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
namespace RB2_H_c73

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

theorem pt0 : ((-194463273/200000000) ≤ Real.cos (6917/2048) ∧ Real.cos (6917/2048) ≤ (-9723163649/10000000000)) ∧ ((-2336683257/10000000000) ≤ Real.sin (6917/2048) ∧ Real.sin (6917/2048) ≤ (-292085407/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp1 : (11329599/16777216) ≤ (((2:ℕ)):ℝ)^(-((145/256):ℝ)) :=
  rpow_lo 2 (by norm_num) (145/256) 145 256 (11329599/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp2 : (((2:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (11360321/16777216) :=
  rpow_hi 2 (by norm_num) (9/16) 144 256 (11360321/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt3 : ((-9226162379/10000000000) ≤ Real.cos (5623/2048) ∧ Real.cos (5623/2048) ≤ (-4613081189/5000000000)) ∧ ((3857191693/10000000000) ≤ Real.sin (5623/2048) ∧ Real.sin (5623/2048) ≤ (1928595847/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp4 : (4502413/8388608) ≤ (((3:ℕ)):ℝ)^(-((145/256):ℝ)) :=
  rpow_lo 3 (by norm_num) (145/256) 145 256 (4502413/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp5 : (((3:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (4521779/8388608) :=
  rpow_hi 3 (by norm_num) (9/16) 144 256 (4521779/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt6 : ((4454031617/5000000000) ≤ Real.cos (483/1024) ∧ Real.cos (483/1024) ≤ (1781612647/2000000000)) ∧ ((4543832019/10000000000) ≤ Real.sin (483/1024) ∧ Real.sin (483/1024) ≤ (227191601/500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp7 : (3825421/8388608) ≤ (((4:ℕ)):ℝ)^(-((145/256):ℝ)) :=
  rpow_lo 4 (by norm_num) (145/256) 145 256 (3825421/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp8 : (((4:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (3846195/8388608) :=
  rpow_hi 4 (by norm_num) (9/16) 144 256 (3846195/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt9 : ((-9045647607/10000000000) ≤ Real.cos (917/256) ∧ Real.cos (917/256) ≤ (-4522823803/5000000000)) ∧ ((-85267249/200000000) ≤ Real.sin (917/256) ∧ Real.sin (917/256) ≤ (-4263362449/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp10 : (3371233/8388608) ≤ (((5:ℕ)):ℝ)^(-((145/256):ℝ)) :=
  rpow_lo 5 (by norm_num) (145/256) 145 256 (3371233/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp11 : (((5:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (6784993/16777216) :=
  rpow_hi 5 (by norm_num) (9/16) 144 256 (6784993/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt12 : ((9872052191/10000000000) ≤ Real.cos (3135/512) ∧ Real.cos (3135/512) ≤ (308501631/312500000)) ∧ ((-398637173/2500000000) ≤ Real.sin (3135/512) ∧ Real.sin (3135/512) ≤ (-1594548691/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp13 : (3040465/8388608) ≤ (((6:ℕ)):ℝ)^(-((145/256):ℝ)) :=
  rpow_lo 6 (by norm_num) (145/256) 145 256 (3040465/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp14 : (((6:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (6123645/16777216) :=
  rpow_hi 6 (by norm_num) (9/16) 144 256 (6123645/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt15 : ((-4054626771/10000000000) ≤ Real.cos (509/256) ∧ Real.cos (509/256) ≤ (-405462677/1000000000)) ∧ ((9141116001/10000000000) ≤ Real.sin (509/256) ∧ Real.sin (509/256) ≤ (4570558001/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp16 : (2786255/8388608) ≤ (((7:ℕ)):ℝ)^(-((145/256):ℝ)) :=
  rpow_lo 7 (by norm_num) (145/256) 145 256 (2786255/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp17 : (((7:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (5615035/16777216) :=
  rpow_hi 7 (by norm_num) (9/16) 144 256 (5615035/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt18 : ((-7599706043/10000000000) ≤ Real.cos (7883/2048) ∧ Real.cos (7883/2048) ≤ (-3799853021/5000000000)) ∧ ((-6499574453/10000000000) ≤ Real.sin (7883/2048) ∧ Real.sin (7883/2048) ≤ (-1624893613/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp19 : (1291647/4194304) ≤ (((8:ℕ)):ℝ)^(-((145/256):ℝ)) :=
  rpow_lo 8 (by norm_num) (145/256) 145 256 (1291647/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp20 : (((8:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (1302183/4194304) :=
  rpow_hi 8 (by norm_num) (9/16) 144 256 (1302183/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt21 : ((7020938309/10000000000) ≤ Real.cos (11245/2048) ∧ Real.cos (11245/2048) ≤ (702093831/1000000000)) ∧ ((-356042221/500000000) ≤ Real.sin (11245/2048) ∧ Real.sin (11245/2048) ≤ (-7120844419/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp22 : (4833155/16777216) ≤ (((9:ℕ)):ℝ)^(-((145/256):ℝ)) :=
  rpow_lo 9 (by norm_num) (145/256) 145 256 (4833155/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp23 : (((9:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (4874821/16777216) :=
  rpow_hi 9 (by norm_num) (9/16) 144 256 (4874821/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt24 : ((1559825991/2000000000) ≤ Real.cos (1385/2048) ∧ Real.cos (1385/2048) ≤ (1949782489/2500000000)) ∧ ((6258879447/10000000000) ≤ Real.sin (1385/2048) ∧ Real.sin (1385/2048) ≤ (782359931/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp25 : (4553165/16777216) ≤ (((10:ℕ)):ℝ)^(-((145/256):ℝ)) :=
  rpow_lo 10 (by norm_num) (145/256) 145 256 (4553165/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp26 : (((10:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (1148577/4194304) :=
  rpow_hi 10 (by norm_num) (9/16) 144 256 (1148577/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt27 : ((-2100693707/5000000000) ≤ Real.cos (4105/2048) ∧ Real.cos (4105/2048) ≤ (-4201387413/10000000000)) ∧ ((9074598823/10000000000) ≤ Real.sin (4105/2048) ∧ Real.sin (4105/2048) ≤ (1134324853/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp28 : (4313883/16777216) ≤ (((11:ℕ)):ℝ)^(-((145/256):ℝ)) :=
  rpow_lo 11 (by norm_num) (145/256) 145 256 (4313883/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp29 : (((11:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (4354485/16777216) :=
  rpow_hi 11 (by norm_num) (9/16) 144 256 (4354485/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt30 : ((-99713669/100000000) ≤ Real.cos (6589/2048) ∧ Real.cos (6589/2048) ≤ (-9971366899/10000000000)) ∧ ((-189050613/2500000000) ≤ Real.sin (6589/2048) ∧ Real.sin (6589/2048) ≤ (-756202451/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp31 : (64163/262144) ≤ (((12:ℕ)):ℝ)^(-((145/256):ℝ)) :=
  rpow_lo 12 (by norm_num) (145/256) 145 256 (64163/262144) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp32 : (((12:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (4146491/16777216) :=
  rpow_hi 12 (by norm_num) (9/16) 144 256 (4146491/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt33 : ((-3707992283/10000000000) ≤ Real.cos (8873/2048) ∧ Real.cos (8873/2048) ≤ (-1853996141/5000000000)) ∧ ((-9287130517/10000000000) ≤ Real.sin (8873/2048) ∧ Real.sin (8873/2048) ≤ (-2321782629/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp34 : (3924417/16777216) ≤ (((13:ℕ)):ℝ)^(-((145/256):ℝ)) :=
  rpow_lo 13 (by norm_num) (145/256) 145 256 (3924417/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp35 : (((13:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (990985/4194304) :=
  rpow_hi 13 (by norm_num) (9/16) 144 256 (990985/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt36 : ((6078369233/10000000000) ≤ Real.cos (10989/2048) ∧ Real.cos (10989/2048) ≤ (3039184617/5000000000)) ∧ ((-3970309417/5000000000) ≤ Real.sin (10989/2048) ∧ Real.sin (10989/2048) ≤ (-7940618833/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp37 : (1881549/8388608) ≤ (((14:ℕ)):ℝ)^(-((145/256):ℝ)) :=
  rpow_lo 14 (by norm_num) (145/256) 145 256 (1881549/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp38 : (((14:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (3802097/16777216) :=
  rpow_hi 14 (by norm_num) (9/16) 144 256 (3802097/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt39 : ((9990345601/10000000000) ≤ Real.cos (45/1024) ∧ Real.cos (45/1024) ≤ (4995172801/5000000000)) ∧ ((219655847/5000000000) ≤ Real.sin (45/1024) ∧ Real.sin (45/1024) ≤ (87862339/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp40 : (56545/262144) ≤ (((15:ℕ)):ℝ)^(-((145/256):ℝ)) :=
  rpow_lo 15 (by norm_num) (145/256) 145 256 (56545/262144) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp41 : (((15:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (1828685/8388608) :=
  rpow_hi 15 (by norm_num) (9/16) 144 256 (1828685/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt42 : ((1467679529/2500000000) ≤ Real.cos (483/512) ∧ Real.cos (483/512) ≤ (5870718117/10000000000)) ∧ ((809534859/1000000000) ≤ Real.sin (483/512) ∧ Real.sin (483/512) ≤ (8095348591/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp43 : (872245/4194304) ≤ (((16:ℕ)):ℝ)^(-((145/256):ℝ)) :=
  rpow_lo 16 (by norm_num) (145/256) 145 256 (872245/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp44 : (((16:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (1763489/8388608) :=
  rpow_hi 16 (by norm_num) (9/16) 144 256 (1763489/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt45 : ((-1080302683/5000000000) ≤ Real.cos (3663/2048) ∧ Real.cos (3663/2048) ≤ (-432121073/2000000000)) ∧ ((9763799693/10000000000) ≤ Real.sin (3663/2048) ∧ Real.sin (3663/2048) ≤ (4881899847/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp46 : (3371209/16777216) ≤ (((17:ℕ)):ℝ)^(-((145/256):ℝ)) :=
  rpow_lo 17 (by norm_num) (145/256) 145 256 (3371209/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp47 : (((17:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (3408731/16777216) :=
  rpow_hi 17 (by norm_num) (9/16) 144 256 (3408731/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt48 : ((-4245197437/5000000000) ≤ Real.cos (2647/1024) ∧ Real.cos (2647/1024) ≤ (-8490394873/10000000000)) ∧ ((5283293943/10000000000) ≤ Real.sin (2647/1024) ∧ Real.sin (2647/1024) ≤ (660411743/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp49 : (1631907/8388608) ≤ (((18:ℕ)):ℝ)^(-((145/256):ℝ)) :=
  rpow_lo 18 (by norm_num) (145/256) 145 256 (1631907/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp50 : (((18:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (1650439/8388608) :=
  rpow_hi 18 (by norm_num) (9/16) 144 256 (1650439/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt51 : ((-9806044037/10000000000) ≤ Real.cos (3419/1024) ∧ Real.cos (3419/1024) ≤ (-2451511009/2500000000)) ∧ ((-1959974581/10000000000) ≤ Real.sin (3419/1024) ∧ Real.sin (3419/1024) ≤ (-97998729/500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp52 : (1582689/8388608) ≤ (((19:ℕ)):ℝ)^(-((145/256):ℝ)) :=
  rpow_lo 19 (by norm_num) (145/256) 145 256 (1582689/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp53 : (((19:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (200125/1048576) :=
  rpow_hi 19 (by norm_num) (9/16) 144 256 (200125/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt54 : ((-6120719807/10000000000) ≤ Real.cos (4151/1024) ∧ Real.cos (4151/1024) ≤ (-3060359903/5000000000)) ∧ ((-988502569/1250000000) ≤ Real.sin (4151/1024) ∧ Real.sin (4151/1024) ≤ (-7908020551/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp55 : (3074737/16777216) ≤ (((20:ℕ)):ℝ)^(-((145/256):ℝ)) :=
  rpow_lo 20 (by norm_num) (145/256) 145 256 (3074737/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp56 : (((20:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (3110935/16777216) :=
  rpow_hi 20 (by norm_num) (9/16) 144 256 (3110935/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt57 : ((42015823/2000000000) ≤ Real.cos (4847/1024) ∧ Real.cos (4847/1024) ≤ (52519779/2500000000)) ∧ ((-1999558619/2000000000) ≤ Real.sin (4847/1024) ∧ Real.sin (4847/1024) ≤ (-4998896547/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp58 : (1495465/8388608) ≤ (((21:ℕ)):ℝ)^(-((145/256):ℝ)) :=
  rpow_lo 21 (by norm_num) (145/256) 145 256 (1495465/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp59 : (((21:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (1513359/8388608) :=
  rpow_hi 21 (by norm_num) (9/16) 144 256 (1513359/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp60 : (2824741/4194304) ≤ (((2:ℕ)):ℝ)^(-((73/128):ℝ)) :=
  rpow_lo 2 (by norm_num) (73/128) 146 256 (2824741/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp61 : (((2:ℕ)):ℝ)^(-((145/256):ℝ)) ≤ (2832401/4194304) :=
  rpow_hi 2 (by norm_num) (145/256) 145 256 (2832401/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp62 : (8966265/16777216) ≤ (((3:ℕ)):ℝ)^(-((73/128):ℝ)) :=
  rpow_lo 3 (by norm_num) (73/128) 146 256 (8966265/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp63 : (((3:ℕ)):ℝ)^(-((145/256):ℝ)) ≤ (9004831/16777216) :=
  rpow_hi 3 (by norm_num) (145/256) 145 256 (9004831/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp64 : (7609523/16777216) ≤ (((4:ℕ)):ℝ)^(-((73/128):ℝ)) :=
  rpow_lo 4 (by norm_num) (73/128) 146 256 (7609523/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp65 : (((4:ℕ)):ℝ)^(-((145/256):ℝ)) ≤ (7650847/16777216) :=
  rpow_hi 4 (by norm_num) (145/256) 145 256 (7650847/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp66 : (3350105/8388608) ≤ (((5:ℕ)):ℝ)^(-((73/128):ℝ)) :=
  rpow_lo 5 (by norm_num) (73/128) 146 256 (3350105/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp67 : (((5:ℕ)):ℝ)^(-((145/256):ℝ)) ≤ (6742471/16777216) :=
  rpow_hi 5 (by norm_num) (145/256) 145 256 (6742471/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp68 : (3019259/8388608) ≤ (((6:ℕ)):ℝ)^(-((73/128):ℝ)) :=
  rpow_lo 6 (by norm_num) (73/128) 146 256 (3019259/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp69 : (((6:ℕ)):ℝ)^(-((145/256):ℝ)) ≤ (6080935/16777216) :=
  rpow_hi 6 (by norm_num) (145/256) 145 256 (6080935/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp70 : (5530313/16777216) ≤ (((7:ℕ)):ℝ)^(-((73/128):ℝ)) :=
  rpow_lo 7 (by norm_num) (73/128) 146 256 (5530313/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp71 : (((7:ℕ)):ℝ)^(-((145/256):ℝ)) ≤ (5572515/16777216) :=
  rpow_hi 7 (by norm_num) (145/256) 145 256 (5572515/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp72 : (5124791/16777216) ≤ (((8:ℕ)):ℝ)^(-((73/128):ℝ)) :=
  rpow_lo 8 (by norm_num) (73/128) 146 256 (5124791/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp73 : (((8:ℕ)):ℝ)^(-((145/256):ℝ)) ≤ (5166593/16777216) :=
  rpow_hi 8 (by norm_num) (145/256) 145 256 (5166593/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp74 : (2395925/8388608) ≤ (((9:ℕ)):ℝ)^(-((73/128):ℝ)) :=
  rpow_lo 9 (by norm_num) (73/128) 146 256 (2395925/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp75 : (((9:ℕ)):ℝ)^(-((145/256):ℝ)) ≤ (604145/2097152) :=
  rpow_hi 9 (by norm_num) (145/256) 145 256 (604145/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp76 : (4512395/16777216) ≤ (((10:ℕ)):ℝ)^(-((73/128):ℝ)) :=
  rpow_lo 10 (by norm_num) (73/128) 146 256 (4512395/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp77 : (((10:ℕ)):ℝ)^(-((145/256):ℝ)) ≤ (2276585/8388608) :=
  rpow_hi 10 (by norm_num) (145/256) 145 256 (2276585/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp78 : (8347/32768) ≤ (((11:ℕ)):ℝ)^(-((73/128):ℝ)) :=
  rpow_lo 11 (by norm_num) (73/128) 146 256 (8347/32768) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp79 : (((11:ℕ)):ℝ)^(-((145/256):ℝ)) ≤ (134809/524288) :=
  rpow_hi 11 (by norm_num) (145/256) 145 256 (134809/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp80 : (4066765/16777216) ≤ (((12:ℕ)):ℝ)^(-((73/128):ℝ)) :=
  rpow_lo 12 (by norm_num) (73/128) 146 256 (4066765/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp81 : (((12:ℕ)):ℝ)^(-((145/256):ℝ)) ≤ (4106437/16777216) :=
  rpow_hi 12 (by norm_num) (145/256) 145 256 (4106437/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp82 : (3885293/16777216) ≤ (((13:ℕ)):ℝ)^(-((73/128):ℝ)) :=
  rpow_lo 13 (by norm_num) (73/128) 146 256 (3885293/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp83 : (((13:ℕ)):ℝ)^(-((145/256):ℝ)) ≤ (1962211/8388608) :=
  rpow_hi 13 (by norm_num) (145/256) 145 256 (1962211/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp84 : (465563/2097152) ≤ (((14:ℕ)):ℝ)^(-((73/128):ℝ)) :=
  rpow_lo 14 (by norm_num) (73/128) 146 256 (465563/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp85 : (((14:ℕ)):ℝ)^(-((145/256):ℝ)) ≤ (3763103/16777216) :=
  rpow_hi 14 (by norm_num) (145/256) 145 256 (3763103/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp86 : (27975/131072) ≤ (((15:ℕ)):ℝ)^(-((73/128):ℝ)) :=
  rpow_lo 15 (by norm_num) (73/128) 146 256 (27975/131072) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp87 : (((15:ℕ)):ℝ)^(-((145/256):ℝ)) ≤ (3618885/16777216) :=
  rpow_hi 15 (by norm_num) (145/256) 145 256 (3618885/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp88 : (3451397/16777216) ≤ (((16:ℕ)):ℝ)^(-((73/128):ℝ)) :=
  rpow_lo 16 (by norm_num) (73/128) 146 256 (3451397/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp89 : (((16:ℕ)):ℝ)^(-((145/256):ℝ)) ≤ (3488985/16777216) :=
  rpow_hi 16 (by norm_num) (145/256) 145 256 (3488985/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp90 : (416763/2097152) ≤ (((17:ℕ)):ℝ)^(-((73/128):ℝ)) :=
  rpow_lo 17 (by norm_num) (73/128) 146 256 (416763/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp91 : (((17:ℕ)):ℝ)^(-((145/256):ℝ)) ≤ (1685607/8388608) :=
  rpow_hi 17 (by norm_num) (145/256) 145 256 (1685607/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp92 : (3227171/16777216) ≤ (((18:ℕ)):ℝ)^(-((73/128):ℝ)) :=
  rpow_lo 18 (by norm_num) (73/128) 146 256 (3227171/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp93 : (((18:ℕ)):ℝ)^(-((145/256):ℝ)) ≤ (3263819/16777216) :=
  rpow_hi 18 (by norm_num) (145/256) 145 256 (3263819/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp94 : (3129179/16777216) ≤ (((19:ℕ)):ℝ)^(-((73/128):ℝ)) :=
  rpow_lo 19 (by norm_num) (73/128) 146 256 (3129179/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp95 : (((19:ℕ)):ℝ)^(-((145/256):ℝ)) ≤ (3165383/16777216) :=
  rpow_hi 19 (by norm_num) (145/256) 145 256 (3165383/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp96 : (1519483/8388608) ≤ (((20:ℕ)):ℝ)^(-((73/128):ℝ)) :=
  rpow_lo 20 (by norm_num) (73/128) 146 256 (1519483/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp97 : (((20:ℕ)):ℝ)^(-((145/256):ℝ)) ≤ (1537371/8388608) :=
  rpow_hi 20 (by norm_num) (145/256) 145 256 (1537371/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt98 : ((-9712801169/10000000000) ≤ Real.cos (3463/1024) ∧ Real.cos (3463/1024) ≤ (-607050073/625000000)) ∧ ((-2379389303/10000000000) ≤ Real.sin (3463/1024) ∧ Real.sin (3463/1024) ≤ (-1189694651/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt99 : ((-9252314127/10000000000) ≤ Real.cos (5637/2048) ∧ Real.cos (5637/2048) ≤ (-4626157063/5000000000)) ∧ ((237127037/625000000) ≤ Real.sin (5637/2048) ∧ Real.sin (5637/2048) ≤ (3794032593/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt100 : ((1773105159/2000000000) ≤ Real.cos (985/2048) ∧ Real.cos (985/2048) ≤ (2216381449/2500000000)) ∧ ((4626278457/10000000000) ≤ Real.sin (985/2048) ∧ Real.sin (985/2048) ≤ (2313139229/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt101 : ((-9001456717/10000000000) ≤ Real.cos (7357/2048) ∧ Real.cos (7357/2048) ≤ (-2250364179/2500000000)) ∧ ((-2177944959/5000000000) ≤ Real.sin (7357/2048) ∧ Real.sin (7357/2048) ≤ (-4355889917/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt102 : ((9890060029/10000000000) ≤ Real.cos (3141/512) ∧ Real.cos (3141/512) ≤ (989006003/1000000000)) ∧ ((-73937687/500000000) ≤ Real.sin (3141/512) ∧ Real.sin (3141/512) ≤ (-1478753739/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt103 : ((-2085173119/5000000000) ≤ Real.cos (2049/1024) ∧ Real.cos (2049/1024) ≤ (-4170346237/10000000000)) ∧ ((9088905999/10000000000) ≤ Real.sin (2049/1024) ∧ Real.sin (2049/1024) ≤ (4544453/5000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt104 : ((-234691787/312500000) ≤ Real.cos (7911/2048) ∧ Real.cos (7911/2048) ≤ (-7510137183/10000000000)) ∧ ((-3301433003/5000000000) ≤ Real.sin (7911/2048) ∧ Real.sin (7911/2048) ≤ (-1320573201/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt105 : ((1781122643/2500000000) ≤ Real.cos (11275/2048) ∧ Real.cos (11275/2048) ≤ (7124490573/10000000000)) ∧ ((-438577397/625000000) ≤ Real.sin (11275/2048) ∧ Real.sin (11275/2048) ≤ (-7017238351/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt106 : ((3851750611/5000000000) ≤ Real.cos (177/256) ∧ Real.cos (177/256) ≤ (7703501223/10000000000)) ∧ ((6376211171/10000000000) ≤ Real.sin (177/256) ∧ Real.sin (177/256) ≤ (1594052793/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt107 : ((-4342659397/10000000000) ≤ Real.cos (4137/2048) ∧ Real.cos (4137/2048) ≤ (-1085664849/2500000000)) ∧ ((9007847099/10000000000) ≤ Real.sin (4137/2048) ∧ Real.sin (4137/2048) ≤ (90078471/100000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt108 : ((-9957888081/10000000000) ≤ Real.cos (3311/1024) ∧ Real.cos (3311/1024) ≤ (-124473601/125000000)) ∧ ((-229192193/2500000000) ≤ Real.sin (3311/1024) ∧ Real.sin (3311/1024) ≤ (-916768771/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt109 : ((-354874293/1000000000) ≤ Real.cos (2227/512) ∧ Real.cos (2227/512) ≤ (-3548742929/10000000000)) ∧ ((-4674570131/5000000000) ≤ Real.sin (2227/512) ∧ Real.sin (2227/512) ≤ (-9349140261/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt110 : ((6213178951/10000000000) ≤ Real.cos (689/128) ∧ Real.cos (689/128) ≤ (776647369/1250000000)) ∧ ((-7835585959/10000000000) ≤ Real.sin (689/128) ∧ Real.sin (689/128) ≤ (-3917792979/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt111 : ((4990389447/5000000000) ≤ Real.cos (127/2048) ∧ Real.cos (127/2048) ≤ (1996155779/2000000000)) ∧ ((24788793/400000000) ≤ Real.sin (127/2048) ∧ Real.sin (127/2048) ≤ (309859913/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt112 : ((228780381/400000000) ≤ Real.cos (985/1024) ∧ Real.cos (985/1024) ≤ (2859754763/5000000000)) ∧ ((8202878201/10000000000) ≤ Real.sin (985/1024) ∧ Real.sin (985/1024) ≤ (4101439101/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt113 : ((-2341387311/10000000000) ≤ Real.cos (3701/2048) ∧ Real.cos (3701/2048) ≤ (-234138731/1000000000)) ∧ ((9722031961/10000000000) ≤ Real.sin (3701/2048) ∧ Real.sin (3701/2048) ≤ (4861015981/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt114 : ((-4294729493/5000000000) ≤ Real.cos (5333/2048) ∧ Real.cos (5333/2048) ≤ (-1717891797/2000000000)) ∧ ((2560331733/5000000000) ≤ Real.sin (5333/2048) ∧ Real.sin (5333/2048) ≤ (5120663467/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt115 : ((-4883472303/5000000000) ≤ Real.cos (6877/2048) ∧ Real.cos (6877/2048) ≤ (-1953388921/2000000000)) ∧ ((-1073172059/5000000000) ≤ Real.sin (6877/2048) ∧ Real.sin (6877/2048) ≤ (-2146344117/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt116 : ((-5965108703/10000000000) ≤ Real.cos (4171/1024) ∧ Real.cos (4171/1024) ≤ (-2982554351/5000000000)) ∧ ((-8026049973/10000000000) ≤ Real.sin (4171/1024) ∧ Real.sin (4171/1024) ≤ (-2006512493/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt117 : ((410174781/10000000000) ≤ Real.cos (9735/2048) ∧ Real.cos (9735/2048) ≤ (205087391/5000000000)) ∧ ((-2497896073/2500000000) ≤ Real.sin (9735/2048) ∧ Real.sin (9735/2048) ≤ (-9991584291/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp118 : (2955571/16777216) ≤ (((21:ℕ)):ℝ)^(-((73/128):ℝ)) :=
  rpow_lo 21 (by norm_num) (73/128) 146 256 (2955571/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp119 : (((21:ℕ)):ℝ)^(-((145/256):ℝ)) ≤ (2990935/16777216) :=
  rpow_hi 21 (by norm_num) (145/256) 145 256 (2990935/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp120 : (2817103/4194304) ≤ (((2:ℕ)):ℝ)^(-((147/256):ℝ)) :=
  rpow_lo 2 (by norm_num) (147/256) 147 256 (2817103/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp121 : (((2:ℕ)):ℝ)^(-((73/128):ℝ)) ≤ (11298969/16777216) :=
  rpow_hi 2 (by norm_num) (73/128) 146 256 (11298969/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp122 : (8927869/16777216) ≤ (((3:ℕ)):ℝ)^(-((147/256):ℝ)) :=
  rpow_lo 3 (by norm_num) (147/256) 147 256 (8927869/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp123 : (((3:ℕ)):ℝ)^(-((73/128):ℝ)) ≤ (4483135/8388608) :=
  rpow_hi 3 (by norm_num) (73/128) 146 256 (4483135/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp124 : (7568427/16777216) ≤ (((4:ℕ)):ℝ)^(-((147/256):ℝ)) :=
  rpow_lo 4 (by norm_num) (147/256) 147 256 (7568427/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp125 : (((4:ℕ)):ℝ)^(-((73/128):ℝ)) ≤ (951191/2097152) :=
  rpow_hi 4 (by norm_num) (73/128) 146 256 (951191/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp126 : (6658219/16777216) ≤ (((5:ℕ)):ℝ)^(-((147/256):ℝ)) :=
  rpow_lo 5 (by norm_num) (147/256) 147 256 (6658219/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp127 : (((5:ℕ)):ℝ)^(-((73/128):ℝ)) ≤ (6700215/16777216) :=
  rpow_hi 5 (by norm_num) (73/128) 146 256 (6700215/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp128 : (5996401/16777216) ≤ (((6:ℕ)):ℝ)^(-((147/256):ℝ)) :=
  rpow_lo 6 (by norm_num) (147/256) 147 256 (5996401/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp129 : (((6:ℕ)):ℝ)^(-((73/128):ℝ)) ≤ (6038523/16777216) :=
  rpow_hi 6 (by norm_num) (73/128) 146 256 (6038523/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp130 : (5488435/16777216) ≤ (((7:ℕ)):ℝ)^(-((147/256):ℝ)) :=
  rpow_lo 7 (by norm_num) (147/256) 147 256 (5488435/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp131 : (((7:ℕ)):ℝ)^(-((73/128):ℝ)) ≤ (2765159/8388608) :=
  rpow_hi 7 (by norm_num) (73/128) 146 256 (2765159/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp132 : (1270833/4194304) ≤ (((8:ℕ)):ℝ)^(-((147/256):ℝ)) :=
  rpow_lo 8 (by norm_num) (147/256) 147 256 (1270833/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp133 : (((8:ℕ)):ℝ)^(-((73/128):ℝ)) ≤ (1281199/4194304) :=
  rpow_hi 8 (by norm_num) (73/128) 146 256 (1281199/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp134 : (2375449/8388608) ≤ (((9:ℕ)):ℝ)^(-((147/256):ℝ)) :=
  rpow_lo 9 (by norm_num) (147/256) 147 256 (2375449/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp135 : (((9:ℕ)):ℝ)^(-((73/128):ℝ)) ≤ (4791855/16777216) :=
  rpow_hi 9 (by norm_num) (73/128) 146 256 (4791855/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp136 : (4471991/16777216) ≤ (((10:ℕ)):ℝ)^(-((147/256):ℝ)) :=
  rpow_lo 10 (by norm_num) (147/256) 147 256 (4471991/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp137 : (((10:ℕ)):ℝ)^(-((73/128):ℝ)) ≤ (282025/1048576) :=
  rpow_hi 10 (by norm_num) (73/128) 146 256 (282025/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp138 : (1058455/4194304) ≤ (((11:ℕ)):ℝ)^(-((147/256):ℝ)) :=
  rpow_lo 11 (by norm_num) (147/256) 147 256 (1058455/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp139 : (((11:ℕ)):ℝ)^(-((73/128):ℝ)) ≤ (4273669/16777216) :=
  rpow_hi 11 (by norm_num) (73/128) 146 256 (4273669/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp140 : (4027481/16777216) ≤ (((12:ℕ)):ℝ)^(-((147/256):ℝ)) :=
  rpow_lo 12 (by norm_num) (147/256) 147 256 (4027481/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp141 : (((12:ℕ)):ℝ)^(-((73/128):ℝ)) ≤ (2033385/8388608) :=
  rpow_hi 12 (by norm_num) (73/128) 146 256 (2033385/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp142 : (3846559/16777216) ≤ (((13:ℕ)):ℝ)^(-((147/256):ℝ)) :=
  rpow_lo 13 (by norm_num) (147/256) 147 256 (3846559/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp143 : (((13:ℕ)):ℝ)^(-((73/128):ℝ)) ≤ (1942649/8388608) :=
  rpow_hi 13 (by norm_num) (73/128) 146 256 (1942649/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp144 : (1843153/8388608) ≤ (((14:ℕ)):ℝ)^(-((147/256):ℝ)) :=
  rpow_lo 14 (by norm_num) (147/256) 147 256 (1843153/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp145 : (((14:ℕ)):ℝ)^(-((73/128):ℝ)) ≤ (3724509/16777216) :=
  rpow_hi 14 (by norm_num) (73/128) 146 256 (3724509/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp146 : (3543121/16777216) ≤ (((15:ℕ)):ℝ)^(-((147/256):ℝ)) :=
  rpow_lo 15 (by norm_num) (147/256) 147 256 (3543121/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp147 : (((15:ℕ)):ℝ)^(-((73/128):ℝ)) ≤ (3580805/16777216) :=
  rpow_hi 15 (by norm_num) (73/128) 146 256 (3580805/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp148 : (1707109/8388608) ≤ (((16:ℕ)):ℝ)^(-((147/256):ℝ)) :=
  rpow_lo 16 (by norm_num) (147/256) 147 256 (1707109/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp149 : (((16:ℕ)):ℝ)^(-((73/128):ℝ)) ≤ (1725701/8388608) :=
  rpow_hi 16 (by norm_num) (73/128) 146 256 (1725701/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp150 : (25761/131072) ≤ (((17:ℕ)):ℝ)^(-((147/256):ℝ)) :=
  rpow_lo 17 (by norm_num) (147/256) 147 256 (25761/131072) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp151 : (((17:ℕ)):ℝ)^(-((73/128):ℝ)) ≤ (3334109/16777216) :=
  rpow_hi 17 (by norm_num) (73/128) 146 256 (3334109/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp152 : (3190939/16777216) ≤ (((18:ℕ)):ℝ)^(-((147/256):ℝ)) :=
  rpow_lo 18 (by norm_num) (147/256) 147 256 (3190939/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp153 : (((18:ℕ)):ℝ)^(-((73/128):ℝ)) ≤ (403397/2097152) :=
  rpow_hi 18 (by norm_num) (73/128) 146 256 (403397/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp154 : (1546697/8388608) ≤ (((19:ℕ)):ℝ)^(-((147/256):ℝ)) :=
  rpow_lo 19 (by norm_num) (147/256) 147 256 (1546697/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp155 : (((19:ℕ)):ℝ)^(-((73/128):ℝ)) ≤ (97787/524288) :=
  rpow_hi 19 (by norm_num) (73/128) 146 256 (97787/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp156 : (3003611/16777216) ≤ (((20:ℕ)):ℝ)^(-((147/256):ℝ)) :=
  rpow_lo 20 (by norm_num) (147/256) 147 256 (3003611/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp157 : (((20:ℕ)):ℝ)^(-((73/128):ℝ)) ≤ (3038971/16777216) :=
  rpow_hi 20 (by norm_num) (73/128) 146 256 (3038971/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp158 : (11237943/16777216) ≤ (((2:ℕ)):ℝ)^(-((37/64):ℝ)) :=
  rpow_lo 2 (by norm_num) (37/64) 148 256 (11237943/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp159 : (((2:ℕ)):ℝ)^(-((147/256):ℝ)) ≤ (11268417/16777216) :=
  rpow_hi 2 (by norm_num) (147/256) 147 256 (11268417/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp160 : (8889637/16777216) ≤ (((3:ℕ)):ℝ)^(-((37/64):ℝ)) :=
  rpow_lo 3 (by norm_num) (37/64) 148 256 (8889637/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp161 : (((3:ℕ)):ℝ)^(-((147/256):ℝ)) ≤ (4463937/8388608) :=
  rpow_hi 3 (by norm_num) (147/256) 147 256 (4463937/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp162 : (7527553/16777216) ≤ (((4:ℕ)):ℝ)^(-((37/64):ℝ)) :=
  rpow_lo 4 (by norm_num) (37/64) 148 256 (7527553/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp163 : (((4:ℕ)):ℝ)^(-((147/256):ℝ)) ≤ (473027/1048576) :=
  rpow_hi 4 (by norm_num) (147/256) 147 256 (473027/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp164 : (6616491/16777216) ≤ (((5:ℕ)):ℝ)^(-((37/64):ℝ)) :=
  rpow_lo 5 (by norm_num) (37/64) 148 256 (6616491/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp165 : (((5:ℕ)):ℝ)^(-((147/256):ℝ)) ≤ (416139/1048576) :=
  rpow_hi 5 (by norm_num) (147/256) 147 256 (416139/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp166 : (2977289/8388608) ≤ (((6:ℕ)):ℝ)^(-((37/64):ℝ)) :=
  rpow_lo 6 (by norm_num) (37/64) 148 256 (2977289/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp167 : (((6:ℕ)):ℝ)^(-((147/256):ℝ)) ≤ (2998203/8388608) :=
  rpow_hi 6 (by norm_num) (147/256) 147 256 (2998203/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp168 : (5446875/16777216) ≤ (((7:ℕ)):ℝ)^(-((37/64):ℝ)) :=
  rpow_lo 7 (by norm_num) (37/64) 148 256 (5446875/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp169 : (((7:ℕ)):ℝ)^(-((147/256):ℝ)) ≤ (686055/2097152) :=
  rpow_hi 7 (by norm_num) (147/256) 147 256 (686055/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp170 : (157569/524288) ≤ (((8:ℕ)):ℝ)^(-((37/64):ℝ)) :=
  rpow_lo 8 (by norm_num) (37/64) 148 256 (157569/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp171 : (((8:ℕ)):ℝ)^(-((147/256):ℝ)) ≤ (5083337/16777216) :=
  rpow_hi 8 (by norm_num) (147/256) 147 256 (5083337/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp172 : (588787/2097152) ≤ (((9:ℕ)):ℝ)^(-((37/64):ℝ)) :=
  rpow_lo 9 (by norm_num) (37/64) 148 256 (588787/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp173 : (((9:ℕ)):ℝ)^(-((147/256):ℝ)) ≤ (4750903/16777216) :=
  rpow_hi 9 (by norm_num) (147/256) 147 256 (4750903/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp174 : (1107987/4194304) ≤ (((10:ℕ)):ℝ)^(-((37/64):ℝ)) :=
  rpow_lo 10 (by norm_num) (37/64) 148 256 (1107987/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp175 : (((10:ℕ)):ℝ)^(-((147/256):ℝ)) ≤ (1117999/4194304) :=
  rpow_hi 10 (by norm_num) (147/256) 147 256 (1117999/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp176 : (1048587/4194304) ≤ (((11:ℕ)):ℝ)^(-((37/64):ℝ)) :=
  rpow_lo 11 (by norm_num) (37/64) 148 256 (1048587/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp177 : (((11:ℕ)):ℝ)^(-((147/256):ℝ)) ≤ (4233825/16777216) :=
  rpow_hi 11 (by norm_num) (147/256) 147 256 (4233825/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp178 : (3988577/16777216) ≤ (((12:ℕ)):ℝ)^(-((37/64):ℝ)) :=
  rpow_lo 12 (by norm_num) (37/64) 148 256 (3988577/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp179 : (((12:ℕ)):ℝ)^(-((147/256):ℝ)) ≤ (2013743/8388608) :=
  rpow_hi 12 (by norm_num) (147/256) 147 256 (2013743/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp180 : (952053/4194304) ≤ (((13:ℕ)):ℝ)^(-((37/64):ℝ)) :=
  rpow_lo 13 (by norm_num) (37/64) 148 256 (952053/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp181 : (((13:ℕ)):ℝ)^(-((147/256):ℝ)) ≤ (961641/4194304) :=
  rpow_hi 13 (by norm_num) (147/256) 147 256 (961641/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp182 : (912125/4194304) ≤ (((14:ℕ)):ℝ)^(-((37/64):ℝ)) :=
  rpow_lo 14 (by norm_num) (37/64) 148 256 (912125/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp183 : (((14:ℕ)):ℝ)^(-((147/256):ℝ)) ≤ (3686311/16777216) :=
  rpow_hi 14 (by norm_num) (147/256) 147 256 (3686311/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp184 : (1752919/8388608) ≤ (((15:ℕ)):ℝ)^(-((37/64):ℝ)) :=
  rpow_lo 15 (by norm_num) (37/64) 148 256 (1752919/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp185 : (((15:ℕ)):ℝ)^(-((147/256):ℝ)) ≤ (1771563/8388608) :=
  rpow_hi 15 (by norm_num) (147/256) 147 256 (1771563/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp186 : (3377441/16777216) ≤ (((16:ℕ)):ℝ)^(-((37/64):ℝ)) :=
  rpow_lo 16 (by norm_num) (37/64) 148 256 (3377441/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp187 : (((16:ℕ)):ℝ)^(-((147/256):ℝ)) ≤ (3414223/16777216) :=
  rpow_hi 16 (by norm_num) (147/256) 147 256 (3414223/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp188 : (815279/4194304) ≤ (((17:ℕ)):ℝ)^(-((37/64):ℝ)) :=
  rpow_lo 17 (by norm_num) (37/64) 148 256 (815279/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp189 : (((17:ℕ)):ℝ)^(-((147/256):ℝ)) ≤ (3297413/16777216) :=
  rpow_hi 17 (by norm_num) (147/256) 147 256 (3297413/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp190 : (3155115/16777216) ≤ (((18:ℕ)):ℝ)^(-((37/64):ℝ)) :=
  rpow_lo 18 (by norm_num) (37/64) 148 256 (3155115/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp191 : (((18:ℕ)):ℝ)^(-((147/256):ℝ)) ≤ (99717/524288) :=
  rpow_hi 18 (by norm_num) (147/256) 147 256 (99717/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp192 : (3058019/16777216) ≤ (((19:ℕ)):ℝ)^(-((37/64):ℝ)) :=
  rpow_lo 19 (by norm_num) (37/64) 148 256 (3058019/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp193 : (((19:ℕ)):ℝ)^(-((147/256):ℝ)) ≤ (3093399/16777216) :=
  rpow_hi 19 (by norm_num) (147/256) 147 256 (3093399/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp194 : (2920629/16777216) ≤ (((21:ℕ)):ℝ)^(-((147/256):ℝ)) :=
  rpow_lo 21 (by norm_num) (147/256) 147 256 (2920629/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp195 : (((21:ℕ)):ℝ)^(-((73/128):ℝ)) ≤ (369447/2097152) :=
  rpow_hi 21 (by norm_num) (73/128) 146 256 (369447/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp196 : (742167/4194304) ≤ (((20:ℕ)):ℝ)^(-((37/64):ℝ)) :=
  rpow_lo 20 (by norm_num) (37/64) 148 256 (742167/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp197 : (((20:ℕ)):ℝ)^(-((147/256):ℝ)) ≤ (93863/524288) :=
  rpow_hi 20 (by norm_num) (147/256) 147 256 (93863/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt198 : ((-2436105781/2500000000) ≤ Real.cos (3449/1024) ∧ Real.cos (3449/1024) ≤ (-9744423123/10000000000)) ∧ ((-1123189431/5000000000) ≤ Real.sin (3449/1024) ∧ Real.sin (3449/1024) ≤ (-2246378861/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp199 : (2794313/4194304) ≤ (((2:ℕ)):ℝ)^(-((75/128):ℝ)) :=
  rpow_lo 2 (by norm_num) (75/128) 75 128 (2794313/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp200 : (((2:ℕ)):ℝ)^(-((37/64):ℝ)) ≤ (2809487/4194304) :=
  rpow_hi 2 (by norm_num) (37/64) 74 128 (2809487/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt201 : ((-4584336363/5000000000) ≤ Real.cos (5593/2048) ∧ Real.cos (5593/2048) ≤ (-366746909/400000000)) ∧ ((3991921899/10000000000) ≤ Real.sin (5593/2048) ∧ Real.sin (5593/2048) ≤ (39919219/100000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp202 : (8813665/16777216) ≤ (((3:ℕ)):ℝ)^(-((75/128):ℝ)) :=
  rpow_lo 3 (by norm_num) (75/128) 75 128 (8813665/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp203 : (((3:ℕ)):ℝ)^(-((37/64):ℝ)) ≤ (4444821/8388608) :=
  rpow_hi 3 (by norm_num) (37/64) 74 128 (4444821/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt204 : ((8988695749/10000000000) ≤ Real.cos (929/2048) ∧ Real.cos (929/2048) ≤ (35954783/40000000)) ∧ ((2191081281/5000000000) ≤ Real.sin (929/2048) ∧ Real.sin (929/2048) ≤ (4382162563/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp205 : (3723233/8388608) ≤ (((4:ℕ)):ℝ)^(-((75/128):ℝ)) :=
  rpow_lo 4 (by norm_num) (75/128) 75 128 (3723233/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp206 : (((4:ℕ)):ℝ)^(-((37/64):ℝ)) ≤ (3763779/8388608) :=
  rpow_hi 4 (by norm_num) (37/64) 74 128 (3763779/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt207 : ((-9135148681/10000000000) ≤ Real.cos (1823/512) ∧ Real.cos (1823/512) ≤ (-228378717/250000000)) ∧ ((-2034026707/5000000000) ≤ Real.sin (1823/512) ∧ Real.sin (1823/512) ≤ (-4068053413/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp208 : (6533817/16777216) ≤ (((5:ℕ)):ℝ)^(-((75/128):ℝ)) :=
  rpow_lo 5 (by norm_num) (75/128) 75 128 (6533817/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp209 : (((5:ℕ)):ℝ)^(-((37/64):ℝ)) ≤ (413531/1048576) :=
  rpow_hi 5 (by norm_num) (37/64) 74 128 (413531/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt210 : ((9831079549/10000000000) ≤ Real.cos (12491/2048) ∧ Real.cos (12491/2048) ≤ (196621591/200000000)) ∧ ((-915133173/5000000000) ≤ Real.sin (12491/2048) ∧ Real.sin (12491/2048) ≤ (-366053269/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp211 : (2935903/8388608) ≤ (((6:ℕ)):ℝ)^(-((75/128):ℝ)) :=
  rpow_lo 6 (by norm_num) (75/128) 75 128 (2935903/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp212 : (((6:ℕ)):ℝ)^(-((37/64):ℝ)) ≤ (5954583/16777216) :=
  rpow_hi 6 (by norm_num) (37/64) 74 128 (5954583/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt213 : ((-3816733439/10000000000) ≤ Real.cos (4019/2048) ∧ Real.cos (4019/2048) ≤ (-1908366719/5000000000)) ∧ ((4621486391/5000000000) ≤ Real.sin (4019/2048) ∧ Real.sin (4019/2048) ≤ (9242972783/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp214 : (5364695/16777216) ≤ (((7:ℕ)):ℝ)^(-((75/128):ℝ)) :=
  rpow_lo 7 (by norm_num) (75/128) 75 128 (5364695/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp215 : (((7:ℕ)):ℝ)^(-((37/64):ℝ)) ≤ (170215/524288) :=
  rpow_hi 7 (by norm_num) (37/64) 74 128 (170215/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt216 : ((-7774565737/10000000000) ≤ Real.cos (7827/2048) ∧ Real.cos (7827/2048) ≤ (-971820717/1250000000)) ∧ ((-3144683117/5000000000) ≤ Real.sin (7827/2048) ∧ Real.sin (7827/2048) ≤ (-6289366233/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp217 : (1240239/4194304) ≤ (((8:ℕ)):ℝ)^(-((75/128):ℝ)) :=
  rpow_lo 8 (by norm_num) (75/128) 75 128 (1240239/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp218 : (((8:ℕ)):ℝ)^(-((37/64):ℝ)) ≤ (5042213/16777216) :=
  rpow_hi 8 (by norm_num) (37/64) 74 128 (5042213/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt219 : ((681291191/1000000000) ≤ Real.cos (5593/1024) ∧ Real.cos (5593/1024) ≤ (6812911911/10000000000)) ∧ ((-228753909/312500000) ≤ Real.sin (5593/1024) ∧ Real.sin (5593/1024) ≤ (-7320125087/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp220 : (2315065/8388608) ≤ (((9:ℕ)):ℝ)^(-((75/128):ℝ)) :=
  rpow_lo 9 (by norm_num) (75/128) 75 128 (2315065/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp221 : (((9:ℕ)):ℝ)^(-((37/64):ℝ)) ≤ (4710301/16777216) :=
  rpow_hi 9 (by norm_num) (37/64) 74 128 (4710301/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt222 : ((3993971839/5000000000) ≤ Real.cos (661/1024) ∧ Real.cos (661/1024) ≤ (7987943679/10000000000)) ∧ ((3008020769/5000000000) ≤ Real.sin (661/1024) ∧ Real.sin (661/1024) ≤ (6016041539/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp223 : (4352935/16777216) ≤ (((10:ℕ)):ℝ)^(-((75/128):ℝ)) :=
  rpow_lo 10 (by norm_num) (75/128) 75 128 (4352935/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp224 : (((10:ℕ)):ℝ)^(-((37/64):ℝ)) ≤ (4431953/16777216) :=
  rpow_hi 10 (by norm_num) (37/64) 74 128 (4431953/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt225 : ((-782261541/2000000000) ≤ Real.cos (505/256) ∧ Real.cos (505/256) ≤ (-488913463/1250000000)) ∧ ((920335113/1000000000) ≤ Real.sin (505/256) ∧ Real.sin (505/256) ≤ (9203351131/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp226 : (4116505/16777216) ≤ (((11:ℕ)):ℝ)^(-((75/128):ℝ)) :=
  rpow_lo 11 (by norm_num) (75/128) 75 128 (4116505/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp227 : (((11:ℕ)):ℝ)^(-((37/64):ℝ)) ≤ (4194353/16777216) :=
  rpow_hi 11 (by norm_num) (37/64) 74 128 (4194353/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt228 : ((-4995383013/5000000000) ≤ Real.cos (3261/1024) ∧ Real.cos (3261/1024) ≤ (-399630641/400000000)) ∧ ((-429644297/10000000000) ≤ Real.sin (3261/1024) ∧ Real.sin (3261/1024) ≤ (-53705537/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp229 : (977973/4194304) ≤ (((12:ℕ)):ℝ)^(-((75/128):ℝ)) :=
  rpow_lo 12 (by norm_num) (75/128) 75 128 (977973/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp230 : (((12:ℕ)):ℝ)^(-((37/64):ℝ)) ≤ (1994291/8388608) :=
  rpow_hi 12 (by norm_num) (37/64) 74 128 (1994291/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt231 : ((-2009362643/5000000000) ≤ Real.cos (2201/512) ∧ Real.cos (2201/512) ≤ (-803745057/2000000000)) ∧ ((-9156956213/10000000000) ≤ Real.sin (2201/512) ∧ Real.sin (2201/512) ≤ (-2289239053/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp232 : (933165/4194304) ≤ (((13:ℕ)):ℝ)^(-((75/128):ℝ)) :=
  rpow_lo 13 (by norm_num) (75/128) 75 128 (933165/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp233 : (((13:ℕ)):ℝ)^(-((37/64):ℝ)) ≤ (3808217/16777216) :=
  rpow_hi 13 (by norm_num) (37/64) 74 128 (3808217/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt234 : ((2899743457/5000000000) ≤ Real.cos (5459/1024) ∧ Real.cos (5459/1024) ≤ (1159897383/2000000000)) ∧ ((-8146530031/10000000000) ≤ Real.sin (5459/1024) ∧ Real.sin (5459/1024) ≤ (-814653003/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp235 : (1787023/8388608) ≤ (((14:ℕ)):ℝ)^(-((75/128):ℝ)) :=
  rpow_lo 14 (by norm_num) (75/128) 75 128 (1787023/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp236 : (((14:ℕ)):ℝ)^(-((37/64):ℝ)) ≤ (3648505/16777216) :=
  rpow_hi 14 (by norm_num) (37/64) 74 128 (3648505/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt237 : ((4999827003/5000000000) ≤ Real.cos (12885/2048) ∧ Real.cos (12885/2048) ≤ (9999654007/10000000000)) ∧ ((83185031/10000000000) ≤ Real.sin (12885/2048) ∧ Real.sin (12885/2048) ≤ (10398129/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp238 : (3432445/16777216) ≤ (((15:ℕ)):ℝ)^(-((75/128):ℝ)) :=
  rpow_lo 15 (by norm_num) (75/128) 75 128 (3432445/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp239 : (((15:ℕ)):ℝ)^(-((37/64):ℝ)) ≤ (3505843/16777216) :=
  rpow_hi 15 (by norm_num) (37/64) 74 128 (3505843/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt240 : ((6163176193/10000000000) ≤ Real.cos (1857/2048) ∧ Real.cos (1857/2048) ≤ (3081588097/5000000000)) ∧ ((314999071/400000000) ≤ Real.sin (1857/2048) ∧ Real.sin (1857/2048) ≤ (984372097/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp241 : (3305069/16777216) ≤ (((16:ℕ)):ℝ)^(-((75/128):ℝ)) :=
  rpow_lo 16 (by norm_num) (75/128) 75 128 (3305069/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp242 : (((16:ℕ)):ℝ)^(-((37/64):ℝ)) ≤ (1688723/8388608) :=
  rpow_hi 16 (by norm_num) (37/64) 74 128 (1688723/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt243 : ((-1792068943/10000000000) ≤ Real.cos (1793/1024) ∧ Real.cos (1793/1024) ≤ (-896034471/5000000000)) ∧ ((2459528523/2500000000) ≤ Real.sin (1793/1024) ∧ Real.sin (1793/1024) ≤ (9838114093/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp244 : (1594863/8388608) ≤ (((17:ℕ)):ℝ)^(-((75/128):ℝ)) :=
  rpow_lo 17 (by norm_num) (75/128) 75 128 (1594863/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp245 : (((17:ℕ)):ℝ)^(-((37/64):ℝ)) ≤ (3261121/16777216) :=
  rpow_hi 17 (by norm_num) (37/64) 74 128 (3261121/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt246 : ((-1656613447/2000000000) ≤ Real.cos (163/64) ∧ Real.cos (163/64) ≤ (-4141533617/5000000000)) ∧ ((2801374537/5000000000) ≤ Real.sin (163/64) ∧ Real.sin (163/64) ≤ (224109963/400000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp247 : (3084667/16777216) ≤ (((18:ℕ)):ℝ)^(-((75/128):ℝ)) :=
  rpow_lo 18 (by norm_num) (75/128) 75 128 (3084667/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp248 : (((18:ℕ)):ℝ)^(-((37/64):ℝ)) ≤ (197195/1048576) :=
  rpow_hi 18 (by norm_num) (37/64) 74 128 (197195/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt249 : ((-1234388201/1250000000) ≤ Real.cos (3379/1024) ∧ Real.cos (3379/1024) ≤ (-9875105607/10000000000)) ∧ ((-19694103/125000000) ≤ Real.sin (3379/1024) ∧ Real.sin (3379/1024) ≤ (-1575528239/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp250 : (747119/4194304) ≤ (((19:ℕ)):ℝ)^(-((75/128):ℝ)) :=
  rpow_lo 19 (by norm_num) (75/128) 75 128 (747119/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp251 : (((19:ℕ)):ℝ)^(-((37/64):ℝ)) ≤ (382253/2097152) :=
  rpow_hi 19 (by norm_num) (37/64) 74 128 (382253/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt252 : ((-257144803/400000000) ≤ Real.cos (8221/2048) ∧ Real.cos (8221/2048) ≤ (-3214310037/5000000000)) ∧ ((-7659820099/10000000000) ≤ Real.sin (8221/2048) ∧ Real.sin (8221/2048) ≤ (-3829910049/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp253 : (2899995/16777216) ≤ (((20:ℕ)):ℝ)^(-((75/128):ℝ)) :=
  rpow_lo 20 (by norm_num) (75/128) 75 128 (2899995/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp254 : (((20:ℕ)):ℝ)^(-((37/64):ℝ)) ≤ (2968673/16777216) :=
  rpow_hi 20 (by norm_num) (37/64) 74 128 (2968673/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt255 : ((-190284569/10000000000) ≤ Real.cos (2403/512) ∧ Real.cos (2403/512) ≤ (-23785571/1250000000)) ∧ ((-4999094713/5000000000) ≤ Real.sin (2403/512) ∧ Real.sin (2403/512) ≤ (-399927577/400000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp256 : (352283/2097152) ≤ (((21:ℕ)):ℝ)^(-((75/128):ℝ)) :=
  rpow_lo 21 (by norm_num) (75/128) 75 128 (352283/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp257 : (((21:ℕ)):ℝ)^(-((37/64):ℝ)) ≤ (1443053/8388608) :=
  rpow_hi 21 (by norm_num) (37/64) 74 128 (1443053/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt258 : ((-4866669179/5000000000) ≤ Real.cos (1727/512) ∧ Real.cos (1727/512) ≤ (-9733338357/10000000000)) ∧ ((-458786417/2000000000) ≤ Real.sin (1727/512) ∧ Real.sin (1727/512) ≤ (-573483021/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt259 : ((-2299416063/2500000000) ≤ Real.cos (701/256) ∧ Real.cos (701/256) ≤ (-9197664251/10000000000)) ∧ ((3924662063/10000000000) ≤ Real.sin (701/256) ∧ Real.sin (701/256) ≤ (245291379/625000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt260 : ((8949833969/10000000000) ≤ Real.cos (947/2048) ∧ Real.cos (947/2048) ≤ (894983397/1000000000)) ∧ ((4460994499/10000000000) ≤ Real.sin (947/2048) ∧ Real.sin (947/2048) ≤ (8921989/20000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt261 : ((-9090922661/10000000000) ≤ Real.cos (3657/1024) ∧ Real.cos (3657/1024) ≤ (-454546133/500000000)) ∧ ((-2082974147/5000000000) ≤ Real.sin (3657/1024) ∧ Real.sin (3657/1024) ≤ (-4165948293/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt262 : ((9851852453/10000000000) ≤ Real.cos (12515/2048) ∧ Real.cos (12515/2048) ≤ (4925926227/5000000000)) ∧ ((-1714935347/10000000000) ≤ Real.sin (12515/2048) ∧ Real.sin (12515/2048) ≤ (-857467673/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt263 : ((-786753029/2000000000) ≤ Real.cos (4045/2048) ∧ Real.cos (4045/2048) ≤ (-491720643/1250000000)) ∧ ((9193774621/10000000000) ≤ Real.sin (4045/2048) ∧ Real.sin (4045/2048) ≤ (4596887311/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt264 : ((-3843927193/5000000000) ≤ Real.cos (7855/2048) ∧ Real.cos (7855/2048) ≤ (-1537570877/2000000000)) ∧ ((-3197534009/5000000000) ≤ Real.sin (7855/2048) ∧ Real.sin (7855/2048) ≤ (-6395068017/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt265 : ((6919405537/10000000000) ≤ Real.cos (701/128) ∧ Real.cos (701/128) ≤ (3459702769/5000000000)) ∧ ((-7219544793/10000000000) ≤ Real.sin (701/128) ∧ Real.sin (701/128) ≤ (-902443099/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt266 : ((7892971783/10000000000) ≤ Real.cos (677/1024) ∧ Real.cos (677/1024) ≤ (986621473/1250000000)) ∧ ((3070056857/5000000000) ≤ Real.sin (677/1024) ∧ Real.sin (677/1024) ≤ (1228022743/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt267 : ((-4059089723/10000000000) ≤ Real.cos (4073/2048) ∧ Real.cos (4073/2048) ≤ (-2029544861/5000000000)) ∧ ((9139135113/10000000000) ≤ Real.sin (4073/2048) ∧ Real.sin (4073/2048) ≤ (4569567557/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt268 : ((-623909149/625000000) ≤ Real.cos (6555/2048) ∧ Real.cos (6555/2048) ≤ (-9982546383/10000000000)) ∧ ((-590565579/10000000000) ≤ Real.sin (6555/2048) ∧ Real.sin (6555/2048) ≤ (-295282789/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt269 : ((-3861655107/10000000000) ≤ Real.cos (8839/2048) ∧ Real.cos (8839/2048) ≤ (-1930827553/5000000000)) ∧ ((-9224295087/10000000000) ≤ Real.sin (8839/2048) ∧ Real.sin (8839/2048) ≤ (-4612147543/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt270 : ((371116011/625000000) ≤ Real.cos (10953/2048) ∧ Real.cos (10953/2048) ≤ (5937856177/10000000000)) ∧ ((-804623291/1000000000) ≤ Real.sin (10953/2048) ∧ Real.sin (10953/2048) ≤ (-8046232909/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt271 : ((4998262029/5000000000) ≤ Real.cos (27/1024) ∧ Real.cos (27/1024) ≤ (9996524059/10000000000)) ∧ ((65910331/2500000000) ≤ Real.sin (27/1024) ∧ Real.sin (27/1024) ≤ (10545653/400000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt272 : ((1504001489/2500000000) ≤ Real.cos (1895/2048) ∧ Real.cos (1895/2048) ≤ (6016005957/10000000000)) ∧ ((1996992619/2500000000) ≤ Real.sin (1895/2048) ∧ Real.sin (1895/2048) ≤ (7987970477/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt273 : ((-494769899/2500000000) ≤ Real.cos (3625/2048) ∧ Real.cos (3625/2048) ≤ (-395815919/2000000000)) ∧ ((392088243/400000000) ≤ Real.sin (3625/2048) ∧ Real.sin (3625/2048) ≤ (2450551519/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt274 : ((-1048531493/1250000000) ≤ Real.cos (5255/2048) ∧ Real.cos (5255/2048) ≤ (-8388251943/10000000000)) ∧ ((5444008571/10000000000) ≤ Real.sin (5255/2048) ∧ Real.sin (5255/2048) ≤ (1361002143/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt275 : ((-4921226031/5000000000) ≤ Real.cos (3399/1024) ∧ Real.cos (3399/1024) ≤ (-9842452061/10000000000)) ∧ ((-442022159/2500000000) ≤ Real.sin (3399/1024) ∧ Real.sin (3399/1024) ≤ (-353617727/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt276 : ((-3138898801/5000000000) ≤ Real.cos (8261/2048) ∧ Real.cos (8261/2048) ≤ (-6277797601/10000000000)) ∧ ((-3891955077/5000000000) ≤ Real.sin (8261/2048) ∧ Real.sin (8261/2048) ≤ (-7783910153/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt277 : ((9899257/10000000000) ≤ Real.cos (9653/2048) ∧ Real.cos (9653/2048) ≤ (4949629/5000000000)) ∧ ((-9999995101/10000000000) ≤ Real.sin (9653/2048) ∧ Real.sin (9653/2048) ≤ (-99999951/100000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt278 : ((1208683071/2000000000) ≤ Real.cos (2745/512) ∧ Real.cos (2745/512) ≤ (1510853839/2500000000)) ∧ ((-3983626829/5000000000) ≤ Real.sin (2745/512) ∧ Real.sin (2745/512) ≤ (-7967253657/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp279 : (1371241/8388608) ≤ (((22:ℕ)):ℝ)^(-((75/128):ℝ)) :=
  rpow_lo 22 (by norm_num) (75/128) 75 128 (1371241/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp280 : (((22:ℕ)):ℝ)^(-((37/64):ℝ)) ≤ (175595/1048576) :=
  rpow_hi 22 (by norm_num) (37/64) 74 128 (175595/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt281 : ((9546756173/10000000000) ≤ Real.cos (12249/2048) ∧ Real.cos (12249/2048) ≤ (4773378087/5000000000)) ∧ ((-1488241123/5000000000) ≤ Real.sin (12249/2048) ∧ Real.sin (12249/2048) ≤ (-595296449/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp282 : (2671973/16777216) ≤ (((23:ℕ)):ℝ)^(-((75/128):ℝ)) :=
  rpow_lo 23 (by norm_num) (75/128) 75 128 (2671973/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp283 : (((23:ℕ)):ℝ)^(-((37/64):ℝ)) ≤ (2738239/16777216) :=
  rpow_hi 23 (by norm_num) (37/64) 74 128 (2738239/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile0 (σ t : ℝ) (h1 : (9/16) ≤ σ) (h2 : σ ≤ (145/256)) (h3 : (28537/2048) ≤ t) (h4 : t ≤ (57101/4096)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (28537/2048) ≤ t ∧ t ≤ (57101/4096) := ⟨h3, h4⟩
  have hM : (-7/16) ≤ σ - 1 ∧ σ - 1 ≤ (-111/256) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11329599/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11360321/16777216) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2r : (9890170545806291259/1024000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (19789698578602091117/2048000000000000000) := imul_nn (9890170545806291259/1024000000000000000) (19789698578602091117/2048000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (1769539/524288) (1771965/524288) hx2r (by norm_num)
  have hd2 := dtrig _ (6917/2048) (1213/524288) (by norm_num) hx2
  have hc2r : (-9728569833/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4858865721/5000000000) := cos_encl2 _ (6917/2048) (isub (-9728569833/10000000000) (-4858865721/5000000000) (imul_py (-194463273/200000000) (-77785101/80000000) pt0.1 hd2.1 (by norm_num)) (imul_nx (-5406183/10000000000) (5406183/10000000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-294897363/1250000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-462836271/2000000000) := sin_encl2 _ (6917/2048) (iadd (-294897363/1250000000) (-462836271/2000000000) (imul_py (-2336683257/10000000000) (-1168338501/5000000000) pt0.2 hd2.1 (by norm_num)) (imul_nx (-22495647/10000000000) (22495647/10000000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-9728569833/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-4858865721/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-294897363/1250000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-462836271/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-164687151/250000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-1312470441/2000000000) := imul_px (-164687151/250000000) (-1312470441/2000000000) hp2 hc2 (by norm_num)
  have hi2 : (-399366463/2500000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-1562759087/10000000000) := imul_px (-399366463/2500000000) (-1562759087/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (85312849/250000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (687529559/2000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-399366463/2500000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-1562759087/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (4502413/8388608) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4521779/8388608) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3r : (15675549440847629293/1024000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (62731860295288511899/4096000000000000000) := imul_nn (15675549440847629293/1024000000000000000) (62731860295288511899/4096000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (1437483/524288) (1441493/524288) hx3r (by norm_num)
  have hd3 := dtrig _ (5623/2048) (2005/524288) (by norm_num) hx3
  have hc3r : (-9240913183/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2302836027/2500000000) := cos_encl2 _ (5623/2048) (isub (-9240913183/10000000000) (-2302836027/2500000000) (imul_py (-9226162379/10000000000) (-144157733/156250000) pt3.1 hd3.1 (by norm_num)) (imul_px (-3687701/2500000000) (3687701/2500000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (3821880483/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (1946237349/5000000000) := sin_encl2 _ (5623/2048) (iadd (3821880483/10000000000) (1946237349/5000000000) (imul_nn (3857163487/10000000000) (1928595847/5000000000) pt3.2 hd3.1 (by norm_num)) (imul_nx (-8820751/2500000000) (8820751/2500000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-9240913183/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-2302836027/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (3821880483/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (1946237349/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-996240787/2000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-2471999851/5000000000) := imul_px (-996240787/2000000000) (-2471999851/5000000000) hp3 hc3 (by norm_num)
  have hi3 : (512828957/2500000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (1049096009/5000000000) := imul_nn (512828957/2500000000) (1049096009/5000000000) hp3 hs3 (by norm_num)
  have hS3 : (-62747599/400000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-1506351907/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (56731247/1250000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (535432931/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (3825421/8388608) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (3846195/8388608) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4r : (19780341091625852223/1024000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (3957939715717882939/204800000000000000) := imul_nn (19780341091625852223/1024000000000000000) (3957939715717882939/204800000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (61215/131072) (62433/131072) hx4r (by norm_num)
  have hd4 := dtrig _ (483/1024) (609/131072) (by norm_num) hx4
  have hc4r : (4443427533/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (558073453/625000000) := cos_encl2 _ (483/1024) (isub (4443427533/5000000000) (558073453/625000000) (imul_nn (8907967079/10000000000) (1781612647/2000000000) pt6.1 hd4.1 (by norm_num)) (imul_px (-21112013/10000000000) (21112013/10000000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (2251196713/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (2292610783/5000000000) := sin_encl2 _ (483/1024) (iadd (2251196713/5000000000) (2292610783/5000000000) (imul_nn (1135945743/2500000000) (227191601/500000000) pt6.2 hd4.1 (by norm_num)) (imul_px (-20694773/5000000000) (20694773/5000000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (4443427533/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (558073453/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (2251196713/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (2292610783/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (1013158619/2500000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (4094046259/10000000000) := imul_nn (1013158619/2500000000) (4094046259/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (1026603601/5000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (1051167027/5000000000) := imul_nn (1026603601/5000000000) (1051167027/5000000000) hp4 hs4 (by norm_num)
  have hS4 : (2483944501/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (161730897/625000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (1253528589/5000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (527553397/2000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (3371233/8388608) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (6784993/16777216) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5r : (45928529707105286679/2048000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (9190051423795036399/409600000000000000) := imul_nn (45928529707105286679/2048000000000000000) (9190051423795036399/409600000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3750213/1048576) (3761851/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (917/256) (5819/1048576) (by norm_num) hx5
  have hc5r : (-9069306843/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2255462271/2500000000) := cos_encl2 _ (917/256) (isub (-9069306843/10000000000) (-2255462271/2500000000) (imul_py (-9045647607/10000000000) (-56534427/62500000) pt9.1 hd5.1 (by norm_num)) (imul_nx (-5914809/2500000000) (5914809/2500000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-2156780323/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-842619721/2000000000) := sin_encl2 _ (917/256) (iadd (-2156780323/5000000000) (-842619721/2000000000) (imul_py (-85267249/200000000) (-4263296801/10000000000) pt9.2 hd5.1 (by norm_num)) (imul_nx (-12549549/2500000000) (12549549/2500000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-9069306843/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-2255462271/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-2156780323/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-842619721/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-3667782751/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-3625721377/10000000000) := imul_px (-3667782751/10000000000) (-3625721377/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (-1744477677/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-846584859/5000000000) := imul_px (-1744477677/10000000000) (-846584859/5000000000) hp5 hs5 (by norm_num)
  have hS5 : (-4735353/40000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-41521081/400000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (762579501/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (944597267/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (3040465/8388608) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6123645/16777216) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6r : (51131439973334351977/2048000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (20462251490488397689/819200000000000000) := imul_nn (51131439973334351977/2048000000000000000) (20462251490488397689/819200000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (6414103/1048576) (6426857/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (3135/512) (6377/1048576) (by norm_num) hx6
  have hc6r : (39448689/40000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (988174957/1000000000) := cos_encl2 _ (3135/512) (isub (39448689/40000000) (988174957/1000000000) (imul_nn (2467967407/2500000000) (308501631/312500000) pt12.1 hd6.1 (by norm_num)) (imul_nx (-4848689/5000000000) (4848689/5000000000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-1654586379/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-383620379/2500000000) := sin_encl2 _ (3135/512) (iadd (-1654586379/10000000000) (-383620379/2500000000) (imul_py (-398637173/2500000000) (-1594519203/10000000000) pt12.2 hd6.1 (by norm_num)) (imul_px (-60037687/10000000000) (60037687/10000000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (39448689/40000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (988174957/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-1654586379/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-383620379/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (3574560827/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (3606815717/10000000000) := imul_nn (3574560827/10000000000) (3606815717/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (-301960099/5000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-556175391/10000000000) := imul_px (-301960099/5000000000) (-556175391/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (2390722577/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (642197173/2500000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (158659303/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (97105469/2500000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (2786255/8388608) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (5615035/16777216) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7r : (55530437923564813523/2048000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (27778353855314576151/1024000000000000000) := imul_nn (55530437923564813523/2048000000000000000) (27778353855314576151/1024000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (259749/131072) (261467/131072) hx7r (by norm_num)
  have hd7 := dtrig _ (509/256) (859/131072) (by norm_num) hx7
  have hc7r : (-822906889/2000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1997316011/5000000000) := cos_encl2 _ (509/256) (isub (-822906889/2000000000) (-1997316011/5000000000) (imul_py (-4054626771/10000000000) (-253408731/625000000) pt15.1 hd7.1 (by norm_num)) (imul_px (-29953837/5000000000) (29953837/5000000000) pt15.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (9114347089/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (9167688607/10000000000) := sin_encl2 _ (509/256) (iadd (9114347089/10000000000) (9167688607/10000000000) (imul_nn (4570459847/5000000000) (4570558001/5000000000) pt15.2 hd7.1 (by norm_num)) (imul_nx (-5314521/2000000000) (5314521/2000000000) pt15.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-822906889/2000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-1997316011/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (9114347089/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (9167688607/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-1377061303/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-265361391/2000000000) := imul_px (-1377061303/10000000000) (-265361391/2000000000) hp7 hc7 (by norm_num)
  have hi7 : (189206713/625000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (1534130943/5000000000) := imul_nn (189206713/625000000) (1534130943/5000000000) hp7 hs7 (by norm_num)
  have hS7 : (506830637/5000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (1241981737/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (3185966711/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (1728341881/5000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (1291647/4194304) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (1302183/4194304) := rpow_mid 8 (by norm_num) rp19 rp20 h1 h2
  have hx8r : (59341023274890797837/2048000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (118738191471511192427/4096000000000000000) := imul_nn (59341023274890797837/2048000000000000000) (118738191471511192427/4096000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (2014399/524288) (2021697/524288) hx8r (by norm_num)
  have hd8 := dtrig _ (7883/2048) (3649/524288) (by norm_num) hx8
  have hc8r : (-764494253/1000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-472142843/625000000) := cos_encl2 _ (7883/2048) (isub (-764494253/1000000000) (-472142843/625000000) (imul_py (-7599706043/10000000000) (-303980879/400000000) pt18.1 hd8.1 (by norm_num)) (imul_nx (-45236487/10000000000) (45236487/10000000000) pt18.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-6552467763/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-161163093/250000000) := sin_encl2 _ (7883/2048) (iadd (-6552467763/10000000000) (-161163093/250000000) (imul_py (-6499574453/10000000000) (-649941703/1000000000) pt18.2 hd8.1 (by norm_num)) (imul_nx (-5289331/1000000000) (5289331/1000000000) pt18.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-764494253/1000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-472142843/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-6552467763/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-161163093/250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-2373484183/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-2326362177/10000000000) := imul_px (-2373484183/10000000000) (-2326362177/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (-1017154709/5000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-992612007/5000000000) := imul_px (-1017154709/5000000000) (-992612007/5000000000) hp8 hs8 (by norm_num)
  have hS8 : (-1359822909/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-27109511/250000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (1151657293/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (367864937/2500000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (4833155/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (4874821/16777216) := rpow_mid 9 (by norm_num) rp22 rp23 h1 h2
  have hx9r : (15675549440854249877/512000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (125463720590526375211/4096000000000000000) := imul_nn (15675549440854249877/512000000000000000) (125463720590526375211/4096000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (5749751/1048576) (5765129/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (11245/2048) (7689/1048576) (by norm_num) hx9
  have hc9r : (696853381/1000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (7073154051/10000000000) := cos_encl2 _ (11245/2048) (isub (696853381/1000000000) (7073154051/10000000000) (imul_nn (7020749551/10000000000) (702093831/1000000000) pt21.1 hd9.1 (by norm_num)) (imul_nx (-52215741/10000000000) (52215741/10000000000) pt21.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-717232757/1000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-282766793/400000000) := sin_encl2 _ (11245/2048) (iadd (-717232757/1000000000) (-282766793/400000000) (imul_py (-356042221/500000000) (-284826119/400000000) pt21.2 hd9.1 (by norm_num)) (imul_px (-1029663/200000000) (1029663/200000000) pt21.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (696853381/1000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (7073154051/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-717232757/1000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-282766793/400000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (501871169/2500000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (513797401/2500000000) := imul_nn (501871169/2500000000) (513797401/2500000000) hp9 hc9 (by norm_num)
  have hi9 : (-1042002829/5000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-1018237873/5000000000) := imul_px (-1042002829/5000000000) (-1018237873/5000000000) hp9 hs9 (by norm_num)
  have hS9 : (647661767/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (242702291/2500000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-186469673/2000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-282507999/5000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (4553165/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (1148577/4194304) := rpow_mid 10 (by norm_num) rp25 rp26 h1 h2
  have hx10r : (6570887079874438007/204800000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (65739955697551977369/2048000000000000000) := imul_nn (6570887079874438007/204800000000000000) (65739955697551977369/2048000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (700951/1048576) (717289/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (1385/2048) (8169/1048576) (by norm_num) hx10
  have hc10r : (1937533267/2500000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (7847890167/10000000000) := cos_encl2 _ (1385/2048) (isub (1937533267/2500000000) (7847890167/10000000000) (imul_nn (7798893279/10000000000) (1949782489/2500000000) pt24.1 hd10.1 (by norm_num)) (imul_px (-48760211/10000000000) (48760211/10000000000) pt24.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (6197929879/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (6319639081/10000000000) := sin_encl2 _ (1385/2048) (iadd (6197929879/10000000000) (6319639081/10000000000) (imul_nn (782336189/1250000000) (782359931/1250000000) pt24.2 hd10.1 (by norm_num)) (imul_px (-60759633/10000000000) (60759633/10000000000) pt24.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (1937533267/2500000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (7847890167/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (6197929879/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (6319639081/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (2103306927/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (268635337/1250000000) := imul_nn (2103306927/10000000000) (268635337/1250000000) hp10 hc10 (by norm_num)
  have hi10 : (1682054841/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (865291607/5000000000) := imul_nn (1682054841/10000000000) (865291607/5000000000) hp10 hs10 (by norm_num)
  have hS10 : (1375484347/5000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (155994593/500000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (187426619/2500000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (72847951/625000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (4313883/16777216) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4354485/16777216) := rpow_mid 11 (by norm_num) rp28 rp29 h1 h2
  have hx11r : (34214368699910187029/1024000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (136922217972110716563/4096000000000000000) := imul_nn (34214368699910187029/1024000000000000000) (136922217972110716563/4096000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (2093411/1048576) (2110109/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (4105/2048) (8349/1048576) (by norm_num) hx11
  have hc11r : (-4273641429/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-206450011/500000000) := cos_encl2 _ (4105/2048) (isub (-4273641429/10000000000) (-206450011/500000000) (imul_py (-2100693707/5000000000) (-840250847/2000000000) pt27.1 hd11.1 (by norm_num)) (imul_px (-14450803/2000000000) (14450803/2000000000) pt27.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (9040858771/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1138506403/1250000000) := sin_encl2 _ (4105/2048) (iadd (9040858771/10000000000) (1138506403/1250000000) (imul_nn (9074311171/10000000000) (1134324853/1250000000) pt27.2 hd11.1 (by norm_num)) (imul_nx (-83631/25000000) (83631/25000000) pt27.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-4273641429/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-206450011/500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (9040858771/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (1138506403/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-277303271/2500000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-530839677/5000000000) := imul_px (-277303271/2500000000) (-530839677/5000000000) hp11 hc11 (by norm_num)
  have hi11 : (1162326543/5000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (2363972213/10000000000) := imul_nn (1162326543/5000000000) (2363972213/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (164175561/1000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (1029106253/5000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (1537179781/5000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (3529539429/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (64163/262144) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (4146491/16777216) := rpow_mid 12 (by norm_num) rp31 rp32 h1 h2
  have hx12r : (70911781064973416831/2048000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (141890654609595579193/4096000000000000000) := imul_nn (70911781064973416831/2048000000000000000) (141890654609595579193/4096000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (3364841/1048576) (3382295/1048576) hx12r (by norm_num)
  have hd12 := dtrig _ (6589/2048) (8727/1048576) (by norm_num) hx12
  have hc12r : (-9977660559/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9964727893/10000000000) := cos_encl2 _ (6589/2048) (isub (-9977660559/10000000000) (-9964727893/10000000000) (imul_py (-99713669/100000000) (-623188847/625000000) pt30.1 hd12.1 (by norm_num)) (imul_nx (-6293659/10000000000) (6293659/10000000000) pt30.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-167838261/2000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-673187407/10000000000) := sin_encl2 _ (6589/2048) (iadd (-167838261/2000000000) (-673187407/10000000000) (imul_py (-189050613/2500000000) (-37808813/500000000) pt30.2 hd12.1 (by norm_num)) (imul_nx (-82988853/10000000000) (82988853/10000000000) pt30.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-9977660559/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-9964727893/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-167838261/2000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-673187407/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-616495009/2500000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-60974773/250000000) := imul_px (-616495009/2500000000) (-60974773/250000000) hp12 hc12 (by norm_num)
  have hi12 : (-41481247/2000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-164770979/10000000000) := imul_px (-41481247/2000000000) (-164770979/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (-412112213/5000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-190389207/5000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (2866953327/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (67295369/200000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (3924417/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (990985/4194304) := rpow_mid 13 (by norm_num) rp34 rp35 h1 h2
  have hx13r : (73195959813853113663/2048000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (14646117326046221543/409600000000000000) := imul_nn (73195959813853113663/2048000000000000000) (14646117326046221543/409600000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (4533871/1048576) (4552081/1048576) hx13r (by norm_num)
  have hd13 := dtrig _ (8873/2048) (9105/1048576) (by norm_num) hx13
  have hc13r : (-1894317169/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3627210439/10000000000) := cos_encl2 _ (8873/2048) (isub (-1894317169/5000000000) (-3627210439/10000000000) (imul_py (-3707992283/10000000000) (-1853926247/5000000000) pt33.1 hd13.1 (by norm_num)) (imul_nx (-16128411/2000000000) (16128411/2000000000) pt33.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-9319327773/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1156822893/1250000000) := sin_encl2 _ (8873/2048) (iadd (-9319327773/10000000000) (-1156822893/1250000000) (imul_py (-9287130517/10000000000) (-23216951/25000000) pt33.2 hd13.1 (by norm_num)) (imul_nx (-4024657/1250000000) (4024657/1250000000) pt33.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-1894317169/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-3627210439/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-9319327773/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-1156822893/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-44756887/500000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-42422671/500000000) := imul_px (-44756887/500000000) (-42422671/500000000) hp13 hc13 (by norm_num)
  have hi13 : (-44037409/200000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-27059647/125000000) := imul_px (-44037409/200000000) (-27059647/125000000) hp13 hs13 (by norm_num)
  have hS13 : (-859681083/5000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-614615917/5000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (665082877/10000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (119999669/1000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (1881549/8388608) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (3802097/16777216) := rpow_mid 14 (by norm_num) rp37 rp38 h1 h2
  have hx14r : (941384737690048123/25600000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (18836601572301486919/512000000000000000) := imul_nn (941384737690048123/25600000000000000) (18836601572301486919/512000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (702141/131072) (704451/131072) hx14r (by norm_num)
  have hd14 := dtrig _ (10989/2048) (1155/131072) (by norm_num) hx14
  have hc14r : (46938757/78125000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (768542697/1250000000) := cos_encl2 _ (10989/2048) (isub (46938757/78125000) (768542697/1250000000) (imul_nn (3039066619/5000000000) (3039184617/5000000000) pt36.1 hd14.1 (by norm_num)) (imul_nx (-34986171/5000000000) (34986171/5000000000) pt36.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-1998545281/2500000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3943374123/5000000000) := sin_encl2 _ (10989/2048) (iadd (-1998545281/2500000000) (-3943374123/5000000000) (imul_py (-3970309417/5000000000) (-992538817/1250000000) pt36.2 hd14.1 (by norm_num)) (imul_px (-5356229/1000000000) (5356229/1000000000) pt36.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (46938757/78125000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (768542697/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-1998545281/2500000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-3943374123/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (134761919/1000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (1393353407/10000000000) := imul_nn (134761919/1000000000) (1393353407/10000000000) hp14 hc14 (by norm_num)
  have hi14 : (-45291561/250000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-4422457/25000000) := imul_px (-45291561/250000000) (-4422457/25000000) hp14 hs14 (by norm_num)
  have hS14 : (-1452121/39062500) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (164121573/10000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-1146579563/10000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (-56898611/1000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (56545/262144) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (1828685/8388608) := rpow_mid 15 (by norm_num) rp40 rp41 h1 h2
  have hx15r : (77279628588826970527/2048000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (604032713020266959/16000000000000000) := imul_nn (77279628588826970527/2048000000000000000) (604032713020266959/16000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 6 (36647/1048576) (55513/1048576) hx15r (by norm_num)
  have hd15 := dtrig _ (45/1024) (9433/1048576) (by norm_num) hx15
  have hc15r : (9985989297/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1998859531/2000000000) := cos_encl2 _ (45/1024) (isub (9985989297/10000000000) (1998859531/2000000000) (imul_nn (199798827/200000000) (4995172801/5000000000) pt39.1 hd15.1 (by norm_num)) (imul_px (-3952053/10000000000) (3952053/10000000000) pt39.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (349420669/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (529184943/10000000000) := sin_encl2 _ (45/1024) (iadd (349420669/10000000000) (529184943/10000000000) (imul_nn (439293917/10000000000) (87862339/2000000000) pt39.2 hd15.1 (by norm_num)) (imul_px (-2808539/312500000) (2808539/312500000) pt39.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (9985989297/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (1998859531/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (349420669/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (529184943/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (2153998431/10000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (2178719307/10000000000) := imul_nn (2153998431/10000000000) (2178719307/10000000000) hp15 hc15 (by norm_num)
  have hi15 : (75370757/10000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (14420041/1250000000) := imul_nn (75370757/10000000000) (14420041/1250000000) hp15 hs15 (by norm_num)
  have hS15 : (356451091/2000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (29285511/125000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-535604403/5000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-226812891/5000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (872245/4194304) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (1763489/8388608) := rpow_mid 16 (by norm_num) rp43 rp44 h1 h2
  have hx16r : (39560682183264917077/1024000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (39579397157166210069/1024000000000000000) := imul_nn (39560682183264917077/1024000000000000000) (39579397157166210069/1024000000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (61215/65536) (62433/65536) hx16r (by norm_num)
  have hd16 := dtrig _ (483/512) (609/65536) (by norm_num) hx16
  have hc16r : (5795237783/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (2972972487/5000000000) := cos_encl2 _ (483/512) (isub (5795237783/10000000000) (2972972487/5000000000) (imul_nn (9172601/15625000) (5870718117/10000000000) pt42.1 hd16.1 (by norm_num)) (imul_px (-75226857/10000000000) (75226857/10000000000) pt42.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (2010111203/2500000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (4074951421/5000000000) := sin_encl2 _ (483/512) (iadd (2010111203/2500000000) (4074951421/5000000000) (imul_nn (8094999063/10000000000) (8095348591/10000000000) pt42.2 hd16.1 (by norm_num)) (imul_px (-54554251/10000000000) (54554251/10000000000) pt42.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (5795237783/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (2972972487/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (2010111203/2500000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (4074951421/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (4820697/40000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (1249981947/10000000000) := imul_nn (4820697/40000000) (1249981947/10000000000) hp16 hc16 (by norm_num)
  have hi16 : (1672086187/10000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (1713307383/10000000000) := imul_nn (1672086187/10000000000) (1713307383/10000000000) hp16 hs16 (by norm_num)
  have hS16 : (597485941/2000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (3592822827/10000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (600877381/10000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (1259681601/10000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (3371209/16777216) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (3408731/16777216) := rpow_mid 17 (by norm_num) rp46 rp47 h1 h2
  have hx17r : (20212852299826352803/512000000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (161779315159005095211/4096000000000000000) := imul_nn (20212852299826352803/512000000000000000) (161779315159005095211/4096000000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (1865533/1048576) (1885379/1048576) hx17r (by norm_num)
  have hd17 := dtrig _ (3663/2048) (9923/1048576) (by norm_num) hx17
  have hc17r : (-70406351/312500000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2068110753/10000000000) := cos_encl2 _ (3663/2048) (isub (-70406351/312500000) (-2068110753/10000000000) (imul_py (-1080302683/5000000000) (-2160508619/10000000000) pt45.1 hd17.1 (by norm_num)) (imul_px (-46198933/5000000000) (46198933/5000000000) pt45.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (9742916019/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (9784246173/10000000000) := sin_encl2 _ (3663/2048) (iadd (9742916019/10000000000) (9784246173/10000000000) (imul_nn (4881681249/5000000000) (4881899847/5000000000) pt45.2 hd17.1 (by norm_num)) (imul_nx (-20446479/10000000000) (20446479/10000000000) pt45.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (-70406351/312500000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-2068110753/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (9742916019/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (9784246173/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (-457756637/10000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-83113117/2000000000) := imul_px (-457756637/10000000000) (-83113117/2000000000) hp17 hc17 (by norm_num)
  have hi17 : (1957738767/10000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (993962981/5000000000) := imul_nn (1957738767/10000000000) (993962981/5000000000) hp17 hs17 (by norm_num)
  have hS17 : (632418267/2500000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (1588628621/5000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (639654037/2500000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (3247607563/10000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (1631907/8388608) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (1650439/8388608) := rpow_mid 18 (by norm_num) rp49 rp50 h1 h2
  have hx18r : (10310317356882000911/256000000000000000) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (8252155887384001153/204800000000000000) := imul_nn (10310317356882000911/256000000000000000) (8252155887384001153/204800000000000000) hT hL18 (by norm_num)
  have hx18 := ared 6 (2700393/1048576) (2720663/1048576) hx18r (by norm_num)
  have hd18 := dtrig _ (2647/1024) (10135/1048576) (by norm_num) hx18
  have hc18r : (-1708292099/2000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4219466329/5000000000) := cos_encl2 _ (2647/1024) (isub (-1708292099/2000000000) (-4219466329/5000000000) (imul_py (-4245197437/5000000000) (-8489998279/10000000000) pt48.1 hd18.1 (by norm_num)) (imul_px (-51065621/10000000000) (51065621/10000000000) pt48.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18r : (1040196667/2000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1341339441/2500000000) := sin_encl2 _ (2647/1024) (iadd (1040196667/2000000000) (1341339441/2500000000) (imul_nn (1056609431/2000000000) (660411743/1250000000) pt48.2 hd18.1 (by norm_num)) (imul_nx (-4103191/500000000) (4103191/500000000) pt48.1 hd18.2 (by norm_num)) (by norm_num))
  have hc18 : (-1708292099/2000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-4219466329/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc18r; exact hc18r
  have hs18 : (1040196667/2000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (1341339441/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs18r; exact hs18r
  have hr18 : (-1680512371/10000000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-820848541/5000000000) := imul_px (-1680512371/10000000000) (-820848541/5000000000) hp18 hc18 (by norm_num)
  have hi18 : (1011791361/10000000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (1055621589/10000000000) := imul_nn (1011791361/10000000000) (1055621589/10000000000) hp18 hs18 (by norm_num)
  have hS18 : (849160697/10000000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (9597251/62500000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (3570407509/10000000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (134475911/312500000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (1582689/8388608) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (200125/1048576) := rpow_mid 19 (by norm_num) rp52 rp53 h1 h2
  have hx19r : (84025455148445844963/2048000000000000000) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (21016301268679256617/512000000000000000) := imul_nn (84025455148445844963/2048000000000000000) (21016301268679256617/512000000000000000) hT hL19 (by norm_num)
  have hx19 := ared 6 (872661/262144) (877867/262144) hx19r (by norm_num)
  have hd19 := dtrig _ (3419/1024) (2603/262144) (by norm_num) hx19
  have hc19r : (-9825505913/10000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9786098731/10000000000) := cos_encl2 _ (3419/1024) (isub (-9825505913/10000000000) (-9786098731/10000000000) (imul_py (-9806044037/10000000000) (-9805560607/10000000000) pt51.1 hd19.1 (by norm_num)) (imul_nx (-4865469/2500000000) (4865469/2500000000) pt51.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19r : (-411469047/2000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1862507301/10000000000) := sin_encl2 _ (3419/1024) (iadd (-411469047/2000000000) (-1862507301/10000000000) (imul_py (-1959974581/10000000000) (-391975591/2000000000) pt51.2 hd19.1 (by norm_num)) (imul_nx (-48685327/5000000000) (48685327/5000000000) pt51.1 hd19.2 (by norm_num)) (by norm_num))
  have hc19 : (-9825505913/10000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-9786098731/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc19r; exact hc19r
  have hs19 : (-411469047/2000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-1862507301/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs19r; exact hs19r
  have hr19 : (-1875237819/10000000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-57698603/312500000) := imul_px (-1875237819/10000000000) (-57698603/312500000) hp19 hc19 (by norm_num)
  have hi19 : (-392652717/10000000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-70280309/2000000000) := imul_px (-392652717/10000000000) (-70280309/2000000000) hp19 hs19 (by norm_num)
  have hS19 : (-513038561/5000000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (-2428087/78125000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (397219349/1250000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (3951827607/10000000000) := SI_step 18 hI18 hi19 (by norm_num)
  have hL20 := logb20
  have hp20 : (3074737/16777216) ≤ (((20:ℕ)):ℝ)^(-σ) ∧ (((20:ℕ)):ℝ)^(-σ) ≤ (3110935/16777216) := rpow_mid 20 (by norm_num) rp55 rp56 h1 h2
  have hx20r : (85489211890383359313/2048000000000000000) ≤ t * Real.log (((20:ℕ)):ℝ) ∧ t * Real.log (((20:ℕ)):ℝ) ≤ (171059308552257602587/4096000000000000000) := imul_nn (85489211890383359313/2048000000000000000) (171059308552257602587/4096000000000000000) hT hL20 (by norm_num)
  have hx20 := ared 6 (530011/131072) (532645/131072) hx20r (by norm_num)
  have hd20 := dtrig _ (4151/1024) (1317/131072) (by norm_num) hx20
  have hc20r : (-6200178907/10000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-604095173/1000000000) := cos_encl2 _ (4151/1024) (isub (-6200178907/10000000000) (-604095173/1000000000) (imul_py (-6120719807/10000000000) (-612041083/1000000000) pt54.1 hd20.1 (by norm_num)) (imul_nx (-794591/100000000) (794591/100000000) pt54.2 hd20.2 (by norm_num)) (by norm_num))
  have hs20r : (-796952101/1000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7846120893/10000000000) := sin_encl2 _ (4151/1024) (iadd (-796952101/1000000000) (-7846120893/10000000000) (imul_py (-988502569/1250000000) (-7907621351/10000000000) pt54.2 hd20.1 (by norm_num)) (imul_nx (-30750229/5000000000) (30750229/5000000000) pt54.1 hd20.2 (by norm_num)) (by norm_num))
  have hc20 : (-6200178907/10000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ≤ (-604095173/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc20r; exact hc20r
  have hs20 : (-796952101/1000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ≤ (-7846120893/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs20r; exact hs20r
  have hr20 : (-1149675463/10000000000) ≤ rr 20 σ t ∧ rr 20 σ t ≤ (-553558403/5000000000) := imul_px (-1149675463/10000000000) (-553558403/5000000000) hp20 hc20 (by norm_num)
  have hi20 : (-1477757803/10000000000) ≤ ii 20 σ t ∧ ii 20 σ t ≤ (-1437947643/10000000000) := imul_px (-1477757803/10000000000) (-1437947643/10000000000) hp20 hs20 (by norm_num)
  have hS20 : (-435150517/2000000000) ≤ SR 20 σ t ∧ SR 20 σ t ≤ (-708955971/5000000000) := SR_step 19 hS19 hr20 (by norm_num)
  have hI20 : (1699996989/10000000000) ≤ SI 20 σ t ∧ SI 20 σ t ≤ (628469991/2500000000) := SI_step 19 hI19 hi20 (by norm_num)
  have hL21 := logb21
  have hp21 : (1495465/8388608) ≤ (((21:ℕ)):ℝ)^(-σ) ∧ (((21:ℕ)):ℝ)^(-σ) ≤ (1513359/8388608) := rpow_mid 21 (by norm_num) rp58 rp59 h1 h2
  have hx21r : (86881536805286440297/2048000000000000000) ≤ t * Real.log (((21:ℕ)):ℝ) ∧ t * Real.log (((21:ℕ)):ℝ) ≤ (1086532973228102477/25600000000000000) := imul_nn (86881536805286440297/2048000000000000000) (1086532973228102477/25600000000000000) hT hL21 (by norm_num)
  have hx21 := ared 6 (4952641/1048576) (4974015/1048576) hx21r (by norm_num)
  have hd21 := dtrig _ (4847/1024) (10687/1048576) (by norm_num) hx21
  have hc21r : (108171521/10000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (155987899/5000000000) := cos_encl2 _ (4847/1024) (isub (108171521/10000000000) (155987899/5000000000) (imul_nn (210068203/10000000000) (52519779/2500000000) pt57.1 hd21.1 (by norm_num)) (imul_nx (-50948341/5000000000) (50948341/5000000000) pt57.2 hd21.2 (by norm_num)) (by norm_num))
  have hs21r : (-1999986841/2000000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4997566361/5000000000) := sin_encl2 _ (4847/1024) (iadd (-1999986841/2000000000) (-4997566361/5000000000) (imul_py (-1999558619/2000000000) (-1249659229/1250000000) pt57.2 hd21.1 (by norm_num)) (imul_px (-214111/1000000000) (214111/1000000000) pt57.1 hd21.2 (by norm_num)) (by norm_num))
  have hc21 : (108171521/10000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ≤ (155987899/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc21r; exact hc21r
  have hs21 : (-1999986841/2000000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ≤ (-4997566361/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs21r; exact hs21r
  have hr21 : (150657/78125000) ≤ rr 21 σ t ∧ rr 21 σ t ≤ (56282447/10000000000) := imul_nn (150657/78125000) (56282447/10000000000) hp21 hc21 (by norm_num)
  have hi21 : (-1804052643/10000000000) ≤ ii 21 σ t ∧ ii 21 σ t ≤ (-222733187/1250000000) := imul_px (-1804052643/10000000000) (-222733187/1250000000) hp21 hs21 (by norm_num)
  have hS21 : (-2156468489/10000000000) ≤ SR 21 σ t ∧ SR 21 σ t ≤ (-272325899/2000000000) := SR_step 20 hS20 hr21 (by norm_num)
  have hI21 : (-52027827/5000000000) ≤ SI 21 σ t ∧ SI 21 σ t ≤ (183003617/2500000000) := SI_step 20 hI20 hi21 (by norm_num)
  have e1 := imul_nx (295197019/5000000000) (235863741/2500000000) hM hS21 (by norm_num)
  have e2 := imul_px (-1450605933/10000000000) (1275596867/1250000000) hT hI21 (by norm_num)
  have e3 := icmul (3163797/78125000) (1181931387/10000000000) (((21:ℕ)):ℝ) (by positivity) hr21 (by norm_num)
  have hPR : (-455245879/10000000000) ≤ PRe 21 σ t ∧ PRe 21 σ t ≤ (12330161287/10000000000) := iadd (-455245879/10000000000) (12330161287/10000000000) (iadd (-172042379/2000000000) (111482299/100000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-15031311913/5000000000) (-18973057079/10000000000) hT hS21 (by norm_num)
  have f2 := imul_nx (-32025633/1000000000) (45524349/10000000000) hM hI21 (by norm_num)
  have f3 := icmul (-37885105503/10000000000) (-4677396927/1250000000) (((21:ℕ)):ℝ) (by positivity) hi21 (by norm_num)
  have hPI : (7311027241/10000000000) ≤ PIm 21 σ t ∧ PIm 21 σ t ≤ (9616152377/5000000000) := isub (7311027241/10000000000) (9616152377/5000000000) (isub (-1204325927/400000000) (-18652800749/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (9/16) ≤ σ ∧ σ ≤ (145/256) := ⟨h1, h2⟩
  have h2s : (1/8) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (17/128) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-24623571/10000000000) (-8361463/10000000000) hM hr21 (by norm_num)
  have u2 := imul_px (-5029941893/2000000000) (-24828659989/10000000000) hT hi21 (by norm_num)
  have hY := iadd (-6293583259/2500000000) (-6209255363/2500000000) u1 u2 (by norm_num)
  have v1 := imul_nn (10748247/400000000) (196153809/2500000000) hT hr21 (by norm_num)
  have v2 := imul_nx (386302871/5000000000) (98659129/1250000000) hM hi21 (by norm_num)
  have hYI := isub (-520566857/10000000000) (6004747/5000000000) v1 v2 (by norm_num)
  have hm := imul_py (-154876709/625000000) (-2438964843/10000000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-972950947583/5000000000) (-1944025385379/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (17417602539/10000000000) (4628739357/2500000000) hT h2s (by norm_num)
  have g1 := imul_py (-10952012029/10000000000) (-749775443/2000000000) hw hr21 (by norm_num)
  have g2 := imul_px (-3340195789/10000000000) (-1551791249/5000000000) hwi hi21 (by norm_num)
  have hZ := iadd (-7146103909/5000000000) (-6852459713/10000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (33588271/10000000000) (13025839/1250000000) hwi hr21 (by norm_num)
  have g4 := imul_nx (69279835151/2000000000) (3510509457/100000000) hw hi21 (by norm_num)
  have hZI := isub (-351017357429/10000000000) (-346294969043/10000000000) g3 g4 (by norm_num)
  have hPR2 : (1488318717/1250000000) ≤ PRe2 21 σ t ∧ PRe2 21 σ t ≤ (4978027101/2000000000) := PRe2_encl 21 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (739012059/1250000000) ≤ PIm2 21 σ t ∧ PIm2 21 σ t ≤ (9059200899/5000000000) := PIm2_encl 21 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (1488318717/1250000000)^2 ≤ PRe2 21 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (739012059/1250000000)^2 ≤ PIm2 21 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 21 σ t (9/16) (145/256) (57101/4096) (1513359/8388608) (1488318717/1250000000) (739012059/1250000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp21.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile1 (σ t : ℝ) (h1 : (145/256) ≤ σ) (h2 : σ ≤ (73/128)) (h3 : (28537/2048) ≤ t) (h4 : t ≤ (57101/4096)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (28537/2048) ≤ t ∧ t ≤ (57101/4096) := ⟨h3, h4⟩
  have hM : (-111/256) ≤ σ - 1 ∧ σ - 1 ≤ (-55/128) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2824741/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (2832401/4194304) := rpow_mid 2 (by norm_num) rp60 rp61 h1 h2
  have hx2r : (9890170545806291259/1024000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (19789698578602091117/2048000000000000000) := imul_nn (9890170545806291259/1024000000000000000) (19789698578602091117/2048000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (1769539/524288) (1771965/524288) hx2r (by norm_num)
  have hd2 := dtrig _ (6917/2048) (1213/524288) (by norm_num) hx2
  have hc2r : (-9728569833/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4858865721/5000000000) := cos_encl2 _ (6917/2048) (isub (-9728569833/10000000000) (-4858865721/5000000000) (imul_py (-194463273/200000000) (-77785101/80000000) pt0.1 hd2.1 (by norm_num)) (imul_nx (-5406183/10000000000) (5406183/10000000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-294897363/1250000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-462836271/2000000000) := sin_encl2 _ (6917/2048) (iadd (-294897363/1250000000) (-462836271/2000000000) (imul_py (-2336683257/10000000000) (-1168338501/5000000000) pt0.2 hd2.1 (by norm_num)) (imul_nx (-22495647/10000000000) (22495647/10000000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-9728569833/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-4858865721/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-294897363/1250000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-462836271/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-1642418559/2500000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-3272303871/5000000000) := imul_px (-1642418559/2500000000) (-3272303871/5000000000) hp2 hc2 (by norm_num)
  have hi2 : (-199143311/1250000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-1558533419/10000000000) := imul_px (-199143311/1250000000) (-1558533419/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (857581441/2500000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (1727696129/5000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-199143311/1250000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-1558533419/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (8966265/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9004831/16777216) := rpow_mid 3 (by norm_num) rp62 rp63 h1 h2
  have hx3r : (15675549440847629293/1024000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (62731860295288511899/4096000000000000000) := imul_nn (15675549440847629293/1024000000000000000) (62731860295288511899/4096000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (1437483/524288) (1441493/524288) hx3r (by norm_num)
  have hd3 := dtrig _ (5623/2048) (2005/524288) (by norm_num) hx3
  have hc3r : (-9240913183/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2302836027/2500000000) := cos_encl2 _ (5623/2048) (isub (-9240913183/10000000000) (-2302836027/2500000000) (imul_py (-9226162379/10000000000) (-144157733/156250000) pt3.1 hd3.1 (by norm_num)) (imul_px (-3687701/2500000000) (3687701/2500000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (3821880483/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (1946237349/5000000000) := sin_encl2 _ (5623/2048) (iadd (3821880483/10000000000) (1946237349/5000000000) (imul_nn (3857163487/10000000000) (1928595847/5000000000) pt3.2 hd3.1 (by norm_num)) (imul_nx (-8820751/2500000000) (8820751/2500000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-9240913183/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-2302836027/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (3821880483/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (1946237349/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-4959873051/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-2461414107/5000000000) := imul_px (-4959873051/10000000000) (-2461414107/5000000000) hp3 hc3 (by norm_num)
  have hi3 : (1021265781/5000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (261150873/1250000000) := imul_nn (1021265781/5000000000) (261150873/1250000000) hp3 hs3 (by norm_num)
  have hS3 : (-1529547287/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-366858989/2500000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (224692537/5000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (106134713/2000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (7609523/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (7650847/16777216) := rpow_mid 4 (by norm_num) rp64 rp65 h1 h2
  have hx4r : (19780341091625852223/1024000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (3957939715717882939/204800000000000000) := imul_nn (19780341091625852223/1024000000000000000) (3957939715717882939/204800000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (61215/131072) (62433/131072) hx4r (by norm_num)
  have hd4 := dtrig _ (483/1024) (609/131072) (by norm_num) hx4
  have hc4r : (4443427533/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (558073453/625000000) := cos_encl2 _ (483/1024) (isub (4443427533/5000000000) (558073453/625000000) (imul_nn (8907967079/10000000000) (1781612647/2000000000) pt6.1 hd4.1 (by norm_num)) (imul_px (-21112013/10000000000) (21112013/10000000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (2251196713/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (2292610783/5000000000) := sin_encl2 _ (483/1024) (iadd (2251196713/5000000000) (2292610783/5000000000) (imul_nn (1135945743/2500000000) (227191601/500000000) pt6.2 hd4.1 (by norm_num)) (imul_px (-20694773/5000000000) (20694773/5000000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (4443427533/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (558073453/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (2251196713/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (2292610783/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (4030747891/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (407193623/1000000000) := imul_nn (4030747891/10000000000) (407193623/1000000000) hp4 hc4 (by norm_num)
  have hi4 : (63816209/312500000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (2090980331/10000000000) := imul_nn (63816209/312500000) (2090980331/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (625300151/2500000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (1302250137/5000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (1245751881/5000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (327706737/1250000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (3350105/8388608) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (6742471/16777216) := rpow_mid 5 (by norm_num) rp66 rp67 h1 h2
  have hx5r : (45928529707105286679/2048000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (9190051423795036399/409600000000000000) := imul_nn (45928529707105286679/2048000000000000000) (9190051423795036399/409600000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3750213/1048576) (3761851/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (917/256) (5819/1048576) (by norm_num) hx5
  have hc5r : (-9069306843/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2255462271/2500000000) := cos_encl2 _ (917/256) (isub (-9069306843/10000000000) (-2255462271/2500000000) (imul_py (-9045647607/10000000000) (-56534427/62500000) pt9.1 hd5.1 (by norm_num)) (imul_nx (-5914809/2500000000) (5914809/2500000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-2156780323/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-842619721/2000000000) := sin_encl2 _ (917/256) (iadd (-2156780323/5000000000) (-842619721/2000000000) (imul_py (-85267249/200000000) (-4263296801/10000000000) pt9.2 hd5.1 (by norm_num)) (imul_nx (-12549549/2500000000) (12549549/2500000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-9069306843/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-2255462271/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-2156780323/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-842619721/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-1822398257/5000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-1801499231/5000000000) := imul_px (-1822398257/5000000000) (-1801499231/5000000000) hp5 hc5 (by norm_num)
  have hi5 : (-43338623/250000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-1682558381/10000000000) := imul_px (-43338623/250000000) (-1682558381/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (-114359591/1000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-249624547/2500000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (378979421/5000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (187819103/2000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (3019259/8388608) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6080935/16777216) := rpow_mid 6 (by norm_num) rp68 rp69 h1 h2
  have hx6r : (51131439973334351977/2048000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (20462251490488397689/819200000000000000) := imul_nn (51131439973334351977/2048000000000000000) (20462251490488397689/819200000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (6414103/1048576) (6426857/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (3135/512) (6377/1048576) (by norm_num) hx6
  have hc6r : (39448689/40000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (988174957/1000000000) := cos_encl2 _ (3135/512) (isub (39448689/40000000) (988174957/1000000000) (imul_nn (2467967407/2500000000) (308501631/312500000) pt12.1 hd6.1 (by norm_num)) (imul_nx (-4848689/5000000000) (4848689/5000000000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-1654586379/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-383620379/2500000000) := sin_encl2 _ (3135/512) (iadd (-1654586379/10000000000) (-383620379/2500000000) (imul_py (-398637173/2500000000) (-1594519203/10000000000) pt12.2 hd6.1 (by norm_num)) (imul_px (-60037687/10000000000) (60037687/10000000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (39448689/40000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (988174957/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-1654586379/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-383620379/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (3549629727/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (716331921/2000000000) := imul_nn (3549629727/10000000000) (716331921/2000000000) hp6 hc6 (by norm_num)
  have hi6 : (-299854047/5000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-69037037/1250000000) := imul_px (-299854047/5000000000) (-69037037/1250000000) hp6 hs6 (by norm_num)
  have hS6 : (2406033817/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (2583161417/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (39562687/2500000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (386799219/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (5530313/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (5572515/16777216) := rpow_mid 7 (by norm_num) rp70 rp71 h1 h2
  have hx7r : (55530437923564813523/2048000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (27778353855314576151/1024000000000000000) := imul_nn (55530437923564813523/2048000000000000000) (27778353855314576151/1024000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (259749/131072) (261467/131072) hx7r (by norm_num)
  have hd7 := dtrig _ (509/256) (859/131072) (by norm_num) hx7
  have hc7r : (-822906889/2000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1997316011/5000000000) := cos_encl2 _ (509/256) (isub (-822906889/2000000000) (-1997316011/5000000000) (imul_py (-4054626771/10000000000) (-253408731/625000000) pt15.1 hd7.1 (by norm_num)) (imul_px (-29953837/5000000000) (29953837/5000000000) pt15.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (9114347089/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (9167688607/10000000000) := sin_encl2 _ (509/256) (iadd (9114347089/10000000000) (9167688607/10000000000) (imul_nn (4570459847/5000000000) (4570558001/5000000000) pt15.2 hd7.1 (by norm_num)) (imul_nx (-5314521/2000000000) (5314521/2000000000) pt15.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-822906889/2000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-1997316011/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (9114347089/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (9167688607/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-136663347/1000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-329189977/2500000000) := imul_px (-136663347/1000000000) (-329189977/2500000000) hp7 hc7 (by norm_num)
  have hi7 : (120175343/400000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (47578553/156250000) := imul_nn (120175343/400000000) (47578553/156250000) hp7 hs7 (by norm_num)
  have hS7 : (1039400347/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (1266401509/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (3162634323/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (3431826611/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5124791/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (5166593/16777216) := rpow_mid 8 (by norm_num) rp72 rp73 h1 h2
  have hx8r : (59341023274890797837/2048000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (118738191471511192427/4096000000000000000) := imul_nn (59341023274890797837/2048000000000000000) (118738191471511192427/4096000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (2014399/524288) (2021697/524288) hx8r (by norm_num)
  have hd8 := dtrig _ (7883/2048) (3649/524288) (by norm_num) hx8
  have hc8r : (-764494253/1000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-472142843/625000000) := cos_encl2 _ (7883/2048) (isub (-764494253/1000000000) (-472142843/625000000) (imul_py (-7599706043/10000000000) (-303980879/400000000) pt18.1 hd8.1 (by norm_num)) (imul_nx (-45236487/10000000000) (45236487/10000000000) pt18.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-6552467763/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-161163093/250000000) := sin_encl2 _ (7883/2048) (iadd (-6552467763/10000000000) (-161163093/250000000) (imul_py (-6499574453/10000000000) (-649941703/1000000000) pt18.2 hd8.1 (by norm_num)) (imul_nx (-5289331/1000000000) (5289331/1000000000) pt18.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-764494253/1000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-472142843/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-6552467763/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-161163093/250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-588570633/2500000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-2307542221/10000000000) := imul_px (-588570633/2500000000) (-2307542221/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (-403570343/2000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-1969163819/10000000000) := imul_px (-403570343/2000000000) (-1969163819/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (-262976437/2000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-130142589/1250000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (71548913/625000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (182832849/1250000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (2395925/8388608) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (604145/2097152) := rpow_mid 9 (by norm_num) rp74 rp75 h1 h2
  have hx9r : (15675549440854249877/512000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (125463720590526375211/4096000000000000000) := imul_nn (15675549440854249877/512000000000000000) (125463720590526375211/4096000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (5749751/1048576) (5765129/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (11245/2048) (7689/1048576) (by norm_num) hx9
  have hc9r : (696853381/1000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (7073154051/10000000000) := cos_encl2 _ (11245/2048) (isub (696853381/1000000000) (7073154051/10000000000) (imul_nn (7020749551/10000000000) (702093831/1000000000) pt21.1 hd9.1 (by norm_num)) (imul_nx (-52215741/10000000000) (52215741/10000000000) pt21.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-717232757/1000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-282766793/400000000) := sin_encl2 _ (11245/2048) (iadd (-717232757/1000000000) (-282766793/400000000) (imul_py (-356042221/500000000) (-284826119/400000000) pt21.2 hd9.1 (by norm_num)) (imul_px (-1029663/200000000) (1029663/200000000) pt21.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (696853381/1000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (7073154051/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-717232757/1000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-282766793/400000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (398065671/2000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (3260201/16000000) := imul_nn (398065671/2000000000) (3260201/16000000) hp9 hc9 (by norm_num)
  have hi9 : (-516548853/2500000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-2019071663/10000000000) := imul_px (-516548853/2500000000) (-2019071663/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (67544617/1000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (996484913/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-230353201/2500000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-556408871/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (4512395/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (2276585/8388608) := rpow_mid 10 (by norm_num) rp76 rp77 h1 h2
  have hx10r : (6570887079874438007/204800000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (65739955697551977369/2048000000000000000) := imul_nn (6570887079874438007/204800000000000000) (65739955697551977369/2048000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (700951/1048576) (717289/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (1385/2048) (8169/1048576) (by norm_num) hx10
  have hc10r : (1937533267/2500000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (7847890167/10000000000) := cos_encl2 _ (1385/2048) (isub (1937533267/2500000000) (7847890167/10000000000) (imul_nn (7798893279/10000000000) (1949782489/2500000000) pt24.1 hd10.1 (by norm_num)) (imul_px (-48760211/10000000000) (48760211/10000000000) pt24.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (6197929879/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (6319639081/10000000000) := sin_encl2 _ (1385/2048) (iadd (6197929879/10000000000) (6319639081/10000000000) (imul_nn (782336189/1250000000) (782359931/1250000000) pt24.2 hd10.1 (by norm_num)) (imul_px (-60759633/10000000000) (60759633/10000000000) pt24.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (1937533267/2500000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (7847890167/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (6197929879/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (6319639081/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (2084473473/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (266229943/1250000000) := imul_nn (2084473473/10000000000) (266229943/1250000000) hp10 hc10 (by norm_num)
  have hi10 : (1666993367/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (1715087359/10000000000) := imul_nn (1666993367/10000000000) (1715087359/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (2759919643/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (3126324457/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (745580563/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (144834811/1250000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (8347/32768) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (134809/524288) := rpow_mid 11 (by norm_num) rp78 rp79 h1 h2
  have hx11r : (34214368699910187029/1024000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (136922217972110716563/4096000000000000000) := imul_nn (34214368699910187029/1024000000000000000) (136922217972110716563/4096000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (2093411/1048576) (2110109/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (4105/2048) (8349/1048576) (by norm_num) hx11
  have hc11r : (-4273641429/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-206450011/500000000) := cos_encl2 _ (4105/2048) (isub (-4273641429/10000000000) (-206450011/500000000) (imul_py (-2100693707/5000000000) (-840250847/2000000000) pt27.1 hd11.1 (by norm_num)) (imul_px (-14450803/2000000000) (14450803/2000000000) pt27.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (9040858771/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1138506403/1250000000) := sin_encl2 _ (4105/2048) (iadd (9040858771/10000000000) (1138506403/1250000000) (imul_nn (9074311171/10000000000) (1134324853/1250000000) pt27.2 hd11.1 (by norm_num)) (imul_nx (-83631/25000000) (83631/25000000) pt27.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-4273641429/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-206450011/500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (9040858771/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (1138506403/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-68679491/625000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-1051781153/10000000000) := imul_px (-68679491/625000000) (-1051781153/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (460595997/2000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (1170966413/5000000000) := imul_nn (460595997/2000000000) (1170966413/5000000000) hp11 hs11 (by norm_num)
  have hS11 : (1661047787/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (259317913/1250000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (762140137/2500000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (1750305657/5000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (4066765/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (4106437/16777216) := rpow_mid 12 (by norm_num) rp80 rp81 h1 h2
  have hx12r : (70911781064973416831/2048000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (141890654609595579193/4096000000000000000) := imul_nn (70911781064973416831/2048000000000000000) (141890654609595579193/4096000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (3364841/1048576) (3382295/1048576) hx12r (by norm_num)
  have hd12 := dtrig _ (6589/2048) (8727/1048576) (by norm_num) hx12
  have hc12r : (-9977660559/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9964727893/10000000000) := cos_encl2 _ (6589/2048) (isub (-9977660559/10000000000) (-9964727893/10000000000) (imul_py (-99713669/100000000) (-623188847/625000000) pt30.1 hd12.1 (by norm_num)) (imul_nx (-6293659/10000000000) (6293659/10000000000) pt30.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-167838261/2000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-673187407/10000000000) := sin_encl2 _ (6589/2048) (iadd (-167838261/2000000000) (-673187407/10000000000) (imul_py (-189050613/2500000000) (-37808813/500000000) pt30.2 hd12.1 (by norm_num)) (imul_nx (-82988853/10000000000) (82988853/10000000000) pt30.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-9977660559/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-9964727893/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-167838261/2000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-673187407/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-97686373/400000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-120771547/500000000) := imul_px (-97686373/400000000) (-120771547/500000000) hp12 hc12 (by norm_num)
  have hi12 : (-102701373/5000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-163179337/10000000000) := imul_px (-102701373/5000000000) (-163179337/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (-390555769/5000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-85221909/2500000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (1421578901/5000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (3337431977/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (3885293/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (1962211/8388608) := rpow_mid 13 (by norm_num) rp82 rp83 h1 h2
  have hx13r : (73195959813853113663/2048000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (14646117326046221543/409600000000000000) := imul_nn (73195959813853113663/2048000000000000000) (14646117326046221543/409600000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (4533871/1048576) (4552081/1048576) hx13r (by norm_num)
  have hd13 := dtrig _ (8873/2048) (9105/1048576) (by norm_num) hx13
  have hc13r : (-1894317169/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3627210439/10000000000) := cos_encl2 _ (8873/2048) (isub (-1894317169/5000000000) (-3627210439/10000000000) (imul_py (-3707992283/10000000000) (-1853926247/5000000000) pt33.1 hd13.1 (by norm_num)) (imul_nx (-16128411/2000000000) (16128411/2000000000) pt33.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-9319327773/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1156822893/1250000000) := sin_encl2 _ (8873/2048) (iadd (-9319327773/10000000000) (-1156822893/1250000000) (imul_py (-9287130517/10000000000) (-23216951/25000000) pt33.2 hd13.1 (by norm_num)) (imul_nx (-4024657/1250000000) (4024657/1250000000) pt33.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-1894317169/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-3627210439/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-9319327773/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-1156822893/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-886213777/10000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-839994867/10000000000) := imul_px (-886213777/10000000000) (-839994867/10000000000) hp13 hc13 (by norm_num)
  have hi13 : (-108995959/500000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-214319033/1000000000) := imul_px (-108995959/500000000) (-214319033/1000000000) hp13 hs13 (by norm_num)
  have hS13 : (-333465063/2000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-1180882503/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (331619311/5000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (1194241647/10000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (465563/2097152) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (3763103/16777216) := rpow_mid 14 (by norm_num) rp84 rp85 h1 h2
  have hx14r : (941384737690048123/25600000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (18836601572301486919/512000000000000000) := imul_nn (941384737690048123/25600000000000000) (18836601572301486919/512000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (702141/131072) (704451/131072) hx14r (by norm_num)
  have hd14 := dtrig _ (10989/2048) (1155/131072) (by norm_num) hx14
  have hc14r : (46938757/78125000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (768542697/1250000000) := cos_encl2 _ (10989/2048) (isub (46938757/78125000) (768542697/1250000000) (imul_nn (3039066619/5000000000) (3039184617/5000000000) pt36.1 hd14.1 (by norm_num)) (imul_nx (-34986171/5000000000) (34986171/5000000000) pt36.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-1998545281/2500000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3943374123/5000000000) := sin_encl2 _ (10989/2048) (iadd (-1998545281/2500000000) (-3943374123/5000000000) (imul_py (-3970309417/5000000000) (-992538817/1250000000) pt36.2 hd14.1 (by norm_num)) (imul_px (-5356229/1000000000) (5356229/1000000000) pt36.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (46938757/78125000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (768542697/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-1998545281/2500000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-3943374123/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (1333798127/10000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (1379063287/10000000000) := imul_nn (1333798127/10000000000) (1379063287/10000000000) hp14 hc14 (by norm_num)
  have hi14 : (-28016909/156250000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-1750840269/10000000000) := imul_px (-28016909/156250000) (-1750840269/10000000000) hp14 hs14 (by norm_num)
  have hS14 : (-83381797/2500000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (12386299/625000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-564921777/5000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (-278299311/5000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (27975/131072) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (3618885/16777216) := rpow_mid 15 (by norm_num) rp86 rp87 h1 h2
  have hx15r : (77279628588826970527/2048000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (604032713020266959/16000000000000000) := imul_nn (77279628588826970527/2048000000000000000) (604032713020266959/16000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 6 (36647/1048576) (55513/1048576) hx15r (by norm_num)
  have hd15 := dtrig _ (45/1024) (9433/1048576) (by norm_num) hx15
  have hc15r : (9985989297/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1998859531/2000000000) := cos_encl2 _ (45/1024) (isub (9985989297/10000000000) (1998859531/2000000000) (imul_nn (199798827/200000000) (4995172801/5000000000) pt39.1 hd15.1 (by norm_num)) (imul_px (-3952053/10000000000) (3952053/10000000000) pt39.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (349420669/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (529184943/10000000000) := sin_encl2 _ (45/1024) (iadd (349420669/10000000000) (529184943/10000000000) (imul_nn (439293917/10000000000) (87862339/2000000000) pt39.2 hd15.1 (by norm_num)) (imul_px (-2808539/312500000) (2808539/312500000) pt39.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (9985989297/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (1998859531/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (349420669/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (529184943/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (2131332783/10000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (107789677/500000000) := imul_nn (2131332783/10000000000) (107789677/500000000) hp15 hc15 (by norm_num)
  have hi15 : (74577661/10000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (114146439/10000000000) := imul_nn (74577661/10000000000) (114146439/10000000000) hp15 hs15 (by norm_num)
  have hS15 : (359561119/2000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (588493581/2500000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-1055265893/10000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-442452183/10000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (3451397/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (3488985/16777216) := rpow_mid 16 (by norm_num) rp88 rp89 h1 h2
  have hx16r : (39560682183264917077/1024000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (39579397157166210069/1024000000000000000) := imul_nn (39560682183264917077/1024000000000000000) (39579397157166210069/1024000000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (61215/65536) (62433/65536) hx16r (by norm_num)
  have hd16 := dtrig _ (483/512) (609/65536) (by norm_num) hx16
  have hc16r : (5795237783/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (2972972487/5000000000) := cos_encl2 _ (483/512) (isub (5795237783/10000000000) (2972972487/5000000000) (imul_nn (9172601/15625000) (5870718117/10000000000) pt42.1 hd16.1 (by norm_num)) (imul_px (-75226857/10000000000) (75226857/10000000000) pt42.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (2010111203/2500000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (4074951421/5000000000) := sin_encl2 _ (483/512) (iadd (2010111203/2500000000) (4074951421/5000000000) (imul_nn (8094999063/10000000000) (8095348591/10000000000) pt42.2 hd16.1 (by norm_num)) (imul_px (-54554251/10000000000) (54554251/10000000000) pt42.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (5795237783/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (2972972487/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (2010111203/2500000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (4074951421/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (596096107/5000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (618258501/5000000000) := imul_nn (596096107/5000000000) (618258501/5000000000) hp16 hc16 (by norm_num)
  have hi16 : (330814923/2000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (338970289/2000000000) := imul_nn (330814923/2000000000) (338970289/2000000000) hp16 hs16 (by norm_num)
  have hS16 : (2989997809/10000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (1795245663/5000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (299404361/5000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (626199631/5000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (416763/2097152) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (1685607/8388608) := rpow_mid 17 (by norm_num) rp90 rp91 h1 h2
  have hx17r : (20212852299826352803/512000000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (161779315159005095211/4096000000000000000) := imul_nn (20212852299826352803/512000000000000000) (161779315159005095211/4096000000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (1865533/1048576) (1885379/1048576) hx17r (by norm_num)
  have hd17 := dtrig _ (3663/2048) (9923/1048576) (by norm_num) hx17
  have hc17r : (-70406351/312500000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2068110753/10000000000) := cos_encl2 _ (3663/2048) (isub (-70406351/312500000) (-2068110753/10000000000) (imul_py (-1080302683/5000000000) (-2160508619/10000000000) pt45.1 hd17.1 (by norm_num)) (imul_px (-46198933/5000000000) (46198933/5000000000) pt45.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (9742916019/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (9784246173/10000000000) := sin_encl2 _ (3663/2048) (iadd (9742916019/10000000000) (9784246173/10000000000) (imul_nn (4881681249/5000000000) (4881899847/5000000000) pt45.2 hd17.1 (by norm_num)) (imul_nx (-20446479/10000000000) (20446479/10000000000) pt45.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (-70406351/312500000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-2068110753/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (9742916019/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (9784246173/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (-452718499/10000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-51373961/1250000000) := imul_px (-452718499/10000000000) (-51373961/1250000000) hp17 hc17 (by norm_num)
  have hi17 : (968095519/5000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (1966046553/10000000000) := imul_nn (968095519/5000000000) (1966046553/10000000000) hp17 hs17 (by norm_num)
  have hS17 : (253727931/1000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (1589749819/5000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (31687497/125000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (643689163/2000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (3227171/16777216) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (3263819/16777216) := rpow_mid 18 (by norm_num) rp92 rp93 h1 h2
  have hx18r : (10310317356882000911/256000000000000000) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (8252155887384001153/204800000000000000) := imul_nn (10310317356882000911/256000000000000000) (8252155887384001153/204800000000000000) hT hL18 (by norm_num)
  have hx18 := ared 6 (2700393/1048576) (2720663/1048576) hx18r (by norm_num)
  have hd18 := dtrig _ (2647/1024) (10135/1048576) (by norm_num) hx18
  have hc18r : (-1708292099/2000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4219466329/5000000000) := cos_encl2 _ (2647/1024) (isub (-1708292099/2000000000) (-4219466329/5000000000) (imul_py (-4245197437/5000000000) (-8489998279/10000000000) pt48.1 hd18.1 (by norm_num)) (imul_px (-51065621/10000000000) (51065621/10000000000) pt48.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18r : (1040196667/2000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1341339441/2500000000) := sin_encl2 _ (2647/1024) (iadd (1040196667/2000000000) (1341339441/2500000000) (imul_nn (1056609431/2000000000) (660411743/1250000000) pt48.2 hd18.1 (by norm_num)) (imul_nx (-4103191/500000000) (4103191/500000000) pt48.1 hd18.2 (by norm_num)) (by norm_num))
  have hc18 : (-1708292099/2000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-4219466329/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc18r; exact hc18r
  have hs18 : (1040196667/2000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (1341339441/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs18r; exact hs18r
  have hr18 : (-1661645237/10000000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-405816417/2500000000) := imul_px (-1661645237/10000000000) (-405816417/2500000000) hp18 hc18 (by norm_num)
  have hi18 : (100043193/1000000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (4077227/39062500) := imul_nn (100043193/1000000000) (4077227/39062500) hp18 hs18 (by norm_num)
  have hS18 : (875634073/10000000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (155623397/1000000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (353543169/1000000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (4262215927/10000000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (3129179/16777216) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (3165383/16777216) := rpow_mid 19 (by norm_num) rp94 rp95 h1 h2
  have hx19r : (84025455148445844963/2048000000000000000) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (21016301268679256617/512000000000000000) := imul_nn (84025455148445844963/2048000000000000000) (21016301268679256617/512000000000000000) hT hL19 (by norm_num)
  have hx19 := ared 6 (872661/262144) (877867/262144) hx19r (by norm_num)
  have hd19 := dtrig _ (3419/1024) (2603/262144) (by norm_num) hx19
  have hc19r : (-9825505913/10000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9786098731/10000000000) := cos_encl2 _ (3419/1024) (isub (-9825505913/10000000000) (-9786098731/10000000000) (imul_py (-9806044037/10000000000) (-9805560607/10000000000) pt51.1 hd19.1 (by norm_num)) (imul_nx (-4865469/2500000000) (4865469/2500000000) pt51.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19r : (-411469047/2000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1862507301/10000000000) := sin_encl2 _ (3419/1024) (iadd (-411469047/2000000000) (-1862507301/10000000000) (imul_py (-1959974581/10000000000) (-391975591/2000000000) pt51.2 hd19.1 (by norm_num)) (imul_nx (-48685327/5000000000) (48685327/5000000000) pt51.1 hd19.2 (by norm_num)) (by norm_num))
  have hc19 : (-9825505913/10000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-9786098731/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc19r; exact hc19r
  have hs19 : (-411469047/2000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-1862507301/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs19r; exact hs19r
  have hr19 : (-1853793227/10000000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-1825240531/10000000000) := imul_px (-1853793227/10000000000) (-1825240531/10000000000) hp19 hc19 (by norm_num)
  have hi19 : (-48520309/1250000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-173691473/5000000000) := imul_px (-48520309/1250000000) (-173691473/5000000000) hp19 hs19 (by norm_num)
  have hS19 : (-489079577/5000000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (-269006561/10000000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (1573634609/5000000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (3914832981/10000000000) := SI_step 18 hI18 hi19 (by norm_num)
  have hL20 := logb20
  have hp20 : (1519483/8388608) ≤ (((20:ℕ)):ℝ)^(-σ) ∧ (((20:ℕ)):ℝ)^(-σ) ≤ (1537371/8388608) := rpow_mid 20 (by norm_num) rp96 rp97 h1 h2
  have hx20r : (85489211890383359313/2048000000000000000) ≤ t * Real.log (((20:ℕ)):ℝ) ∧ t * Real.log (((20:ℕ)):ℝ) ≤ (171059308552257602587/4096000000000000000) := imul_nn (85489211890383359313/2048000000000000000) (171059308552257602587/4096000000000000000) hT hL20 (by norm_num)
  have hx20 := ared 6 (530011/131072) (532645/131072) hx20r (by norm_num)
  have hd20 := dtrig _ (4151/1024) (1317/131072) (by norm_num) hx20
  have hc20r : (-6200178907/10000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-604095173/1000000000) := cos_encl2 _ (4151/1024) (isub (-6200178907/10000000000) (-604095173/1000000000) (imul_py (-6120719807/10000000000) (-612041083/1000000000) pt54.1 hd20.1 (by norm_num)) (imul_nx (-794591/100000000) (794591/100000000) pt54.2 hd20.2 (by norm_num)) (by norm_num))
  have hs20r : (-796952101/1000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7846120893/10000000000) := sin_encl2 _ (4151/1024) (iadd (-796952101/1000000000) (-7846120893/10000000000) (imul_py (-988502569/1250000000) (-7907621351/10000000000) pt54.2 hd20.1 (by norm_num)) (imul_nx (-30750229/5000000000) (30750229/5000000000) pt54.1 hd20.2 (by norm_num)) (by norm_num))
  have hc20 : (-6200178907/10000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ≤ (-604095173/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc20r; exact hc20r
  have hs20 : (-796952101/1000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ≤ (-7846120893/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs20r; exact hs20r
  have hr20 : (-568149999/5000000000) ≤ rr 20 σ t ∧ rr 20 σ t ≤ (-547118393/5000000000) := imul_px (-568149999/5000000000) (-547118393/5000000000) hp20 hc20 (by norm_num)
  have hi20 : (-1460565387/10000000000) ≤ ii 20 σ t ∧ ii 20 σ t ≤ (-142121879/1000000000) := imul_px (-1460565387/10000000000) (-142121879/1000000000) hp20 hs20 (by norm_num)
  have hS20 : (-132153697/625000000) ≤ SR 20 σ t ∧ SR 20 σ t ≤ (-1363243347/10000000000) := SR_step 19 hS19 hr20 (by norm_num)
  have hI20 : (1686703831/10000000000) ≤ SI 20 σ t ∧ SI 20 σ t ≤ (2493614191/10000000000) := SI_step 19 hI19 hi20 (by norm_num)
  have e1 := imul_nx (4686149/80000000) (916816273/10000000000) hM hS20 (by norm_num)
  have e2 := imul_nn (23502669543/10000000000) (3476266209/1000000000) hT hI20 (by norm_num)
  have e3 := icmul (-568149999/250000000) (-547118393/250000000) (((20:ℕ)):ℝ) (by positivity) hr20 (by norm_num)
  have hPR : (21288097/156250000) ≤ PRe 20 σ t ∧ PRe 20 σ t ≤ (13794742643/10000000000) := iadd (21288097/156250000) (13794742643/10000000000) (iadd (3011054771/1250000000) (35679478363/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-29476985361/10000000000) (-151964357/80000000) hT hS20 (by norm_num)
  have f2 := imul_py (-1081215529/10000000000) (-22648611/312500000) hM hI20 (by norm_num)
  have f3 := icmul (-1460565387/500000000) (-142121879/50000000) (((20:ℕ)):ℝ) (by positivity) hi20 (by norm_num)
  have hPI : (-327854009/10000000000) ≤ PIm 20 σ t ∧ PIm 20 σ t ≤ (2824244661/2500000000) := isub (-327854009/10000000000) (2824244661/2500000000) (isub (-28752229809/10000000000) (-2239291137/1250000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (145/256) ≤ σ ∧ σ ≤ (73/128) := ⟨h1, h2⟩
  have h2s : (17/128) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (9/64) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (117544967/2500000000) (246346289/5000000000) hM hr20 (by norm_num)
  have u2 := imul_px (-4072253133/2000000000) (-4950844801/2500000000) hT hi20 (by norm_num)
  have hY := iadd (-19891085797/10000000000) (-9655343313/5000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-3960196911/2500000000) (-15247185137/10000000000) hT hr20 (by norm_num)
  have v2 := imul_nx (152669987/2500000000) (79161503/1250000000) hM hi20 (by norm_num)
  have hYI := isub (-4118519917/2500000000) (-3171573017/2000000000) v1 v2 (by norm_num)
  have hm := imul_py (-618209839/2500000000) (-486755371/2000000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-972948353589/5000000000) (-1944020197391/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (18506202697/10000000000) (19604072571/10000000000) hT h2s (by norm_num)
  have g1 := imul_nx (212721841271/10000000000) (13819515153/625000000) hw hr20 (by norm_num)
  have g2 := imul_px (-572660597/2000000000) (-26301363/100000000) hwi hi20 (by norm_num)
  have hZ := iadd (104929269143/5000000000) (54620526537/2500000000) g1 g2 (by norm_num)
  have g3 := imul_px (-2227610763/10000000000) (-253127097/1250000000) hwi hr20 (by norm_num)
  have g4 := imul_nx (276287803267/10000000000) (284210937719/10000000000) hw hi20 (by norm_num)
  have hZI := isub (-143219274241/5000000000) (-278312820043/10000000000) g3 g4 (by norm_num)
  have hPR2 : (11892192097/10000000000) ≤ PRe2 20 σ t ∧ PRe2 20 σ t ≤ (24650627651/10000000000) := PRe2_encl 20 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (320379229/500000000) ≤ PIm2 20 σ t ∧ PIm2 20 σ t ≤ (574199429/312500000) := PIm2_encl 20 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (11892192097/10000000000)^2 ≤ PRe2 20 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (320379229/500000000)^2 ≤ PIm2 20 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 20 σ t (145/256) (73/128) (57101/4096) (1537371/8388608) (11892192097/10000000000) (320379229/500000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp20.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile2 (σ t : ℝ) (h1 : (9/16) ≤ σ) (h2 : σ ≤ (145/256)) (h3 : (57101/4096) ≤ t) (h4 : t ≤ (7141/512)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (57101/4096) ≤ t ∧ t ≤ (7141/512) := ⟨h3, h4⟩
  have hM : (-7/16) ≤ σ - 1 ∧ σ - 1 ≤ (-111/256) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11329599/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11360321/16777216) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2r : (19789698578550129207/2048000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (2474882008192457797/256000000000000000) := imul_nn (19789698578550129207/2048000000000000000) (2474882008192457797/256000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (3543503/1048576) (3548721/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (3463/1024) (2609/1048576) (by norm_num) hx2
  have hc2r : (-4859360707/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9706850857/10000000000) := cos_encl2 _ (3463/1024) (isub (-4859360707/5000000000) (-9706850857/10000000000) (imul_py (-9712801169/10000000000) (-4856385551/5000000000) pt98.1 hd2.1 (by norm_num)) (imul_nx (-1184049/2000000000) (1184049/2000000000) pt98.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-2403556077/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1177607581/5000000000) := sin_encl2 _ (3463/1024) (iadd (-2403556077/10000000000) (-1177607581/5000000000) (imul_py (-2379389303/10000000000) (-148711371/625000000) pt98.2 hd2.1 (by norm_num)) (imul_nx (-12083387/5000000000) (12083387/5000000000) pt98.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-4859360707/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-9706850857/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-2403556077/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-1177607581/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-32904087/50000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-3277502291/5000000000) := imul_px (-32904087/50000000) (-3277502291/5000000000) hp2 hc2 (by norm_num)
  have hi2 : (-813757437/5000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-795234541/5000000000) := imul_px (-813757437/5000000000) (-795234541/5000000000) hp2 hs2 (by norm_num)
  have hS2 : (17095913/50000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (1722497709/5000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-813757437/5000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-795234541/5000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (4502413/8388608) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4521779/8388608) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3r : (31365930147592265489/2048000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (7845190353385321859/512000000000000000) := imul_nn (31365930147592265489/2048000000000000000) (7845190353385321859/512000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (1441065/524288) (1445079/524288) hx3r (by norm_num)
  have hd3 := dtrig _ (5637/2048) (2007/524288) (by norm_num) hx3
  have hc3r : (-9266837869/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-288678831/312500000) := cos_encl2 _ (5637/2048) (isub (-9266837869/10000000000) (-288678831/312500000) (imul_py (-9252314127/10000000000) (-4626123167/5000000000) pt99.1 hd3.1 (by norm_num)) (imul_px (-7261871/5000000000) (7261871/5000000000) pt99.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (3758586483/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (3829450903/10000000000) := sin_encl2 _ (5637/2048) (iadd (3758586483/10000000000) (3829450903/10000000000) (imul_nn (3794004793/10000000000) (3794032593/10000000000) pt99.2 hd3.1 (by norm_num)) (imul_nx (-3541831/1000000000) (3541831/1000000000) pt99.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-9266837869/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-288678831/312500000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (3758586483/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (3829450903/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-4995178327/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-1239539453/2500000000) := imul_px (-4995178327/10000000000) (-1239539453/2500000000) hp3 hc3 (by norm_num)
  have hi3 : (1008672037/5000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (1032109897/5000000000) := imul_nn (1008672037/5000000000) (1032109897/5000000000) hp3 hs3 (by norm_num)
  have hS3 : (-1575995727/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-756581197/5000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (974573/25000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (59218839/1250000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (3825421/8388608) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (3846195/8388608) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4r : (39579397157126810379/2048000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (494976401638174499/25600000000000000) := imul_nn (39579397157126810379/2048000000000000000) (494976401638174499/25600000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (499457/1048576) (509183/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (985/2048) (4863/1048576) (by norm_num) hx4
  have hc4r : (8843975077/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (2221745293/2500000000) := cos_encl2 _ (985/2048) (isub (8843975077/10000000000) (2221745293/2500000000) (imul_nn (8865430453/10000000000) (2216381449/2500000000) pt100.1 hd4.1 (by norm_num)) (imul_px (-1340961/625000000) (1340961/625000000) pt100.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (2292556447/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4667394269/10000000000) := sin_encl2 _ (985/2048) (iadd (2292556447/5000000000) (4667394269/10000000000) (imul_nn (925245741/2000000000) (2313139229/5000000000) pt100.2 hd4.1 (by norm_num)) (imul_px (-41115811/10000000000) (41115811/10000000000) pt100.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (8843975077/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (2221745293/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (2292556447/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (4667394269/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (2016540049/5000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (4074700183/10000000000) := imul_nn (2016540049/5000000000) (4074700183/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (2090929407/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (2140010417/10000000000) := imul_nn (2090929407/10000000000) (2140010417/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (2457084371/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (2561537789/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (2480758607/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (2613761129/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (3371233/8388608) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (6784993/16777216) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5r : (91900514237846268867/4096000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1149299613269826359/51200000000000000) := imul_nn (91900514237846268867/4096000000000000000) (1149299613269826359/51200000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3761099/1048576) (3772469/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (7357/2048) (5685/1048576) (by norm_num) hx5
  have hc5r : (-4512536389/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8977708359/10000000000) := cos_encl2 _ (7357/2048) (isub (-4512536389/5000000000) (-8977708359/10000000000) (imul_py (-9001456717/10000000000) (-450066221/500000000) pt101.1 hd5.1 (by norm_num)) (imul_nx (-23616061/10000000000) (23616061/10000000000) pt101.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-4404692563/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4307023253/10000000000) := sin_encl2 _ (7357/2048) (iadd (-4404692563/10000000000) (-4307023253/10000000000) (imul_py (-2177944959/5000000000) (-2177912949/5000000000) pt101.2 hd5.1 (by norm_num)) (imul_nx (-9760529/2000000000) (9760529/2000000000) pt101.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-4512536389/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-8977708359/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-4404692563/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-4307023253/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-3649893739/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-3607982001/10000000000) := imul_px (-3649893739/10000000000) (-3607982001/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (-1781332983/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-1730916371/10000000000) := imul_px (-1781332983/10000000000) (-1730916371/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (-149101171/1250000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-261611053/2500000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (87428203/1250000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (441422379/5000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (3040465/8388608) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6123645/16777216) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6r : (102311257452337836221/4096000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (2558990873952779249/102400000000000000) := imul_nn (102311257452337836221/4096000000000000000) (2558990873952779249/102400000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (6426487/1048576) (6439049/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (3141/512) (6281/1048576) (by norm_num) hx6
  have hc6r : (4940512411/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9898917807/10000000000) := cos_encl2 _ (3141/512) (isub (4940512411/5000000000) (9898917807/10000000000) (imul_nn (9889882599/10000000000) (989006003/1000000000) pt102.1 hd6.1 (by norm_num)) (imul_nx (-8857777/10000000000) (8857777/10000000000) pt102.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-1537995481/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-354871367/2500000000) := sin_encl2 _ (3141/512) (iadd (-1537995481/10000000000) (-354871367/2500000000) (imul_py (-73937687/500000000) (-1478727209/10000000000) pt102.2 hd6.1 (by norm_num)) (imul_px (-59241741/10000000000) (59241741/10000000000) pt102.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (4940512411/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (9898917807/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-1537995481/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-354871367/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (3581393973/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (903270521/2500000000) := imul_nn (3581393973/10000000000) (903270521/2500000000) hp6 hc6 (by norm_num)
  have hi6 : (-561364791/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-257247441/5000000000) := imul_px (-561364791/10000000000) (-257247441/5000000000) hp6 hs6 (by norm_num)
  have hS6 : (477716921/2000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (160414867/625000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (138060833/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (92087469/2500000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (2786255/8388608) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (5615035/16777216) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7r : (111113415421154095279/4096000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (3473936093602588191/128000000000000000) := imul_nn (111113415421154095279/4096000000000000000) (3473936093602588191/128000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (1045721/524288) (1052455/524288) hx7r (by norm_num)
  have hd7 := dtrig _ (2049/1024) (3367/524288) (by norm_num) hx7
  have hc7r : (-2114357791/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2055945447/5000000000) := cos_encl2 _ (2049/1024) (isub (-2114357791/5000000000) (-2055945447/5000000000) (imul_py (-2085173119/5000000000) (-2085130119/5000000000) pt103.1 hd7.1 (by norm_num)) (imul_px (-912021/156250000) (912021/156250000) pt103.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (906193643/1000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (9115688143/10000000000) := sin_encl2 _ (2049/1024) (iadd (906193643/1000000000) (9115688143/10000000000) (imul_nn (9088718573/10000000000) (4544453/5000000) pt103.2 hd7.1 (by norm_num)) (imul_nx (-26782143/10000000000) (26782143/10000000000) pt103.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-2114357791/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-2055945447/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (906193643/1000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (9115688143/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-1415275693/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-682877097/5000000000) := imul_px (-1415275693/10000000000) (-682877097/5000000000) hp7 hc7 (by norm_num)
  have hi7 : (150494967/500000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (1525429129/5000000000) := imul_nn (150494967/500000000) (1525429129/5000000000) hp7 hs7 (by norm_num)
  have hS7 : (60831807/625000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (600441839/5000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (3147960173/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (1709604067/5000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (1291647/4194304) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (1302183/4194304) := rpow_mid 8 (by norm_num) rp19 rp20 h1 h2
  have hx8r : (118738191471406926001/4096000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (14849292049142071507/512000000000000000) := imul_nn (118738191471406926001/4096000000000000000) (14849292049142071507/512000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (4043097/1048576) (4057767/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (7911/2048) (7335/1048576) (by norm_num) hx8
  have hc8r : (-188908139/250000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-373188253/500000000) := cos_encl2 _ (7911/2048) (isub (-188908139/250000000) (-373188253/500000000) (imul_py (-234691787/312500000) (-1877488359/2500000000) pt104.1 hd8.1 (by norm_num)) (imul_nx (-5773547/1250000000) (5773547/1250000000) pt104.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-3327700463/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-102346399/156250000) := sin_encl2 _ (7911/2048) (iadd (-3327700463/5000000000) (-102346399/156250000) (imul_py (-3301433003/5000000000) (-825338057/1250000000) pt104.2 hd8.1 (by norm_num)) (imul_nx (-1313373/250000000) (1313373/250000000) pt104.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-188908139/250000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-373188253/500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-3327700463/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-102346399/156250000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-2345971749/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-574621543/2500000000) := imul_px (-2345971749/10000000000) (-574621543/2500000000) hp8 hc8 (by norm_num)
  have hi8 : (-516566631/2500000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-2017142017/10000000000) := imul_px (-516566631/2500000000) (-2017142017/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (-1372662837/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-548801247/5000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (1081693649/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (1402066117/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (4833155/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (4874821/16777216) := rpow_mid 9 (by norm_num) rp22 rp23 h1 h2
  have hx9r : (31365930147605512921/1024000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (15690380706764309651/512000000000000000) := imul_nn (31365930147605512921/1024000000000000000) (15690380706764309651/512000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (2815/512) (5645/1024) hx9r (by norm_num)
  have hd9 := dtrig _ (11275/2048) (15/2048) (by norm_num) hx9
  have hc9r : (7072903689/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (3587943181/5000000000) := cos_encl2 _ (11275/2048) (isub (7072903689/10000000000) (3587943181/5000000000) (imul_nn (3562149739/5000000000) (7124490573/10000000000) pt105.1 hd9.1 (by norm_num)) (imul_nx (-51395789/10000000000) (51395789/10000000000) pt105.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-44183873/62500000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3482434403/5000000000) := sin_encl2 _ (11275/2048) (iadd (-44183873/62500000) (-3482434403/5000000000) (imul_py (-438577397/625000000) (-3508525067/5000000000) pt105.2 hd9.1 (by norm_num)) (imul_px (-3261333/625000000) (3261333/625000000) pt105.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (7072903689/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (3587943181/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-44183873/62500000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-3482434403/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (63673481/312500000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (2085039707/10000000000) := imul_nn (63673481/312500000) (2085039707/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (-1027052269/5000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-2006428867/10000000000) := imul_px (-1027052269/5000000000) (-2006428867/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (132977711/2000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (987437213/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-972410889/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-2417451/40000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (4553165/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (1148577/4194304) := rpow_mid 10 (by norm_num) rp25 rp26 h1 h2
  have hx10r : (13147991139499957411/409600000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (8221380074538426129/256000000000000000) := imul_nn (13147991139499957411/409600000000000000) (8221380074538426129/256000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (716867/1048576) (733117/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (177/256) (8125/1048576) (by norm_num) hx10
  have hc10r : (956732903/1250000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (3876453979/5000000000) := cos_encl2 _ (177/256) (isub (956732903/1250000000) (3876453979/5000000000) (imul_nn (7703269959/10000000000) (7703501223/10000000000) pt106.1 hd10.1 (by norm_num)) (imul_px (-9881347/2000000000) (9881347/2000000000) pt106.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (3158164187/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (804487819/1250000000) := sin_encl2 _ (177/256) (iadd (3158164187/5000000000) (804487819/1250000000) (imul_nn (3188009877/5000000000) (1594052793/2500000000) pt106.2 hd10.1 (by norm_num)) (imul_px (-2984569/500000000) (2984569/500000000) pt106.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (956732903/1250000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (3876453979/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (3158164187/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (804487819/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (83087211/400000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (265384071/1250000000) := imul_nn (83087211/400000000) (265384071/1250000000) hp10 hc10 (by norm_num)
  have hi10 : (1714186983/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (1762421047/10000000000) := imul_nn (1714186983/10000000000) (1762421047/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (274206883/1000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (3110509781/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (370888047/5000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (1158058297/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (4313883/16777216) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4354485/16777216) := rpow_mid 11 (by norm_num) rp28 rp29 h1 h2
  have hx11r : (68461108986003139417/2048000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (17123370143059537083/512000000000000000) := imul_nn (68461108986003139417/2048000000000000000) (17123370143059537083/512000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (2109605/1048576) (2126683/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (4137/2048) (8539/1048576) (by norm_num) hx11
  have hc11r : (-35328113/80000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-170766427/400000000) := cos_encl2 _ (4137/2048) (isub (-35328113/80000000) (-170766427/400000000) (imul_py (-4342659397/10000000000) (-4342515403/10000000000) pt107.1 hd11.1 (by norm_num)) (imul_px (-9169341/1250000000) (9169341/1250000000) pt107.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (8972184297/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (4521605611/5000000000) := sin_encl2 _ (4137/2048) (iadd (8972184297/10000000000) (4521605611/5000000000) (imul_nn (9007548419/10000000000) (90078471/100000000) pt107.2 hd11.1 (by norm_num)) (imul_nx (-17682061/5000000000) (17682061/5000000000) pt107.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-35328113/80000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-170766427/400000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (8972184297/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (4521605611/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-573082783/5000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-137214807/1250000000) := imul_px (-573082783/5000000000) (-137214807/1250000000) hp11 hc11 (by norm_num)
  have hi11 : (2306994993/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (2347143151/10000000000) := imul_nn (2306994993/10000000000) (2347143151/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (49871977/312500000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (80511653/400000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (3048771087/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (438150181/1250000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (64163/262144) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (4146491/16777216) := rpow_mid 12 (by norm_num) rp31 rp32 h1 h2
  have hx12r : (141890654609491084363/4096000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (17744718386142484913/512000000000000000) := imul_nn (141890654609491084363/4096000000000000000) (17744718386142484913/512000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (845431/262144) (849801/262144) hx12r (by norm_num)
  have hd12 := dtrig _ (3311/1024) (2185/262144) (by norm_num) hx12
  have hc12r : (-9965529453/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-388668/390625) := cos_encl2 _ (3311/1024) (isub (-9965529453/10000000000) (-388668/390625) (imul_py (-9957888081/10000000000) (-2489385543/2500000000) pt108.1 hd12.1 (by norm_num)) (imul_nx (-1910343/2500000000) (1910343/2500000000) pt108.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-9997689/100000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-833736797/10000000000) := sin_encl2 _ (3311/1024) (iadd (-9997689/100000000) (-833736797/10000000000) (imul_py (-229192193/2500000000) (-36669477/400000000) pt108.2 hd12.1 (by norm_num)) (imul_nx (-1296877/156250000) (1296877/156250000) pt108.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-9965529453/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-388668/390625) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-9997689/100000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-833736797/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-307872729/1250000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-487072361/2000000000) := imul_px (-307872729/1250000000) (-487072361/2000000000) hp12 hc12 (by norm_num)
  have hi12 : (-247093007/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-51016859/2500000000) := imul_px (-247093007/10000000000) (-51016859/2500000000) hp12 hs12 (by norm_num)
  have hS12 : (-108384821/1250000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-5282131/125000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (2188811/7812500) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (825283503/2500000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (3924417/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (990985/4194304) := rpow_mid 13 (by norm_num) rp34 rp35 h1 h2
  have hx13r : (146461173260357663499/4096000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (1831630336163921263/51200000000000000) := imul_nn (146461173260357663499/4096000000000000000) (1831630336163921263/51200000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (2275991/524288) (2284905/524288) hx13r (by norm_num)
  have hd13 := dtrig _ (2227/512) (4457/524288) (by norm_num) hx13
  have hc13r : (-1814110233/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1734568581/5000000000) := cos_encl2 _ (2227/512) (isub (-1814110233/5000000000) (-1734568581/5000000000) (imul_py (-354874293/1000000000) (-1774307349/5000000000) pt109.1 hd13.1 (by norm_num)) (imul_nx (-2483673/312500000) (2483673/312500000) pt109.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-4689654157/5000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9318634387/10000000000) := sin_encl2 _ (2227/512) (iadd (-4689654157/5000000000) (-9318634387/10000000000) (imul_py (-4674570131/5000000000) (-9348802439/10000000000) pt109.2 hd13.1 (by norm_num)) (imul_nx (-7542013/2500000000) (7542013/2500000000) pt109.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-1814110233/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-1734568581/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-4689654157/5000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-9318634387/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-857236877/10000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-16229559/200000000) := imul_px (-857236877/10000000000) (-16229559/200000000) hp13 hc13 (by norm_num)
  have hi13 : (-1108021003/5000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-2179754209/10000000000) := imul_px (-1108021003/5000000000) (-2179754209/10000000000) hp13 hs13 (by norm_num)
  have hS13 : (-344863089/2000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-123404843/1000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (292818037/5000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (1121379803/10000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (1881549/8388608) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (3802097/16777216) := rpow_mid 14 (by norm_num) rp37 rp38 h1 h2
  have hx14r : (1883660157228841079/51200000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (2355688548848617679/64000000000000000) := imul_nn (1883660157228841079/51200000000000000) (2355688548848617679/64000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (2817477/524288) (2826811/524288) hx14r (by norm_num)
  have hd14 := dtrig _ (689/128) (4667/524288) (by norm_num) hx14
  have hc14r : (6143183567/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (3141464087/5000000000) := cos_encl2 _ (689/128) (isub (6143183567/10000000000) (3141464087/5000000000) (imul_nn (6212932789/10000000000) (776647369/1250000000) pt110.1 hd14.1 (by norm_num)) (imul_nx (-34874611/5000000000) (34874611/5000000000) pt110.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-7890893169/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1944992077/2500000000) := sin_encl2 _ (689/128) (iadd (-7890893169/10000000000) (-1944992077/2500000000) (imul_py (-7835585959/10000000000) (-3917637759/5000000000) pt110.2 hd14.1 (by norm_num)) (imul_px (-5530721/1000000000) (5530721/1000000000) pt110.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (6143183567/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (3141464087/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-7890893169/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-1944992077/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (688952261/5000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (1423853777/10000000000) := imul_nn (688952261/5000000000) (1423853777/10000000000) hp14 hc14 (by norm_num)
  have hi14 : (-1788255051/10000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-1745032261/10000000000) := imul_px (-1788255051/10000000000) (-1745032261/10000000000) hp14 hs14 (by norm_num)
  have hS14 : (-346410923/10000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (189805347/10000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-1202618977/10000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (-311826229/5000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (56545/262144) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (1828685/8388608) := rpow_mid 15 (by norm_num) rp40 rp41 h1 h2
  have hx15r : (154632374533083675371/4096000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (75539790961239319/2000000000000000) := imul_nn (154632374533083675371/4096000000000000000) (75539790961239319/2000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 6 (55499/1048576) (74549/1048576) hx15r (by norm_num)
  have hd15 := dtrig _ (127/2048) (9525/1048576) (by norm_num) hx15
  have hc15r : (1994947547/2000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (4993204137/5000000000) := cos_encl2 _ (127/2048) (isub (1994947547/2000000000) (4993204137/5000000000) (imul_nn (4990183557/5000000000) (1996155779/2000000000) pt111.1 hd15.1 (by norm_num)) (imul_px (-5629379/10000000000) (5629379/10000000000) pt111.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (264515689/5000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (142076541/2000000000) := sin_encl2 _ (127/2048) (iadd (264515689/5000000000) (142076541/2000000000) (imul_nn (619694257/10000000000) (309859913/5000000000) pt111.2 hd15.1 (by norm_num)) (imul_px (-90662879/10000000000) (90662879/10000000000) pt111.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (1994947547/2000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (4993204137/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (264515689/5000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (142076541/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (1075785723/5000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (544249863/2500000000) := imul_nn (1075785723/5000000000) (544249863/2500000000) hp15 hc15 (by norm_num)
  have hi15 : (28528289/2500000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (154860759/10000000000) := imul_nn (28528289/2500000000) (154860759/10000000000) hp15 hs15 (by norm_num)
  have hS15 : (1805160523/10000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (2366804799/10000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-1088505821/10000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-468791699/10000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (872245/4194304) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (1763489/8388608) := rpow_mid 16 (by norm_num) rp43 rp44 h1 h2
  have hx16r : (79158794314280058521/2048000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (4949764016380166829/128000000000000000) := imul_nn (79158794314280058521/2048000000000000000) (4949764016380166829/128000000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (499457/524288) (509183/524288) hx16r (by norm_num)
  have hd16 := dtrig _ (985/1024) (4863/524288) (by norm_num) hx16
  have hc16r : (5643178213/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (2897797401/5000000000) := cos_encl2 _ (985/1024) (isub (5643178213/10000000000) (2897797401/5000000000) (imul_nn (5719263489/10000000000) (2859754763/5000000000) pt112.1 hd16.1 (by norm_num)) (imul_px (-19021319/2500000000) (19021319/2500000000) pt112.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (8149474391/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (8255929149/10000000000) := sin_encl2 _ (985/1024) (iadd (8149474391/10000000000) (8255929149/10000000000) (imul_nn (4101262669/5000000000) (4101439101/5000000000) pt112.2 hd16.1 (by norm_num)) (imul_px (-53050947/10000000000) (53050947/10000000000) pt112.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (5643178213/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (2897797401/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (8149474391/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (8255929149/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (1173552031/10000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (304593673/2500000000) := imul_nn (1173552031/10000000000) (304593673/2500000000) hp16 hc16 (by norm_num)
  have hi16 : (847379957/5000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (867798343/5000000000) := imul_nn (847379957/5000000000) (867798343/5000000000) hp16 hs16 (by norm_num)
  have hS16 : (1489356277/5000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (3585179491/10000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (606254093/10000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (1266804987/10000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (3371209/16777216) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (3408731/16777216) := rpow_mid 17 (by norm_num) rp46 rp47 h1 h2
  have hx17r : (40444828789725078719/1024000000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (20231976489911829651/512000000000000000) := imul_nn (40444828789725078719/1024000000000000000) (20231976489911829651/512000000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (1885111/1048576) (1904713/1048576) hx17r (by norm_num)
  have hd17 := dtrig _ (3701/2048) (9801/1048576) (by norm_num) hx17
  have hc17r : (-97290351/400000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2250413567/10000000000) := cos_encl2 _ (3701/2048) (isub (-97290351/400000000) (-2250413567/10000000000) (imul_py (-2341387311/10000000000) (-2341285031/10000000000) pt113.1 hd17.1 (by norm_num)) (imul_px (-11358933/1250000000) (11358933/1250000000) pt113.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (1939944483/2000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (9743916821/10000000000) := sin_encl2 _ (3701/2048) (iadd (1939944483/2000000000) (9743916821/10000000000) (imul_nn (4860803637/5000000000) (4861015981/5000000000) pt113.2 hd17.1 (by norm_num)) (imul_nx (-21884859/10000000000) (21884859/10000000000) pt113.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (-97290351/400000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-2250413567/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (1939944483/2000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (9743916821/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (-494177097/10000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-22609873/500000000) := imul_px (-494177097/10000000000) (-22609873/500000000) hp17 hc17 (by norm_num)
  have hi17 : (15227027/78125000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (1979731997/10000000000) := imul_nn (15227027/78125000) (1979731997/10000000000) hp17 hs17 (by norm_num)
  have hS17 : (2484535457/10000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (3132982031/10000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (2555313549/10000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (405817123/1250000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (1631907/8388608) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (1650439/8388608) := rpow_mid 18 (by norm_num) rp49 rp50 h1 h2
  have hx18r : (20630389718446898203/512000000000000000) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (1032007236157145273/25600000000000000) := imul_nn (20630389718446898203/512000000000000000) (1032007236157145273/25600000000000000) hT hL18 (by norm_num)
  have hx18 := ared 6 (2720351/1048576) (2740641/1048576) hx18r (by norm_num)
  have hd18 := dtrig _ (5333/2048) (10145/1048576) (by norm_num) hx18
  have hc18r : (-4319500769/5000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-426975721/500000000) := cos_encl2 _ (5333/2048) (isub (-4319500769/5000000000) (-426975721/500000000) (imul_py (-4294729493/5000000000) (-2147264243/2500000000) pt114.1 hd18.1 (by norm_num)) (imul_px (-6192819/1250000000) (6192819/1250000000) pt114.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18r : (1259330141/2500000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (2601883353/5000000000) := sin_encl2 _ (5333/2048) (iadd (1259330141/2500000000) (2601883353/5000000000) (imul_nn (5120423803/10000000000) (5120663467/10000000000) pt114.2 hd18.1 (by norm_num)) (imul_nx (-83103239/10000000000) (83103239/10000000000) pt114.1 hd18.2 (by norm_num)) (by norm_num))
  have hc18 : (-4319500769/5000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-426975721/500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc18r; exact hc18r
  have hs18 : (1259330141/2500000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (2601883353/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs18r; exact hs18r
  have hr18 : (-1699703343/10000000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-207658013/1250000000) := imul_px (-1699703343/10000000000) (-207658013/1250000000) hp18 hc18 (by norm_num)
  have hi18 : (195990531/2000000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (511914463/5000000000) := imul_nn (195990531/2000000000) (511914463/5000000000) hp18 hs18 (by norm_num)
  have hS18 : (392416057/5000000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (1471717927/10000000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (883816551/2500000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (427036591/1000000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (1582689/8388608) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (200125/1048576) := rpow_mid 19 (by norm_num) rp52 rp53 h1 h2
  have hx19r : (168130410149329158399/4096000000000000000) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (2628279843779243297/64000000000000000) := imul_nn (168130410149329158399/4096000000000000000) (2628279843779243297/64000000000000000) hT hL19 (by norm_num)
  have hx19 := ared 6 (1755343/524288) (1765681/524288) hx19r (by norm_num)
  have hd19 := dtrig _ (6877/2048) (5169/524288) (by norm_num) hx19
  have hc19r : (-2447026399/2500000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9745308933/10000000000) := cos_encl2 _ (6877/2048) (isub (-2447026399/2500000000) (-9745308933/10000000000) (imul_py (-4883472303/5000000000) (-9766469923/10000000000) pt115.1 hd19.1 (by norm_num)) (imul_nx (-2116099/1000000000) (2116099/1000000000) pt115.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19r : (-280329657/1250000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-409989333/2000000000) := sin_encl2 _ (6877/2048) (iadd (-280329657/1250000000) (-409989333/2000000000) (imul_py (-1073172059/5000000000) (-2146239803/10000000000) pt115.2 hd19.1 (by norm_num)) (imul_nx (-48146569/5000000000) (48146569/5000000000) pt115.1 hd19.2 (by norm_num)) (by norm_num))
  have hc19 : (-2447026399/2500000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-9745308933/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc19r; exact hc19r
  have hs19 : (-280329657/1250000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-409989333/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs19r; exact hs19r
  have hr19 : (-233512477/1250000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-367731887/2000000000) := imul_px (-233512477/1250000000) (-367731887/2000000000) hp19 hc19 (by norm_num)
  have hi19 : (-214008227/5000000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-386765961/10000000000) := imul_px (-214008227/5000000000) (-386765961/10000000000) hp19 hs19 (by norm_num)
  have hS19 : (-541633851/5000000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (-91735377/2500000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (12428999/40000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (3883599949/10000000000) := SI_step 18 hI18 hi19 (by norm_num)
  have hL20 := logb20
  have hp20 : (3074737/16777216) ≤ (((20:ℕ)):ℝ)^(-σ) ∧ (((20:ℕ)):ℝ)^(-σ) ≤ (3110935/16777216) := rpow_mid 20 (by norm_num) rp55 rp56 h1 h2
  have hx20r : (171059308552152650949/4096000000000000000) ≤ t * Real.log (((20:ℕ)):ℝ) ∧ t * Real.log (((20:ℕ)):ℝ) ≤ (21392524165455448067/512000000000000000) := imul_nn (171059308552152650949/4096000000000000000) (21392524165455448067/512000000000000000) hT hL20 (by norm_num)
  have hx20 := ared 6 (2130347/524288) (2140757/524288) hx20r (by norm_num)
  have hd20 := dtrig _ (4171/1024) (5205/524288) (by norm_num) hx20
  have hc20r : (-3022394659/5000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-47081073/80000000) := cos_encl2 _ (4171/1024) (isub (-3022394659/5000000000) (-47081073/80000000) (imul_py (-5965108703/10000000000) (-298240737/500000000) pt116.1 hd20.1 (by norm_num)) (imul_nx (-15936123/2000000000) (15936123/2000000000) pt116.2 hd20.2 (by norm_num)) (by norm_num))
  have hs20r : (-8085270079/10000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7966434341/10000000000) := sin_encl2 _ (4171/1024) (iadd (-8085270079/10000000000) (-7966434341/10000000000) (imul_py (-8026049973/10000000000) (-8025654447/10000000000) pt116.2 hd20.1 (by norm_num)) (imul_nx (-29610053/5000000000) (29610053/5000000000) pt116.1 hd20.2 (by norm_num)) (by norm_num))
  have hc20 : (-3022394659/5000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ≤ (-47081073/80000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc20r; exact hc20r
  have hs20 : (-8085270079/10000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ≤ (-7966434341/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs20r; exact hs20r
  have hr20 : (-560431083/5000000000) ≤ rr 20 σ t ∧ rr 20 σ t ≤ (-1078560331/10000000000) := imul_px (-560431083/5000000000) (-1078560331/10000000000) hp20 hc20 (by norm_num)
  have hi20 : (-149922071/1000000000) ≤ ii 20 σ t ∧ ii 20 σ t ≤ (-1459997321/10000000000) := imul_px (-149922071/1000000000) (-1459997321/10000000000) hp20 hs20 (by norm_num)
  have hS20 : (-551032467/2500000000) ≤ SR 20 σ t ∧ SR 20 σ t ≤ (-1445501839/10000000000) := SR_step 19 hS19 hr20 (by norm_num)
  have hI20 : (20100363/125000000) ≤ SI 20 σ t ∧ SI 20 σ t ≤ (605900657/2500000000) := SI_step 19 hI19 hi20 (by norm_num)
  have hL21 := logb21
  have hp21 : (1495465/8388608) ≤ (((21:ℕ)):ℝ)^(-σ) ∧ (((21:ℕ)):ℝ)^(-σ) ≤ (1513359/8388608) := rpow_mid 21 (by norm_num) rp58 rp59 h1 h2
  have hx21r : (173845275716391387581/4096000000000000000) ≤ t * Real.log (((21:ℕ)):ℝ) ∧ t * Real.log (((21:ℕ)):ℝ) ≤ (135880842048683557/3200000000000000) := imul_nn (173845275716391387581/4096000000000000000) (135880842048683557/3200000000000000) hT hL21 (by norm_num)
  have hx21 := ared 6 (4973581/1048576) (4995059/1048576) hx21r (by norm_num)
  have hd21 := dtrig _ (9735/2048) (10739/1048576) (by norm_num) hx21
  have hc21r : (307824373/10000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (256251839/5000000000) := cos_encl2 _ (9735/2048) (isub (307824373/10000000000) (256251839/5000000000) (imul_nn (410153269/10000000000) (205087391/5000000000) pt117.1 hd21.1 (by norm_num)) (imul_nx (-1598889/156250000) (1598889/156250000) pt117.2 hd21.2 (by norm_num)) (by norm_num))
  have hs21r : (-9995785101/10000000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-249671487/250000000) := sin_encl2 _ (9735/2048) (iadd (-9995785101/10000000000) (-249671487/250000000) (imul_py (-2497896073/2500000000) (-9991060289/10000000000) pt117.2 hd21.1 (by norm_num)) (imul_px (-4200809/10000000000) (4200809/10000000000) pt117.1 hd21.2 (by norm_num)) (by norm_num))
  have hc21 : (307824373/10000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ≤ (256251839/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc21r; exact hc21r
  have hs21 : (-9995785101/10000000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ≤ (-249671487/250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs21r; exact hs21r
  have hr21 : (54876873/10000000000) ≤ rr 21 σ t ∧ rr 21 σ t ≤ (9245897/1000000000) := imul_nn (54876873/10000000000) (9245897/1000000000) hp21 hc21 (by norm_num)
  have hi21 : (-901652059/5000000000) ≤ ii 21 σ t ∧ ii 21 σ t ≤ (-1780390597/10000000000) := imul_px (-901652059/5000000000) (-1780390597/10000000000) hp21 hs21 (by norm_num)
  have hS21 : (-429850599/2000000000) ≤ SR 21 σ t ∧ SR 21 σ t ≤ (-1353042869/10000000000) := SR_step 20 hS20 hr21 (by norm_num)
  have hI21 : (-97637539/5000000000) ≤ SI 21 σ t ∧ SI 21 σ t ≤ (643212031/10000000000) := SI_step 20 hI20 hi21 (by norm_num)
  have e1 := imul_nx (586670931/10000000000) (470149093/5000000000) hM hS21 (by norm_num)
  have e2 := imul_px (-2723553383/10000000000) (179420981/200000000) hT hI21 (by norm_num)
  have e3 := icmul (1152414333/10000000000) (194163837/1000000000) (((21:ℕ)):ℝ) (by positivity) hr21 (by norm_num)
  have hPR : (-984468119/10000000000) ≤ PRe 21 σ t ∧ PRe 21 σ t ≤ (5926492803/5000000000) := iadd (-984468119/10000000000) (5926492803/5000000000) (iadd (-534220613/2500000000) (2477836809/2500000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-29976202417/10000000000) (-589447791/312500000) hT hS21 (by norm_num)
  have f2 := imul_nx (-17587829/625000000) (85432847/10000000000) hM hI21 (by norm_num)
  have f3 := icmul (-18934693239/5000000000) (-37388202537/10000000000) (((21:ℕ)):ℝ) (by positivity) hi21 (by norm_num)
  have hPI : (7326567273/10000000000) ≤ PIm 21 σ t ∧ PIm 21 σ t ≤ (1928846243/1000000000) := isub (7326567273/10000000000) (1928846243/1000000000) (isub (-469713051/156250000) (-1161307753/625000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (9/16) ≤ σ ∧ σ ≤ (145/256) := ⟨h1, h2⟩
  have h2s : (1/8) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (17/128) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-101127/25000000) (-23794269/10000000000) hM hr21 (by norm_num)
  have u2 := imul_px (-25151161537/10000000000) (-24819844599/10000000000) hT hi21 (by norm_num)
  have hY := iadd (-25191612337/10000000000) (-6210909717/2500000000) u1 u2 (by norm_num)
  have v1 := imul_nn (765020587/10000000000) (257909963/2000000000) hT hr21 (by norm_num)
  have v2 := imul_nx (154393247/2000000000) (49309097/625000000) hM hi21 (by norm_num)
  have hYI := isub (-4784993/2000000000) (25879179/500000000) v1 v2 (by norm_num)
  have hm := imul_py (-154876709/625000000) (-2438964843/10000000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-60866881609/312500000) (-243232854083/1250000000) hm hsq (by norm_num)
  have hwi := imul_nn (3485168457/2000000000) (18523712159/10000000000) hT h2s (by norm_num)
  have g1 := imul_py (-18008605379/10000000000) (-5339143377/5000000000) hw hr21 (by norm_num)
  have g2 := imul_px (-1670194321/5000000000) (-1551240287/5000000000) hwi hi21 (by norm_num)
  have hZ := iadd (-21348994021/10000000000) (-430648979/312500000) g1 g2 (by norm_num)
  have g3 := imul_nn (95627573/10000000000) (34253667/2000000000) hwi hr21 (by norm_num)
  have g4 := imul_nx (43304948629/1250000000) (175618397209/5000000000) hw hi21 (by norm_num)
  have hZI := isub (-70228233369/2000000000) (-346268320697/10000000000) g3 g4 (by norm_num)
  have hPR2 : (2838158271/2500000000) ≤ PRe2 21 σ t ∧ PRe2 21 σ t ≤ (24394106191/10000000000) := PRe2_encl 21 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (2837179077/5000000000) ≤ PIm2 21 σ t ∧ PIm2 21 σ t ≤ (4481586069/2500000000) := PIm2_encl 21 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (2838158271/2500000000)^2 ≤ PRe2 21 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (2837179077/5000000000)^2 ≤ PIm2 21 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 21 σ t (9/16) (145/256) (7141/512) (1513359/8388608) (2838158271/2500000000) (2837179077/5000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp21.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile3 (σ t : ℝ) (h1 : (145/256) ≤ σ) (h2 : σ ≤ (73/128)) (h3 : (57101/4096) ≤ t) (h4 : t ≤ (7141/512)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (57101/4096) ≤ t ∧ t ≤ (7141/512) := ⟨h3, h4⟩
  have hM : (-111/256) ≤ σ - 1 ∧ σ - 1 ≤ (-55/128) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2824741/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (2832401/4194304) := rpow_mid 2 (by norm_num) rp60 rp61 h1 h2
  have hx2r : (19789698578550129207/2048000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (2474882008192457797/256000000000000000) := imul_nn (19789698578550129207/2048000000000000000) (2474882008192457797/256000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (3543503/1048576) (3548721/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (3463/1024) (2609/1048576) (by norm_num) hx2
  have hc2r : (-4859360707/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9706850857/10000000000) := cos_encl2 _ (3463/1024) (isub (-4859360707/5000000000) (-9706850857/10000000000) (imul_py (-9712801169/10000000000) (-4856385551/5000000000) pt98.1 hd2.1 (by norm_num)) (imul_nx (-1184049/2000000000) (1184049/2000000000) pt98.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-2403556077/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1177607581/5000000000) := sin_encl2 _ (3463/1024) (iadd (-2403556077/10000000000) (-1177607581/5000000000) (imul_py (-2379389303/10000000000) (-148711371/625000000) pt98.2 hd2.1 (by norm_num)) (imul_nx (-12083387/5000000000) (12083387/5000000000) pt98.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-4859360707/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-9706850857/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-2403556077/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-1177607581/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-1640755907/2500000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-3268639993/5000000000) := imul_px (-1640755907/2500000000) (-3268639993/5000000000) hp2 hc2 (by norm_num)
  have hi2 : (-1623114261/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-1586168487/10000000000) := imul_px (-1623114261/10000000000) (-1586168487/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (859244093/2500000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (1731360007/5000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-1623114261/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-1586168487/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (8966265/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9004831/16777216) := rpow_mid 3 (by norm_num) rp62 rp63 h1 h2
  have hx3r : (31365930147592265489/2048000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (7845190353385321859/512000000000000000) := imul_nn (31365930147592265489/2048000000000000000) (7845190353385321859/512000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (1441065/524288) (1445079/524288) hx3r (by norm_num)
  have hd3 := dtrig _ (5637/2048) (2007/524288) (by norm_num) hx3
  have hc3r : (-9266837869/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-288678831/312500000) := cos_encl2 _ (5637/2048) (isub (-9266837869/10000000000) (-288678831/312500000) (imul_py (-9252314127/10000000000) (-4626123167/5000000000) pt99.1 hd3.1 (by norm_num)) (imul_px (-7261871/5000000000) (7261871/5000000000) pt99.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (3758586483/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (3829450903/10000000000) := sin_encl2 _ (5637/2048) (iadd (3758586483/10000000000) (3829450903/10000000000) (imul_nn (3794004793/10000000000) (3794032593/10000000000) pt99.2 hd3.1 (by norm_num)) (imul_nx (-3541831/1000000000) (3541831/1000000000) pt99.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-9266837869/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-288678831/312500000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (3758586483/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (3829450903/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-4973787601/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-2468462847/5000000000) := imul_px (-4973787601/10000000000) (-2468462847/5000000000) hp3 hc3 (by norm_num)
  have hi3 : (502176321/2500000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (1027690119/5000000000) := imul_nn (502176321/2500000000) (1027690119/5000000000) hp3 hs3 (by norm_num)
  have hS3 : (-1536811229/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-18427571/125000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (385591023/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (469211751/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (7609523/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (7650847/16777216) := rpow_mid 4 (by norm_num) rp64 rp65 h1 h2
  have hx4r : (39579397157126810379/2048000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (494976401638174499/25600000000000000) := imul_nn (39579397157126810379/2048000000000000000) (494976401638174499/25600000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (499457/1048576) (509183/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (985/2048) (4863/1048576) (by norm_num) hx4
  have hc4r : (8843975077/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (2221745293/2500000000) := cos_encl2 _ (985/2048) (isub (8843975077/10000000000) (2221745293/2500000000) (imul_nn (8865430453/10000000000) (2216381449/2500000000) pt100.1 hd4.1 (by norm_num)) (imul_px (-1340961/625000000) (1340961/625000000) pt100.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (2292556447/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4667394269/10000000000) := sin_encl2 _ (985/2048) (iadd (2292556447/5000000000) (4667394269/10000000000) (imul_nn (925245741/2000000000) (2313139229/5000000000) pt100.2 hd4.1 (by norm_num)) (imul_px (-41115811/10000000000) (41115811/10000000000) pt100.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (8843975077/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (2221745293/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (2292556447/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (4667394269/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (2005649559/5000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (4052694633/10000000000) := imul_nn (2005649559/5000000000) (4052694633/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (2079637171/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (1064226611/5000000000) := imul_nn (2079637171/10000000000) (1064226611/5000000000) hp4 hs4 (by norm_num)
  have hS4 : (2474487889/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (2578488953/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (1232614097/5000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (2597664973/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (3350105/8388608) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (6742471/16777216) := rpow_mid 5 (by norm_num) rp66 rp67 h1 h2
  have hx5r : (91900514237846268867/4096000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1149299613269826359/51200000000000000) := imul_nn (91900514237846268867/4096000000000000000) (1149299613269826359/51200000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3761099/1048576) (3772469/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (7357/2048) (5685/1048576) (by norm_num) hx5
  have hc5r : (-4512536389/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8977708359/10000000000) := cos_encl2 _ (7357/2048) (isub (-4512536389/5000000000) (-8977708359/10000000000) (imul_py (-9001456717/10000000000) (-450066221/500000000) pt101.1 hd5.1 (by norm_num)) (imul_nx (-23616061/10000000000) (23616061/10000000000) pt101.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-4404692563/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4307023253/10000000000) := sin_encl2 _ (7357/2048) (iadd (-4404692563/10000000000) (-4307023253/10000000000) (imul_py (-2177944959/5000000000) (-2177912949/5000000000) pt101.2 hd5.1 (by norm_num)) (imul_nx (-9760529/2000000000) (9760529/2000000000) pt101.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-4512536389/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-8977708359/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-4404692563/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-4307023253/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-3627019613/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-3585370261/10000000000) := imul_px (-3627019613/10000000000) (-3585370261/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (-1770169251/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-172006847/1000000000) := imul_px (-1770169251/10000000000) (-172006847/1000000000) hp5 hs5 (by norm_num)
  have hS5 : (-288132931/2500000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-251720327/2500000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (695058943/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (877596503/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (3019259/8388608) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6080935/16777216) := rpow_mid 6 (by norm_num) rp68 rp69 h1 h2
  have hx6r : (102311257452337836221/4096000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (2558990873952779249/102400000000000000) := imul_nn (102311257452337836221/4096000000000000000) (2558990873952779249/102400000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (6426487/1048576) (6439049/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (3141/512) (6281/1048576) (by norm_num) hx6
  have hc6r : (4940512411/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9898917807/10000000000) := cos_encl2 _ (3141/512) (isub (4940512411/5000000000) (9898917807/10000000000) (imul_nn (9889882599/10000000000) (989006003/1000000000) pt102.1 hd6.1 (by norm_num)) (imul_nx (-8857777/10000000000) (8857777/10000000000) pt102.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-1537995481/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-354871367/2500000000) := sin_encl2 _ (3141/512) (iadd (-1537995481/10000000000) (-354871367/2500000000) (imul_py (-73937687/500000000) (-1478727209/10000000000) pt102.2 hd6.1 (by norm_num)) (imul_px (-59241741/10000000000) (59241741/10000000000) pt102.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (4940512411/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (9898917807/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-1537995481/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-354871367/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (1778207607/5000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (1793941133/5000000000) := imul_nn (1778207607/5000000000) (1793941133/5000000000) hp6 hc6 (by norm_num)
  have hi6 : (-557449493/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-51090649/1000000000) := imul_px (-557449493/10000000000) (-51090649/1000000000) hp6 hs6 (by norm_num)
  have hS6 : (240388349/1000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (1290500479/5000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (2752189/200000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (366690013/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (5530313/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (5572515/16777216) := rpow_mid 7 (by norm_num) rp70 rp71 h1 h2
  have hx7r : (111113415421154095279/4096000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (3473936093602588191/128000000000000000) := imul_nn (111113415421154095279/4096000000000000000) (3473936093602588191/128000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (1045721/524288) (1052455/524288) hx7r (by norm_num)
  have hd7 := dtrig _ (2049/1024) (3367/524288) (by norm_num) hx7
  have hc7r : (-2114357791/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2055945447/5000000000) := cos_encl2 _ (2049/1024) (isub (-2114357791/5000000000) (-2055945447/5000000000) (imul_py (-2085173119/5000000000) (-2085130119/5000000000) pt103.1 hd7.1 (by norm_num)) (imul_px (-912021/156250000) (912021/156250000) pt103.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (906193643/1000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (9115688143/10000000000) := sin_encl2 _ (2049/1024) (iadd (906193643/1000000000) (9115688143/10000000000) (imul_nn (9088718573/10000000000) (4544453/5000000) pt103.2 hd7.1 (by norm_num)) (imul_nx (-26782143/10000000000) (26782143/10000000000) pt103.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-2114357791/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-2055945447/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (906193643/1000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (9115688143/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-1404558481/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-5294579/39062500) := imul_px (-1404558481/10000000000) (-5294579/39062500) hp7 hc7 (by norm_num)
  have hi7 : (2987107327/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (1513877777/5000000000) := imul_nn (2987107327/10000000000) (1513877777/5000000000) hp7 hs7 (by norm_num)
  have hS7 : (999325009/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (612794367/5000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (3124716777/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (3394445567/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5124791/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (5166593/16777216) := rpow_mid 8 (by norm_num) rp72 rp73 h1 h2
  have hx8r : (118738191471406926001/4096000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (14849292049142071507/512000000000000000) := imul_nn (118738191471406926001/4096000000000000000) (14849292049142071507/512000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (4043097/1048576) (4057767/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (7911/2048) (7335/1048576) (by norm_num) hx8
  have hc8r : (-188908139/250000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-373188253/500000000) := cos_encl2 _ (7911/2048) (isub (-188908139/250000000) (-373188253/500000000) (imul_py (-234691787/312500000) (-1877488359/2500000000) pt104.1 hd8.1 (by norm_num)) (imul_nx (-5773547/1250000000) (5773547/1250000000) pt104.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-3327700463/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-102346399/156250000) := sin_encl2 _ (7911/2048) (iadd (-3327700463/5000000000) (-102346399/156250000) (imul_py (-3301433003/5000000000) (-825338057/1250000000) pt104.2 hd8.1 (by norm_num)) (imul_nx (-1313373/250000000) (1313373/250000000) pt104.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-188908139/250000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-373188253/500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-3327700463/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-102346399/156250000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-581748169/2500000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-2279891729/10000000000) := imul_px (-581748169/2500000000) (-2279891729/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (-1024775143/5000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-200082361/1000000000) := imul_px (-1024775143/5000000000) (-200082361/1000000000) hp8 hs8 (by norm_num)
  have hS8 : (-1327667667/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-210860599/2000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (1075166491/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (1393621957/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (2395925/8388608) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (604145/2097152) := rpow_mid 9 (by norm_num) rp74 rp75 h1 h2
  have hx9r : (31365930147605512921/1024000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (15690380706764309651/512000000000000000) := imul_nn (31365930147605512921/1024000000000000000) (15690380706764309651/512000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (2815/512) (5645/1024) hx9r (by norm_num)
  have hd9 := dtrig _ (11275/2048) (15/2048) (by norm_num) hx9
  have hc9r : (7072903689/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (3587943181/5000000000) := cos_encl2 _ (11275/2048) (isub (7072903689/10000000000) (3587943181/5000000000) (imul_nn (3562149739/5000000000) (7124490573/10000000000) pt105.1 hd9.1 (by norm_num)) (imul_nx (-51395789/10000000000) (51395789/10000000000) pt105.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-44183873/62500000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3482434403/5000000000) := sin_encl2 _ (11275/2048) (iadd (-44183873/62500000) (-3482434403/5000000000) (imul_py (-438577397/625000000) (-3508525067/5000000000) pt105.2 hd9.1 (by norm_num)) (imul_px (-3261333/625000000) (3261333/625000000) pt105.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (7072903689/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (3587943181/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-44183873/62500000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-3482434403/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (2020138117/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (3307553/16000000) := imul_nn (2020138117/10000000000) (3307553/16000000) hp9 hc9 (by norm_num)
  have hi9 : (-254568729/1250000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-198928157/1000000000) := imul_px (-254568729/1250000000) (-198928157/1000000000) hp9 hs9 (by norm_num)
  have hS9 : (13849409/200000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (101291763/1000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-961383341/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-595659613/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (4512395/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (2276585/8388608) := rpow_mid 10 (by norm_num) rp76 rp77 h1 h2
  have hx10r : (13147991139499957411/409600000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (8221380074538426129/256000000000000000) := imul_nn (13147991139499957411/409600000000000000) (8221380074538426129/256000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (716867/1048576) (733117/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (177/256) (8125/1048576) (by norm_num) hx10
  have hc10r : (956732903/1250000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (3876453979/5000000000) := cos_encl2 _ (177/256) (isub (956732903/1250000000) (3876453979/5000000000) (imul_nn (7703269959/10000000000) (7703501223/10000000000) pt106.1 hd10.1 (by norm_num)) (imul_px (-9881347/2000000000) (9881347/2000000000) pt106.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (3158164187/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (804487819/1250000000) := sin_encl2 _ (177/256) (iadd (3158164187/5000000000) (804487819/1250000000) (imul_nn (3188009877/5000000000) (1594052793/2500000000) pt106.2 hd10.1 (by norm_num)) (imul_px (-2984569/500000000) (2984569/500000000) pt106.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (956732903/1250000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (3876453979/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (3158164187/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (804487819/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (514645191/2500000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (420812463/2000000000) := imul_nn (514645191/2500000000) (420812463/2000000000) hp10 hc10 (by norm_num)
  have hi10 : (1698837791/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (109165007/625000000) := imul_nn (1698837791/10000000000) (109165007/625000000) hp10 hs10 (by norm_num)
  have hS10 : (1375525607/5000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (623395989/2000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (14749089/200000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (1150980499/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (8347/32768) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (134809/524288) := rpow_mid 11 (by norm_num) rp78 rp79 h1 h2
  have hx11r : (68461108986003139417/2048000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (17123370143059537083/512000000000000000) := imul_nn (68461108986003139417/2048000000000000000) (17123370143059537083/512000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (2109605/1048576) (2126683/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (4137/2048) (8539/1048576) (by norm_num) hx11
  have hc11r : (-35328113/80000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-170766427/400000000) := cos_encl2 _ (4137/2048) (isub (-35328113/80000000) (-170766427/400000000) (imul_py (-4342659397/10000000000) (-4342515403/10000000000) pt107.1 hd11.1 (by norm_num)) (imul_px (-9169341/1250000000) (9169341/1250000000) pt107.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (8972184297/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (4521605611/5000000000) := sin_encl2 _ (4137/2048) (iadd (8972184297/10000000000) (4521605611/5000000000) (imul_nn (9007548419/10000000000) (90078471/100000000) pt107.2 hd11.1 (by norm_num)) (imul_nx (-17682061/5000000000) (17682061/5000000000) pt107.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-35328113/80000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-170766427/400000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (8972184297/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (4521605611/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-1135479829/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-1087484257/10000000000) := imul_px (-1135479829/10000000000) (-1087484257/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (2285486521/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (1162630331/5000000000) := imul_nn (2285486521/10000000000) (1162630331/5000000000) hp11 hs11 (by norm_num)
  have hS11 : (323114277/2000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (253686961/1250000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (3022940971/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (3476241161/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (4066765/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (4106437/16777216) := rpow_mid 12 (by norm_num) rp80 rp81 h1 h2
  have hx12r : (141890654609491084363/4096000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (17744718386142484913/512000000000000000) := imul_nn (141890654609491084363/4096000000000000000) (17744718386142484913/512000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (845431/262144) (849801/262144) hx12r (by norm_num)
  have hd12 := dtrig _ (3311/1024) (2185/262144) (by norm_num) hx12
  have hc12r : (-9965529453/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-388668/390625) := cos_encl2 _ (3311/1024) (isub (-9965529453/10000000000) (-388668/390625) (imul_py (-9957888081/10000000000) (-2489385543/2500000000) pt108.1 hd12.1 (by norm_num)) (imul_nx (-1910343/2500000000) (1910343/2500000000) pt108.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-9997689/100000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-833736797/10000000000) := sin_encl2 _ (3311/1024) (iadd (-9997689/100000000) (-833736797/10000000000) (imul_py (-229192193/2500000000) (-36669477/400000000) pt108.2 hd12.1 (by norm_num)) (imul_nx (-1296877/156250000) (1296877/156250000) pt108.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-9965529453/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-388668/390625) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-9997689/100000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-833736797/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-1219595041/5000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-1205918441/5000000000) := imul_px (-1219595041/5000000000) (-1205918441/5000000000) hp12 hc12 (by norm_num)
  have hi12 : (-48941231/2000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-202096201/10000000000) := imul_px (-48941231/2000000000) (-202096201/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (-823618697/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-191170597/5000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (43409919/156250000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (10231703/31250000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (3885293/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (1962211/8388608) := rpow_mid 13 (by norm_num) rp82 rp83 h1 h2
  have hx13r : (146461173260357663499/4096000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (1831630336163921263/51200000000000000) := imul_nn (146461173260357663499/4096000000000000000) (1831630336163921263/51200000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (2275991/524288) (2284905/524288) hx13r (by norm_num)
  have hd13 := dtrig _ (2227/512) (4457/524288) (by norm_num) hx13
  have hc13r : (-1814110233/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1734568581/5000000000) := cos_encl2 _ (2227/512) (isub (-1814110233/5000000000) (-1734568581/5000000000) (imul_py (-354874293/1000000000) (-1774307349/5000000000) pt109.1 hd13.1 (by norm_num)) (imul_nx (-2483673/312500000) (2483673/312500000) pt109.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-4689654157/5000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9318634387/10000000000) := sin_encl2 _ (2227/512) (iadd (-4689654157/5000000000) (-9318634387/10000000000) (imul_py (-4674570131/5000000000) (-9348802439/10000000000) pt109.2 hd13.1 (by norm_num)) (imul_nx (-7542013/2500000000) (7542013/2500000000) pt109.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-1814110233/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-1734568581/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-4689654157/5000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-9318634387/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-424345381/5000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-803388019/10000000000) := imul_px (-424345381/5000000000) (-803388019/10000000000) hp13 hc13 (by norm_num)
  have hi13 : (-438789891/2000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-1079011707/5000000000) := imul_px (-438789891/2000000000) (-1079011707/5000000000) hp13 hs13 (by norm_num)
  have hS13 : (-1672309459/10000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-1185729213/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (584285361/10000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (558060773/5000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (465563/2097152) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (3763103/16777216) := rpow_mid 14 (by norm_num) rp84 rp85 h1 h2
  have hx14r : (1883660157228841079/51200000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (2355688548848617679/64000000000000000) := imul_nn (1883660157228841079/51200000000000000) (2355688548848617679/64000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (2817477/524288) (2826811/524288) hx14r (by norm_num)
  have hd14 := dtrig _ (689/128) (4667/524288) (by norm_num) hx14
  have hc14r : (6143183567/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (3141464087/5000000000) := cos_encl2 _ (689/128) (isub (6143183567/10000000000) (3141464087/5000000000) (imul_nn (6212932789/10000000000) (776647369/1250000000) pt110.1 hd14.1 (by norm_num)) (imul_nx (-34874611/5000000000) (34874611/5000000000) pt110.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-7890893169/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1944992077/2500000000) := sin_encl2 _ (689/128) (iadd (-7890893169/10000000000) (-1944992077/2500000000) (imul_py (-7835585959/10000000000) (-3917637759/5000000000) pt110.2 hd14.1 (by norm_num)) (imul_px (-5530721/1000000000) (5530721/1000000000) pt110.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (6143183567/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (3141464087/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-7890893169/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-1944992077/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (272754571/2000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (44039089/312500000) := imul_nn (272754571/2000000000) (44039089/312500000) hp14 hc14 (by norm_num)
  have hi14 : (-442478713/2500000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-345427073/2000000000) := imul_px (-442478713/2500000000) (-345427073/2000000000) hp14 hs14 (by norm_num)
  have hS14 : (-77134151/2500000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (44704327/2000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-1185629491/10000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (-611013819/10000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (27975/131072) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (3618885/16777216) := rpow_mid 15 (by norm_num) rp86 rp87 h1 h2
  have hx15r : (154632374533083675371/4096000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (75539790961239319/2000000000000000) := imul_nn (154632374533083675371/4096000000000000000) (75539790961239319/2000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 6 (55499/1048576) (74549/1048576) hx15r (by norm_num)
  have hd15 := dtrig _ (127/2048) (9525/1048576) (by norm_num) hx15
  have hc15r : (1994947547/2000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (4993204137/5000000000) := cos_encl2 _ (127/2048) (isub (1994947547/2000000000) (4993204137/5000000000) (imul_nn (4990183557/5000000000) (1996155779/2000000000) pt111.1 hd15.1 (by norm_num)) (imul_px (-5629379/10000000000) (5629379/10000000000) pt111.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (264515689/5000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (142076541/2000000000) := sin_encl2 _ (127/2048) (iadd (264515689/5000000000) (142076541/2000000000) (imul_nn (619694257/10000000000) (309859913/5000000000) pt111.2 hd15.1 (by norm_num)) (imul_px (-90662879/10000000000) (90662879/10000000000) pt111.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (1994947547/2000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (4993204137/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (264515689/5000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (142076541/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (266116417/1250000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (1077045891/5000000000) := imul_nn (266116417/1250000000) (1077045891/5000000000) hp15 hc15 (by norm_num)
  have hi15 : (11291239/1000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (153231223/10000000000) := imul_nn (11291239/1000000000) (153231223/10000000000) hp15 hs15 (by norm_num)
  have hS15 : (455098683/2500000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (2377613417/10000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-1072717101/10000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-114445649/2500000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (3451397/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (3488985/16777216) := rpow_mid 16 (by norm_num) rp88 rp89 h1 h2
  have hx16r : (79158794314280058521/2048000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (4949764016380166829/128000000000000000) := imul_nn (79158794314280058521/2048000000000000000) (4949764016380166829/128000000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (499457/524288) (509183/524288) hx16r (by norm_num)
  have hd16 := dtrig _ (985/1024) (4863/524288) (by norm_num) hx16
  have hc16r : (5643178213/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (2897797401/5000000000) := cos_encl2 _ (985/1024) (isub (5643178213/10000000000) (2897797401/5000000000) (imul_nn (5719263489/10000000000) (2859754763/5000000000) pt112.1 hd16.1 (by norm_num)) (imul_px (-19021319/2500000000) (19021319/2500000000) pt112.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (8149474391/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (8255929149/10000000000) := sin_encl2 _ (985/1024) (iadd (8149474391/10000000000) (8255929149/10000000000) (imul_nn (4101262669/5000000000) (4101439101/5000000000) pt112.2 hd16.1 (by norm_num)) (imul_px (-53050947/10000000000) (53050947/10000000000) pt112.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (5643178213/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (2897797401/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (8149474391/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (8255929149/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (1160910627/10000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (75328139/625000000) := imul_nn (1160910627/10000000000) (75328139/625000000) hp16 hc16 (by norm_num)
  have hi16 : (1676504103/10000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (343380129/2000000000) := imul_nn (1676504103/10000000000) (343380129/2000000000) hp16 hs16 (by norm_num)
  have hS16 : (2981305359/10000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (3582863641/10000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (301893501/5000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (1259118049/10000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (416763/2097152) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (1685607/8388608) := rpow_mid 17 (by norm_num) rp90 rp91 h1 h2
  have hx17r : (40444828789725078719/1024000000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (20231976489911829651/512000000000000000) := imul_nn (40444828789725078719/1024000000000000000) (20231976489911829651/512000000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (1885111/1048576) (1904713/1048576) hx17r (by norm_num)
  have hd17 := dtrig _ (3701/2048) (9801/1048576) (by norm_num) hx17
  have hc17r : (-97290351/400000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2250413567/10000000000) := cos_encl2 _ (3701/2048) (isub (-97290351/400000000) (-2250413567/10000000000) (imul_py (-2341387311/10000000000) (-2341285031/10000000000) pt113.1 hd17.1 (by norm_num)) (imul_px (-11358933/1250000000) (11358933/1250000000) pt113.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (1939944483/2000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (9743916821/10000000000) := sin_encl2 _ (3701/2048) (iadd (1939944483/2000000000) (9743916821/10000000000) (imul_nn (4860803637/5000000000) (4861015981/5000000000) pt113.2 hd17.1 (by norm_num)) (imul_nx (-21884859/10000000000) (21884859/10000000000) pt113.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (-97290351/400000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-2250413567/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (1939944483/2000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (9743916821/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (-48873811/1000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-447220377/10000000000) := imul_px (-48873811/1000000000) (-447220377/10000000000) hp17 hc17 (by norm_num)
  have hi17 : (240950907/1250000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (1957942773/10000000000) := imul_nn (240950907/1250000000) (1957942773/10000000000) hp17 hs17 (by norm_num)
  have hS17 : (2492567249/10000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (24497213/78125000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (1265697129/5000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (1608530411/5000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (3227171/16777216) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (3263819/16777216) := rpow_mid 18 (by norm_num) rp92 rp93 h1 h2
  have hx18r : (20630389718446898203/512000000000000000) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (1032007236157145273/25600000000000000) := imul_nn (20630389718446898203/512000000000000000) (1032007236157145273/25600000000000000) hT hL18 (by norm_num)
  have hx18 := ared 6 (2720351/1048576) (2740641/1048576) hx18r (by norm_num)
  have hd18 := dtrig _ (5333/2048) (10145/1048576) (by norm_num) hx18
  have hc18r : (-4319500769/5000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-426975721/500000000) := cos_encl2 _ (5333/2048) (isub (-4319500769/5000000000) (-426975721/500000000) (imul_py (-4294729493/5000000000) (-2147264243/2500000000) pt114.1 hd18.1 (by norm_num)) (imul_px (-6192819/1250000000) (6192819/1250000000) pt114.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18r : (1259330141/2500000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (2601883353/5000000000) := sin_encl2 _ (5333/2048) (iadd (1259330141/2500000000) (2601883353/5000000000) (imul_nn (5120423803/10000000000) (5120663467/10000000000) pt114.2 hd18.1 (by norm_num)) (imul_nx (-83103239/10000000000) (83103239/10000000000) pt114.1 hd18.2 (by norm_num)) (by norm_num))
  have hc18 : (-4319500769/5000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-426975721/500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc18r; exact hc18r
  have hs18 : (1259330141/2500000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (2601883353/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs18r; exact hs18r
  have hr18 : (-105038797/625000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-1642613011/10000000000) := imul_px (-105038797/625000000) (-1642613011/10000000000) hp18 hc18 (by norm_num)
  have hi18 : (968950679/10000000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (506167193/5000000000) := imul_nn (968950679/10000000000) (506167193/5000000000) hp18 hs18 (by norm_num)
  have hS18 : (811946497/10000000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (1493030253/10000000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (3500344937/10000000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (528674401/1250000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (3129179/16777216) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (3165383/16777216) := rpow_mid 19 (by norm_num) rp94 rp95 h1 h2
  have hx19r : (168130410149329158399/4096000000000000000) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (2628279843779243297/64000000000000000) := imul_nn (168130410149329158399/4096000000000000000) (2628279843779243297/64000000000000000) hT hL19 (by norm_num)
  have hx19 := ared 6 (1755343/524288) (1765681/524288) hx19r (by norm_num)
  have hd19 := dtrig _ (6877/2048) (5169/524288) (by norm_num) hx19
  have hc19r : (-2447026399/2500000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9745308933/10000000000) := cos_encl2 _ (6877/2048) (isub (-2447026399/2500000000) (-9745308933/10000000000) (imul_py (-4883472303/5000000000) (-9766469923/10000000000) pt115.1 hd19.1 (by norm_num)) (imul_nx (-2116099/1000000000) (2116099/1000000000) pt115.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19r : (-280329657/1250000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-409989333/2000000000) := sin_encl2 _ (6877/2048) (iadd (-280329657/1250000000) (-409989333/2000000000) (imul_py (-1073172059/5000000000) (-2146239803/10000000000) pt115.2 hd19.1 (by norm_num)) (imul_nx (-48146569/5000000000) (48146569/5000000000) pt115.1 hd19.2 (by norm_num)) (by norm_num))
  have hc19 : (-2447026399/2500000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-9745308933/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc19r; exact hc19r
  have hs19 : (-280329657/1250000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-409989333/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs19r; exact hs19r
  have hr19 : (-461684213/2500000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-908816339/5000000000) := imul_px (-461684213/2500000000) (-908816339/5000000000) hp19 hc19 (by norm_num)
  have hi19 : (-423121801/10000000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-382342937/10000000000) := imul_px (-423121801/10000000000) (-382342937/10000000000) hp19 hs19 (by norm_num)
  have hS19 : (-206958071/2000000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (-12984097/400000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (96163223/312500000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (3847052271/10000000000) := SI_step 18 hI18 hi19 (by norm_num)
  have hL20 := logb20
  have hp20 : (1519483/8388608) ≤ (((20:ℕ)):ℝ)^(-σ) ∧ (((20:ℕ)):ℝ)^(-σ) ≤ (1537371/8388608) := rpow_mid 20 (by norm_num) rp96 rp97 h1 h2
  have hx20r : (171059308552152650949/4096000000000000000) ≤ t * Real.log (((20:ℕ)):ℝ) ∧ t * Real.log (((20:ℕ)):ℝ) ≤ (21392524165455448067/512000000000000000) := imul_nn (171059308552152650949/4096000000000000000) (21392524165455448067/512000000000000000) hT hL20 (by norm_num)
  have hx20 := ared 6 (2130347/524288) (2140757/524288) hx20r (by norm_num)
  have hd20 := dtrig _ (4171/1024) (5205/524288) (by norm_num) hx20
  have hc20r : (-3022394659/5000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-47081073/80000000) := cos_encl2 _ (4171/1024) (isub (-3022394659/5000000000) (-47081073/80000000) (imul_py (-5965108703/10000000000) (-298240737/500000000) pt116.1 hd20.1 (by norm_num)) (imul_nx (-15936123/2000000000) (15936123/2000000000) pt116.2 hd20.2 (by norm_num)) (by norm_num))
  have hs20r : (-8085270079/10000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7966434341/10000000000) := sin_encl2 _ (4171/1024) (iadd (-8085270079/10000000000) (-7966434341/10000000000) (imul_py (-8026049973/10000000000) (-8025654447/10000000000) pt116.2 hd20.1 (by norm_num)) (imul_nx (-29610053/5000000000) (29610053/5000000000) pt116.1 hd20.2 (by norm_num)) (by norm_num))
  have hc20 : (-3022394659/5000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ≤ (-47081073/80000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc20r; exact hc20r
  have hs20 : (-8085270079/10000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ≤ (-7966434341/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs20r; exact hs20r
  have hr20 : (-553910959/5000000000) ≤ rr 20 σ t ∧ rr 20 σ t ≤ (-266503133/2500000000) := imul_px (-553910959/5000000000) (-266503133/2500000000) hp20 hc20 (by norm_num)
  have hi20 : (-46305581/312500000) ≤ ii 20 σ t ∧ ii 20 σ t ≤ (-288602389/2000000000) := imul_px (-46305581/312500000) (-288602389/2000000000) hp20 hs20 (by norm_num)
  have hS20 : (-2142612273/10000000000) ≤ SR 20 σ t ∧ SR 20 σ t ≤ (-1390614957/10000000000) := SR_step 19 hS19 hr20 (by norm_num)
  have hI20 : (24928821/156250000) ≤ SI 20 σ t ∧ SI 20 σ t ≤ (1202020163/5000000000) := SI_step 19 hI19 hi20 (by norm_num)
  have hL21 := logb21
  have hp21 : (2955571/16777216) ≤ (((21:ℕ)):ℝ)^(-σ) ∧ (((21:ℕ)):ℝ)^(-σ) ≤ (2990935/16777216) := rpow_mid 21 (by norm_num) rp118 rp119 h1 h2
  have hx21r : (173845275716391387581/4096000000000000000) ≤ t * Real.log (((21:ℕ)):ℝ) ∧ t * Real.log (((21:ℕ)):ℝ) ≤ (135880842048683557/3200000000000000) := imul_nn (173845275716391387581/4096000000000000000) (135880842048683557/3200000000000000) hT hL21 (by norm_num)
  have hx21 := ared 6 (4973581/1048576) (4995059/1048576) hx21r (by norm_num)
  have hd21 := dtrig _ (9735/2048) (10739/1048576) (by norm_num) hx21
  have hc21r : (307824373/10000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (256251839/5000000000) := cos_encl2 _ (9735/2048) (isub (307824373/10000000000) (256251839/5000000000) (imul_nn (410153269/10000000000) (205087391/5000000000) pt117.1 hd21.1 (by norm_num)) (imul_nx (-1598889/156250000) (1598889/156250000) pt117.2 hd21.2 (by norm_num)) (by norm_num))
  have hs21r : (-9995785101/10000000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-249671487/250000000) := sin_encl2 _ (9735/2048) (iadd (-9995785101/10000000000) (-249671487/250000000) (imul_py (-2497896073/2500000000) (-9991060289/10000000000) pt117.2 hd21.1 (by norm_num)) (imul_px (-4200809/10000000000) (4200809/10000000000) pt117.1 hd21.2 (by norm_num)) (by norm_num))
  have hc21 : (307824373/10000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ≤ (256251839/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc21r; exact hc21r
  have hs21 : (-9995785101/10000000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ≤ (-249671487/250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs21r; exact hs21r
  have hr21 : (27114057/5000000000) ≤ rr 21 σ t ∧ rr 21 σ t ≤ (45682943/5000000000) := imul_nn (27114057/5000000000) (45682943/5000000000) hp21 hc21 (by norm_num)
  have hi21 : (-1781984777/10000000000) ≤ ii 21 σ t ∧ ii 21 σ t ≤ (-351868537/2000000000) := imul_px (-1781984777/10000000000) (-351868537/2000000000) hp21 hs21 (by norm_num)
  have hS21 : (-2088384159/10000000000) ≤ SR 21 σ t ∧ SR 21 σ t ≤ (-1299249071/10000000000) := SR_step 20 hS20 hr21 (by norm_num)
  have hI21 : (-186540233/10000000000) ≤ SI 21 σ t ∧ SI 21 σ t ≤ (644697641/10000000000) := SI_step 20 hI20 hi21 (by norm_num)
  have e1 := imul_nx (111654217/2000000000) (905510319/10000000000) hM hS21 (by norm_num)
  have e2 := imul_px (-130086309/500000000) (8991769247/10000000000) hT hI21 (by norm_num)
  have e3 := icmul (569395197/5000000000) (959341803/5000000000) (((21:ℕ)):ℝ) (by positivity) hr21 (by norm_num)
  have hPR : (-904664701/10000000000) ≤ PRe 21 σ t ∧ PRe 21 σ t ≤ (2953990793/2500000000) := iadd (-904664701/10000000000) (2953990793/2500000000) (iadd (-408691019/2000000000) (4948639783/5000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-29127248593/10000000000) (-113202547/62500000) hT hS21 (by norm_num)
  have f2 := imul_nx (-69884217/2500000000) (2022067/250000000) hM hI21 (by norm_num)
  have f3 := icmul (-37421680317/10000000000) (-7389239277/2000000000) (((21:ℕ)):ℝ) (by positivity) hi21 (by norm_num)
  have hPI : (967258139/1250000000) ≤ PIm 21 σ t ∧ PIm 21 σ t ≤ (3917761933/2000000000) := isub (967258139/1250000000) (3917761933/2000000000) (isub (-29208131273/10000000000) (-4458217663/2500000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (145/256) ≤ σ ∧ σ ≤ (73/128) := ⟨h1, h2⟩
  have h2s : (17/128) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (9/64) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-19807839/5000000000) (-11650571/5000000000) hM hr21 (by norm_num)
  have u2 := imul_px (-994152601/400000000) (-24526422523/10000000000) hT hi21 (by norm_num)
  have hY := iadd (-24893430703/10000000000) (-4909944733/2000000000) u1 u2 (by norm_num)
  have v1 := imul_nn (755976449/10000000000) (637152141/5000000000) hT hr21 (by norm_num)
  have v2 := imul_nx (755967559/10000000000) (386328731/5000000000) hM hi21 (by norm_num)
  have hYI := isub (-16681013/10000000000) (518336723/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-618209839/2500000000) (-486755371/2000000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-3895470047/20000000) (-486464411169/2500000000) hm hsq (by norm_num)
  have hwi := imul_nn (18514957427/10000000000) (9806671143/5000000000) hT h2s (by norm_num)
  have g1 := imul_py (-4448913403/2500000000) (-5276009509/5000000000) hw hr21 (by norm_num)
  have g2 := imul_px (-1747533869/5000000000) (-3257415491/10000000000) hwi hi21 (by norm_num)
  have hZ := iadd (-425814427/200000000) (-13809434509/10000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (50201561/5000000000) (559997/31250000) hwi hr21 (by norm_num)
  have g4 := imul_nx (342343041321/10000000000) (347083416151/10000000000) hw hi21 (by norm_num)
  have hZI := isub (-346983013029/10000000000) (-342163842281/10000000000) g3 g4 (by norm_num)
  have hPR2 : (11285710141/10000000000) ≤ PRe2 21 σ t ∧ PRe2 21 σ t ≤ (24207879181/10000000000) := PRe2_encl 21 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (6101980031/10000000000) ≤ PIm2 21 σ t ∧ PIm2 21 σ t ≤ (4559839287/2500000000) := PIm2_encl 21 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (11285710141/10000000000)^2 ≤ PRe2 21 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (6101980031/10000000000)^2 ≤ PIm2 21 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 21 σ t (145/256) (73/128) (7141/512) (2990935/16777216) (11285710141/10000000000) (6101980031/10000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp21.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile4 (σ t : ℝ) (h1 : (73/128) ≤ σ) (h2 : σ ≤ (147/256)) (h3 : (28537/2048) ≤ t) (h4 : t ≤ (57101/4096)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (28537/2048) ≤ t ∧ t ≤ (57101/4096) := ⟨h3, h4⟩
  have hM : (-55/128) ≤ σ - 1 ∧ σ - 1 ≤ (-109/256) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2817103/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11298969/16777216) := rpow_mid 2 (by norm_num) rp120 rp121 h1 h2
  have hx2r : (9890170545806291259/1024000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (19789698578602091117/2048000000000000000) := imul_nn (9890170545806291259/1024000000000000000) (19789698578602091117/2048000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (1769539/524288) (1771965/524288) hx2r (by norm_num)
  have hd2 := dtrig _ (6917/2048) (1213/524288) (by norm_num) hx2
  have hc2r : (-9728569833/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4858865721/5000000000) := cos_encl2 _ (6917/2048) (isub (-9728569833/10000000000) (-4858865721/5000000000) (imul_py (-194463273/200000000) (-77785101/80000000) pt0.1 hd2.1 (by norm_num)) (imul_nx (-5406183/10000000000) (5406183/10000000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-294897363/1250000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-462836271/2000000000) := sin_encl2 _ (6917/2048) (iadd (-294897363/1250000000) (-462836271/2000000000) (imul_py (-2336683257/10000000000) (-1168338501/5000000000) pt0.2 hd2.1 (by norm_num)) (imul_nx (-22495647/10000000000) (22495647/10000000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-9728569833/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-4858865721/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-294897363/1250000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-462836271/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-6551909981/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-6526911353/10000000000) := imul_px (-6551909981/10000000000) (-6526911353/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (-317767731/2000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-1554319199/10000000000) := imul_px (-317767731/2000000000) (-1554319199/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (3448090019/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (3473088647/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-317767731/2000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-1554319199/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (8927869/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4483135/8388608) := rpow_mid 3 (by norm_num) rp122 rp123 h1 h2
  have hx3r : (15675549440847629293/1024000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (62731860295288511899/4096000000000000000) := imul_nn (15675549440847629293/1024000000000000000) (62731860295288511899/4096000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (1437483/524288) (1441493/524288) hx3r (by norm_num)
  have hd3 := dtrig _ (5623/2048) (2005/524288) (by norm_num) hx3
  have hc3r : (-9240913183/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2302836027/2500000000) := cos_encl2 _ (5623/2048) (isub (-9240913183/10000000000) (-2302836027/2500000000) (imul_py (-9226162379/10000000000) (-144157733/156250000) pt3.1 hd3.1 (by norm_num)) (imul_px (-3687701/2500000000) (3687701/2500000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (3821880483/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (1946237349/5000000000) := sin_encl2 _ (5623/2048) (iadd (3821880483/10000000000) (1946237349/5000000000) (imul_nn (3857163487/10000000000) (1928595847/5000000000) pt3.2 hd3.1 (by norm_num)) (imul_nx (-8820751/2500000000) (8820751/2500000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-9240913183/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-2302836027/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (3821880483/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (1946237349/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-1543323/3125000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-1225436829/2500000000) := imul_px (-1543323/3125000) (-1225436829/2500000000) hp3 hc3 (by norm_num)
  have hi3 : (2033784883/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (2080260463/10000000000) := imul_nn (2033784883/10000000000) (2080260463/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (-1490543581/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-1428658669/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (111236557/2500000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (32871329/625000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (7568427/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (951191/2097152) := rpow_mid 4 (by norm_num) rp124 rp125 h1 h2
  have hx4r : (19780341091625852223/1024000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (3957939715717882939/204800000000000000) := imul_nn (19780341091625852223/1024000000000000000) (3957939715717882939/204800000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (61215/131072) (62433/131072) hx4r (by norm_num)
  have hd4 := dtrig _ (483/1024) (609/131072) (by norm_num) hx4
  have hc4r : (4443427533/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (558073453/625000000) := cos_encl2 _ (483/1024) (isub (4443427533/5000000000) (558073453/625000000) (imul_nn (8907967079/10000000000) (1781612647/2000000000) pt6.1 hd4.1 (by norm_num)) (imul_px (-21112013/10000000000) (21112013/10000000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (2251196713/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (2292610783/5000000000) := sin_encl2 _ (483/1024) (iadd (2251196713/5000000000) (2292610783/5000000000) (imul_nn (1135945743/2500000000) (227191601/500000000) pt6.2 hd4.1 (by norm_num)) (imul_px (-20694773/5000000000) (20694773/5000000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (4443427533/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (558073453/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (2251196713/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (2292610783/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (4008979429/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (4049945419/10000000000) := imul_nn (4008979429/10000000000) (4049945419/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (2031090019/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (519921957/2500000000) := imul_nn (2031090019/10000000000) (519921957/2500000000) hp4 hs4 (by norm_num)
  have hS4 : (314804481/1250000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (10485147/40000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (2476036247/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (651407273/2500000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (6658219/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (6700215/16777216) := rpow_mid 5 (by norm_num) rp126 rp127 h1 h2
  have hx5r : (45928529707105286679/2048000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (9190051423795036399/409600000000000000) := imul_nn (45928529707105286679/2048000000000000000) (9190051423795036399/409600000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3750213/1048576) (3761851/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (917/256) (5819/1048576) (by norm_num) hx5
  have hc5r : (-9069306843/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2255462271/2500000000) := cos_encl2 _ (917/256) (isub (-9069306843/10000000000) (-2255462271/2500000000) (imul_py (-9045647607/10000000000) (-56534427/62500000) pt9.1 hd5.1 (by norm_num)) (imul_nx (-5914809/2500000000) (5914809/2500000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-2156780323/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-842619721/2000000000) := sin_encl2 _ (917/256) (iadd (-2156780323/5000000000) (-842619721/2000000000) (imul_py (-85267249/200000000) (-4263296801/10000000000) pt9.2 hd5.1 (by norm_num)) (imul_nx (-12549549/2500000000) (12549549/2500000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-9069306843/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-2255462271/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-2156780323/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-842619721/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-3621954069/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-3580418049/10000000000) := imul_px (-3621954069/10000000000) (-3580418049/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (-861340277/5000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-1672013591/10000000000) := imul_px (-861340277/5000000000) (-1672013591/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (-1103518221/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-959131299/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (753355693/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (933615501/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (5996401/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6038523/16777216) := rpow_mid 6 (by norm_num) rp128 rp129 h1 h2
  have hx6r : (51131439973334351977/2048000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (20462251490488397689/819200000000000000) := imul_nn (51131439973334351977/2048000000000000000) (20462251490488397689/819200000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (6414103/1048576) (6426857/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (3135/512) (6377/1048576) (by norm_num) hx6
  have hc6r : (39448689/40000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (988174957/1000000000) := cos_encl2 _ (3135/512) (isub (39448689/40000000) (988174957/1000000000) (imul_nn (2467967407/2500000000) (308501631/312500000) pt12.1 hd6.1 (by norm_num)) (imul_nx (-4848689/5000000000) (4848689/5000000000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-1654586379/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-383620379/2500000000) := sin_encl2 _ (3135/512) (iadd (-1654586379/10000000000) (-383620379/2500000000) (imul_py (-398637173/2500000000) (-1594519203/10000000000) pt12.2 hd6.1 (by norm_num)) (imul_px (-60037687/10000000000) (60037687/10000000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (39448689/40000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (988174957/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-1654586379/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-383620379/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (3524872037/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (1778339507/5000000000) := imul_nn (3524872037/10000000000) (1778339507/5000000000) hp6 hc6 (by norm_num)
  have hi6 : (-595525379/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-548444181/10000000000) := imul_px (-595525379/10000000000) (-548444181/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (302669227/1250000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (519509543/2000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (78915157/5000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (9629283/250000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (5488435/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (2765159/8388608) := rpow_mid 7 (by norm_num) rp130 rp131 h1 h2
  have hx7r : (55530437923564813523/2048000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (27778353855314576151/1024000000000000000) := imul_nn (55530437923564813523/2048000000000000000) (27778353855314576151/1024000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (259749/131072) (261467/131072) hx7r (by norm_num)
  have hd7 := dtrig _ (509/256) (859/131072) (by norm_num) hx7
  have hc7r : (-822906889/2000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1997316011/5000000000) := cos_encl2 _ (509/256) (isub (-822906889/2000000000) (-1997316011/5000000000) (imul_py (-4054626771/10000000000) (-253408731/625000000) pt15.1 hd7.1 (by norm_num)) (imul_px (-29953837/5000000000) (29953837/5000000000) pt15.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (9114347089/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (9167688607/10000000000) := sin_encl2 _ (509/256) (iadd (9114347089/10000000000) (9167688607/10000000000) (imul_nn (4570459847/5000000000) (4570558001/5000000000) pt15.2 hd7.1 (by norm_num)) (imul_nx (-5314521/2000000000) (5314521/2000000000) pt15.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-822906889/2000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-1997316011/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (9114347089/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (9167688607/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-339071213/2500000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-653394407/5000000000) := imul_px (-339071213/2500000000) (-653394407/5000000000) hp7 hc7 (by norm_num)
  have hi7 : (2981633041/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (1510984699/5000000000) := imul_nn (2981633041/10000000000) (1510984699/5000000000) hp7 hs7 (by norm_num)
  have hS7 : (266267241/2500000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (1290758901/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (627892671/2000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (1703570359/5000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (1270833/4194304) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (1281199/4194304) := rpow_mid 8 (by norm_num) rp132 rp133 h1 h2
  have hx8r : (59341023274890797837/2048000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (118738191471511192427/4096000000000000000) := imul_nn (59341023274890797837/2048000000000000000) (118738191471511192427/4096000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (2014399/524288) (2021697/524288) hx8r (by norm_num)
  have hd8 := dtrig _ (7883/2048) (3649/524288) (by norm_num) hx8
  have hc8r : (-764494253/1000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-472142843/625000000) := cos_encl2 _ (7883/2048) (isub (-764494253/1000000000) (-472142843/625000000) (imul_py (-7599706043/10000000000) (-303980879/400000000) pt18.1 hd8.1 (by norm_num)) (imul_nx (-45236487/10000000000) (45236487/10000000000) pt18.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-6552467763/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-161163093/250000000) := sin_encl2 _ (7883/2048) (iadd (-6552467763/10000000000) (-161163093/250000000) (imul_py (-6499574453/10000000000) (-649941703/1000000000) pt18.2 hd8.1 (by norm_num)) (imul_nx (-5289331/1000000000) (5289331/1000000000) pt18.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-764494253/1000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-472142843/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-6552467763/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-161163093/250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-2335236723/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-286109307/1250000000) := imul_px (-2335236723/10000000000) (-286109307/1250000000) hp8 hc8 (by norm_num)
  have hi8 : (-2001527583/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-1953233499/10000000000) := imul_px (-2001527583/10000000000) (-1953233499/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (-1270167759/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-199623111/2000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (284483943/2500000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (1453907219/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (2375449/8388608) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (4791855/16777216) := rpow_mid 9 (by norm_num) rp134 rp135 h1 h2
  have hx9r : (15675549440854249877/512000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (125463720590526375211/4096000000000000000) := imul_nn (15675549440854249877/512000000000000000) (125463720590526375211/4096000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (5749751/1048576) (5765129/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (11245/2048) (7689/1048576) (by norm_num) hx9
  have hc9r : (696853381/1000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (7073154051/10000000000) := cos_encl2 _ (11245/2048) (isub (696853381/1000000000) (7073154051/10000000000) (imul_nn (7020749551/10000000000) (702093831/1000000000) pt21.1 hd9.1 (by norm_num)) (imul_nx (-52215741/10000000000) (52215741/10000000000) pt21.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-717232757/1000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-282766793/400000000) := sin_encl2 _ (11245/2048) (iadd (-717232757/1000000000) (-282766793/400000000) (imul_py (-356042221/500000000) (-284826119/400000000) pt21.2 hd9.1 (by norm_num)) (imul_px (-1029663/200000000) (1029663/200000000) pt21.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (696853381/1000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (7073154051/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-717232757/1000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-282766793/400000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (1927069/9765625) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (2020211733/10000000000) := imul_nn (1927069/9765625) (2020211733/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (-1024268679/5000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-2001816319/10000000000) := imul_px (-1024268679/5000000000) (-2001816319/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (703150897/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (511048089/5000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-455300793/5000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-5479091/100000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (4471991/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (282025/1048576) := rpow_mid 10 (by norm_num) rp136 rp137 h1 h2
  have hx10r : (6570887079874438007/204800000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (65739955697551977369/2048000000000000000) := imul_nn (6570887079874438007/204800000000000000) (65739955697551977369/2048000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (700951/1048576) (717289/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (1385/2048) (8169/1048576) (by norm_num) hx10
  have hc10r : (1937533267/2500000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (7847890167/10000000000) := cos_encl2 _ (1385/2048) (isub (1937533267/2500000000) (7847890167/10000000000) (imul_nn (7798893279/10000000000) (1949782489/2500000000) pt24.1 hd10.1 (by norm_num)) (imul_px (-48760211/10000000000) (48760211/10000000000) pt24.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (6197929879/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (6319639081/10000000000) := sin_encl2 _ (1385/2048) (iadd (6197929879/10000000000) (6319639081/10000000000) (imul_nn (782336189/1250000000) (782359931/1250000000) pt24.2 hd10.1 (by norm_num)) (imul_px (-60759633/10000000000) (60759633/10000000000) pt24.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (1937533267/2500000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (7847890167/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (6197929879/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (6319639081/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (206580909/1000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (2110768533/10000000000) := imul_nn (206580909/1000000000) (2110768533/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (1652067103/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (849865061/5000000000) := imul_nn (1652067103/10000000000) (849865061/5000000000) hp10 hs10 (by norm_num)
  have hS10 : (2768959987/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (3132864711/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (741465517/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (575910511/5000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1058455/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4273669/16777216) := rpow_mid 11 (by norm_num) rp138 rp139 h1 h2
  have hx11r : (34214368699910187029/1024000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (136922217972110716563/4096000000000000000) := imul_nn (34214368699910187029/1024000000000000000) (136922217972110716563/4096000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (2093411/1048576) (2110109/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (4105/2048) (8349/1048576) (by norm_num) hx11
  have hc11r : (-4273641429/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-206450011/500000000) := cos_encl2 _ (4105/2048) (isub (-4273641429/10000000000) (-206450011/500000000) (imul_py (-2100693707/5000000000) (-840250847/2000000000) pt27.1 hd11.1 (by norm_num)) (imul_px (-14450803/2000000000) (14450803/2000000000) pt27.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (9040858771/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1138506403/1250000000) := sin_encl2 _ (4105/2048) (iadd (9040858771/10000000000) (1138506403/1250000000) (imul_nn (9074311171/10000000000) (1134324853/1250000000) pt27.2 hd11.1 (by norm_num)) (imul_nx (-83631/25000000) (83631/25000000) pt27.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-4273641429/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-206450011/500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (9040858771/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (1138506403/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-217725383/2000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-520987621/5000000000) := imul_px (-217725383/2000000000) (-520987621/5000000000) hp11 hc11 (by norm_num)
  have hi11 : (2281508963/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (2320098649/10000000000) := imul_nn (2281508963/10000000000) (2320098649/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (105020817/625000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (2090889469/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (37787181/125000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (3471919671/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (4027481/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (2033385/8388608) := rpow_mid 12 (by norm_num) rp140 rp141 h1 h2
  have hx12r : (70911781064973416831/2048000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (141890654609595579193/4096000000000000000) := imul_nn (70911781064973416831/2048000000000000000) (141890654609595579193/4096000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (3364841/1048576) (3382295/1048576) hx12r (by norm_num)
  have hd12 := dtrig _ (6589/2048) (8727/1048576) (by norm_num) hx12
  have hc12r : (-9977660559/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9964727893/10000000000) := cos_encl2 _ (6589/2048) (isub (-9977660559/10000000000) (-9964727893/10000000000) (imul_py (-99713669/100000000) (-623188847/625000000) pt30.1 hd12.1 (by norm_num)) (imul_nx (-6293659/10000000000) (6293659/10000000000) pt30.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-167838261/2000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-673187407/10000000000) := sin_encl2 _ (6589/2048) (iadd (-167838261/2000000000) (-673187407/10000000000) (imul_py (-189050613/2500000000) (-37808813/500000000) pt30.2 hd12.1 (by norm_num)) (imul_nx (-82988853/10000000000) (82988853/10000000000) pt30.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-9977660559/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-9964727893/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-167838261/2000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-673187407/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-37790137/156250000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-1196049221/5000000000) := imul_px (-37790137/156250000) (-1196049221/5000000000) hp12 hc12 (by norm_num)
  have hi12 : (-101709307/5000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-80801531/5000000000) := imul_px (-101709307/5000000000) (-80801531/5000000000) hp12 hs12 (by norm_num)
  have hS12 : (-46139731/625000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-301208973/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (1409777933/5000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (3310316609/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (3846559/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (1942649/8388608) := rpow_mid 13 (by norm_num) rp142 rp143 h1 h2
  have hx13r : (73195959813853113663/2048000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (14646117326046221543/409600000000000000) := imul_nn (73195959813853113663/2048000000000000000) (14646117326046221543/409600000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (4533871/1048576) (4552081/1048576) hx13r (by norm_num)
  have hd13 := dtrig _ (8873/2048) (9105/1048576) (by norm_num) hx13
  have hc13r : (-1894317169/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3627210439/10000000000) := cos_encl2 _ (8873/2048) (isub (-1894317169/5000000000) (-3627210439/10000000000) (imul_py (-3707992283/10000000000) (-1853926247/5000000000) pt33.1 hd13.1 (by norm_num)) (imul_nx (-16128411/2000000000) (16128411/2000000000) pt33.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-9319327773/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1156822893/1250000000) := sin_encl2 _ (8873/2048) (iadd (-9319327773/10000000000) (-1156822893/1250000000) (imul_py (-9287130517/10000000000) (-23216951/25000000) pt33.2 hd13.1 (by norm_num)) (imul_nx (-4024657/1250000000) (4024657/1250000000) pt33.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-1894317169/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-3627210439/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-9319327773/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-1156822893/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-877378787/10000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-831620631/10000000000) := imul_px (-877378787/10000000000) (-831620631/10000000000) hp13 hc13 (by norm_num)
  have hi13 : (-2158186767/10000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-2121824031/10000000000) := imul_px (-2158186767/10000000000) (-2121824031/10000000000) hp13 hs13 (by norm_num)
  have hS13 : (-1615614483/10000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-283207401/2500000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (661369099/10000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (594246289/5000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (1843153/8388608) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (3724509/16777216) := rpow_mid 14 (by norm_num) rp144 rp145 h1 h2
  have hx14r : (941384737690048123/25600000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (18836601572301486919/512000000000000000) := imul_nn (941384737690048123/25600000000000000) (18836601572301486919/512000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (702141/131072) (704451/131072) hx14r (by norm_num)
  have hd14 := dtrig _ (10989/2048) (1155/131072) (by norm_num) hx14
  have hc14r : (46938757/78125000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (768542697/1250000000) := cos_encl2 _ (10989/2048) (isub (46938757/78125000) (768542697/1250000000) (imul_nn (3039066619/5000000000) (3039184617/5000000000) pt36.1 hd14.1 (by norm_num)) (imul_nx (-34986171/5000000000) (34986171/5000000000) pt36.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-1998545281/2500000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3943374123/5000000000) := sin_encl2 _ (10989/2048) (iadd (-1998545281/2500000000) (-3943374123/5000000000) (imul_py (-3970309417/5000000000) (-992538817/1250000000) pt36.2 hd14.1 (by norm_num)) (imul_px (-5356229/1000000000) (5356229/1000000000) pt36.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (46938757/78125000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (768542697/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-1998545281/2500000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-3943374123/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (1320118877/10000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (682459877/5000000000) := imul_nn (1320118877/10000000000) (682459877/5000000000) hp14 hc14 (by norm_num)
  have hi14 : (-1774692509/10000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-1732883893/10000000000) := imul_px (-1774692509/10000000000) (-1732883893/10000000000) hp14 hs14 (by norm_num)
  have hS14 : (-147747803/5000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (4641803/200000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-111332341/1000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (-108878263/2000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (3543121/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (3580805/16777216) := rpow_mid 15 (by norm_num) rp146 rp147 h1 h2
  have hx15r : (77279628588826970527/2048000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (604032713020266959/16000000000000000) := imul_nn (77279628588826970527/2048000000000000000) (604032713020266959/16000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 6 (36647/1048576) (55513/1048576) hx15r (by norm_num)
  have hd15 := dtrig _ (45/1024) (9433/1048576) (by norm_num) hx15
  have hc15r : (9985989297/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1998859531/2000000000) := cos_encl2 _ (45/1024) (isub (9985989297/10000000000) (1998859531/2000000000) (imul_nn (199798827/200000000) (4995172801/5000000000) pt39.1 hd15.1 (by norm_num)) (imul_px (-3952053/10000000000) (3952053/10000000000) pt39.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (349420669/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (529184943/10000000000) := sin_encl2 _ (45/1024) (iadd (349420669/10000000000) (529184943/10000000000) (imul_nn (439293917/10000000000) (87862339/2000000000) pt39.2 hd15.1 (by norm_num)) (imul_px (-2808539/312500000) (2808539/312500000) pt39.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (9985989297/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (1998859531/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (349420669/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (529184943/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (421781163/2000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (1066554517/5000000000) := imul_nn (421781163/2000000000) (1066554517/5000000000) hp15 hc15 (by norm_num)
  have hi15 : (73792917/10000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (28236331/2500000000) := imul_nn (73792917/10000000000) (28236331/2500000000) hp15 hs15 (by norm_num)
  have hS15 : (1813410209/10000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (147824949/625000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-1039530493/10000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-431445991/10000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (1707109/8388608) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (1725701/8388608) := rpow_mid 16 (by norm_num) rp148 rp149 h1 h2
  have hx16r : (39560682183264917077/1024000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (39579397157166210069/1024000000000000000) := imul_nn (39560682183264917077/1024000000000000000) (39579397157166210069/1024000000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (61215/65536) (62433/65536) hx16r (by norm_num)
  have hd16 := dtrig _ (483/512) (609/65536) (by norm_num) hx16
  have hc16r : (5795237783/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (2972972487/5000000000) := cos_encl2 _ (483/512) (isub (5795237783/10000000000) (2972972487/5000000000) (imul_nn (9172601/15625000) (5870718117/10000000000) pt42.1 hd16.1 (by norm_num)) (imul_px (-75226857/10000000000) (75226857/10000000000) pt42.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (2010111203/2500000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (4074951421/5000000000) := sin_encl2 _ (483/512) (iadd (2010111203/2500000000) (4074951421/5000000000) (imul_nn (8094999063/10000000000) (8095348591/10000000000) pt42.2 hd16.1 (by norm_num)) (imul_px (-54554251/10000000000) (54554251/10000000000) pt42.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (5795237783/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (2972972487/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (2010111203/2500000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (4074951421/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (1179349729/10000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (305799341/2500000000) := imul_nn (1179349729/10000000000) (305799341/2500000000) hp16 hc16 (by norm_num)
  have hi16 : (1636256659/10000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (1676594673/10000000000) := imul_nn (1636256659/10000000000) (1676594673/10000000000) hp16 hs16 (by norm_num)
  have hS16 : (1496379969/5000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (897099137/2500000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (298363083/5000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (622574341/5000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (25761/131072) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (3334109/16777216) := rpow_mid 17 (by norm_num) rp150 rp151 h1 h2
  have hx17r : (20212852299826352803/512000000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (161779315159005095211/4096000000000000000) := imul_nn (20212852299826352803/512000000000000000) (161779315159005095211/4096000000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (1865533/1048576) (1885379/1048576) hx17r (by norm_num)
  have hd17 := dtrig _ (3663/2048) (9923/1048576) (by norm_num) hx17
  have hc17r : (-70406351/312500000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2068110753/10000000000) := cos_encl2 _ (3663/2048) (isub (-70406351/312500000) (-2068110753/10000000000) (imul_py (-1080302683/5000000000) (-2160508619/10000000000) pt45.1 hd17.1 (by norm_num)) (imul_px (-46198933/5000000000) (46198933/5000000000) pt45.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (9742916019/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (9784246173/10000000000) := sin_encl2 _ (3663/2048) (iadd (9742916019/10000000000) (9784246173/10000000000) (imul_nn (4881681249/5000000000) (4881899847/5000000000) pt45.2 hd17.1 (by norm_num)) (imul_nx (-20446479/10000000000) (20446479/10000000000) pt45.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (-70406351/312500000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-2068110753/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (9742916019/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (9784246173/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (-447735689/10000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-406468209/10000000000) := imul_px (-447735689/10000000000) (-406468209/10000000000) hp17 hc17 (by norm_num)
  have hi17 : (76595233/400000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (1944407417/10000000000) := imul_nn (76595233/400000000) (1944407417/10000000000) hp17 hs17 (by norm_num)
  have hS17 : (2545024249/10000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (3181928339/10000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (2511606991/10000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (3189556099/10000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (3190939/16777216) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (403397/2097152) := rpow_mid 18 (by norm_num) rp152 rp153 h1 h2
  have hx18r : (10310317356882000911/256000000000000000) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (8252155887384001153/204800000000000000) := imul_nn (10310317356882000911/256000000000000000) (8252155887384001153/204800000000000000) hT hL18 (by norm_num)
  have hx18 := ared 6 (2700393/1048576) (2720663/1048576) hx18r (by norm_num)
  have hd18 := dtrig _ (2647/1024) (10135/1048576) (by norm_num) hx18
  have hc18r : (-1708292099/2000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4219466329/5000000000) := cos_encl2 _ (2647/1024) (isub (-1708292099/2000000000) (-4219466329/5000000000) (imul_py (-4245197437/5000000000) (-8489998279/10000000000) pt48.1 hd18.1 (by norm_num)) (imul_px (-51065621/10000000000) (51065621/10000000000) pt48.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18r : (1040196667/2000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1341339441/2500000000) := sin_encl2 _ (2647/1024) (iadd (1040196667/2000000000) (1341339441/2500000000) (imul_nn (1056609431/2000000000) (660411743/1250000000) pt48.2 hd18.1 (by norm_num)) (imul_nx (-4103191/500000000) (4103191/500000000) pt48.1 hd18.2 (by norm_num)) (by norm_num))
  have hc18 : (-1708292099/2000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-4219466329/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc18r; exact hc18r
  have hs18 : (1040196667/2000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (1341339441/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs18r; exact hs18r
  have hr18 : (-1642989893/10000000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-1605040987/10000000000) := imul_px (-1642989893/10000000000) (-1605040987/10000000000) hp18 hc18 (by norm_num)
  have hi18 : (98919991/1000000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (1032051671/10000000000) := imul_nn (98919991/1000000000) (1032051671/10000000000) hp18 hs18 (by norm_num)
  have hS18 : (225508589/2500000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (197110919/1250000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (3500806901/10000000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (422160777/1000000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (1546697/8388608) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (97787/524288) := rpow_mid 19 (by norm_num) rp154 rp155 h1 h2
  have hx19r : (84025455148445844963/2048000000000000000) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (21016301268679256617/512000000000000000) := imul_nn (84025455148445844963/2048000000000000000) (21016301268679256617/512000000000000000) hT hL19 (by norm_num)
  have hx19 := ared 6 (872661/262144) (877867/262144) hx19r (by norm_num)
  have hd19 := dtrig _ (3419/1024) (2603/262144) (by norm_num) hx19
  have hc19r : (-9825505913/10000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9786098731/10000000000) := cos_encl2 _ (3419/1024) (isub (-9825505913/10000000000) (-9786098731/10000000000) (imul_py (-9806044037/10000000000) (-9805560607/10000000000) pt51.1 hd19.1 (by norm_num)) (imul_nx (-4865469/2500000000) (4865469/2500000000) pt51.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19r : (-411469047/2000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1862507301/10000000000) := sin_encl2 _ (3419/1024) (iadd (-411469047/2000000000) (-1862507301/10000000000) (imul_py (-1959974581/10000000000) (-391975591/2000000000) pt51.2 hd19.1 (by norm_num)) (imul_nx (-48685327/5000000000) (48685327/5000000000) pt51.1 hd19.2 (by norm_num)) (by norm_num))
  have hc19 : (-9825505913/10000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-9786098731/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc19r; exact hc19r
  have hs19 : (-411469047/2000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-1862507301/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs19r; exact hs19r
  have hr19 : (-366518687/2000000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-7217469/40000000) := imul_px (-366518687/2000000000) (-7217469/40000000) hp19 hc19 (by norm_num)
  have hi19 : (-76744697/2000000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-343410307/10000000000) := imul_px (-76744697/2000000000) (-343410307/10000000000) hp19 hs19 (by norm_num)
  have hS19 : (-930559079/10000000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (-113739949/5000000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (389635427/1250000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (3878197463/10000000000) := SI_step 18 hI18 hi19 (by norm_num)
  have hL20 := logb20
  have hp20 : (3003611/16777216) ≤ (((20:ℕ)):ℝ)^(-σ) ∧ (((20:ℕ)):ℝ)^(-σ) ≤ (3038971/16777216) := rpow_mid 20 (by norm_num) rp156 rp157 h1 h2
  have hx20r : (85489211890383359313/2048000000000000000) ≤ t * Real.log (((20:ℕ)):ℝ) ∧ t * Real.log (((20:ℕ)):ℝ) ≤ (171059308552257602587/4096000000000000000) := imul_nn (85489211890383359313/2048000000000000000) (171059308552257602587/4096000000000000000) hT hL20 (by norm_num)
  have hx20 := ared 6 (530011/131072) (532645/131072) hx20r (by norm_num)
  have hd20 := dtrig _ (4151/1024) (1317/131072) (by norm_num) hx20
  have hc20r : (-6200178907/10000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-604095173/1000000000) := cos_encl2 _ (4151/1024) (isub (-6200178907/10000000000) (-604095173/1000000000) (imul_py (-6120719807/10000000000) (-612041083/1000000000) pt54.1 hd20.1 (by norm_num)) (imul_nx (-794591/100000000) (794591/100000000) pt54.2 hd20.2 (by norm_num)) (by norm_num))
  have hs20r : (-796952101/1000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7846120893/10000000000) := sin_encl2 _ (4151/1024) (iadd (-796952101/1000000000) (-7846120893/10000000000) (imul_py (-988502569/1250000000) (-7907621351/10000000000) pt54.2 hd20.1 (by norm_num)) (imul_nx (-30750229/5000000000) (30750229/5000000000) pt54.1 hd20.2 (by norm_num)) (by norm_num))
  have hc20 : (-6200178907/10000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ≤ (-604095173/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc20r; exact hc20r
  have hs20 : (-796952101/1000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ≤ (-7846120893/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs20r; exact hs20r
  have hr20 : (-561540243/5000000000) ≤ rr 20 σ t ∧ rr 20 σ t ≤ (-540753277/5000000000) := imul_px (-561540243/5000000000) (-540753277/5000000000) hp20 hc20 (by norm_num)
  have hi20 : (-144357343/1000000000) ≤ ii 20 σ t ∧ ii 20 σ t ≤ (-280936897/2000000000) := imul_px (-144357343/1000000000) (-280936897/2000000000) hp20 hs20 (by norm_num)
  have hS20 : (-410727913/2000000000) ≤ SR 20 σ t ∧ SR 20 σ t ≤ (-327246613/2500000000) := SR_step 19 hS19 hr20 (by norm_num)
  have hI20 : (836754993/5000000000) ≤ SI 20 σ t ∧ SI 20 σ t ≤ (1236756489/5000000000) := SI_step 19 hI19 hi20 (by norm_num)
  have e1 := imul_nx (557341887/10000000000) (882423251/10000000000) hM hS20 (by norm_num)
  have e2 := imul_nn (932753017/400000000) (8620609409/2500000000) hT hI20 (by norm_num)
  have e3 := icmul (-561540243/250000000) (-540753277/250000000) (((20:ℕ)):ℝ) (by positivity) hr20 (by norm_num)
  have hPR : (176819699/1250000000) ≤ PRe 20 σ t ∧ PRe 20 σ t ≤ (13734729807/10000000000) := iadd (176819699/1250000000) (13734729807/10000000000) (iadd (1492260457/625000000) (35364860887/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-28629119337/10000000000) (-18239524599/10000000000) hT hS20 (by norm_num)
  have f2 := imul_py (-132854701/1250000000) (-712549173/10000000000) hM hI20 (by norm_num)
  have f3 := icmul (-144357343/50000000) (-280936897/100000000) (((20:ℕ)):ℝ) (by positivity) hi20 (by norm_num)
  have hPI : (11069971/625000000) ≤ PIm 20 σ t ∧ PIm 20 σ t ≤ (11694781609/10000000000) := isub (11069971/625000000) (11694781609/10000000000) (isub (-6979142541/2500000000) (-17176686991/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (73/128) ≤ σ ∧ σ ≤ (147/256) := ⟨h1, h2⟩
  have h2s : (9/64) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (19/128) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (115121303/2500000000) (482573647/10000000000) hM hr20 (by norm_num)
  have u2 := imul_px (-4024877267/2000000000) (-9786494421/5000000000) hT hi20 (by norm_num)
  have hY := iadd (-19663901123/10000000000) (-3818083039/2000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-15656498739/10000000000) (-188372513/125000000) hT hr20 (by norm_num)
  have v2 := imul_nx (119617663/2000000000) (620285459/10000000000) hM hi20 (by norm_num)
  have hYI := isub (-8138392099/5000000000) (-3133577871/2000000000) v1 v2 (by norm_num)
  have hm := imul_py (-154209137/625000000) (-2428283691/10000000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-972945607007/5000000000) (-1944014704227/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (2449350357/1250000000) (10346593857/5000000000) hT h2s (by norm_num)
  have g1 := imul_nx (210246464369/10000000000) (109269622517/5000000000) hw hr20 (by norm_num)
  have g2 := imul_px (-2987213597/10000000000) (-550490311/2000000000) hwi hi20 (by norm_num)
  have hZ := iadd (51814812693/2500000000) (215786793479/10000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-581002883/2500000000) (-2119190771/10000000000) hwi hr20 (by norm_num)
  have g4 := imul_nx (273072729363/10000000000) (280903685423/10000000000) hw hi20 (by norm_num)
  have hZI := isub (-56645539391/2000000000) (-137595960067/5000000000) g3 g4 (by norm_num)
  have hPR2 : (59116727/50000000) ≤ PRe2 20 σ t ∧ PRe2 20 σ t ≤ (24465792009/10000000000) := PRe2_encl 20 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (6830948809/10000000000) ≤ PIm2 20 σ t ∧ PIm2 20 σ t ≤ (4671635177/2500000000) := PIm2_encl 20 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (59116727/50000000)^2 ≤ PRe2 20 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (6830948809/10000000000)^2 ≤ PIm2 20 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 20 σ t (73/128) (147/256) (57101/4096) (3038971/16777216) (59116727/50000000) (6830948809/10000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp20.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile5 (σ t : ℝ) (h1 : (147/256) ≤ σ) (h2 : σ ≤ (37/64)) (h3 : (28537/2048) ≤ t) (h4 : t ≤ (57101/4096)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (28537/2048) ≤ t ∧ t ≤ (57101/4096) := ⟨h3, h4⟩
  have hM : (-109/256) ≤ σ - 1 ∧ σ - 1 ≤ (-27/64) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11237943/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11268417/16777216) := rpow_mid 2 (by norm_num) rp158 rp159 h1 h2
  have hx2r : (9890170545806291259/1024000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (19789698578602091117/2048000000000000000) := imul_nn (9890170545806291259/1024000000000000000) (19789698578602091117/2048000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (1769539/524288) (1771965/524288) hx2r (by norm_num)
  have hd2 := dtrig _ (6917/2048) (1213/524288) (by norm_num) hx2
  have hc2r : (-9728569833/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4858865721/5000000000) := cos_encl2 _ (6917/2048) (isub (-9728569833/10000000000) (-4858865721/5000000000) (imul_py (-194463273/200000000) (-77785101/80000000) pt0.1 hd2.1 (by norm_num)) (imul_nx (-5406183/10000000000) (5406183/10000000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-294897363/1250000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-462836271/2000000000) := sin_encl2 _ (6917/2048) (iadd (-294897363/1250000000) (-462836271/2000000000) (imul_py (-2336683257/10000000000) (-1168338501/5000000000) pt0.2 hd2.1 (by norm_num)) (imul_nx (-22495647/10000000000) (22495647/10000000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-9728569833/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-4858865721/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-294897363/1250000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-462836271/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-102096779/156250000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-20341447/31250000) := imul_px (-102096779/156250000) (-20341447/31250000) hp2 hc2 (by norm_num)
  have hi2 : (-792271247/5000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-1550116429/10000000000) := imul_px (-792271247/5000000000) (-1550116429/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (54153221/156250000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (10908553/31250000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-792271247/5000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-1550116429/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (8889637/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4463937/8388608) := rpow_mid 3 (by norm_num) rp160 rp161 h1 h2
  have hx3r : (15675549440847629293/1024000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (62731860295288511899/4096000000000000000) := imul_nn (15675549440847629293/1024000000000000000) (62731860295288511899/4096000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (1437483/524288) (1441493/524288) hx3r (by norm_num)
  have hd3 := dtrig _ (5623/2048) (2005/524288) (by norm_num) hx3
  have hc3r : (-9240913183/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2302836027/2500000000) := cos_encl2 _ (5623/2048) (isub (-9240913183/10000000000) (-2302836027/2500000000) (imul_py (-9226162379/10000000000) (-144157733/156250000) pt3.1 hd3.1 (by norm_num)) (imul_px (-3687701/2500000000) (3687701/2500000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (3821880483/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (1946237349/5000000000) := sin_encl2 _ (5623/2048) (iadd (3821880483/10000000000) (1946237349/5000000000) (imul_nn (3857163487/10000000000) (1928595847/5000000000) pt3.2 hd3.1 (by norm_num)) (imul_nx (-8820751/2500000000) (8820751/2500000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-9240913183/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-2302836027/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (3821880483/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (1946237349/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-614685629/1250000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-4880756461/10000000000) := imul_px (-614685629/1250000000) (-4880756461/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (2025075563/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (2071352223/10000000000) := imul_nn (2025075563/10000000000) (2071352223/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (-181459861/1250000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-1390019501/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (440533069/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (260617897/5000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (7527553/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (473027/1048576) := rpow_mid 4 (by norm_num) rp162 rp163 h1 h2
  have hx4r : (19780341091625852223/1024000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (3957939715717882939/204800000000000000) := imul_nn (19780341091625852223/1024000000000000000) (3957939715717882939/204800000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (61215/131072) (62433/131072) hx4r (by norm_num)
  have hd4 := dtrig _ (483/1024) (609/131072) (by norm_num) hx4
  have hc4r : (4443427533/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (558073453/625000000) := cos_encl2 _ (483/1024) (isub (4443427533/5000000000) (558073453/625000000) (imul_nn (8907967079/10000000000) (1781612647/2000000000) pt6.1 hd4.1 (by norm_num)) (imul_px (-21112013/10000000000) (21112013/10000000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (2251196713/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (2292610783/5000000000) := sin_encl2 _ (483/1024) (iadd (2251196713/5000000000) (2292610783/5000000000) (imul_nn (1135945743/2500000000) (227191601/500000000) pt6.2 hd4.1 (by norm_num)) (imul_px (-20694773/5000000000) (20694773/5000000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (4443427533/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (558073453/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (2251196713/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (2292610783/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (3987328559/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (1007018323/2500000000) := imul_nn (3987328559/10000000000) (1007018323/2500000000) hp4 hc4 (by norm_num)
  have hi4 : (2020120927/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (206845627/1000000000) := imul_nn (2020120927/10000000000) (206845627/1000000000) hp4 hs4 (by norm_num)
  have hS4 : (2535649671/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (2638053791/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (615163499/2500000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (80927877/312500000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (6616491/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (416139/1048576) := rpow_mid 5 (by norm_num) rp164 rp165 h1 h2
  have hx5r : (45928529707105286679/2048000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (9190051423795036399/409600000000000000) := imul_nn (45928529707105286679/2048000000000000000) (9190051423795036399/409600000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3750213/1048576) (3761851/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (917/256) (5819/1048576) (by norm_num) hx5
  have hc5r : (-9069306843/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2255462271/2500000000) := cos_encl2 _ (917/256) (isub (-9069306843/10000000000) (-2255462271/2500000000) (imul_py (-9045647607/10000000000) (-56534427/62500000) pt9.1 hd5.1 (by norm_num)) (imul_nx (-5914809/2500000000) (5914809/2500000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-2156780323/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-842619721/2000000000) := sin_encl2 _ (917/256) (iadd (-2156780323/5000000000) (-842619721/2000000000) (imul_py (-85267249/200000000) (-4263296801/10000000000) pt9.2 hd5.1 (by norm_num)) (imul_nx (-12549549/2500000000) (12549549/2500000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-9069306843/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-2255462271/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-2156780323/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-842619721/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-899813719/2500000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-3557979063/10000000000) := imul_px (-899813719/2500000000) (-3557979063/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (-1711884321/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-332306969/2000000000) := imul_px (-1711884321/10000000000) (-332306969/2000000000) hp5 hs5 (by norm_num)
  have hS5 : (-212721041/2000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-114990659/1250000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (29950787/400000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (928157219/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (2977289/8388608) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (2998203/8388608) := rpow_mid 6 (by norm_num) rp166 rp167 h1 h2
  have hx6r : (51131439973334351977/2048000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (20462251490488397689/819200000000000000) := imul_nn (51131439973334351977/2048000000000000000) (20462251490488397689/819200000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (6414103/1048576) (6426857/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (3135/512) (6377/1048576) (by norm_num) hx6
  have hc6r : (39448689/40000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (988174957/1000000000) := cos_encl2 _ (3135/512) (isub (39448689/40000000) (988174957/1000000000) (imul_nn (2467967407/2500000000) (308501631/312500000) pt12.1 hd6.1 (by norm_num)) (imul_nx (-4848689/5000000000) (4848689/5000000000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-1654586379/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-383620379/2500000000) := sin_encl2 _ (3135/512) (iadd (-1654586379/10000000000) (-383620379/2500000000) (imul_py (-398637173/2500000000) (-1594519203/10000000000) pt12.2 hd6.1 (by norm_num)) (imul_px (-60037687/10000000000) (60037687/10000000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (39448689/40000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (988174957/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-1654586379/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-383620379/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (3500287169/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (1765936089/5000000000) := imul_nn (3500287169/10000000000) (1765936089/5000000000) hp6 hc6 (by norm_num)
  have hi6 : (-591371757/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-136154739/2500000000) := imul_px (-591371757/10000000000) (-136154739/2500000000) hp6 hs6 (by norm_num)
  have hS6 : (609170491/2500000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (1305973453/5000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (78698959/5000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (383538263/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (5446875/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (686055/2097152) := rpow_mid 7 (by norm_num) rp168 rp169 h1 h2
  have hx7r : (55530437923564813523/2048000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (27778353855314576151/1024000000000000000) := imul_nn (55530437923564813523/2048000000000000000) (27778353855314576151/1024000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (259749/131072) (261467/131072) hx7r (by norm_num)
  have hd7 := dtrig _ (509/256) (859/131072) (by norm_num) hx7
  have hc7r : (-822906889/2000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1997316011/5000000000) := cos_encl2 _ (509/256) (isub (-822906889/2000000000) (-1997316011/5000000000) (imul_py (-4054626771/10000000000) (-253408731/625000000) pt15.1 hd7.1 (by norm_num)) (imul_px (-29953837/5000000000) (29953837/5000000000) pt15.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (9114347089/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (9167688607/10000000000) := sin_encl2 _ (509/256) (iadd (9114347089/10000000000) (9167688607/10000000000) (imul_nn (4570459847/5000000000) (4570558001/5000000000) pt15.2 hd7.1 (by norm_num)) (imul_nx (-5314521/2000000000) (5314521/2000000000) pt15.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-822906889/2000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-1997316011/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (9114347089/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (9167688607/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-673007233/5000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-259378687/2000000000) := imul_px (-673007233/5000000000) (-259378687/2000000000) hp7 hc7 (by norm_num)
  have hi7 : (1479527631/5000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (749771429/2500000000) := imul_nn (1479527631/5000000000) (749771429/2500000000) hp7 hs7 (by norm_num)
  have hS7 : (545333749/5000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (1315053471/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (155822659/500000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (3382623979/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (157569/524288) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (5083337/16777216) := rpow_mid 8 (by norm_num) rp170 rp171 h1 h2
  have hx8r : (59341023274890797837/2048000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (118738191471511192427/4096000000000000000) := imul_nn (59341023274890797837/2048000000000000000) (118738191471511192427/4096000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (2014399/524288) (2021697/524288) hx8r (by norm_num)
  have hd8 := dtrig _ (7883/2048) (3649/524288) (by norm_num) hx8
  have hc8r : (-764494253/1000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-472142843/625000000) := cos_encl2 _ (7883/2048) (isub (-764494253/1000000000) (-472142843/625000000) (imul_py (-7599706043/10000000000) (-303980879/400000000) pt18.1 hd8.1 (by norm_num)) (imul_nx (-45236487/10000000000) (45236487/10000000000) pt18.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-6552467763/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-161163093/250000000) := sin_encl2 _ (7883/2048) (iadd (-6552467763/10000000000) (-161163093/250000000) (imul_py (-6499574453/10000000000) (-649941703/1000000000) pt18.2 hd8.1 (by norm_num)) (imul_nx (-5289331/1000000000) (5289331/1000000000) pt18.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-764494253/1000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-472142843/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-6552467763/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-161163093/250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-2316344931/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-567589383/2500000000) := imul_px (-2316344931/10000000000) (-567589383/2500000000) hp8 hc8 (by norm_num)
  have hi8 : (-1985335459/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-19374319/100000000) := imul_px (-1985335459/10000000000) (-19374319/100000000) hp8 hs8 (by norm_num)
  have hS8 : (-1225677433/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-955304061/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (1131117721/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (1445192079/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (588787/2097152) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (4750903/16777216) := rpow_mid 9 (by norm_num) rp172 rp173 h1 h2
  have hx9r : (15675549440854249877/512000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (125463720590526375211/4096000000000000000) := imul_nn (15675549440854249877/512000000000000000) (125463720590526375211/4096000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (5749751/1048576) (5765129/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (11245/2048) (7689/1048576) (by norm_num) hx9
  have hc9r : (696853381/1000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (7073154051/10000000000) := cos_encl2 _ (11245/2048) (isub (696853381/1000000000) (7073154051/10000000000) (imul_nn (7020749551/10000000000) (702093831/1000000000) pt21.1 hd9.1 (by norm_num)) (imul_nx (-52215741/10000000000) (52215741/10000000000) pt21.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-717232757/1000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-282766793/400000000) := sin_encl2 _ (11245/2048) (iadd (-717232757/1000000000) (-282766793/400000000) (imul_py (-356042221/500000000) (-284826119/400000000) pt21.2 hd9.1 (by norm_num)) (imul_px (-1029663/200000000) (1029663/200000000) pt21.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (696853381/1000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (7073154051/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-717232757/1000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-282766793/400000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (489113583/2500000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (2002946663/10000000000) := imul_nn (489113583/2500000000) (2002946663/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (-2031030213/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-1984708449/10000000000) := imul_px (-2031030213/10000000000) (-1984708449/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (730776899/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (523821301/5000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-224978123/2500000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-53951637/1000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (1107987/4194304) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (1117999/4194304) := rpow_mid 10 (by norm_num) rp174 rp175 h1 h2
  have hx10r : (6570887079874438007/204800000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (65739955697551977369/2048000000000000000) := imul_nn (6570887079874438007/204800000000000000) (65739955697551977369/2048000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (700951/1048576) (717289/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (1385/2048) (8169/1048576) (by norm_num) hx10
  have hc10r : (1937533267/2500000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (7847890167/10000000000) := cos_encl2 _ (1385/2048) (isub (1937533267/2500000000) (7847890167/10000000000) (imul_nn (7798893279/10000000000) (1949782489/2500000000) pt24.1 hd10.1 (by norm_num)) (imul_px (-48760211/10000000000) (48760211/10000000000) pt24.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (6197929879/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (6319639081/10000000000) := sin_encl2 _ (1385/2048) (iadd (6197929879/10000000000) (6319639081/10000000000) (imul_nn (782336189/1250000000) (782359931/1250000000) pt24.2 hd10.1 (by norm_num)) (imul_px (-60759633/10000000000) (60759633/10000000000) pt24.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (1937533267/2500000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (7847890167/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (6197929879/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (6319639081/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (2047311469/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (83674749/400000000) := imul_nn (2047311469/10000000000) (83674749/400000000) hp10 hc10 (by norm_num)
  have hi10 : (1637274201/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (6738043/40000000) := imul_nn (1637274201/10000000000) (6738043/40000000) hp10 hs10 (by norm_num)
  have hS10 : (173630523/625000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (3139511327/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (737361709/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (57249719/500000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1048587/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4233825/16777216) := rpow_mid 11 (by norm_num) rp176 rp177 h1 h2
  have hx11r : (34214368699910187029/1024000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (136922217972110716563/4096000000000000000) := imul_nn (34214368699910187029/1024000000000000000) (136922217972110716563/4096000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (2093411/1048576) (2110109/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (4105/2048) (8349/1048576) (by norm_num) hx11
  have hc11r : (-4273641429/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-206450011/500000000) := cos_encl2 _ (4105/2048) (isub (-4273641429/10000000000) (-206450011/500000000) (imul_py (-2100693707/5000000000) (-840250847/2000000000) pt27.1 hd11.1 (by norm_num)) (imul_px (-14450803/2000000000) (14450803/2000000000) pt27.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (9040858771/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1138506403/1250000000) := sin_encl2 _ (4105/2048) (iadd (9040858771/10000000000) (1138506403/1250000000) (imul_nn (9074311171/10000000000) (1134324853/1250000000) pt27.2 hd11.1 (by norm_num)) (imul_nx (-83631/25000000) (83631/25000000) pt27.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-4273641429/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-206450011/500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (9040858771/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (1138506403/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-539238749/5000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-1032260883/10000000000) := imul_px (-539238749/5000000000) (-1032260883/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (2260238403/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (574617013/2500000000) := imul_nn (2260238403/10000000000) (574617013/2500000000) hp11 hs11 (by norm_num)
  have hS11 : (169961087/1000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (526812611/2500000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (187350007/625000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (107608201/312500000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (3988577/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (2013743/8388608) := rpow_mid 12 (by norm_num) rp178 rp179 h1 h2
  have hx12r : (70911781064973416831/2048000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (141890654609595579193/4096000000000000000) := imul_nn (70911781064973416831/2048000000000000000) (141890654609595579193/4096000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (3364841/1048576) (3382295/1048576) hx12r (by norm_num)
  have hd12 := dtrig _ (6589/2048) (8727/1048576) (by norm_num) hx12
  have hc12r : (-9977660559/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9964727893/10000000000) := cos_encl2 _ (6589/2048) (isub (-9977660559/10000000000) (-9964727893/10000000000) (imul_py (-99713669/100000000) (-623188847/625000000) pt30.1 hd12.1 (by norm_num)) (imul_nx (-6293659/10000000000) (6293659/10000000000) pt30.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-167838261/2000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-673187407/10000000000) := sin_encl2 _ (6589/2048) (iadd (-167838261/2000000000) (-673187407/10000000000) (imul_py (-189050613/2500000000) (-37808813/500000000) pt30.2 hd12.1 (by norm_num)) (imul_nx (-82988853/10000000000) (82988853/10000000000) pt30.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-9977660559/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-9964727893/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-167838261/2000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-673187407/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-598801497/2500000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-1184495821/5000000000) := imul_px (-598801497/2500000000) (-1184495821/5000000000) hp12 hc12 (by norm_num)
  have hi12 : (-5036341/250000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-40010509/2500000000) := imul_px (-5036341/250000000) (-40010509/2500000000) hp12 hs12 (by norm_num)
  have hS12 : (-347797559/5000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-130870599/5000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (349518309/1250000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (820855099/2500000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (952053/4194304) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (961641/4194304) := rpow_mid 13 (by norm_num) rp180 rp181 h1 h2
  have hx13r : (73195959813853113663/2048000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (14646117326046221543/409600000000000000) := imul_nn (73195959813853113663/2048000000000000000) (14646117326046221543/409600000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (4533871/1048576) (4552081/1048576) hx13r (by norm_num)
  have hd13 := dtrig _ (8873/2048) (9105/1048576) (by norm_num) hx13
  have hc13r : (-1894317169/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3627210439/10000000000) := cos_encl2 _ (8873/2048) (isub (-1894317169/5000000000) (-3627210439/10000000000) (imul_py (-3707992283/10000000000) (-1853926247/5000000000) pt33.1 hd13.1 (by norm_num)) (imul_nx (-16128411/2000000000) (16128411/2000000000) pt33.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-9319327773/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1156822893/1250000000) := sin_encl2 _ (8873/2048) (iadd (-9319327773/10000000000) (-1156822893/1250000000) (imul_py (-9287130517/10000000000) (-23216951/25000000) pt33.2 hd13.1 (by norm_num)) (imul_nx (-4024657/1250000000) (4024657/1250000000) pt33.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-1894317169/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-3627210439/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-9319327773/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-1156822893/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-868631867/10000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-823330063/10000000000) := imul_px (-868631867/10000000000) (-823330063/10000000000) hp13 hc13 (by norm_num)
  have hi13 : (-213667099/1000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-1050335603/5000000000) := imul_px (-213667099/1000000000) (-1050335603/5000000000) hp13 hs13 (by norm_num)
  have hS13 : (-312845397/2000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-1085071261/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (329737741/5000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (118274919/1000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (912125/4194304) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (3686311/16777216) := rpow_mid 14 (by norm_num) rp182 rp183 h1 h2
  have hx14r : (941384737690048123/25600000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (18836601572301486919/512000000000000000) := imul_nn (941384737690048123/25600000000000000) (18836601572301486919/512000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (702141/131072) (704451/131072) hx14r (by norm_num)
  have hd14 := dtrig _ (10989/2048) (1155/131072) (by norm_num) hx14
  have hc14r : (46938757/78125000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (768542697/1250000000) := cos_encl2 _ (10989/2048) (isub (46938757/78125000) (768542697/1250000000) (imul_nn (3039066619/5000000000) (3039184617/5000000000) pt36.1 hd14.1 (by norm_num)) (imul_nx (-34986171/5000000000) (34986171/5000000000) pt36.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-1998545281/2500000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3943374123/5000000000) := sin_encl2 _ (10989/2048) (iadd (-1998545281/2500000000) (-3943374123/5000000000) (imul_py (-3970309417/5000000000) (-992538817/1250000000) pt36.2 hd14.1 (by norm_num)) (imul_px (-5356229/1000000000) (5356229/1000000000) pt36.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (46938757/78125000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (768542697/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-1998545281/2500000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-3943374123/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (163322501/1250000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (10554073/78125000) := imul_nn (163322501/1250000000) (10554073/78125000) hp14 hc14 (by norm_num)
  have hi14 : (-1756491531/10000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-171511179/1000000000) := imul_px (-1756491531/10000000000) (-171511179/1000000000) hp14 hs14 (by norm_num)
  have hS14 : (-257646977/10000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (265850083/10000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-1097016049/10000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (-2661813/50000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (1752919/8388608) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (1771563/8388608) := rpow_mid 15 (by norm_num) rp184 rp185 h1 h2
  have hx15r : (77279628588826970527/2048000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (604032713020266959/16000000000000000) := imul_nn (77279628588826970527/2048000000000000000) (604032713020266959/16000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 6 (36647/1048576) (55513/1048576) hx15r (by norm_num)
  have hd15 := dtrig _ (45/1024) (9433/1048576) (by norm_num) hx15
  have hc15r : (9985989297/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1998859531/2000000000) := cos_encl2 _ (45/1024) (isub (9985989297/10000000000) (1998859531/2000000000) (imul_nn (199798827/200000000) (4995172801/5000000000) pt39.1 hd15.1 (by norm_num)) (imul_px (-3952053/10000000000) (3952053/10000000000) pt39.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (349420669/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (529184943/10000000000) := sin_encl2 _ (45/1024) (iadd (349420669/10000000000) (529184943/10000000000) (imul_nn (439293917/10000000000) (87862339/2000000000) pt39.2 hd15.1 (by norm_num)) (imul_px (-2808539/312500000) (2808539/312500000) pt39.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (9985989297/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (1998859531/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (349420669/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (529184943/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (41734291/200000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (2110663407/10000000000) := imul_nn (41734291/200000000) (2110663407/10000000000) hp15 hc15 (by norm_num)
  have hi15 : (3650821/500000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (55878429/5000000000) := imul_nn (3650821/500000000) (55878429/5000000000) hp15 hs15 (by norm_num)
  have hS15 : (1829067573/10000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (237651349/1000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-1023999629/10000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-210302871/5000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (3377441/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (3414223/16777216) := rpow_mid 16 (by norm_num) rp186 rp187 h1 h2
  have hx16r : (39560682183264917077/1024000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (39579397157166210069/1024000000000000000) := imul_nn (39560682183264917077/1024000000000000000) (39579397157166210069/1024000000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (61215/65536) (62433/65536) hx16r (by norm_num)
  have hd16 := dtrig _ (483/512) (609/65536) (by norm_num) hx16
  have hc16r : (5795237783/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (2972972487/5000000000) := cos_encl2 _ (483/512) (isub (5795237783/10000000000) (2972972487/5000000000) (imul_nn (9172601/15625000) (5870718117/10000000000) pt42.1 hd16.1 (by norm_num)) (imul_px (-75226857/10000000000) (75226857/10000000000) pt42.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (2010111203/2500000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (4074951421/5000000000) := sin_encl2 _ (483/512) (iadd (2010111203/2500000000) (4074951421/5000000000) (imul_nn (8094999063/10000000000) (8095348591/10000000000) pt42.2 hd16.1 (by norm_num)) (imul_px (-54554251/10000000000) (54554251/10000000000) pt42.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (5795237783/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (2972972487/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (2010111203/2500000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (4074951421/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (145830763/1250000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (242004181/2000000000) := imul_nn (145830763/1250000000) (242004181/2000000000) hp16 hc16 (by norm_num)
  have hi16 : (5058223/31250000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (829267077/5000000000) := imul_nn (5058223/31250000) (829267077/5000000000) hp16 hs16 (by norm_num)
  have hS16 : (2995713677/10000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (717306879/2000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (594631731/10000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (309482103/2500000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (815279/4194304) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (3297413/16777216) := rpow_mid 17 (by norm_num) rp188 rp189 h1 h2
  have hx17r : (20212852299826352803/512000000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (161779315159005095211/4096000000000000000) := imul_nn (20212852299826352803/512000000000000000) (161779315159005095211/4096000000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (1865533/1048576) (1885379/1048576) hx17r (by norm_num)
  have hd17 := dtrig _ (3663/2048) (9923/1048576) (by norm_num) hx17
  have hc17r : (-70406351/312500000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2068110753/10000000000) := cos_encl2 _ (3663/2048) (isub (-70406351/312500000) (-2068110753/10000000000) (imul_py (-1080302683/5000000000) (-2160508619/10000000000) pt45.1 hd17.1 (by norm_num)) (imul_px (-46198933/5000000000) (46198933/5000000000) pt45.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (9742916019/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (9784246173/10000000000) := sin_encl2 _ (3663/2048) (iadd (9742916019/10000000000) (9784246173/10000000000) (imul_nn (4881681249/5000000000) (4881899847/5000000000) pt45.2 hd17.1 (by norm_num)) (imul_nx (-20446479/10000000000) (20446479/10000000000) pt45.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (-70406351/312500000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-2068110753/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (9742916019/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (9784246173/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (-442807803/10000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-40199453/1000000000) := imul_px (-442807803/10000000000) (-40199453/1000000000) hp17 hc17 (by norm_num)
  have hi17 : (236725653/1250000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (384601361/2000000000) := imul_nn (236725653/1250000000) (384601361/2000000000) hp17 hs17 (by norm_num)
  have hS17 : (1276452937/5000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (636907973/2000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (497687391/2000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (3160935217/10000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (3155115/16777216) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (99717/524288) := rpow_mid 18 (by norm_num) rp190 rp191 h1 h2
  have hx18r : (10310317356882000911/256000000000000000) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (8252155887384001153/204800000000000000) := imul_nn (10310317356882000911/256000000000000000) (8252155887384001153/204800000000000000) hT hL18 (by norm_num)
  have hx18 := ared 6 (2700393/1048576) (2720663/1048576) hx18r (by norm_num)
  have hd18 := dtrig _ (2647/1024) (10135/1048576) (by norm_num) hx18
  have hc18r : (-1708292099/2000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4219466329/5000000000) := cos_encl2 _ (2647/1024) (isub (-1708292099/2000000000) (-4219466329/5000000000) (imul_py (-4245197437/5000000000) (-8489998279/10000000000) pt48.1 hd18.1 (by norm_num)) (imul_px (-51065621/10000000000) (51065621/10000000000) pt48.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18r : (1040196667/2000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1341339441/2500000000) := sin_encl2 _ (2647/1024) (iadd (1040196667/2000000000) (1341339441/2500000000) (imul_nn (1056609431/2000000000) (660411743/1250000000) pt48.2 hd18.1 (by norm_num)) (imul_nx (-4103191/500000000) (4103191/500000000) pt48.1 hd18.2 (by norm_num)) (by norm_num))
  have hc18 : (-1708292099/2000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-4219466329/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc18r; exact hc18r
  have hs18 : (1040196667/2000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (1341339441/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs18r; exact hs18r
  have hr18 : (-812271897/5000000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-158702153/1000000000) := imul_px (-812271897/5000000000) (-158702153/1000000000) hp18 hc18 (by norm_num)
  have hi18 : (978094371/10000000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (1020464669/10000000000) := imul_nn (978094371/10000000000) (1020464669/10000000000) hp18 hs18 (by norm_num)
  have hS18 : (5802263/62500000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (319503667/2000000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (1733265663/5000000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (2090699943/5000000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (3058019/16777216) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (3093399/16777216) := rpow_mid 19 (by norm_num) rp192 rp193 h1 h2
  have hx19r : (84025455148445844963/2048000000000000000) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (21016301268679256617/512000000000000000) := imul_nn (84025455148445844963/2048000000000000000) (21016301268679256617/512000000000000000) hT hL19 (by norm_num)
  have hx19 := ared 6 (872661/262144) (877867/262144) hx19r (by norm_num)
  have hd19 := dtrig _ (3419/1024) (2603/262144) (by norm_num) hx19
  have hc19r : (-9825505913/10000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9786098731/10000000000) := cos_encl2 _ (3419/1024) (isub (-9825505913/10000000000) (-9786098731/10000000000) (imul_py (-9806044037/10000000000) (-9805560607/10000000000) pt51.1 hd19.1 (by norm_num)) (imul_nx (-4865469/2500000000) (4865469/2500000000) pt51.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19r : (-411469047/2000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1862507301/10000000000) := sin_encl2 _ (3419/1024) (iadd (-411469047/2000000000) (-1862507301/10000000000) (imul_py (-1959974581/10000000000) (-391975591/2000000000) pt51.2 hd19.1 (by norm_num)) (imul_nx (-48685327/5000000000) (48685327/5000000000) pt51.1 hd19.2 (by norm_num)) (by norm_num))
  have hc19 : (-9825505913/10000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-9786098731/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc19r; exact hc19r
  have hs19 : (-411469047/2000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-1862507301/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs19r; exact hs19r
  have hr19 : (-1811636101/10000000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-2787083/15625000) := imul_px (-1811636101/10000000000) (-2787083/15625000) hp19 hc19 (by norm_num)
  have hi19 : (-189667633/5000000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-21217699/625000000) := imul_px (-189667633/5000000000) (-21217699/625000000) hp19 hs19 (by norm_num)
  have hS19 : (-883274021/10000000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (-37242957/2000000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (154359803/500000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (1920958351/5000000000) := SI_step 18 hI18 hi19 (by norm_num)
  have e1 := imul_nx (39279681/5000000000) (376081517/10000000000) hM hS19 (by norm_num)
  have e2 := imul_nn (21508621573/5000000000) (26779453809/5000000000) hT hI19 (by norm_num)
  have e3 := icmul (-34421085919/10000000000) (-52954577/15625000) (((19:ℕ)):ℝ) (by positivity) hr19 (by norm_num)
  have hPR : (8674716589/10000000000) ≤ PRe 19 σ t ∧ PRe 19 σ t ≤ (4008811971/2000000000) := iadd (8674716589/10000000000) (4008811971/2000000000) (iadd (10773950627/2500000000) (10786997827/2000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-3078358757/2500000000) (-2594732089/10000000000) hT hS19 (by norm_num)
  have f2 := imul_py (-51119253/312500000) (-1302410837/10000000000) hM hI19 (by norm_num)
  have f3 := icmul (-3603685027/5000000000) (-403136281/625000000) (((19:ℕ)):ℝ) (by positivity) hi19 (by norm_num)
  have hPI : (-912168739/2000000000) ≤ PIm 19 σ t ∧ PIm 19 σ t ≤ (6248454061/10000000000) := isub (-912168739/2000000000) (6248454061/10000000000) (isub (-11011024191/10000000000) (-958915993/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (147/256) ≤ σ ∧ σ ≤ (37/64) := ⟨h1, h2⟩
  have h2s : (19/128) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (5/32) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (75251241/1000000000) (192840171/2500000000) hM hr19 (by norm_num)
  have u2 := imul_px (-1057637843/2000000000) (-2365193267/5000000000) hT hi19 (by norm_num)
  have hY := iadd (-907135361/2000000000) (-79180517/200000000) u1 u2 (by norm_num)
  have v1 := imul_px (-1262771399/500000000) (-4970936723/2000000000) hT hr19 (by norm_num)
  have v2 := imul_nx (35804867/2500000000) (40378461/2500000000) hM hi19 (by norm_num)
  have hYI := isub (-99284929/39062500) (-24997903083/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-615386963/2500000000) (-2422485351/10000000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-972942707837/5000000000) (-1944008905887/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (4136680603/2000000000) (21782302857/10000000000) hT h2s (by norm_num)
  have g1 := imul_nx (3467593071/100000000) (70504725349/2000000000) hw hr19 (by norm_num)
  have g2 := imul_px (-165255913/2000000000) (-702166751/10000000000) hwi hi19 (by norm_num)
  have hZ := iadd (69186605507/2000000000) (175910729997/5000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-1973080311/5000000000) (-3689367099/10000000000) hwi hr19 (by norm_num)
  have g4 := imul_nx (65995833309/10000000000) (73814296177/10000000000) hw hi19 (by norm_num)
  have hZI := isub (-77760456799/10000000000) (-8710650051/1250000000) g3 g4 (by norm_num)
  have hPR2 : (6085739817/5000000000) ≤ PRe2 19 σ t ∧ PRe2 19 σ t ≤ (23854974837/10000000000) := PRe2_encl 19 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (759705321/1000000000) ≤ PIm2 19 σ t ∧ PIm2 19 σ t ≤ (1865128813/1000000000) := PIm2_encl 19 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (6085739817/5000000000)^2 ≤ PRe2 19 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (759705321/1000000000)^2 ≤ PIm2 19 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 19 σ t (147/256) (37/64) (57101/4096) (3093399/16777216) (6085739817/5000000000) (759705321/1000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp19.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile6 (σ t : ℝ) (h1 : (73/128) ≤ σ) (h2 : σ ≤ (147/256)) (h3 : (57101/4096) ≤ t) (h4 : t ≤ (7141/512)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (57101/4096) ≤ t ∧ t ≤ (7141/512) := ⟨h3, h4⟩
  have hM : (-55/128) ≤ σ - 1 ∧ σ - 1 ≤ (-109/256) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2817103/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11298969/16777216) := rpow_mid 2 (by norm_num) rp120 rp121 h1 h2
  have hx2r : (19789698578550129207/2048000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (2474882008192457797/256000000000000000) := imul_nn (19789698578550129207/2048000000000000000) (2474882008192457797/256000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (3543503/1048576) (3548721/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (3463/1024) (2609/1048576) (by norm_num) hx2
  have hc2r : (-4859360707/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9706850857/10000000000) := cos_encl2 _ (3463/1024) (isub (-4859360707/5000000000) (-9706850857/10000000000) (imul_py (-9712801169/10000000000) (-4856385551/5000000000) pt98.1 hd2.1 (by norm_num)) (imul_nx (-1184049/2000000000) (1184049/2000000000) pt98.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-2403556077/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1177607581/5000000000) := sin_encl2 _ (3463/1024) (iadd (-2403556077/10000000000) (-1177607581/5000000000) (imul_py (-2379389303/10000000000) (-148711371/625000000) pt98.2 hd2.1 (by norm_num)) (imul_nx (-12083387/5000000000) (12083387/5000000000) pt98.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-4859360707/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-9706850857/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-2403556077/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-1177607581/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-1636319339/2500000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-1629900853/2500000000) := imul_px (-1636319339/2500000000) (-1629900853/2500000000) hp2 hc2 (by norm_num)
  have hi2 : (-404681349/2500000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-1581879543/10000000000) := imul_px (-404681349/2500000000) (-1581879543/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (863680661/2500000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (870099147/2500000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-404681349/2500000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-1581879543/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (8927869/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4483135/8388608) := rpow_mid 3 (by norm_num) rp122 rp123 h1 h2
  have hx3r : (31365930147592265489/2048000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (7845190353385321859/512000000000000000) := imul_nn (31365930147592265489/2048000000000000000) (7845190353385321859/512000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (1441065/524288) (1445079/524288) hx3r (by norm_num)
  have hd3 := dtrig _ (5637/2048) (2007/524288) (by norm_num) hx3
  have hc3r : (-9266837869/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-288678831/312500000) := cos_encl2 _ (5637/2048) (isub (-9266837869/10000000000) (-288678831/312500000) (imul_py (-9252314127/10000000000) (-4626123167/5000000000) pt99.1 hd3.1 (by norm_num)) (imul_px (-7261871/5000000000) (7261871/5000000000) pt99.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (3758586483/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (3829450903/10000000000) := sin_encl2 _ (5637/2048) (iadd (3758586483/10000000000) (3829450903/10000000000) (imul_nn (3794004793/10000000000) (3794032593/10000000000) pt99.2 hd3.1 (by norm_num)) (imul_nx (-3541831/1000000000) (3541831/1000000000) pt99.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-9266837869/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-288678831/312500000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (3758586483/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (3829450903/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-990497713/2000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-1228946107/2500000000) := imul_px (-990497713/2000000000) (-1228946107/2500000000) hp3 hc3 (by norm_num)
  have hi3 : (1000051729/5000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (511644643/2500000000) := imul_nn (1000051729/5000000000) (511644643/2500000000) hp3 hs3 (by norm_num)
  have hS3 : (-1497765921/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-4485587/31250000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (190689031/5000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (464699029/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (7568427/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (951191/2097152) := rpow_mid 4 (by norm_num) rp124 rp125 h1 h2
  have hx4r : (39579397157126810379/2048000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (494976401638174499/25600000000000000) := imul_nn (39579397157126810379/2048000000000000000) (494976401638174499/25600000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (499457/1048576) (509183/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (985/2048) (4863/1048576) (by norm_num) hx4
  have hc4r : (8843975077/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (2221745293/2500000000) := cos_encl2 _ (985/2048) (isub (8843975077/10000000000) (2221745293/2500000000) (imul_nn (8865430453/10000000000) (2216381449/2500000000) pt100.1 hd4.1 (by norm_num)) (imul_px (-1340961/625000000) (1340961/625000000) pt100.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (2292556447/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4667394269/10000000000) := sin_encl2 _ (985/2048) (iadd (2292556447/5000000000) (4667394269/10000000000) (imul_nn (925245741/2000000000) (2313139229/5000000000) pt100.2 hd4.1 (by norm_num)) (imul_px (-41115811/10000000000) (41115811/10000000000) pt100.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (8843975077/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (2221745293/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (2292556447/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (4667394269/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (3989635691/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (2015403869/5000000000) := imul_nn (3989635691/10000000000) (2015403869/5000000000) hp4 hc4 (by norm_num)
  have hi4 : (51710147/250000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (2116958343/10000000000) := imul_nn (51710147/250000000) (2116958343/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (249186977/1000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (1297709949/5000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (1224891971/5000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (645414343/2500000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (6658219/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (6700215/16777216) := rpow_mid 5 (by norm_num) rp126 rp127 h1 h2
  have hx5r : (91900514237846268867/4096000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1149299613269826359/51200000000000000) := imul_nn (91900514237846268867/4096000000000000000) (1149299613269826359/51200000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3761099/1048576) (3772469/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (7357/2048) (5685/1048576) (by norm_num) hx5
  have hc5r : (-4512536389/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8977708359/10000000000) := cos_encl2 _ (7357/2048) (isub (-4512536389/5000000000) (-8977708359/10000000000) (imul_py (-9001456717/10000000000) (-450066221/500000000) pt101.1 hd5.1 (by norm_num)) (imul_nx (-23616061/10000000000) (23616061/10000000000) pt101.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-4404692563/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4307023253/10000000000) := sin_encl2 _ (7357/2048) (iadd (-4404692563/10000000000) (-4307023253/10000000000) (imul_py (-2177944959/5000000000) (-2177912949/5000000000) pt101.2 hd5.1 (by norm_num)) (imul_nx (-9760529/2000000000) (9760529/2000000000) pt101.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-4512536389/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-8977708359/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-4404692563/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-4307023253/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-3604288579/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-1781450163/5000000000) := imul_px (-3604288579/10000000000) (-1781450163/5000000000) hp5 hc5 (by norm_num)
  have hi5 : (-351815071/2000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-8546443/50000000) := imul_px (-351815071/2000000000) (-8546443/50000000) hp5 hs5 (by norm_num)
  have hS5 : (-1112418809/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-241870107/2500000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (690708587/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (218092193/2500000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (5996401/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6038523/16777216) := rpow_mid 6 (by norm_num) rp128 rp129 h1 h2
  have hx6r : (102311257452337836221/4096000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (2558990873952779249/102400000000000000) := imul_nn (102311257452337836221/4096000000000000000) (2558990873952779249/102400000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (6426487/1048576) (6439049/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (3141/512) (6281/1048576) (by norm_num) hx6
  have hc6r : (4940512411/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9898917807/10000000000) := cos_encl2 _ (3141/512) (isub (4940512411/5000000000) (9898917807/10000000000) (imul_nn (9889882599/10000000000) (989006003/1000000000) pt102.1 hd6.1 (by norm_num)) (imul_nx (-8857777/10000000000) (8857777/10000000000) pt102.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-1537995481/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-354871367/2500000000) := sin_encl2 _ (3141/512) (iadd (-1537995481/10000000000) (-354871367/2500000000) (imul_py (-73937687/500000000) (-1478727209/10000000000) pt102.2 hd6.1 (by norm_num)) (imul_px (-59241741/10000000000) (59241741/10000000000) pt102.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (4940512411/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (9898917807/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-1537995481/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-354871367/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (1765805099/5000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (142514331/400000000) := imul_nn (1765805099/5000000000) (142514331/400000000) hp6 hc6 (by norm_num)
  have hi6 : (-276780757/5000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-253671529/5000000000) := imul_px (-276780757/5000000000) (-253671529/5000000000) hp6 hs6 (by norm_num)
  have hS6 : (2419191389/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (2595377847/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (137147073/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (182512857/5000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (5488435/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (2765159/8388608) := rpow_mid 7 (by norm_num) rp130 rp131 h1 h2
  have hx7r : (111113415421154095279/4096000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (3473936093602588191/128000000000000000) := imul_nn (111113415421154095279/4096000000000000000) (3473936093602588191/128000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (1045721/524288) (1052455/524288) hx7r (by norm_num)
  have hd7 := dtrig _ (2049/1024) (3367/524288) (by norm_num) hx7
  have hc7r : (-2114357791/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2055945447/5000000000) := cos_encl2 _ (2049/1024) (isub (-2114357791/5000000000) (-2055945447/5000000000) (imul_py (-2085173119/5000000000) (-2085130119/5000000000) pt103.1 hd7.1 (by norm_num)) (imul_px (-912021/156250000) (912021/156250000) pt103.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (906193643/1000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (9115688143/10000000000) := sin_encl2 _ (2049/1024) (iadd (906193643/1000000000) (9115688143/10000000000) (imul_nn (9088718573/10000000000) (4544453/5000000) pt103.2 hd7.1 (by norm_num)) (imul_nx (-26782143/10000000000) (26782143/10000000000) pt103.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-2114357791/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-2055945447/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (906193643/1000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (9115688143/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-1393922681/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-672574219/5000000000) := imul_px (-1393922681/10000000000) (-672574219/5000000000) hp7 hc7 (by norm_num)
  have hi7 : (46320119/156250000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (3004828347/10000000000) := imul_nn (46320119/156250000) (3004828347/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (256317177/2500000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (1250229409/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (3101634689/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (3369854061/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (1270833/4194304) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (1281199/4194304) := rpow_mid 8 (by norm_num) rp132 rp133 h1 h2
  have hx8r : (118738191471406926001/4096000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (14849292049142071507/512000000000000000) := imul_nn (118738191471406926001/4096000000000000000) (14849292049142071507/512000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (4043097/1048576) (4057767/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (7911/2048) (7335/1048576) (by norm_num) hx8
  have hc8r : (-188908139/250000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-373188253/500000000) := cos_encl2 _ (7911/2048) (isub (-188908139/250000000) (-373188253/500000000) (imul_py (-234691787/312500000) (-1877488359/2500000000) pt104.1 hd8.1 (by norm_num)) (imul_nx (-5773547/1250000000) (5773547/1250000000) pt104.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-3327700463/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-102346399/156250000) := sin_encl2 _ (7911/2048) (iadd (-3327700463/5000000000) (-102346399/156250000) (imul_py (-3301433003/5000000000) (-825338057/1250000000) pt104.2 hd8.1 (by norm_num)) (imul_nx (-1313373/250000000) (1313373/250000000) pt104.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-188908139/250000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-373188253/500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-3327700463/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-102346399/156250000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-2308167637/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-1130723827/5000000000) := imul_px (-2308167637/10000000000) (-1130723827/5000000000) hp8 hc8 (by norm_num)
  have hi8 : (-508242429/2500000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-396927433/2000000000) := imul_px (-508242429/2500000000) (-396927433/2000000000) hp8 hs8 (by norm_num)
  have hS8 : (-1282898929/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-202243649/2000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (1068664973/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (10822007/78125000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (2375449/8388608) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (4791855/16777216) := rpow_mid 9 (by norm_num) rp134 rp135 h1 h2
  have hx9r : (31365930147605512921/1024000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (15690380706764309651/512000000000000000) := imul_nn (31365930147605512921/1024000000000000000) (15690380706764309651/512000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (2815/512) (5645/1024) hx9r (by norm_num)
  have hd9 := dtrig _ (11275/2048) (15/2048) (by norm_num) hx9
  have hc9r : (7072903689/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (3587943181/5000000000) := cos_encl2 _ (11275/2048) (isub (7072903689/10000000000) (3587943181/5000000000) (imul_nn (3562149739/5000000000) (7124490573/10000000000) pt105.1 hd9.1 (by norm_num)) (imul_nx (-51395789/10000000000) (51395789/10000000000) pt105.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-44183873/62500000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3482434403/5000000000) := sin_encl2 _ (11275/2048) (iadd (-44183873/62500000) (-3482434403/5000000000) (imul_py (-438577397/625000000) (-3508525067/5000000000) pt105.2 hd9.1 (by norm_num)) (imul_px (-3261333/625000000) (3261333/625000000) pt105.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (7072903689/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (3587943181/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-44183873/62500000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-3482434403/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (1001436829/5000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (2049553809/10000000000) := imul_nn (1001436829/5000000000) (2049553809/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (-1009572567/5000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-1972280817/10000000000) := imul_px (-1009572567/5000000000) (-1972280817/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (719974729/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (259583891/2500000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-950480161/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-587063921/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (4471991/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (282025/1048576) := rpow_mid 10 (by norm_num) rp136 rp137 h1 h2
  have hx10r : (13147991139499957411/409600000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (8221380074538426129/256000000000000000) := imul_nn (13147991139499957411/409600000000000000) (8221380074538426129/256000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (716867/1048576) (733117/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (177/256) (8125/1048576) (by norm_num) hx10
  have hc10r : (956732903/1250000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (3876453979/5000000000) := cos_encl2 _ (177/256) (isub (956732903/1250000000) (3876453979/5000000000) (imul_nn (7703269959/10000000000) (7703501223/10000000000) pt106.1 hd10.1 (by norm_num)) (imul_px (-9881347/2000000000) (9881347/2000000000) pt106.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (3158164187/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (804487819/1250000000) := sin_encl2 _ (177/256) (iadd (3158164187/5000000000) (804487819/1250000000) (imul_nn (3188009877/5000000000) (1594052793/2500000000) pt106.2 hd10.1 (by norm_num)) (imul_px (-2984569/500000000) (2984569/500000000) pt106.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (956732903/1250000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (3876453979/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (3158164187/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (804487819/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (81605929/400000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (1042611059/5000000000) := imul_nn (81605929/400000000) (1042611059/5000000000) hp10 hc10 (by norm_num)
  have hi10 : (1683626391/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (346200069/2000000000) := imul_nn (1683626391/10000000000) (346200069/2000000000) hp10 hs10 (by norm_num)
  have hS10 : (1380061477/5000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (1561778841/5000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (73314623/1000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (142992053/1250000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1058455/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4273669/16777216) := rpow_mid 11 (by norm_num) rp138 rp139 h1 h2
  have hx11r : (68461108986003139417/2048000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (17123370143059537083/512000000000000000) := imul_nn (68461108986003139417/2048000000000000000) (17123370143059537083/512000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (2109605/1048576) (2126683/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (4137/2048) (8539/1048576) (by norm_num) hx11
  have hc11r : (-35328113/80000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-170766427/400000000) := cos_encl2 _ (4137/2048) (isub (-35328113/80000000) (-170766427/400000000) (imul_py (-4342659397/10000000000) (-4342515403/10000000000) pt107.1 hd11.1 (by norm_num)) (imul_px (-9169341/1250000000) (9169341/1250000000) pt107.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (8972184297/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (4521605611/5000000000) := sin_encl2 _ (4137/2048) (iadd (8972184297/10000000000) (4521605611/5000000000) (imul_nn (9007548419/10000000000) (90078471/100000000) pt107.2 hd11.1 (by norm_num)) (imul_nx (-17682061/5000000000) (17682061/5000000000) pt107.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-35328113/80000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-170766427/400000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (8972184297/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (4521605611/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-1124893587/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-1077345481/10000000000) := imul_px (-1124893587/10000000000) (-1077345481/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (2264178593/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (2303581921/10000000000) := imul_nn (2264178593/10000000000) (2303581921/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (1635229367/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (2046212201/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (2997324823/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (689503669/2000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (4027481/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (2033385/8388608) := rpow_mid 12 (by norm_num) rp140 rp141 h1 h2
  have hx12r : (141890654609491084363/4096000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (17744718386142484913/512000000000000000) := imul_nn (141890654609491084363/4096000000000000000) (17744718386142484913/512000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (845431/262144) (849801/262144) hx12r (by norm_num)
  have hd12 := dtrig _ (3311/1024) (2185/262144) (by norm_num) hx12
  have hc12r : (-9965529453/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-388668/390625) := cos_encl2 _ (3311/1024) (isub (-9965529453/10000000000) (-388668/390625) (imul_py (-9957888081/10000000000) (-2489385543/2500000000) pt108.1 hd12.1 (by norm_num)) (imul_nx (-1910343/2500000000) (1910343/2500000000) pt108.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-9997689/100000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-833736797/10000000000) := sin_encl2 _ (3311/1024) (iadd (-9997689/100000000) (-833736797/10000000000) (imul_py (-229192193/2500000000) (-36669477/400000000) pt108.2 hd12.1 (by norm_num)) (imul_nx (-1296877/156250000) (1296877/156250000) pt108.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-9965529453/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-388668/390625) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-9997689/100000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-833736797/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-150976763/625000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-2388539101/10000000000) := imul_px (-150976763/625000000) (-2388539101/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (-242342363/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-200143999/10000000000) := imul_px (-242342363/10000000000) (-200143999/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (-780398841/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-3423269/100000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (137749123/500000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (1623687173/5000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (3846559/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (1942649/8388608) := rpow_mid 13 (by norm_num) rp142 rp143 h1 h2
  have hx13r : (146461173260357663499/4096000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (1831630336163921263/51200000000000000) := imul_nn (146461173260357663499/4096000000000000000) (1831630336163921263/51200000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (2275991/524288) (2284905/524288) hx13r (by norm_num)
  have hd13 := dtrig _ (2227/512) (4457/524288) (by norm_num) hx13
  have hc13r : (-1814110233/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1734568581/5000000000) := cos_encl2 _ (2227/512) (isub (-1814110233/5000000000) (-1734568581/5000000000) (imul_py (-354874293/1000000000) (-1774307349/5000000000) pt109.1 hd13.1 (by norm_num)) (imul_nx (-2483673/312500000) (2483673/312500000) pt109.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-4689654157/5000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9318634387/10000000000) := sin_encl2 _ (2227/512) (iadd (-4689654157/5000000000) (-9318634387/10000000000) (imul_py (-4674570131/5000000000) (-9348802439/10000000000) pt109.2 hd13.1 (by norm_num)) (imul_nx (-7542013/2500000000) (7542013/2500000000) pt109.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-1814110233/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-1734568581/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-4689654157/5000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-9318634387/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-840229853/10000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-795378731/10000000000) := imul_px (-840229853/10000000000) (-795378731/10000000000) hp13 hc13 (by norm_num)
  have hi13 : (-217207717/1000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-2136509237/10000000000) := imul_px (-217207717/1000000000) (-2136509237/10000000000) hp13 hs13 (by norm_num)
  have hS13 : (-810314347/5000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-1137705631/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (58290529/1000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (1110865109/10000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (1843153/8388608) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (3724509/16777216) := rpow_mid 14 (by norm_num) rp144 rp145 h1 h2
  have hx14r : (1883660157228841079/51200000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (2355688548848617679/64000000000000000) := imul_nn (1883660157228841079/51200000000000000) (2355688548848617679/64000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (2817477/524288) (2826811/524288) hx14r (by norm_num)
  have hd14 := dtrig _ (689/128) (4667/524288) (by norm_num) hx14
  have hc14r : (6143183567/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (3141464087/5000000000) := cos_encl2 _ (689/128) (isub (6143183567/10000000000) (3141464087/5000000000) (imul_nn (6212932789/10000000000) (776647369/1250000000) pt110.1 hd14.1 (by norm_num)) (imul_nx (-34874611/5000000000) (34874611/5000000000) pt110.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-7890893169/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1944992077/2500000000) := sin_encl2 _ (689/128) (iadd (-7890893169/10000000000) (-1944992077/2500000000) (imul_py (-7835585959/10000000000) (-3917637759/5000000000) pt110.2 hd14.1 (by norm_num)) (imul_px (-5530721/1000000000) (5530721/1000000000) pt110.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (6143183567/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (3141464087/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-7890893169/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-1944992077/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (337446547/2500000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (278959543/2000000000) := imul_nn (337446547/2500000000) (278959543/2000000000) hp14 hc14 (by norm_num)
  have hi14 : (-875881393/5000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-854711051/5000000000) := imul_px (-875881393/5000000000) (-854711051/5000000000) hp14 hs14 (by norm_num)
  have hS14 : (-135421253/5000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (64273021/2500000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-146107187/1250000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (-598556993/10000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (3543121/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (3580805/16777216) := rpow_mid 15 (by norm_num) rp146 rp147 h1 h2
  have hx15r : (154632374533083675371/4096000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (75539790961239319/2000000000000000) := imul_nn (154632374533083675371/4096000000000000000) (75539790961239319/2000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 6 (55499/1048576) (74549/1048576) hx15r (by norm_num)
  have hd15 := dtrig _ (127/2048) (9525/1048576) (by norm_num) hx15
  have hc15r : (1994947547/2000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (4993204137/5000000000) := cos_encl2 _ (127/2048) (isub (1994947547/2000000000) (4993204137/5000000000) (imul_nn (4990183557/5000000000) (1996155779/2000000000) pt111.1 hd15.1 (by norm_num)) (imul_px (-5629379/10000000000) (5629379/10000000000) pt111.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (264515689/5000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (142076541/2000000000) := sin_encl2 _ (127/2048) (iadd (264515689/5000000000) (142076541/2000000000) (imul_nn (619694257/10000000000) (309859913/5000000000) pt111.2 hd15.1 (by norm_num)) (imul_px (-90662879/10000000000) (90662879/10000000000) pt111.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (1994947547/2000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (4993204137/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (264515689/5000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (142076541/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (2106529637/10000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (2131425183/10000000000) := imul_nn (2106529637/10000000000) (2131425183/10000000000) hp15 hc15 (by norm_num)
  have hi15 : (27931067/2500000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (30323767/2000000000) := imul_nn (27931067/2500000000) (30323767/2000000000) hp15 hs15 (by norm_num)
  have hS15 : (1835687131/10000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (2388517267/10000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-264283307/2500000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-223469079/5000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (1707109/8388608) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (1725701/8388608) := rpow_mid 16 (by norm_num) rp148 rp149 h1 h2
  have hx16r : (79158794314280058521/2048000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (4949764016380166829/128000000000000000) := imul_nn (79158794314280058521/2048000000000000000) (4949764016380166829/128000000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (499457/524288) (509183/524288) hx16r (by norm_num)
  have hd16 := dtrig _ (985/1024) (4863/524288) (by norm_num) hx16
  have hc16r : (5643178213/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (2897797401/5000000000) := cos_encl2 _ (985/1024) (isub (5643178213/10000000000) (2897797401/5000000000) (imul_nn (5719263489/10000000000) (2859754763/5000000000) pt112.1 hd16.1 (by norm_num)) (imul_px (-19021319/2500000000) (19021319/2500000000) pt112.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (8149474391/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (8255929149/10000000000) := sin_encl2 _ (985/1024) (iadd (8149474391/10000000000) (8255929149/10000000000) (imul_nn (4101262669/5000000000) (4101439101/5000000000) pt112.2 hd16.1 (by norm_num)) (imul_px (-53050947/10000000000) (53050947/10000000000) pt112.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (5643178213/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (2897797401/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (8149474391/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (8255929149/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (143550639/1250000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (298066847/2500000000) := imul_nn (143550639/1250000000) (298066847/2500000000) hp16 hc16 (by norm_num)
  have hi16 : (1658444533/10000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (849203181/5000000000) := imul_nn (1658444533/10000000000) (849203181/5000000000) hp16 hs16 (by norm_num)
  have hS16 : (2984092243/10000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (716156931/2000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (120262261/2000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (312867051/2500000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (25761/131072) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (3334109/16777216) := rpow_mid 17 (by norm_num) rp150 rp151 h1 h2
  have hx17r : (40444828789725078719/1024000000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (20231976489911829651/512000000000000000) := imul_nn (40444828789725078719/1024000000000000000) (20231976489911829651/512000000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (1885111/1048576) (1904713/1048576) hx17r (by norm_num)
  have hd17 := dtrig _ (3701/2048) (9801/1048576) (by norm_num) hx17
  have hc17r : (-97290351/400000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2250413567/10000000000) := cos_encl2 _ (3701/2048) (isub (-97290351/400000000) (-2250413567/10000000000) (imul_py (-2341387311/10000000000) (-2341285031/10000000000) pt113.1 hd17.1 (by norm_num)) (imul_px (-11358933/1250000000) (11358933/1250000000) pt113.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (1939944483/2000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (9743916821/10000000000) := sin_encl2 _ (3701/2048) (iadd (1939944483/2000000000) (9743916821/10000000000) (imul_nn (4860803637/5000000000) (4861015981/5000000000) pt113.2 hd17.1 (by norm_num)) (imul_nx (-21884859/10000000000) (21884859/10000000000) pt113.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (-97290351/400000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-2250413567/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (1939944483/2000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (9743916821/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (-483358853/10000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-88459631/2000000000) := imul_px (-483358853/10000000000) (-88459631/2000000000) hp17 hc17 (by norm_num)
  have hi17 : (953195759/5000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (193639283/1000000000) := imul_nn (953195759/5000000000) (193639283/1000000000) hp17 hs17 (by norm_num)
  have hS17 : (250073339/1000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (6276973/20000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (2507702823/10000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (1593930517/5000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (3190939/16777216) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (403397/2097152) := rpow_mid 18 (by norm_num) rp152 rp153 h1 h2
  have hx18r : (20630389718446898203/512000000000000000) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (1032007236157145273/25600000000000000) := imul_nn (20630389718446898203/512000000000000000) (1032007236157145273/25600000000000000) hT hL18 (by norm_num)
  have hx18 := ared 6 (2720351/1048576) (2740641/1048576) hx18r (by norm_num)
  have hd18 := dtrig _ (5333/2048) (10145/1048576) (by norm_num) hx18
  have hc18r : (-4319500769/5000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-426975721/500000000) := cos_encl2 _ (5333/2048) (isub (-4319500769/5000000000) (-426975721/500000000) (imul_py (-4294729493/5000000000) (-2147264243/2500000000) pt114.1 hd18.1 (by norm_num)) (imul_px (-6192819/1250000000) (6192819/1250000000) pt114.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18r : (1259330141/2500000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (2601883353/5000000000) := sin_encl2 _ (5333/2048) (iadd (1259330141/2500000000) (2601883353/5000000000) (imul_nn (5120423803/10000000000) (5120663467/10000000000) pt114.2 hd18.1 (by norm_num)) (imul_nx (-83103239/10000000000) (83103239/10000000000) pt114.1 hd18.2 (by norm_num)) (by norm_num))
  have hc18 : (-4319500769/5000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-426975721/500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc18r; exact hc18r
  have hs18 : (1259330141/2500000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (2601883353/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs18r; exact hs18r
  have hr18 : (-1661752369/10000000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-812085557/5000000000) := imul_px (-1661752369/10000000000) (-812085557/5000000000) hp18 hc18 (by norm_num)
  have hi18 : (119759013/1250000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (8007751/80000000) := imul_nn (119759013/1250000000) (8007751/80000000) hp18 hs18 (by norm_num)
  have hS18 : (838981021/10000000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (757157693/5000000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (3465774927/10000000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (4188829909/10000000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (1546697/8388608) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (97787/524288) := rpow_mid 19 (by norm_num) rp154 rp155 h1 h2
  have hx19r : (168130410149329158399/4096000000000000000) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (2628279843779243297/64000000000000000) := imul_nn (168130410149329158399/4096000000000000000) (2628279843779243297/64000000000000000) hT hL19 (by norm_num)
  have hx19 := ared 6 (1755343/524288) (1765681/524288) hx19r (by norm_num)
  have hd19 := dtrig _ (6877/2048) (5169/524288) (by norm_num) hx19
  have hc19r : (-2447026399/2500000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9745308933/10000000000) := cos_encl2 _ (6877/2048) (isub (-2447026399/2500000000) (-9745308933/10000000000) (imul_py (-4883472303/5000000000) (-9766469923/10000000000) pt115.1 hd19.1 (by norm_num)) (imul_nx (-2116099/1000000000) (2116099/1000000000) pt115.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19r : (-280329657/1250000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-409989333/2000000000) := sin_encl2 _ (6877/2048) (iadd (-280329657/1250000000) (-409989333/2000000000) (imul_py (-1073172059/5000000000) (-2146239803/10000000000) pt115.2 hd19.1 (by norm_num)) (imul_nx (-48146569/5000000000) (48146569/5000000000) pt115.1 hd19.2 (by norm_num)) (by norm_num))
  have hc19 : (-2447026399/2500000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-9745308933/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc19r; exact hc19r
  have hs19 : (-280329657/1250000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-409989333/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs19r; exact hs19r
  have hr19 : (-456404439/2500000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-1123029/6250000) := imul_px (-456404439/2500000000) (-1123029/6250000) hp19 hc19 (by norm_num)
  have hi19 : (-418283023/10000000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-377970499/10000000000) := imul_px (-418283023/10000000000) (-377970499/10000000000) hp19 hs19 (by norm_num)
  have hS19 : (-197327347/2000000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (-141265507/5000000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (47617061/156250000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (381085941/1000000000) := SI_step 18 hI18 hi19 (by norm_num)
  have hL20 := logb20
  have hp20 : (3003611/16777216) ≤ (((20:ℕ)):ℝ)^(-σ) ∧ (((20:ℕ)):ℝ)^(-σ) ≤ (3038971/16777216) := rpow_mid 20 (by norm_num) rp156 rp157 h1 h2
  have hx20r : (171059308552152650949/4096000000000000000) ≤ t * Real.log (((20:ℕ)):ℝ) ∧ t * Real.log (((20:ℕ)):ℝ) ≤ (21392524165455448067/512000000000000000) := imul_nn (171059308552152650949/4096000000000000000) (21392524165455448067/512000000000000000) hT hL20 (by norm_num)
  have hx20 := ared 6 (2130347/524288) (2140757/524288) hx20r (by norm_num)
  have hd20 := dtrig _ (4171/1024) (5205/524288) (by norm_num) hx20
  have hc20r : (-3022394659/5000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-47081073/80000000) := cos_encl2 _ (4171/1024) (isub (-3022394659/5000000000) (-47081073/80000000) (imul_py (-5965108703/10000000000) (-298240737/500000000) pt116.1 hd20.1 (by norm_num)) (imul_nx (-15936123/2000000000) (15936123/2000000000) pt116.2 hd20.2 (by norm_num)) (by norm_num))
  have hs20r : (-8085270079/10000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7966434341/10000000000) := sin_encl2 _ (4171/1024) (iadd (-8085270079/10000000000) (-7966434341/10000000000) (imul_py (-8026049973/10000000000) (-8025654447/10000000000) pt116.2 hd20.1 (by norm_num)) (imul_nx (-29610053/5000000000) (29610053/5000000000) pt116.1 hd20.2 (by norm_num)) (by norm_num))
  have hc20 : (-3022394659/5000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ≤ (-47081073/80000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc20r; exact hc20r
  have hs20 : (-8085270079/10000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ≤ (-7966434341/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs20r; exact hs20r
  have hr20 : (-218986743/2000000000) ≤ rr 20 σ t ∧ rr 20 σ t ≤ (-526805329/5000000000) := imul_px (-218986743/2000000000) (-526805329/5000000000) hp20 hc20 (by norm_num)
  have hi20 : (-366134961/2500000000) ≤ ii 20 σ t ∧ ii 20 σ t ≤ (-1426224101/10000000000) := imul_px (-366134961/2500000000) (-1426224101/10000000000) hp20 hs20 (by norm_num)
  have hS20 : (-41631409/200000000) ≤ SR 20 σ t ∧ SR 20 σ t ≤ (-167017709/1250000000) := SR_step 19 hS19 hr20 (by norm_num)
  have hI20 : (79147603/500000000) ≤ SI 20 σ t ∧ SI 20 σ t ≤ (2384635309/10000000000) := SI_step 19 hI19 hi20 (by norm_num)
  have hL21 := logb21
  have hp21 : (2920629/16777216) ≤ (((21:ℕ)):ℝ)^(-σ) ∧ (((21:ℕ)):ℝ)^(-σ) ≤ (369447/2097152) := rpow_mid 21 (by norm_num) rp194 rp195 h1 h2
  have hx21r : (173845275716391387581/4096000000000000000) ≤ t * Real.log (((21:ℕ)):ℝ) ∧ t * Real.log (((21:ℕ)):ℝ) ≤ (135880842048683557/3200000000000000) := imul_nn (173845275716391387581/4096000000000000000) (135880842048683557/3200000000000000) hT hL21 (by norm_num)
  have hx21 := ared 6 (4973581/1048576) (4995059/1048576) hx21r (by norm_num)
  have hd21 := dtrig _ (9735/2048) (10739/1048576) (by norm_num) hx21
  have hc21r : (307824373/10000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (256251839/5000000000) := cos_encl2 _ (9735/2048) (isub (307824373/10000000000) (256251839/5000000000) (imul_nn (410153269/10000000000) (205087391/5000000000) pt117.1 hd21.1 (by norm_num)) (imul_nx (-1598889/156250000) (1598889/156250000) pt117.2 hd21.2 (by norm_num)) (by norm_num))
  have hs21r : (-9995785101/10000000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-249671487/250000000) := sin_encl2 _ (9735/2048) (iadd (-9995785101/10000000000) (-249671487/250000000) (imul_py (-2497896073/2500000000) (-9991060289/10000000000) pt117.2 hd21.1 (by norm_num)) (imul_px (-4200809/10000000000) (4200809/10000000000) pt117.1 hd21.2 (by norm_num)) (by norm_num))
  have hc21 : (307824373/10000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ≤ (256251839/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc21r; exact hc21r
  have hs21 : (-9995785101/10000000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ≤ (-249671487/250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs21r; exact hs21r
  have hr21 : (26793503/5000000000) ≤ rr 21 σ t ∧ rr 21 σ t ≤ (90285753/10000000000) := imul_nn (26793503/5000000000) (90285753/10000000000) hp21 hc21 (by norm_num)
  have hi21 : (-880459027/5000000000) ≤ ii 21 σ t ∧ ii 21 σ t ≤ (-869271499/5000000000) := imul_px (-880459027/5000000000) (-869271499/5000000000) hp21 hs21 (by norm_num)
  have hS21 : (-506995861/2500000000) ≤ SR 21 σ t ∧ SR 21 σ t ≤ (-1245855919/10000000000) := SR_step 20 hS20 hr21 (by norm_num)
  have hI21 : (-88982997/5000000000) ≤ SI 21 σ t ∧ SI 21 σ t ≤ (646092311/10000000000) := SI_step 20 hI20 hi21 (by norm_num)
  have e1 := imul_nx (53046209/1000000000) (871399137/10000000000) hM hS21 (by norm_num)
  have e2 := imul_px (-2482138991/10000000000) (225280527/250000000) hT hI21 (by norm_num)
  have e3 := icmul (562663563/5000000000) (1896000813/10000000000) (((21:ℕ)):ℝ) (by positivity) hr21 (by norm_num)
  have hPR : (-33053991/400000000) ≤ PRe 21 σ t ∧ PRe 21 σ t ≤ (1177862103/1000000000) := iadd (-33053991/400000000) (1177862103/1000000000) (iadd (-1951676901/10000000000) (9882620217/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-28284823777/10000000000) (-17368071003/10000000000) hT hS21 (by norm_num)
  have f2 := imul_nx (-27761779/1000000000) (19117441/2500000000) hM hI21 (by norm_num)
  have f3 := icmul (-18489639567/5000000000) (-18254701479/5000000000) (((21:ℕ)):ℝ) (by positivity) hi21 (by norm_num)
  have hPI : (8148109417/10000000000) ≤ PIm 21 σ t ∧ PIm 21 σ t ≤ (19888825921/10000000000) := isub (8148109417/10000000000) (19888825921/10000000000) (isub (-28361293541/10000000000) (-17090453213/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (73/128) ≤ σ ∧ σ ≤ (147/256) := ⟨h1, h2⟩
  have h2s : (9/64) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (19/128) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-1939733/500000000) (-11408171/5000000000) hM hr21 (by norm_num)
  have u2 := imul_px (-24559991843/10000000000) (-24236460871/10000000000) hT hi21 (by norm_num)
  have hY := iadd (-24598786503/10000000000) (-24259277213/10000000000) u1 u2 (by norm_num)
  have v1 := imul_nn (186759743/2500000000) (62961969/500000000) hT hr21 (by norm_num)
  have v2 := imul_nx (74023901/1000000000) (756644477/10000000000) hM hi21 (by norm_num)
  have hYI := isub (-1921101/2000000000) (51900037/1000000000) v1 v2 (by norm_num)
  have hm := imul_py (-154209137/625000000) (-2428283691/10000000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-60866547823/312500000) (-243231518939/1250000000) hm hsq (by norm_num)
  have hwi := imul_nn (1960407257/1000000000) (20702972413/10000000000) hT h2s (by norm_num)
  have g1 := imul_py (-17585222729/10000000000) (-10427239091/10000000000) hw hr21 (by norm_num)
  have g2 := imul_px (-364562379/1000000000) (-3408252309/10000000000) hwi hi21 (by norm_num)
  have hZ := iadd (-21230846519/10000000000) (-69177457/50000000) g1 g2 (by norm_num)
  have g3 := imul_nn (21010471/2000000000) (93459173/5000000000) hwi hr21 (by norm_num)
  have g4 := imul_nx (67658952663/2000000000) (85744802357/2500000000) hw hi21 (by norm_num)
  have hZI := isub (-342874157073/10000000000) (-338107844969/10000000000) g3 g4 (by norm_num)
  have hPR2 : (140237993/125000000) ≤ PRe2 21 σ t ∧ PRe2 21 σ t ≤ (24023111539/10000000000) := PRe2_encl 21 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (6527997497/10000000000) ≤ PIm2 21 σ t ∧ PIm2 21 σ t ≤ (18551930877/10000000000) := PIm2_encl 21 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (140237993/125000000)^2 ≤ PRe2 21 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (6527997497/10000000000)^2 ≤ PIm2 21 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 21 σ t (73/128) (147/256) (7141/512) (369447/2097152) (140237993/125000000) (6527997497/10000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp21.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile7 (σ t : ℝ) (h1 : (147/256) ≤ σ) (h2 : σ ≤ (37/64)) (h3 : (57101/4096) ≤ t) (h4 : t ≤ (7141/512)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (57101/4096) ≤ t ∧ t ≤ (7141/512) := ⟨h3, h4⟩
  have hM : (-109/256) ≤ σ - 1 ∧ σ - 1 ≤ (-27/64) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11237943/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11268417/16777216) := rpow_mid 2 (by norm_num) rp158 rp159 h1 h2
  have hx2r : (19789698578550129207/2048000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (2474882008192457797/256000000000000000) := imul_nn (19789698578550129207/2048000000000000000) (2474882008192457797/256000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (3543503/1048576) (3548721/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (3463/1024) (2609/1048576) (by norm_num) hx2
  have hc2r : (-4859360707/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9706850857/10000000000) := cos_encl2 _ (3463/1024) (isub (-4859360707/5000000000) (-9706850857/10000000000) (imul_py (-9712801169/10000000000) (-4856385551/5000000000) pt98.1 hd2.1 (by norm_num)) (imul_nx (-1184049/2000000000) (1184049/2000000000) pt98.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-2403556077/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1177607581/5000000000) := sin_encl2 _ (3463/1024) (iadd (-2403556077/10000000000) (-1177607581/5000000000) (imul_py (-2379389303/10000000000) (-148711371/625000000) pt98.2 hd2.1 (by norm_num)) (imul_nx (-12083387/5000000000) (12083387/5000000000) pt98.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-4859360707/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-9706850857/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-2403556077/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-1177607581/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-1305515833/2000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-6501974859/10000000000) := imul_px (-1305515833/2000000000) (-6501974859/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (-807174211/5000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-1577602251/10000000000) := imul_px (-807174211/5000000000) (-1577602251/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (694484167/2000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (3498025141/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-807174211/5000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-1577602251/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (8889637/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4463937/8388608) := rpow_mid 3 (by norm_num) rp160 rp161 h1 h2
  have hx3r : (31365930147592265489/2048000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (7845190353385321859/512000000000000000) := imul_nn (31365930147592265489/2048000000000000000) (7845190353385321859/512000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (1441065/524288) (1445079/524288) hx3r (by norm_num)
  have hd3 := dtrig _ (5637/2048) (2007/524288) (by norm_num) hx3
  have hc3r : (-9266837869/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-288678831/312500000) := cos_encl2 _ (5637/2048) (isub (-9266837869/10000000000) (-288678831/312500000) (imul_py (-9252314127/10000000000) (-4626123167/5000000000) pt99.1 hd3.1 (by norm_num)) (imul_px (-7261871/5000000000) (7261871/5000000000) pt99.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (3758586483/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (3829450903/10000000000) := sin_encl2 _ (5637/2048) (iadd (3758586483/10000000000) (3829450903/10000000000) (imul_nn (3794004793/10000000000) (3794032593/10000000000) pt99.2 hd3.1 (by norm_num)) (imul_nx (-3541831/1000000000) (3541831/1000000000) pt99.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-9266837869/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-288678831/312500000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (3758586483/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (3829450903/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-986256133/2000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-4894733461/10000000000) := imul_px (-986256133/2000000000) (-4894733461/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (1991538373/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (2037814567/10000000000) := imul_nn (1991538373/10000000000) (2037814567/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (-145885983/1000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-8729427/62500000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (377189951/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (115053079/2500000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (7527553/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (473027/1048576) := rpow_mid 4 (by norm_num) rp162 rp163 h1 h2
  have hx4r : (39579397157126810379/2048000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (494976401638174499/25600000000000000) := imul_nn (39579397157126810379/2048000000000000000) (494976401638174499/25600000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (499457/1048576) (509183/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (985/2048) (4863/1048576) (by norm_num) hx4
  have hc4r : (8843975077/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (2221745293/2500000000) := cos_encl2 _ (985/2048) (isub (8843975077/10000000000) (2221745293/2500000000) (imul_nn (8865430453/10000000000) (2216381449/2500000000) pt100.1 hd4.1 (by norm_num)) (imul_px (-1340961/625000000) (1340961/625000000) pt100.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (2292556447/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4667394269/10000000000) := sin_encl2 _ (985/2048) (iadd (2292556447/5000000000) (4667394269/10000000000) (imul_nn (925245741/2000000000) (2313139229/5000000000) pt100.2 hd4.1 (by norm_num)) (imul_px (-41115811/10000000000) (41115811/10000000000) pt100.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (8843975077/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (2221745293/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (2292556447/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (4667394269/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (3968089289/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (4009038967/10000000000) := imul_nn (3968089289/10000000000) (4009038967/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (102861763/500000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (2105525503/10000000000) := imul_nn (102861763/500000000) (2105525503/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (2509229459/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (2612330647/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (2434425211/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (2565737819/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (6616491/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (416139/1048576) := rpow_mid 5 (by norm_num) rp164 rp165 h1 h2
  have hx5r : (91900514237846268867/4096000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1149299613269826359/51200000000000000) := imul_nn (91900514237846268867/4096000000000000000) (1149299613269826359/51200000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3761099/1048576) (3772469/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (7357/2048) (5685/1048576) (by norm_num) hx5
  have hc5r : (-4512536389/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8977708359/10000000000) := cos_encl2 _ (7357/2048) (isub (-4512536389/5000000000) (-8977708359/10000000000) (imul_py (-9001456717/10000000000) (-450066221/500000000) pt101.1 hd5.1 (by norm_num)) (imul_nx (-23616061/10000000000) (23616061/10000000000) pt101.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-4404692563/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4307023253/10000000000) := sin_encl2 _ (7357/2048) (iadd (-4404692563/10000000000) (-4307023253/10000000000) (imul_py (-2177944959/5000000000) (-2177912949/5000000000) pt101.2 hd5.1 (by norm_num)) (imul_nx (-9760529/2000000000) (9760529/2000000000) pt101.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-4512536389/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-8977708359/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-4404692563/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-4307023253/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-3581700097/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-1770285563/5000000000) := imul_px (-3581700097/10000000000) (-1770285563/5000000000) hp5 hc5 (by norm_num)
  have hi5 : (-218506379/1250000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-1698576247/10000000000) := imul_px (-218506379/1250000000) (-1698576247/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (-536235319/5000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-928240479/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (686374179/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (216790393/2500000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (2977289/8388608) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (2998203/8388608) := rpow_mid 6 (by norm_num) rp166 rp167 h1 h2
  have hx6r : (102311257452337836221/4096000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (2558990873952779249/102400000000000000) := imul_nn (102311257452337836221/4096000000000000000) (2558990873952779249/102400000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (6426487/1048576) (6439049/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (3141/512) (6281/1048576) (by norm_num) hx6
  have hc6r : (4940512411/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9898917807/10000000000) := cos_encl2 _ (3141/512) (isub (4940512411/5000000000) (9898917807/10000000000) (imul_nn (9889882599/10000000000) (989006003/1000000000) pt102.1 hd6.1 (by norm_num)) (imul_nx (-8857777/10000000000) (8857777/10000000000) pt102.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-1537995481/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-354871367/2500000000) := sin_encl2 _ (3141/512) (iadd (-1537995481/10000000000) (-354871367/2500000000) (imul_py (-73937687/500000000) (-1478727209/10000000000) pt102.2 hd6.1 (by norm_num)) (imul_px (-59241741/10000000000) (59241741/10000000000) pt102.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (4940512411/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (9898917807/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-1537995481/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-354871367/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (1753489167/5000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (3538008341/10000000000) := imul_nn (1753489167/5000000000) (3538008341/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (-274850289/5000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-503804501/10000000000) := imul_px (-274850289/5000000000) (-503804501/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (152156731/625000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (1304883931/5000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (136673601/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (363357071/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (5446875/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (686055/2097152) := rpow_mid 7 (by norm_num) rp168 rp169 h1 h2
  have hx7r : (111113415421154095279/4096000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (3473936093602588191/128000000000000000) := imul_nn (111113415421154095279/4096000000000000000) (3473936093602588191/128000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (1045721/524288) (1052455/524288) hx7r (by norm_num)
  have hd7 := dtrig _ (2049/1024) (3367/524288) (by norm_num) hx7
  have hc7r : (-2114357791/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2055945447/5000000000) := cos_encl2 _ (2049/1024) (isub (-2114357791/5000000000) (-2055945447/5000000000) (imul_py (-2085173119/5000000000) (-2085130119/5000000000) pt103.1 hd7.1 (by norm_num)) (imul_px (-912021/156250000) (912021/156250000) pt103.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (906193643/1000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (9115688143/10000000000) := sin_encl2 _ (2049/1024) (iadd (906193643/1000000000) (9115688143/10000000000) (imul_nn (9088718573/10000000000) (4544453/5000000) pt103.2 hd7.1 (by norm_num)) (imul_nx (-26782143/10000000000) (26782143/10000000000) pt103.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-2114357791/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-2055945447/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (906193643/1000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (9115688143/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-691683643/5000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-1334962589/10000000000) := imul_px (-691683643/5000000000) (-1334962589/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (735509917/2500000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (1491037233/5000000000) := imul_nn (735509917/2500000000) (1491037233/5000000000) hp7 hs7 (by norm_num)
  have hS7 : (105114041/1000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (1274805273/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (3078713269/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (3345431537/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (157569/524288) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (5083337/16777216) := rpow_mid 8 (by norm_num) rp170 rp171 h1 h2
  have hx8r : (118738191471406926001/4096000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (14849292049142071507/512000000000000000) := imul_nn (118738191471406926001/4096000000000000000) (14849292049142071507/512000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (4043097/1048576) (4057767/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (7911/2048) (7335/1048576) (by norm_num) hx8
  have hc8r : (-188908139/250000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-373188253/500000000) := cos_encl2 _ (7911/2048) (isub (-188908139/250000000) (-373188253/500000000) (imul_py (-234691787/312500000) (-1877488359/2500000000) pt104.1 hd8.1 (by norm_num)) (imul_nx (-5773547/1250000000) (5773547/1250000000) pt104.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-3327700463/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-102346399/156250000) := sin_encl2 _ (7911/2048) (iadd (-3327700463/5000000000) (-102346399/156250000) (imul_py (-3301433003/5000000000) (-825338057/1250000000) pt104.2 hd8.1 (by norm_num)) (imul_nx (-1313373/250000000) (1313373/250000000) pt104.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-188908139/250000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-373188253/500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-3327700463/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-102346399/156250000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-2289494831/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-560788153/2500000000) := imul_px (-2289494831/10000000000) (-560788153/2500000000) hp8 hc8 (by norm_num)
  have hi8 : (-2016523229/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-1968581511/10000000000) := imul_px (-2016523229/10000000000) (-1968581511/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (-1238354421/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-968347339/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (26554751/250000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (688425013/5000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (588787/2097152) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (4750903/16777216) := rpow_mid 9 (by norm_num) rp172 rp173 h1 h2
  have hx9r : (31365930147605512921/1024000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (15690380706764309651/512000000000000000) := imul_nn (31365930147605512921/1024000000000000000) (15690380706764309651/512000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (2815/512) (5645/1024) hx9r (by norm_num)
  have hd9 := dtrig _ (11275/2048) (15/2048) (by norm_num) hx9
  have hc9r : (7072903689/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (3587943181/5000000000) := cos_encl2 _ (11275/2048) (isub (7072903689/10000000000) (3587943181/5000000000) (imul_nn (3562149739/5000000000) (7124490573/10000000000) pt105.1 hd9.1 (by norm_num)) (imul_nx (-51395789/10000000000) (51395789/10000000000) pt105.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-44183873/62500000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3482434403/5000000000) := sin_encl2 _ (11275/2048) (iadd (-44183873/62500000) (-3482434403/5000000000) (imul_py (-438577397/625000000) (-3508525067/5000000000) pt105.2 hd9.1 (by norm_num)) (imul_px (-3261333/625000000) (3261333/625000000) pt105.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (7072903689/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (3587943181/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-44183873/62500000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-3482434403/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (124109797/625000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (2032037977/10000000000) := imul_nn (124109797/625000000) (2032037977/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (-100094459/500000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-977712681/5000000000) := imul_px (-100094459/500000000) (-977712681/5000000000) hp9 hs9 (by norm_num)
  have hS9 : (747402331/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (531845319/5000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-46984957/500000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-72321917/1250000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (1107987/4194304) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (1117999/4194304) := rpow_mid 10 (by norm_num) rp174 rp175 h1 h2
  have hx10r : (13147991139499957411/409600000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (8221380074538426129/256000000000000000) := imul_nn (13147991139499957411/409600000000000000) (8221380074538426129/256000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (716867/1048576) (733117/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (177/256) (8125/1048576) (by norm_num) hx10
  have hc10r : (956732903/1250000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (3876453979/5000000000) := cos_encl2 _ (177/256) (isub (956732903/1250000000) (3876453979/5000000000) (imul_nn (7703269959/10000000000) (7703501223/10000000000) pt106.1 hd10.1 (by norm_num)) (imul_px (-9881347/2000000000) (9881347/2000000000) pt106.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (3158164187/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (804487819/1250000000) := sin_encl2 _ (177/256) (iadd (3158164187/5000000000) (804487819/1250000000) (imul_nn (3188009877/5000000000) (1594052793/2500000000) pt106.2 hd10.1 (by norm_num)) (imul_px (-2984569/500000000) (2984569/500000000) pt106.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (956732903/1250000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (3876453979/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (3158164187/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (804487819/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (252735047/1250000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (2066551053/10000000000) := imul_nn (252735047/1250000000) (2066551053/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (834275451/5000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (1715500979/10000000000) := imul_nn (834275451/5000000000) (1715500979/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (2769282707/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (3130241691/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (364425881/5000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (1136925643/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1048587/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4233825/16777216) := rpow_mid 11 (by norm_num) rp176 rp177 h1 h2
  have hx11r : (68461108986003139417/2048000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (17123370143059537083/512000000000000000) := imul_nn (68461108986003139417/2048000000000000000) (17123370143059537083/512000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (2109605/1048576) (2126683/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (4137/2048) (8539/1048576) (by norm_num) hx11
  have hc11r : (-35328113/80000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-170766427/400000000) := cos_encl2 _ (4137/2048) (isub (-35328113/80000000) (-170766427/400000000) (imul_py (-4342659397/10000000000) (-4342515403/10000000000) pt107.1 hd11.1 (by norm_num)) (imul_px (-9169341/1250000000) (9169341/1250000000) pt107.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (8972184297/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (4521605611/5000000000) := sin_encl2 _ (4137/2048) (iadd (8972184297/10000000000) (4521605611/5000000000) (imul_nn (9007548419/10000000000) (90078471/100000000) pt107.2 hd11.1 (by norm_num)) (imul_nx (-17682061/5000000000) (17682061/5000000000) pt107.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-35328113/80000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-170766427/400000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (8972184297/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (4521605611/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-22288121/200000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-213460273/2000000000) := imul_px (-22288121/200000000) (-213460273/2000000000) hp11 hc11 (by norm_num)
  have hi11 : (560767401/2500000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (71315791/312500000) := imul_nn (560767401/2500000000) (71315791/312500000) hp11 hs11 (by norm_num)
  have hS11 : (1654876657/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (1031470163/5000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (1485960683/5000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (683806191/2000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (3988577/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (2013743/8388608) := rpow_mid 12 (by norm_num) rp178 rp179 h1 h2
  have hx12r : (141890654609491084363/4096000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (17744718386142484913/512000000000000000) := imul_nn (141890654609491084363/4096000000000000000) (17744718386142484913/512000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (845431/262144) (849801/262144) hx12r (by norm_num)
  have hd12 := dtrig _ (3311/1024) (2185/262144) (by norm_num) hx12
  have hc12r : (-9965529453/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-388668/390625) := cos_encl2 _ (3311/1024) (isub (-9965529453/10000000000) (-388668/390625) (imul_py (-9957888081/10000000000) (-2489385543/2500000000) pt108.1 hd12.1 (by norm_num)) (imul_nx (-1910343/2500000000) (1910343/2500000000) pt108.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-9997689/100000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-833736797/10000000000) := sin_encl2 _ (3311/1024) (iadd (-9997689/100000000) (-833736797/10000000000) (imul_py (-229192193/2500000000) (-36669477/400000000) pt108.2 hd12.1 (by norm_num)) (imul_nx (-1296877/156250000) (1296877/156250000) pt108.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-9965529453/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-388668/390625) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-9997689/100000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-833736797/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-299036729/1250000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-2365466683/10000000000) := imul_px (-299036729/1250000000) (-2365466683/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (-60000349/2500000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-198210681/10000000000) := imul_px (-60000349/2500000000) (-198210681/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (-29496687/400000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-302526357/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (273191997/1000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (1610410137/5000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (952053/4194304) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (961641/4194304) := rpow_mid 13 (by norm_num) rp180 rp181 h1 h2
  have hx13r : (146461173260357663499/4096000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (1831630336163921263/51200000000000000) := imul_nn (146461173260357663499/4096000000000000000) (1831630336163921263/51200000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (2275991/524288) (2284905/524288) hx13r (by norm_num)
  have hd13 := dtrig _ (2227/512) (4457/524288) (by norm_num) hx13
  have hc13r : (-1814110233/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1734568581/5000000000) := cos_encl2 _ (2227/512) (isub (-1814110233/5000000000) (-1734568581/5000000000) (imul_py (-354874293/1000000000) (-1774307349/5000000000) pt109.1 hd13.1 (by norm_num)) (imul_nx (-2483673/312500000) (2483673/312500000) pt109.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-4689654157/5000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9318634387/10000000000) := sin_encl2 _ (2227/512) (iadd (-4689654157/5000000000) (-9318634387/10000000000) (imul_py (-4674570131/5000000000) (-9348802439/10000000000) pt109.2 hd13.1 (by norm_num)) (imul_nx (-7542013/2500000000) (7542013/2500000000) pt109.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-1814110233/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-1734568581/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-4689654157/5000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-9318634387/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-166370657/2000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-157489893/2000000000) := imul_px (-166370657/2000000000) (-157489893/2000000000) hp13 hc13 (by norm_num)
  have hi13 : (-1075211457/5000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-1057605007/5000000000) := imul_px (-1075211457/5000000000) (-1057605007/5000000000) hp13 hs13 (by norm_num)
  have hS13 : (-78463523/500000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-544987911/5000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (18171783/312500000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (55280513/500000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (912125/4194304) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (3686311/16777216) := rpow_mid 14 (by norm_num) rp182 rp183 h1 h2
  have hx14r : (1883660157228841079/51200000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (2355688548848617679/64000000000000000) := imul_nn (1883660157228841079/51200000000000000) (2355688548848617679/64000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (2817477/524288) (2826811/524288) hx14r (by norm_num)
  have hd14 := dtrig _ (689/128) (4667/524288) (by norm_num) hx14
  have hc14r : (6143183567/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (3141464087/5000000000) := cos_encl2 _ (689/128) (isub (6143183567/10000000000) (3141464087/5000000000) (imul_nn (6212932789/10000000000) (776647369/1250000000) pt110.1 hd14.1 (by norm_num)) (imul_nx (-34874611/5000000000) (34874611/5000000000) pt110.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-7890893169/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1944992077/2500000000) := sin_encl2 _ (689/128) (iadd (-7890893169/10000000000) (-1944992077/2500000000) (imul_py (-7835585959/10000000000) (-3917637759/5000000000) pt110.2 hd14.1 (by norm_num)) (imul_px (-5530721/1000000000) (5530721/1000000000) pt110.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (6143183567/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (3141464087/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-7890893169/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-1944992077/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (1335943057/10000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (1380492881/10000000000) := imul_nn (1335943057/10000000000) (1380492881/10000000000) hp14 hc14 (by norm_num)
  have hi14 : (-433449243/2500000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-1691890619/10000000000) := imul_px (-433449243/2500000000) (-1691890619/10000000000) hp14 hs14 (by norm_num)
  have hS14 : (-233327403/10000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (290517059/10000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-288074979/2500000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (-586280359/10000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (1752919/8388608) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (1771563/8388608) := rpow_mid 15 (by norm_num) rp184 rp185 h1 h2
  have hx15r : (154632374533083675371/4096000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (75539790961239319/2000000000000000) := imul_nn (154632374533083675371/4096000000000000000) (75539790961239319/2000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 6 (55499/1048576) (74549/1048576) hx15r (by norm_num)
  have hd15 := dtrig _ (127/2048) (9525/1048576) (by norm_num) hx15
  have hc15r : (1994947547/2000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (4993204137/5000000000) := cos_encl2 _ (127/2048) (isub (1994947547/2000000000) (4993204137/5000000000) (imul_nn (4990183557/5000000000) (1996155779/2000000000) pt111.1 hd15.1 (by norm_num)) (imul_px (-5629379/10000000000) (5629379/10000000000) pt111.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (264515689/5000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (142076541/2000000000) := sin_encl2 _ (127/2048) (iadd (264515689/5000000000) (142076541/2000000000) (imul_nn (619694257/10000000000) (309859913/5000000000) pt111.2 hd15.1 (by norm_num)) (imul_px (-90662879/10000000000) (90662879/10000000000) pt111.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (1994947547/2000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (4993204137/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (264515689/5000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (142076541/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (130272711/625000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (1054498637/5000000000) := imul_nn (130272711/625000000) (1054498637/5000000000) hp15 hc15 (by norm_num)
  have hi15 : (110548633/10000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (150023427/10000000000) := imul_nn (110548633/10000000000) (150023427/10000000000) hp15 hs15 (by norm_num)
  have hS15 : (1851035973/10000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (2399514333/10000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-1041751283/10000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-109064233/2500000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (3377441/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (3414223/16777216) := rpow_mid 16 (by norm_num) rp186 rp187 h1 h2
  have hx16r : (79158794314280058521/2048000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (4949764016380166829/128000000000000000) := imul_nn (79158794314280058521/2048000000000000000) (4949764016380166829/128000000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (499457/524288) (509183/524288) hx16r (by norm_num)
  have hd16 := dtrig _ (985/1024) (4863/524288) (by norm_num) hx16
  have hc16r : (5643178213/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (2897797401/5000000000) := cos_encl2 _ (985/1024) (isub (5643178213/10000000000) (2897797401/5000000000) (imul_nn (5719263489/10000000000) (2859754763/5000000000) pt112.1 hd16.1 (by norm_num)) (imul_px (-19021319/2500000000) (19021319/2500000000) pt112.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (8149474391/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (8255929149/10000000000) := sin_encl2 _ (985/1024) (iadd (8149474391/10000000000) (8255929149/10000000000) (imul_nn (4101262669/5000000000) (4101439101/5000000000) pt112.2 hd16.1 (by norm_num)) (imul_px (-53050947/10000000000) (53050947/10000000000) pt112.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (5643178213/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (2897797401/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (8149474391/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (8255929149/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (568017407/5000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (73714007/625000000) := imul_nn (568017407/5000000000) (73714007/625000000) hp16 hc16 (by norm_num)
  have hi16 : (1640580233/10000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (1680110883/10000000000) := imul_nn (1640580233/10000000000) (1680110883/10000000000) hp16 hs16 (by norm_num)
  have hS16 : (2987070787/10000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (715787689/2000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (11976579/200000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (1243853951/10000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (815279/4194304) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (3297413/16777216) := rpow_mid 17 (by norm_num) rp188 rp189 h1 h2
  have hx17r : (40444828789725078719/1024000000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (20231976489911829651/512000000000000000) := imul_nn (40444828789725078719/1024000000000000000) (20231976489911829651/512000000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (1885111/1048576) (1904713/1048576) hx17r (by norm_num)
  have hd17 := dtrig _ (3701/2048) (9801/1048576) (by norm_num) hx17
  have hc17r : (-97290351/400000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2250413567/10000000000) := cos_encl2 _ (3701/2048) (isub (-97290351/400000000) (-2250413567/10000000000) (imul_py (-2341387311/10000000000) (-2341285031/10000000000) pt113.1 hd17.1 (by norm_num)) (imul_px (-11358933/1250000000) (11358933/1250000000) pt113.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (1939944483/2000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (9743916821/10000000000) := sin_encl2 _ (3701/2048) (iadd (1939944483/2000000000) (9743916821/10000000000) (imul_nn (4860803637/5000000000) (4861015981/5000000000) pt113.2 hd17.1 (by norm_num)) (imul_nx (-21884859/10000000000) (21884859/10000000000) pt113.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (-97290351/400000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-2250413567/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (1939944483/2000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (9743916821/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (-47803889/1000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-109357531/2500000000) := imul_px (-47803889/1000000000) (-109357531/2500000000) hp17 hc17 (by norm_num)
  have hi17 : (235676169/1250000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (478770107/2500000000) := imul_nn (235676169/1250000000) (478770107/2500000000) hp17 hs17 (by norm_num)
  have hS17 : (2509031897/10000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (3141508321/10000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (1242119151/5000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (3158934379/10000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (3155115/16777216) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (99717/524288) := rpow_mid 18 (by norm_num) rp190 rp191 h1 h2
  have hx18r : (20630389718446898203/512000000000000000) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (1032007236157145273/25600000000000000) := imul_nn (20630389718446898203/512000000000000000) (1032007236157145273/25600000000000000) hT hL18 (by norm_num)
  have hx18 := ared 6 (2720351/1048576) (2740641/1048576) hx18r (by norm_num)
  have hd18 := dtrig _ (5333/2048) (10145/1048576) (by norm_num) hx18
  have hc18r : (-4319500769/5000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-426975721/500000000) := cos_encl2 _ (5333/2048) (isub (-4319500769/5000000000) (-426975721/500000000) (imul_py (-4294729493/5000000000) (-2147264243/2500000000) pt114.1 hd18.1 (by norm_num)) (imul_px (-6192819/1250000000) (6192819/1250000000) pt114.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18r : (1259330141/2500000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (2601883353/5000000000) := sin_encl2 _ (5333/2048) (iadd (1259330141/2500000000) (2601883353/5000000000) (imul_nn (5120423803/10000000000) (5120663467/10000000000) pt114.2 hd18.1 (by norm_num)) (imul_nx (-83103239/10000000000) (83103239/10000000000) pt114.1 hd18.2 (by norm_num)) (by norm_num))
  have hc18 : (-4319500769/5000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-426975721/500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc18r; exact hc18r
  have hs18 : (1259330141/2500000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (2601883353/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs18r; exact hs18r
  have hr18 : (-82154781/500000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-1605936887/10000000000) := imul_px (-82154781/500000000) (-1605936887/10000000000) hp18 hc18 (by norm_num)
  have hi18 : (94731603/1000000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (247432711/2500000000) := imul_nn (94731603/1000000000) (247432711/2500000000) hp18 hs18 (by norm_num)
  have hS18 : (865936277/10000000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (767785717/5000000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (857888583/2500000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (4148665223/10000000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (3058019/16777216) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (3093399/16777216) := rpow_mid 19 (by norm_num) rp192 rp193 h1 h2
  have hx19r : (168130410149329158399/4096000000000000000) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (2628279843779243297/64000000000000000) := imul_nn (168130410149329158399/4096000000000000000) (2628279843779243297/64000000000000000) hT hL19 (by norm_num)
  have hx19 := ared 6 (1755343/524288) (1765681/524288) hx19r (by norm_num)
  have hd19 := dtrig _ (6877/2048) (5169/524288) (by norm_num) hx19
  have hc19r : (-2447026399/2500000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9745308933/10000000000) := cos_encl2 _ (6877/2048) (isub (-2447026399/2500000000) (-9745308933/10000000000) (imul_py (-4883472303/5000000000) (-9766469923/10000000000) pt115.1 hd19.1 (by norm_num)) (imul_nx (-2116099/1000000000) (2116099/1000000000) pt115.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19r : (-280329657/1250000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-409989333/2000000000) := sin_encl2 _ (6877/2048) (iadd (-280329657/1250000000) (-409989333/2000000000) (imul_py (-1073172059/5000000000) (-2146239803/10000000000) pt115.2 hd19.1 (by norm_num)) (imul_nx (-48146569/5000000000) (48146569/5000000000) pt115.1 hd19.2 (by norm_num)) (by norm_num))
  have hc19 : (-2447026399/2500000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-9745308933/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc19r; exact hc19r
  have hs19 : (-280329657/1250000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-409989333/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs19r; exact hs19r
  have hr19 : (-360948039/2000000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-1776298277/10000000000) := imul_px (-360948039/2000000000) (-1776298277/10000000000) hp19 hc19 (by norm_num)
  have hi19 : (-82699917/2000000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-373648157/10000000000) := imul_px (-82699917/2000000000) (-373648157/10000000000) hp19 hs19 (by norm_num)
  have hS19 : (-469401959/5000000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (-240726843/10000000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (3018054747/10000000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (1887508533/5000000000) := SI_step 18 hI18 hi19 (by norm_num)
  have hL20 := logb20
  have hp20 : (742167/4194304) ≤ (((20:ℕ)):ℝ)^(-σ) ∧ (((20:ℕ)):ℝ)^(-σ) ≤ (93863/524288) := rpow_mid 20 (by norm_num) rp196 rp197 h1 h2
  have hx20r : (171059308552152650949/4096000000000000000) ≤ t * Real.log (((20:ℕ)):ℝ) ∧ t * Real.log (((20:ℕ)):ℝ) ≤ (21392524165455448067/512000000000000000) := imul_nn (171059308552152650949/4096000000000000000) (21392524165455448067/512000000000000000) hT hL20 (by norm_num)
  have hx20 := ared 6 (2130347/524288) (2140757/524288) hx20r (by norm_num)
  have hd20 := dtrig _ (4171/1024) (5205/524288) (by norm_num) hx20
  have hc20r : (-3022394659/5000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-47081073/80000000) := cos_encl2 _ (4171/1024) (isub (-3022394659/5000000000) (-47081073/80000000) (imul_py (-5965108703/10000000000) (-298240737/500000000) pt116.1 hd20.1 (by norm_num)) (imul_nx (-15936123/2000000000) (15936123/2000000000) pt116.2 hd20.2 (by norm_num)) (by norm_num))
  have hs20r : (-8085270079/10000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7966434341/10000000000) := sin_encl2 _ (4171/1024) (iadd (-8085270079/10000000000) (-7966434341/10000000000) (imul_py (-8026049973/10000000000) (-8025654447/10000000000) pt116.2 hd20.1 (by norm_num)) (imul_nx (-29610053/5000000000) (29610053/5000000000) pt116.1 hd20.2 (by norm_num)) (by norm_num))
  have hc20 : (-3022394659/5000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ≤ (-47081073/80000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc20r; exact hc20r
  have hs20 : (-8085270079/10000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ≤ (-7966434341/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs20r; exact hs20r
  have hr20 : (-270548849/2500000000) ≤ rr 20 σ t ∧ rr 20 σ t ≤ (-520676653/5000000000) := imul_px (-270548849/2500000000) (-520676653/5000000000) hp20 hc20 (by norm_num)
  have hi20 : (-57900063/400000000) ≤ ii 20 σ t ∧ ii 20 σ t ≤ (-140963189/1000000000) := imul_px (-57900063/400000000) (-140963189/1000000000) hp20 hs20 (by norm_num)
  have hS20 : (-1010499657/5000000000) ≤ SR 20 σ t ∧ SR 20 σ t ≤ (-1282080149/10000000000) := SR_step 19 hS19 hr20 (by norm_num)
  have hI20 : (392638293/2500000000) ≤ SI 20 σ t ∧ SI 20 σ t ≤ (295673147/1250000000) := SI_step 19 hI19 hi20 (by norm_num)
  have e1 := imul_nx (270438781/5000000000) (172100723/2000000000) hM hS20 (by norm_num)
  have e2 := imul_nn (43789139/20000000) (8247663839/2500000000) hT hI20 (by norm_num)
  have e3 := icmul (-270548849/125000000) (-520676653/250000000) (((20:ℕ)):ℝ) (by positivity) hr20 (by norm_num)
  have hPR : (395769571/5000000000) ≤ PRe 20 σ t ∧ PRe 20 σ t ≤ (13024092851/10000000000) := iadd (395769571/5000000000) (13024092851/10000000000) (iadd (11217723531/5000000000) (33851158971/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-28187414261/10000000000) (-8936530589/5000000000) hT hS20 (by norm_num)
  have f2 := imul_py (-1007136657/10000000000) (-662577119/10000000000) hM hI20 (by norm_num)
  have f3 := icmul (-57900063/20000000) (-140963189/50000000) (((20:ℕ)):ℝ) (by positivity) hi20 (by norm_num)
  have hPI : (333900329/5000000000) ≤ PIm 20 σ t ∧ PIm 20 σ t ≤ (12084106979/10000000000) := isub (333900329/5000000000) (12084106979/10000000000) (isub (-13762418571/5000000000) (-16865924521/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (147/256) ≤ σ ∧ σ ≤ (37/64) := ⟨h1, h2⟩
  have h2s : (19/128) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (5/32) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (17572837/400000000) (460778509/10000000000) hM hr20 (by norm_num)
  have u2 := imul_px (-63089653/31250000) (-4912804599/2500000000) hT hi20 (by norm_num)
  have hY := iadd (-3949873607/2000000000) (-19190439887/10000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-15093666647/10000000000) (-7258583389/5000000000) hT hr20 (by norm_num)
  have v2 := imul_nx (594688453/10000000000) (61631903/1000000000) hM hi20 (by norm_num)
  have hYI := isub (-15709985677/10000000000) (-15111855231/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-615386963/2500000000) (-2422485351/10000000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-486930932999/2500000000) (-486461588293/2500000000) hm hsq (by norm_num)
  have hwi := imul_nn (20693187713/10000000000) (1089630127/500000000) hT h2s (by norm_num)
  have g1 := imul_nx (50657838321/2500000000) (42156353109/2000000000) hw hr20 (by norm_num)
  have g2 := imul_px (-63089653/200000000) (-291697773/1000000000) hwi hi20 (by norm_num)
  have hZ := iadd (99738435317/5000000000) (41572957563/2000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-1179192707/5000000000) (-2154891943/10000000000) hwi hr20 (by norm_num)
  have g4 := imul_nx (274292707247/10000000000) (281933316973/10000000000) hw hi20 (by norm_num)
  have hZI := isub (-284291702387/10000000000) (-27644759919/1000000000) g3 g4 (by norm_num)
  have hPR2 : (1402239089/1250000000) ≤ PRe2 20 σ t ∧ PRe2 20 σ t ≤ (2970610019/1250000000) := PRe2_encl 20 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (7039179513/10000000000) ≤ PIm2 20 σ t ∧ PIm2 20 σ t ≤ (9393617411/5000000000) := PIm2_encl 20 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (1402239089/1250000000)^2 ≤ PRe2 20 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (7039179513/10000000000)^2 ≤ PIm2 20 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 20 σ t (147/256) (37/64) (7141/512) (93863/524288) (1402239089/1250000000) (7039179513/10000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp20.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile8 (σ t : ℝ) (h1 : (37/64) ≤ σ) (h2 : σ ≤ (75/128)) (h3 : (14255/1024) ≤ t) (h4 : t ≤ (57047/4096)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (14255/1024) ≤ t ∧ t ≤ (57047/4096) := ⟨h3, h4⟩
  have hM : (-27/64) ≤ σ - 1 ∧ σ - 1 ≤ (-53/128) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2794313/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (2809487/4194304) := rpow_mid 2 (by norm_num) rp199 rp200 h1 h2
  have hx2r : (988081305886874457/102400000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (19770983604726948599/2048000000000000000) := imul_nn (988081305886874457/102400000000000000) (19770983604726948599/2048000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (882301/262144) (883587/262144) hx2r (by norm_num)
  have hd2 := dtrig _ (3449/1024) (643/262144) (by norm_num) hx2
  have hc2r : (-2437483289/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9738883777/10000000000) := cos_encl2 _ (3449/1024) (isub (-2437483289/2500000000) (-9738883777/10000000000) (imul_py (-2436105781/2500000000) (-9744393809/10000000000) pt198.1 hd2.1 (by norm_num)) (imul_nx (-344377/625000000) (344377/625000000) pt198.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-1135140237/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2222470491/10000000000) := sin_encl2 _ (3449/1024) (iadd (-1135140237/5000000000) (-2222470491/10000000000) (imul_py (-1123189431/5000000000) (-2246372103/10000000000) pt198.2 hd2.1 (by norm_num)) (imul_nx (-5975403/2500000000) (5975403/2500000000) pt198.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-2437483289/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-9738883777/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-1135140237/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-2222470491/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-6530835737/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-6488201509/10000000000) := imul_px (-6530835737/10000000000) (-6488201509/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (-1520710821/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-14806457/100000000) := imul_px (-1520710821/10000000000) (-14806457/100000000) hp2 hs2 (by norm_num)
  have hS2 : (3469164263/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (3511798491/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-1520710821/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-14806457/100000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (8813665/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4444821/8388608) := rpow_mid 3 (by norm_num) rp202 rp203 h1 h2
  have hx3r : (1566071817495062239/102400000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (62672535231700385953/4096000000000000000) := imul_nn (1566071817495062239/102400000000000000) (62672535231700385953/4096000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (2859779/1048576) (2867453/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (5593/2048) (3837/1048576) (by norm_num) hx3
  have hc3r : (-57395501/62500000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4577001953/5000000000) := cos_encl2 _ (5593/2048) (isub (-57395501/62500000) (-4577001953/5000000000) (imul_py (-4584336363/5000000000) (-458430567/500000000) pt201.1 hd3.1 (by norm_num)) (imul_px (-7303717/5000000000) (7303717/5000000000) pt201.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (3958344721/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (4025472351/10000000000) := sin_encl2 _ (5593/2048) (iadd (3958344721/10000000000) (4025472351/10000000000) (imul_nn (997973793/2500000000) (39919219/100000000) pt201.2 hd3.1 (by norm_num)) (imul_nx (-33550451/10000000000) (33550451/10000000000) pt201.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-57395501/62500000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-4577001953/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (3958344721/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (4025472351/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-4865889133/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-2404461021/5000000000) := imul_px (-4865889133/10000000000) (-2404461021/5000000000) hp3 hc3 (by norm_num)
  have hi3 : (1039729247/5000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (426590539/2000000000) := imul_nn (1039729247/5000000000) (426590539/2000000000) hp3 hs3 (by norm_num)
  have hS3 : (-139672487/1000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-1297123551/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (558747673/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (130461399/2000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (3723233/8388608) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (3763779/8388608) := rpow_mid 4 (by norm_num) rp205 rp206 h1 h2
  have hx4r : (1976162611775074629/102400000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (3954196720942856833/204800000000000000) := imul_nn (1976162611775074629/102400000000000000) (3954196720942856833/204800000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (470711/1048576) (480585/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (929/2048) (4937/1048576) (by norm_num) hx4
  have hc4r : (71743709/80000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9009328243/10000000000) := cos_encl2 _ (929/2048) (isub (71743709/80000000) (9009328243/10000000000) (imul_nn (4494298059/5000000000) (35954783/40000000) pt204.1 hd4.1 (by norm_num)) (imul_px (-20632493/10000000000) (20632493/10000000000) pt204.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (2169896301/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4424483951/10000000000) := sin_encl2 _ (929/2048) (iadd (2169896301/5000000000) (4424483951/10000000000) (imul_nn (438211399/1000000000) (4382162563/10000000000) pt204.2 hd4.1 (by norm_num)) (imul_px (-10580347/2500000000) (10580347/2500000000) pt204.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (71743709/80000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (9009328243/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (2169896301/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (4424483951/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (796075299/2000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (2021141079/5000000000) := imul_nn (796075299/2000000000) (2021141079/5000000000) hp4 hc4 (by norm_num)
  have hi4 : (1926190737/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (1985166047/10000000000) := imul_nn (1926190737/10000000000) (1985166047/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (20669213/80000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (2745158607/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (248493841/1000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (1318736521/5000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (6533817/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (413531/1048576) := rpow_mid 5 (by norm_num) rp208 rp209 h1 h2
  have hx5r : (4588507488346959117/204800000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (9181360459067887453/409600000000000000) := imul_nn (4588507488346959117/204800000000000000) (9181360459067887453/409600000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3727913/1048576) (3739095/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (1823/512) (5591/1048576) (by norm_num) hx5
  have hc5r : (-4578419757/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-911332799/1000000000) := cos_encl2 _ (1823/512) (isub (-4578419757/5000000000) (-911332799/1000000000) (imul_py (-9135148681/10000000000) (-9135018823/10000000000) pt207.1 hd5.1 (by norm_num)) (imul_nx (-21690833/10000000000) (21690833/10000000000) pt207.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-1029190491/2500000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-803857407/2000000000) := sin_encl2 _ (1823/512) (iadd (-1029190491/2500000000) (-803857407/2000000000) (imul_py (-2034026707/5000000000) (-813599117/2000000000) pt207.2 hd5.1 (by norm_num)) (imul_nx (-974171/200000000) (974171/200000000) pt207.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-4578419757/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-911332799/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-1029190491/2500000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-803857407/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-1805609227/5000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-1774573843/5000000000) := imul_px (-1805609227/5000000000) (-1774573843/5000000000) hp5 hc5 (by norm_num)
  have hi5 : (-811771723/5000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-78264731/500000000) := imul_px (-811771723/5000000000) (-78264731/500000000) hp5 hs5 (by norm_num)
  have hS5 : (-1027566829/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-803989079/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (215348741/2500000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (536089211/5000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (2935903/8388608) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (5954583/16777216) := rpow_mid 6 (by norm_num) rp211 rp212 h1 h2
  have hx6r : (5108306246766521971/204800000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (20442900488220725083/819200000000000000) := imul_nn (5108306246766521971/204800000000000000) (20442900488220725083/819200000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (6389059/1048576) (6401725/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (12491/2048) (6333/1048576) (by norm_num) hx6
  have hc6r : (9819846131/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9842133663/10000000000) := cos_encl2 _ (12491/2048) (isub (9819846131/10000000000) (9842133663/10000000000) (imul_nn (2457725061/2500000000) (196621591/200000000) pt210.1 hd6.1 (by norm_num)) (imul_nx (-11054113/10000000000) (11054113/10000000000) pt210.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-944821163/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1770856983/10000000000) := sin_encl2 _ (12491/2048) (iadd (-944821163/5000000000) (-1770856983/10000000000) (imul_py (-915133173/5000000000) (-1830232963/10000000000) pt210.2 hd6.1 (by norm_num)) (imul_px (-2968799/500000000) (2968799/500000000) pt210.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (9819846131/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (9842133663/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-944821163/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-1770856983/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (859204403/2500000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (1746588999/5000000000) := imul_nn (859204403/2500000000) (1746588999/5000000000) hp6 hc6 (by norm_num)
  have hi6 : (-5365387/80000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-154944191/2500000000) := imul_px (-5365387/80000000) (-154944191/2500000000) hp6 hs6 (by norm_num)
  have hS6 : (2409250783/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (2689188919/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (190721589/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (226200829/5000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (5364695/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (170215/524288) := rpow_mid 7 (by norm_num) rp214 rp215 h1 h2
  have hx7r : (5547789834954034529/204800000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (27752084068302317397/1024000000000000000) := imul_nn (5547789834954034529/204800000000000000) (27752084068302317397/1024000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (2050905/1048576) (2064551/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (4019/2048) (6823/1048576) (by norm_num) hx7
  have hc7r : (-3876876723/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3756509353/10000000000) := cos_encl2 _ (4019/2048) (isub (-3876876723/10000000000) (-3756509353/10000000000) (imul_py (-3816733439/10000000000) (-3816652637/10000000000) pt213.1 hd7.1 (by norm_num)) (imul_px (-15035821/2500000000) (15035821/2500000000) pt213.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (9217941929/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (4633903981/5000000000) := sin_encl2 _ (4019/2048) (iadd (9217941929/10000000000) (4633903981/5000000000) (imul_nn (2310694277/2500000000) (9242972783/10000000000) pt213.2 hd7.1 (by norm_num)) (imul_nx (-24835179/10000000000) (24835179/10000000000) pt213.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-3876876723/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-3756509353/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (9217941929/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (4633903981/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-314666067/2500000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-1201184209/10000000000) := imul_px (-314666067/2500000000) (-1201184209/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (294753593/1000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (3008880487/10000000000) := imul_nn (294753593/1000000000) (3008880487/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (230117303/2000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (148800471/1000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (3138257519/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (692256429/2000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (1240239/4194304) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (5042213/16777216) := rpow_mid 8 (by norm_num) rp217 rp218 h1 h2
  have hx8r : (5928487835326546751/204800000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (118625901628260433169/4096000000000000000) := imul_nn (5928487835326546751/204800000000000000) (118625901628260433169/4096000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (500025/131072) (501831/131072) hx8r (by norm_num)
  have hd8 := dtrig _ (7827/2048) (903/131072) (by norm_num) hx8
  have hc8r : (-390894767/500000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-773105163/1000000000) := cos_encl2 _ (7827/2048) (isub (-390894767/500000000) (-773105163/1000000000) (imul_py (-7774565737/10000000000) (-7774381233/10000000000) pt216.1 hd8.1 (by norm_num)) (imul_nx (-43329603/10000000000) (43329603/10000000000) pt216.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-6342927887/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6235655323/10000000000) := sin_encl2 _ (7827/2048) (iadd (-6342927887/10000000000) (-6235655323/10000000000) (imul_py (-3144683117/5000000000) (-393076061/625000000) pt216.2 hd8.1 (by norm_num)) (imul_nx (-53561653/10000000000) (53561653/10000000000) pt216.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-390894767/500000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-773105163/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-6342927887/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-6235655323/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-2349584909/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-1143020599/5000000000) := imul_px (-2349584909/10000000000) (-1143020599/5000000000) hp8 hc8 (by norm_num)
  have hi8 : (-1906299201/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-1843858461/10000000000) := imul_px (-1906299201/10000000000) (-1843858461/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (-599499197/5000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-99754561/1250000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (615979159/5000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (404355921/2500000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (2315065/8388608) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (4710301/16777216) := rpow_mid 9 (by norm_num) rp220 rp221 h1 h2
  have hx9r : (1566071817495723671/51200000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (125345070463350171217/4096000000000000000) := imul_nn (1566071817495723671/51200000000000000) (125345070463350171217/4096000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (2859779/524288) (2867453/524288) hx9r (by norm_num)
  have hd9 := dtrig _ (5593/1024) (3837/524288) (by norm_num) hx9
  have hc9r : (3379578573/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (6866484223/10000000000) := cos_encl2 _ (5593/1024) (isub (3379578573/5000000000) (6866484223/10000000000) (imul_nn (3406364729/5000000000) (6812911911/10000000000) pt219.1 hd9.1 (by norm_num)) (imul_nx (-6696539/1250000000) (6696539/1250000000) pt219.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-3684992681/5000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3635034389/5000000000) := sin_encl2 _ (5593/1024) (iadd (-3684992681/5000000000) (-3635034389/5000000000) (imul_py (-228753909/312500000) (-1829982263/2500000000) pt219.2 hd9.1 (by norm_num)) (imul_px (-24930137/5000000000) (24930137/5000000000) pt219.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (3379578573/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (6866484223/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-3684992681/5000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-3635034389/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (1865373627/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (385561079/2000000000) := imul_nn (1865373627/10000000000) (385561079/2000000000) hp9 hc9 (by norm_num)
  have hi9 : (-2069166269/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-2006373617/10000000000) := imul_px (-2069166269/10000000000) (-2006373617/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (666375233/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (1129768907/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-837207951/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-388949933/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (4352935/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (4431953/16777216) := rpow_mid 10 (by norm_num) rp223 rp224 h1 h2
  have hx10r : (656467010012335661/20480000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (65677785900041114043/2048000000000000000) := imul_nn (656467010012335661/20480000000000000) (65677785900041114043/2048000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (668681/1048576) (685047/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (661/1024) (8183/1048576) (by norm_num) hx10
  have hc10r : (7940751751/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (502180773/625000000) := cos_encl2 _ (661/1024) (isub (7940751751/10000000000) (502180773/625000000) (imul_nn (199692511/250000000) (7987943679/10000000000) pt222.1 hd10.1 (by norm_num)) (imul_px (-46948689/10000000000) (46948689/10000000000) pt222.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (5953521097/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1519594697/2500000000) := sin_encl2 _ (661/1024) (iadd (5953521097/10000000000) (1519594697/2500000000) (imul_nn (3007929173/5000000000) (6016041539/10000000000) pt222.2 hd10.1 (by norm_num)) (imul_px (-62337249/10000000000) (62337249/10000000000) pt222.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (7940751751/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (502180773/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (5953521097/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (1519594697/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (515067223/2500000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (8291161/39062500) := imul_nn (515067223/2500000000) (8291161/39062500) hp10 hc10 (by norm_num)
  have hi10 : (61786867/400000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (1605694837/10000000000) := imul_nn (61786867/400000000) (1605694837/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (21813153/80000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (3252306123/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (176865931/2500000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (152093113/1250000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (4116505/16777216) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4194353/16777216) := rpow_mid 11 (by norm_num) rp226 rp227 h1 h2
  have hx11r : (3418199711372742167/102400000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (136792731627379556361/4096000000000000000) := imul_nn (3418199711372742167/102400000000000000) (136792731627379556361/4096000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (64375/32768) (64905/32768) hx11r (by norm_num)
  have hd11 := dtrig _ (505/256) (265/32768) (by norm_num) hx11
  have hc11r : (-1992868331/5000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3836750843/10000000000) := cos_encl2 _ (505/256) (isub (-1992868331/5000000000) (-3836750843/10000000000) (imul_py (-782261541/2000000000) (-19555899/50000000) pt225.1 hd11.1 (by norm_num)) (imul_px (-74428957/10000000000) (74428957/10000000000) pt225.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (1834283761/2000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (288593203/312500000) := sin_encl2 _ (505/256) (iadd (1834283761/2000000000) (288593203/312500000) (imul_nn (920305017/1000000000) (9203351131/10000000000) pt225.2 hd11.1 (by norm_num)) (imul_nx (-6326273/2000000000) (6326273/2000000000) pt225.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-1992868331/5000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-3836750843/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (1834283761/2000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (288593203/312500000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-996445807/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-941395999/10000000000) := imul_px (-996445807/10000000000) (-941395999/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (450065033/2000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (577193149/2500000000) := imul_nn (450065033/2000000000) (577193149/2500000000) hp11 hs11 (by norm_num)
  have hS11 : (865099159/5000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (577727531/2500000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (2957788889/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (1410207/4000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (977973/4194304) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (1994291/8388608) := rpow_mid 12 (by norm_num) rp229 rp230 h1 h2
  have hx12r : (7084468858542916613/204800000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (141756469650506978971/4096000000000000000) := imul_nn (7084468858542916613/204800000000000000) (141756469650506978971/4096000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (1665245/524288) (1674019/524288) hx12r (by norm_num)
  have hd12 := dtrig _ (3261/1024) (4387/524288) (by norm_num) hx12
  have hc12r : (-2498590273/2500000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9986821203/10000000000) := cos_encl2 _ (3261/1024) (isub (-2498590273/2500000000) (-9986821203/10000000000) (imul_py (-4995383013/5000000000) (-9990416269/10000000000) pt228.1 hd12.1 (by norm_num)) (imul_nx (-1797533/5000000000) (1797533/5000000000) pt228.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-32077651/625000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-10813473/312500000) := sin_encl2 _ (3261/1024) (iadd (-32077651/625000000) (-10813473/312500000) (imul_py (-429644297/10000000000) (-85925851/2000000000) pt228.2 hd12.1 (by norm_num)) (imul_nx (-83598119/10000000000) (83598119/10000000000) pt228.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-2498590273/2500000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-9986821203/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-32077651/625000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-10813473/312500000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-47520791/200000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-232859647/1000000000) := imul_px (-47520791/200000000) (-232859647/1000000000) hp12 hc12 (by norm_num)
  have hi12 : (-122017233/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-40341509/5000000000) := imul_px (-122017233/10000000000) (-40341509/5000000000) hp12 hs12 (by norm_num)
  have hS12 : (-40365077/625000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-8843173/5000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (354471457/1250000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (1722417241/5000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (933165/4194304) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (3808217/16777216) := rpow_mid 13 (by norm_num) rp232 rp233 h1 h2
  have hx13r : (7312670618120167749/204800000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (14632266599515924421/409600000000000000) := imul_nn (7312670618120167749/204800000000000000) (14632266599515924421/409600000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (4498673/1048576) (4516623/1048576) hx13r (by norm_num)
  have hd13 := dtrig _ (2201/512) (8975/1048576) (by norm_num) hx13
  have hc13r : (-4097101753/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3940201611/10000000000) := cos_encl2 _ (2201/512) (isub (-4097101753/10000000000) (-3940201611/10000000000) (imul_py (-2009362643/5000000000) (-2009289039/5000000000) pt231.1 hd13.1 (by norm_num)) (imul_nx (-78376467/10000000000) (78376467/10000000000) pt231.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-1838270679/2000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9122223609/10000000000) := sin_encl2 _ (2201/512) (iadd (-1838270679/2000000000) (-9122223609/10000000000) (imul_py (-9156956213/10000000000) (-9156620791/10000000000) pt231.2 hd13.1 (by norm_num)) (imul_nx (-17198591/5000000000) (17198591/5000000000) pt231.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-4097101753/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-3940201611/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-1838270679/2000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-9122223609/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-929990563/10000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-219157829/2500000000) := imul_px (-929990563/10000000000) (-219157829/2500000000) hp13 hc13 (by norm_num)
  have hi13 : (-260790201/1250000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-1014773821/5000000000) := imul_px (-260790201/1250000000) (-1014773821/5000000000) hp13 hs13 (by norm_num)
  have hS13 : (-315166359/2000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-447158831/5000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (11710157/156250000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (35382171/250000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (1787023/8388608) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (3648505/16777216) := rpow_mid 14 (by norm_num) rp235 rp236 h1 h2
  have hx14r : (94049405584130329/2560000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (18818787935326577893/512000000000000000) := imul_nn (94049405584130329/2560000000000000) (18818787935326577893/512000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (2790323/524288) (2799693/524288) hx14r (by norm_num)
  have hd14 := dtrig _ (5459/1024) (4685/524288) (by norm_num) hx14
  have hc14r : (2863229279/5000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1468070931/2500000000) := cos_encl2 _ (5459/1024) (isub (2863229279/5000000000) (1468070931/2500000000) (imul_nn (5799255367/10000000000) (1159897383/2000000000) pt234.1 hd14.1 (by norm_num)) (imul_nx (-72796809/10000000000) (72796809/10000000000) pt234.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-8198353831/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-505898811/625000000) := sin_encl2 _ (5459/1024) (iadd (-8198353831/10000000000) (-505898811/625000000) (imul_py (-8146530031/10000000000) (-1018275597/1250000000) pt234.2 hd14.1 (by norm_num)) (imul_px (-259119/50000000) (259119/50000000) pt234.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (2863229279/5000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (1468070931/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-8198353831/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-505898811/625000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (121990599/1000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (319258221/2500000000) := imul_nn (121990599/1000000000) (319258221/2500000000) hp14 hc14 (by norm_num)
  have hi14 : (-13928737/78125000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-431085973/2500000000) := imul_px (-13928737/78125000) (-431085973/2500000000) hp14 hs14 (by norm_num)
  have hS14 : (-71185161/2000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (191357611/5000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-16147317/156250000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (-77264263/2500000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (3432445/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (3505843/16777216) := rpow_mid 15 (by norm_num) rp238 rp239 h1 h2
  have hx15r : (7720651123339723621/204800000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (603461483680971773/16000000000000000) := imul_nn (7720651123339723621/204800000000000000) (603461483680971773/16000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 5 (6587743/1048576) (6606497/1048576) hx15r (by norm_num)
  have hd15 := dtrig _ (12885/2048) (9377/1048576) (by norm_num) hx15
  have hc15r : (9998510277/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (5000198949/5000000000) := cos_encl2 _ (12885/2048) (isub (9998510277/10000000000) (5000198949/5000000000) (imul_nn (1249906771/1250000000) (9999654007/10000000000) pt237.1 hd15.1 (by norm_num)) (imul_px (-743891/10000000000) (743891/10000000000) pt237.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (-6241243/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (172607979/10000000000) := sin_encl2 _ (12885/2048) (iadd (-6241243/10000000000) (172607979/10000000000) (imul_nn (10397713/1250000000) (10398129/1250000000) pt237.2 hd15.1 (by norm_num)) (imul_px (-89422947/10000000000) (89422947/10000000000) pt237.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (9998510277/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (5000198949/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (-6241243/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (172607979/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (2045591867/10000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (1044864207/5000000000) := imul_nn (2045591867/10000000000) (1044864207/5000000000) hp15 hc15 (by norm_num)
  have hi15 : (-1304199/10000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (7213789/2000000000) := imul_px (-1304199/10000000000) (7213789/2000000000) hp15 hs15 (by norm_num)
  have hS15 : (844833031/5000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (618110909/2500000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-1034732487/10000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-272988107/10000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (3305069/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (1688723/8388608) := rpow_mid 16 (by norm_num) rp241 rp242 h1 h2
  have hx16r : (3952325223551469271/102400000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (39541967209415960943/1024000000000000000) := imul_nn (3952325223551469271/102400000000000000) (39541967209415960943/1024000000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (940969/1048576) (960599/1048576) hx16r (by norm_num)
  have hd16 := dtrig _ (1857/2048) (9815/1048576) (by norm_num) hx16
  have hc16r : (6089193947/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1247377689/2000000000) := cos_encl2 _ (1857/2048) (isub (6089193947/10000000000) (1247377689/2000000000) (imul_nn (3081453099/5000000000) (3081588097/5000000000) pt240.1 hd16.1 (by norm_num)) (imul_px (-73712251/10000000000) (73712251/10000000000) pt240.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (7816942529/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (7932666037/10000000000) := sin_encl2 _ (1857/2048) (iadd (7816942529/10000000000) (7932666037/10000000000) (imul_nn (787463179/1000000000) (984372097/1250000000) pt240.2 hd16.1 (by norm_num)) (imul_px (-57689261/10000000000) (57689261/10000000000) pt240.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (6089193947/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (1247377689/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (7816942529/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (7932666037/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (1199555763/10000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (156944647/1250000000) := imul_nn (1199555763/10000000000) (156944647/1250000000) hp16 hc16 (by norm_num)
  have hi16 : (384979463/2500000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (798468327/5000000000) := imul_nn (384979463/2500000000) (798468327/5000000000) hp16 hs16 (by norm_num)
  have hS16 : (115568873/400000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (932000203/2500000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (101037073/2000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (1323948547/10000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (1594863/8388608) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (3261121/16777216) := rpow_mid 17 (by norm_num) rp244 rp245 h1 h2
  have hx17r : (2019372810975397969/51200000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (161626321638426011217/4096000000000000000) := imul_nn (2019372810975397969/51200000000000000) (161626321638426011217/4096000000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (1826101/1048576) (1845963/1048576) hx17r (by norm_num)
  have hd17 := dtrig _ (1793/1024) (9931/1048576) (by norm_num) hx17
  have hc17r : (-235655641/1250000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1698812383/10000000000) := cos_encl2 _ (1793/1024) (isub (-235655641/1250000000) (-1698812383/10000000000) (imul_py (-1792068943/10000000000) (-223998571/1250000000) pt243.1 hd17.1 (by norm_num)) (imul_px (-18635237/2000000000) (18635237/2000000000) pt243.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (9820700281/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (985508667/1000000000) := sin_encl2 _ (1793/1024) (iadd (9820700281/10000000000) (985508667/1000000000) (imul_nn (4918836429/5000000000) (9838114093/10000000000) pt243.2 hd17.1 (by norm_num)) (imul_nx (-16972577/10000000000) (16972577/10000000000) pt243.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (-235655641/1250000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-1698812383/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (9820700281/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (985508667/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (-3664501/100000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-10093201/312500000) := imul_px (-3664501/100000000) (-10093201/312500000) hp17 hc17 (by norm_num)
  have hi17 : (1867135943/10000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (1915611631/10000000000) := imul_nn (1867135943/10000000000) (1915611631/10000000000) hp17 hs17 (by norm_num)
  have hS17 : (100910869/400000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (170250919/500000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (593080327/2500000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (1619780089/5000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (3084667/16777216) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (197195/1048576) := rpow_mid 18 (by norm_num) rp247 rp248 h1 h2
  have hx18r : (1030056235219910453/25600000000000000) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (8244351883637679091/204800000000000000) := imul_nn (1030056235219910453/25600000000000000) (8244351883637679091/204800000000000000) hT hL18 (by norm_num)
  have hx18 := ared 6 (1330239/524288) (1340353/524288) hx18r (by norm_num)
  have hd18 := dtrig _ (163/64) (5057/524288) (by norm_num) hx18
  have hc18r : (-8337108339/10000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4114320411/5000000000) := cos_encl2 _ (163/64) (isub (-8337108339/10000000000) (-4114320411/5000000000) (imul_py (-1656613447/2000000000) (-4141340963/5000000000) pt246.1 hd18.1 (by norm_num)) (imul_px (-3377569/625000000) (3377569/625000000) pt246.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18r : (5522594437/10000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (2841321543/5000000000) := sin_encl2 _ (163/64) (iadd (5522594437/10000000000) (2841321543/5000000000) (imul_nn (43769441/78125000) (224109963/400000000) pt246.2 hd18.1 (by norm_num)) (imul_nx (-79894011/10000000000) (79894011/10000000000) pt246.1 hd18.2 (by norm_num)) (by norm_num))
  have hc18 : (-8337108339/10000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-4114320411/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc18r; exact hc18r
  have hs18 : (5522594437/10000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (2841321543/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs18r; exact hs18r
  have hr18 : (-195984373/1250000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-1512921857/10000000000) := imul_px (-195984373/1250000000) (-1512921857/10000000000) hp18 hc18 (by norm_num)
  have hi18 : (253846717/2500000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (534338381/5000000000) := imul_nn (253846717/2500000000) (534338381/5000000000) hp18 hs18 (by norm_num)
  have hS18 : (954896741/10000000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (1892096523/10000000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (211731761/625000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (215411847/500000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (747119/4194304) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (382253/2097152) := rpow_mid 19 (by norm_num) rp250 rp251 h1 h2
  have hx19r : (8394595529600837649/204800000000000000) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (20996426305569877099/512000000000000000) := imul_nn (8394595529600837649/204800000000000000) (20996426305569877099/512000000000000000) hT hL19 (by norm_num)
  have hx19 := ared 6 (1724943/524288) (1735153/524288) hx19r (by norm_num)
  have hd19 := dtrig _ (3379/1024) (5105/524288) (by norm_num) hx19
  have hc19r : (-197808931/200000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4929648269/5000000000) := cos_encl2 _ (3379/1024) (isub (-197808931/200000000) (-4929648269/5000000000) (imul_py (-1234388201/1250000000) (-246865937/250000000) pt249.1 hd19.1 (by norm_num)) (imul_nx (-7670471/5000000000) (7670471/5000000000) pt249.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19r : (-167168229/1000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1479299501/10000000000) := sin_encl2 _ (3379/1024) (iadd (-167168229/1000000000) (-1479299501/10000000000) (imul_py (-19694103/125000000) (-1575453551/10000000000) pt249.2 hd19.1 (by norm_num)) (imul_nx (-1923081/200000000) (1923081/200000000) pt249.1 hd19.2 (by norm_num)) (by norm_num))
  have hc19 : (-197808931/200000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-4929648269/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc19r; exact hc19r
  have hs19 : (-167168229/1000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-1479299501/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs19r; exact hs19r
  have hr19 : (-1802755769/10000000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-1756207411/10000000000) := imul_px (-1802755769/10000000000) (-1756207411/10000000000) hp19 hc19 (by norm_num)
  have hi19 : (-304701601/10000000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-32937907/1250000000) := imul_px (-304701601/10000000000) (-32937907/1250000000) hp19 hs19 (by norm_num)
  have hS19 : (-211964757/2500000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (16986139/1250000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (123320263/400000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (1011183421/2500000000) := SI_step 18 hI18 hi19 (by norm_num)
  have hL20 := logb20
  have hp20 : (2899995/16777216) ≤ (((20:ℕ)):ℝ)^(-σ) ∧ (((20:ℕ)):ℝ)^(-σ) ≤ (2968673/16777216) := rpow_mid 20 (by norm_num) rp253 rp254 h1 h2
  have hx20r : (8540832711899742699/204800000000000000) ≤ t * Real.log (((20:ℕ)):ℝ) ∧ t * Real.log (((20:ℕ)):ℝ) ≤ (170897539009485638689/4096000000000000000) := imul_nn (8540832711899742699/204800000000000000) (170897539009485638689/4096000000000000000) hT hL20 (by norm_num)
  have hx20 := ared 6 (4198675/1048576) (4219629/1048576) hx20r (by norm_num)
  have hd20 := dtrig _ (8221/2048) (10477/1048576) (by norm_num) hx20
  have hc20r : (-1301030857/2000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6351764969/10000000000) := cos_encl2 _ (8221/2048) (isub (-1301030857/2000000000) (-6351764969/10000000000) (imul_py (-257144803/400000000) (-6428299179/10000000000) pt252.1 hd20.1 (by norm_num)) (imul_nx (-7653421/1000000000) (7653421/1000000000) pt252.2 hd20.2 (by norm_num)) (by norm_num))
  have hs20r : (-3862026297/5000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7595205251/10000000000) := sin_encl2 _ (8221/2048) (iadd (-3862026297/5000000000) (-7595205251/10000000000) (imul_py (-7659820099/10000000000) (-3829718873/5000000000) pt252.2 hd20.1 (by norm_num)) (imul_nx (-12846499/2000000000) (12846499/2000000000) pt252.1 hd20.2 (by norm_num)) (by norm_num))
  have hc20 : (-1301030857/2000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ≤ (-6351764969/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc20r; exact hc20r
  have hs20 : (-3862026297/5000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ≤ (-7595205251/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs20r; exact hs20r
  have hr20 : (-575532791/5000000000) ≤ rr 20 σ t ∧ rr 20 σ t ≤ (-1097922721/10000000000) := imul_px (-575532791/5000000000) (-1097922721/10000000000) hp20 hc20 (by norm_num)
  have hi20 : (-273349123/2000000000) ≤ ii 20 σ t ∧ ii 20 σ t ≤ (-656427659/5000000000) := imul_px (-273349123/2000000000) (-656427659/5000000000) hp20 hs20 (by norm_num)
  have hS20 : (-199892461/1000000000) ≤ SR 20 σ t ∧ SR 20 σ t ≤ (-962033609/10000000000) := SR_step 19 hS19 hr20 (by norm_num)
  have hI20 : (10726631/62500000) ≤ SI 20 σ t ∧ SI 20 σ t ≤ (1365939183/5000000000) := SI_step 19 hI19 hi20 (by norm_num)
  have hL21 := logb21
  have hp21 : (352283/2097152) ≤ (((21:ℕ)):ℝ)^(-σ) ∧ (((21:ℕ)):ℝ)^(-σ) ≤ (1443053/8388608) := rpow_mid 21 (by norm_num) rp256 rp257 h1 h2
  have hx21r : (8679933469946793331/204800000000000000) ≤ t * Real.log (((21:ℕ)):ℝ) ∧ t * Real.log (((21:ℕ)):ℝ) ≤ (1085505446905370519/25600000000000000) := imul_nn (8679933469946793331/204800000000000000) (1085505446905370519/25600000000000000) hT hL21 (by norm_num)
  have hx21 := ared 6 (613845/131072) (616491/131072) hx21r (by norm_num)
  have hd21 := dtrig _ (2403/512) (1323/131072) (by norm_num) hx21
  have hc21r : (-18200199/625000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-89356259/10000000000) := cos_encl2 _ (2403/512) (isub (-18200199/625000000) (-89356259/10000000000) (imul_py (-190284569/10000000000) (-95137437/5000000000) pt255.1 hd21.1 (by norm_num)) (imul_nx (-20183723/2000000000) (20183723/2000000000) pt255.2 hd21.2 (by norm_num)) (by norm_num))
  have hs21r : (-100001101/100000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-999575943/1000000000) := sin_encl2 _ (2403/512) (iadd (-100001101/100000000) (-999575943/1000000000) (imul_py (-4999094713/5000000000) (-1249710013/1250000000) pt255.2 hd21.1 (by norm_num)) (imul_nx (-960337/5000000000) (960337/5000000000) pt255.1 hd21.2 (by norm_num)) (by norm_num))
  have hc21 : (-18200199/625000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ≤ (-89356259/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc21r; exact hc21r
  have hs21 : (-100001101/100000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ≤ (-999575943/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs21r; exact hs21r
  have hr21 : (-25047161/5000000000) ≤ rr 21 σ t ∧ rr 21 σ t ≤ (-15010209/10000000000) := imul_px (-25047161/5000000000) (-15010209/10000000000) hp21 hc21 (by norm_num)
  have hi21 : (-172027217/1000000000) ≤ ii 21 σ t ∧ ii 21 σ t ≤ (-419775977/2500000000) := imul_px (-172027217/1000000000) (-419775977/2500000000) hp21 hs21 (by norm_num)
  have hS21 : (-512254733/2500000000) ≤ SR 21 σ t ∧ SR 21 σ t ≤ (-488521909/5000000000) := SR_step 20 hS20 hr21 (by norm_num)
  have hI21 : (-401121/1000000000) ≤ SI 21 σ t ∧ SI 21 σ t ≤ (526387229/5000000000) := SI_step 20 hI20 hi21 (by norm_num)
  have e1 := imul_nx (80911441/2000000000) (432214931/5000000000) hM hS21 (by norm_num)
  have e2 := imul_px (-55866089/10000000000) (14662505983/10000000000) hT hI21 (by norm_num)
  have e3 := icmul (-525990381/5000000000) (-315214389/10000000000) (((21:ℕ)):ℝ) (by positivity) hr21 (by norm_num)
  have hPR : (-351644823/5000000000) ≤ PRe 21 σ t ∧ PRe 21 σ t ≤ (950732591/625000000) := iadd (-351644823/5000000000) (950732591/625000000) (iadd (87172779/2500000000) (3105387169/2000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-14268845583/5000000000) (-13601327759/10000000000) hT hS21 (by norm_num)
  have f2 := imul_nx (-17765569/400000000) (169223/1000000000) hM hI21 (by norm_num)
  have f3 := icmul (-3612571557/1000000000) (-8815295517/2500000000) (((21:ℕ)):ℝ) (by positivity) hi21 (by norm_num)
  have hPI : (420112417/625000000) ≤ PIm 21 σ t ∧ PIm 21 σ t ≤ (5742131759/2500000000) := isub (420112417/625000000) (5742131759/2500000000) (isub (-7134845849/2500000000) (-6578594267/5000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (37/64) ≤ σ ∧ σ ≤ (75/128) := ⟨h1, h2⟩
  have h2s : (5/32) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (11/64) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (1553791/2500000000) (21133543/10000000000) hM hr21 (by norm_num)
  have u2 := imul_px (-23959073849/10000000000) (-23374634969/10000000000) hT hi21 (by norm_num)
  have hY := iadd (-4790571737/2000000000) (-11676750713/5000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-697688181/10000000000) (-41791119/2000000000) hT hr21 (by norm_num)
  have v2 := imul_nx (695253961/10000000000) (362869911/5000000000) hM hi21 (by norm_num)
  have hYI := isub (-1423428003/10000000000) (-226052389/2500000000) v1 v2 (by norm_num)
  have hm := imul_py (-2471923829/10000000000) (-598449707/2500000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-485555441529/2500000000) (-1940307931899/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (679731369/312500000) (23937873841/10000000000) hT h2s (by norm_num)
  have g1 := imul_nx (1456221379/5000000000) (1945885651/2000000000) hw hr21 (by norm_num)
  have g2 := imul_px (-2058982909/5000000000) (-3652286713/10000000000) hwi hi21 (by norm_num)
  have hZ := iadd (-60276153/500000000) (3038570771/5000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-119915157/10000000000) (-32649311/10000000000) hwi hr21 (by norm_num)
  have g4 := imul_nx (325797863117/10000000000) (167057502611/5000000000) hw hi21 (by norm_num)
  have hZI := isub (-334234920379/10000000000) (-81457628107/2500000000) g3 g4 (by norm_num)
  have hPR2 : (2193735449/2000000000) ≤ PRe2 21 σ t ∧ PRe2 21 σ t ≤ (27212266441/10000000000) := PRe2_encl 21 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (1827367/3125000) ≤ PIm2 21 σ t ∧ PIm2 21 σ t ≤ (4477452563/2000000000) := PIm2_encl 21 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (2193735449/2000000000)^2 ≤ PRe2 21 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (1827367/3125000)^2 ≤ PIm2 21 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 21 σ t (37/64) (75/128) (57047/4096) (1443053/8388608) (2193735449/2000000000) (1827367/3125000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp21.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile9 (σ t : ℝ) (h1 : (37/64) ≤ σ) (h2 : σ ≤ (75/128)) (h3 : (57047/4096) ≤ t) (h4 : t ≤ (28537/2048)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (57047/4096) ≤ t ∧ t ≤ (28537/2048) := ⟨h3, h4⟩
  have hM : (-27/64) ≤ σ - 1 ∧ σ - 1 ≤ (-53/128) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2794313/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (2809487/4194304) := rpow_mid 2 (by norm_num) rp199 rp200 h1 h2
  have hx2r : (19770983604675035829/2048000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (9890170545832259929/1024000000000000000) := imul_nn (19770983604675035829/2048000000000000000) (9890170545832259929/1024000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (3534345/1048576) (3539447/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (1727/512) (2551/1048576) (by norm_num) hx2
  have hc2r : (-973891909/1000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-486386441/500000000) := cos_encl2 _ (1727/512) (isub (-973891909/1000000000) (-486386441/500000000) (imul_py (-4866669179/5000000000) (-608331847/625000000) pt258.1 hd2.1 (by norm_num)) (imul_nx (-1395183/2500000000) (1395183/2500000000) pt258.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-2317611577/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2270245803/10000000000) := sin_encl2 _ (1727/512) (iadd (-2317611577/10000000000) (-2270245803/10000000000) (imul_py (-458786417/2000000000) (-458785059/2000000000) pt258.2 hd2.1 (by norm_num)) (imul_nx (-5919873/2500000000) (5919873/2500000000) pt258.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-973891909/1000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-486386441/500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-2317611577/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-2270245803/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-3261729071/5000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-6480769897/10000000000) := imul_px (-3261729071/5000000000) (-6480769897/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (-776207399/5000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-94529649/625000000) := imul_px (-776207399/5000000000) (-94529649/625000000) hp2 hs2 (by norm_num)
  have hS2 : (1738270929/5000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (3519230103/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-776207399/5000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-94529649/625000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (8813665/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4444821/8388608) := rpow_mid 3 (by norm_num) rp202 rp203 h1 h2
  have hx3r : (31336267615798251683/2048000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (31351098881747224463/2048000000000000000) := imul_nn (31336267615798251683/2048000000000000000) (31351098881747224463/2048000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (716843/262144) (718805/262144) hx3r (by norm_num)
  have hd3 := dtrig _ (701/256) (981/262144) (by norm_num) hx3
  have hc3r : (-4606175597/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4591456453/5000000000) := cos_encl2 _ (701/256) (isub (-4606175597/5000000000) (-4591456453/5000000000) (imul_py (-2299416063/2500000000) (-1149699981/1250000000) pt259.1 hd3.1 (by norm_num)) (imul_px (-7343471/5000000000) (7343471/5000000000) pt259.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (3890214917/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (3959081729/10000000000) := sin_encl2 _ (701/256) (iadd (3890214917/10000000000) (3959081729/10000000000) (imul_nn (1962317291/5000000000) (245291379/625000000) pt259.2 hd3.1 (by norm_num)) (imul_nx (-6883933/2000000000) (6883933/2000000000) pt259.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-4606175597/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-4591456453/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (3890214917/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (3959081729/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-2440646413/5000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-2412054481/5000000000) := imul_px (-2440646413/5000000000) (-2412054481/5000000000) hp3 hc3 (by norm_num)
  have hi3 : (1021833749/5000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (1048887349/5000000000) := imul_nn (1021833749/5000000000) (1048887349/5000000000) hp3 hs3 (by norm_num)
  have hS3 : (-175593871/1250000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-1304878859/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (4912527/100000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (292650157/5000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (3723233/8388608) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (3763779/8388608) := rpow_mid 4 (by norm_num) rp205 rp206 h1 h2
  have hx4r : (39541967209376598513/2048000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1978034109165184943/102400000000000000) := imul_nn (39541967209376598513/2048000000000000000) (1978034109165184943/102400000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (239923/524288) (244941/524288) hx4r (by norm_num)
  have hd4 := dtrig _ (947/2048) (2509/524288) (by norm_num) hx4
  have hc4r : (8928383229/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (2242795557/2500000000) := cos_encl2 _ (947/2048) (isub (8928383229/10000000000) (2242795557/2500000000) (imul_nn (8949731487/10000000000) (894983397/1000000000) pt260.1 hd4.1 (by norm_num)) (imul_px (-10674129/5000000000) (10674129/5000000000) pt260.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (276132103/625000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4503824269/10000000000) := sin_encl2 _ (947/2048) (iadd (276132103/625000000) (4503824269/10000000000) (imul_nn (4460943417/10000000000) (8921989/20000000) pt260.2 hd4.1 (by norm_num)) (imul_px (-42829769/10000000000) (42829769/10000000000) pt260.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (8928383229/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (2242795557/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (276132103/625000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (4503824269/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (158512359/400000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (2012583451/5000000000) := imul_nn (158512359/400000000) (2012583451/5000000000) hp4 hc4 (by norm_num)
  have hi4 : (98047653/500000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (63148883/312500000) := imul_nn (98047653/500000000) (63148883/312500000) hp4 hs4 (by norm_num)
  have hS4 : (2558058007/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (2720288043/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (7663143/31250000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (260606457/1000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (6533817/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (413531/1048576) := rpow_mid 5 (by norm_num) rp208 rp209 h1 h2
  have hx5r : (91813604590574877849/4096000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (4592852970715730963/204800000000000000) := imul_nn (91813604590574877849/4096000000000000000) (4592852970715730963/204800000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (233693/65536) (234403/65536) hx5r (by norm_num)
  have hd5 := dtrig _ (3657/1024) (355/65536) (by norm_num) hx5
  have hc5r : (-4556744531/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9068222883/10000000000) := cos_encl2 _ (3657/1024) (isub (-4556744531/5000000000) (-9068222883/10000000000) (imul_py (-9090922661/10000000000) (-2272697321/2500000000) pt261.1 hd5.1 (by norm_num)) (imul_nx (-22566401/10000000000) (22566401/10000000000) pt261.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-2107596321/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-164665713/400000000) := sin_encl2 _ (3657/1024) (iadd (-2107596321/5000000000) (-164665713/400000000) (imul_py (-2082974147/5000000000) (-4165887173/10000000000) pt261.2 hd5.1 (by norm_num)) (imul_nx (-12311087/2500000000) (12311087/2500000000) pt261.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-4556744531/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-9068222883/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-2107596321/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-164665713/400000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-3594122167/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-3531581689/10000000000) := imul_px (-3594122167/10000000000) (-3531581689/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (-103897621/625000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-400802357/2500000000) := imul_px (-103897621/625000000) (-400802357/2500000000) hp5 hs5 (by norm_num)
  have hS5 : (-6475401/62500000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-405646823/5000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (49365239/625000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (501427571/5000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (2935903/8388608) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (5954583/16777216) := rpow_mid 6 (by norm_num) rp211 rp212 h1 h2
  have hx6r : (102214502440999571687/4096000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (10226287994677280693/409600000000000000) := imul_nn (102214502440999571687/4096000000000000000) (10226287994677280693/409600000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (3200625/524288) (3207055/524288) hx6r (by norm_num)
  have hd6 := dtrig _ (12515/2048) (3215/524288) (by norm_num) hx6
  have hc6r : (9841151023/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4931184327/5000000000) := cos_encl2 _ (12515/2048) (isub (9841151023/10000000000) (4931184327/5000000000) (imul_nn (9851667223/10000000000) (4925926227/5000000000) pt262.1 hd6.1 (by norm_num)) (imul_nx (-52581/50000000) (52581/50000000) pt262.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-1775348147/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-827245151/5000000000) := sin_encl2 _ (12515/2048) (iadd (-1775348147/10000000000) (-827245151/5000000000) (imul_py (-1714935347/10000000000) (-857451551/5000000000) pt262.2 hd6.1 (by norm_num)) (imul_px (-18879/3125000) (18879/3125000) pt262.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (9841151023/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (4931184327/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-1775348147/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-827245151/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (688854809/2000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (3500359817/10000000000) := imul_nn (688854809/2000000000) (3500359817/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (-630107993/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-579049949/10000000000) := imul_px (-630107993/10000000000) (-579049949/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (481641977/2000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (2689066171/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (159735831/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (423805193/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (5364695/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (170215/524288) := rpow_mid 7 (by norm_num) rp214 rp215 h1 h2
  have hx7r : (111008336273105158813/4096000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (13882609480904223387/512000000000000000) := imul_nn (111008336273105158813/4096000000000000000) (13882609480904223387/512000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (2064079/1048576) (2078001/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (4045/2048) (6961/1048576) (by norm_num) hx7
  have hc7r : (-1997399133/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1936322671/5000000000) := cos_encl2 _ (4045/2048) (isub (-1997399133/5000000000) (-1936322671/5000000000) (imul_py (-786753029/2000000000) (-3933678463/10000000000) pt263.1 hd7.1 (by norm_num)) (imul_px (-61033121/10000000000) (61033121/10000000000) pt263.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (9167457629/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (2304972257/2500000000) := sin_encl2 _ (4045/2048) (iadd (9167457629/10000000000) (2304972257/2500000000) (imul_nn (1838714407/2000000000) (4596887311/5000000000) pt263.2 hd7.1 (by norm_num)) (imul_nx (-13057203/5000000000) (13057203/5000000000) pt263.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-1997399133/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-1936322671/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (9167457629/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (2304972257/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-1296948599/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-1238319939/10000000000) := imul_px (-1296948599/10000000000) (-1238319939/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (2931393033/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (2993323157/10000000000) := imul_nn (2931393033/10000000000) (2993323157/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (555630643/5000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (181343279/1250000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (96597777/312500000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (68342567/200000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (1240239/4194304) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (5042213/16777216) := rpow_mid 8 (by norm_num) rp217 rp218 h1 h2
  have hx8r : (118625901628156265347/4096000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (59341023274942906399/2048000000000000000) := imul_nn (118625901628156265347/4096000000000000000) (59341023274942906399/2048000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (4014499/1048576) (4029021/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (7855/2048) (7261/1048576) (by norm_num) hx8
  have hc8r : (-7732137861/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7643386591/10000000000) := cos_encl2 _ (7855/2048) (isub (-7732137861/10000000000) (-7643386591/10000000000) (imul_py (-3843927193/5000000000) (-3843835033/5000000000) pt264.1 hd8.1 (by norm_num)) (imul_nx (-1771339/400000000) (1771339/400000000) pt264.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-161207589/250000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6341679151/10000000000) := sin_encl2 _ (7855/2048) (iadd (-161207589/250000000) (-6341679151/10000000000) (imul_py (-3197534009/5000000000) (-6394914693/10000000000) pt264.2 hd8.1 (by norm_num)) (imul_nx (-26617771/5000000000) (26617771/5000000000) pt264.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-7732137861/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-7643386591/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-161207589/250000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-6341679151/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-464762283/2000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-452023799/2000000000) := imul_px (-464762283/2000000000) (-452023799/2000000000) hp8 hc8 (by norm_num)
  have hi8 : (-968984367/5000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-375041857/2000000000) := imul_px (-968984367/5000000000) (-375041857/2000000000) hp8 hs8 (by norm_num)
  have hS8 : (-1212550129/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-809372763/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (115316013/1000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (308383813/2000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (2315065/8388608) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (4710301/16777216) := rpow_mid 9 (by norm_num) rp220 rp221 h1 h2
  have hx9r : (31336267615811486587/1024000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (62702197763469136607/2048000000000000000) := imul_nn (31336267615811486587/1024000000000000000) (62702197763469136607/2048000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (5734745/1048576) (5750439/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (701/128) (7847/1048576) (by norm_num) hx9
  have hc9r : (6865184447/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (55787463/80000000) := cos_encl2 _ (701/128) (isub (6865184447/10000000000) (55787463/80000000) (imul_nn (864901473/1250000000) (3459702769/5000000000) pt265.1 hd9.1 (by norm_num)) (imul_nx (-54027337/10000000000) (54027337/10000000000) pt265.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-7271326043/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1433512277/2000000000) := sin_encl2 _ (701/128) (iadd (-7271326043/10000000000) (-1433512277/2000000000) (imul_py (-7219544793/10000000000) (-1443868527/2000000000) pt265.2 hd9.1 (by norm_num)) (imul_px (-1657/320000) (1657/320000) pt265.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (6865184447/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (55787463/80000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-7271326043/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-1433512277/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (1894634751/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (1957831851/10000000000) := imul_nn (1894634751/10000000000) (1957831851/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (-2041467091/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-494520977/2500000000) := imul_px (-2041467091/10000000000) (-494520977/2500000000) hp9 hs9 (by norm_num)
  have hS9 : (341042311/5000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (71778693/625000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-888306961/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-436164843/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (4352935/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (4431953/16777216) := rpow_mid 10 (by norm_num) rp223 rp224 h1 h2
  have hx10r : (13135557179997794617/409600000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (32854435399398272853/1024000000000000000) := imul_nn (13135557179997794617/409600000000000000) (32854435399398272853/1024000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (171259/262144) (175365/262144) hx10r (by norm_num)
  have hd10 := dtrig _ (677/1024) (2053/262144) (by norm_num) hx10
  have hc10r : (7844642979/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (992632317/1250000000) := cos_encl2 _ (677/1024) (isub (7844642979/10000000000) (992632317/1250000000) (imul_nn (7892729731/10000000000) (986621473/1250000000) pt266.1 hd10.1 (by norm_num)) (imul_px (-1502711/312500000) (1502711/312500000) pt266.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (6078111027/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (775241013/1250000000) := sin_encl2 _ (677/1024) (iadd (6078111027/10000000000) (775241013/1250000000) (imul_nn (767490677/1250000000) (1228022743/2000000000) pt266.2 hd10.1 (by norm_num)) (imul_px (-61814389/10000000000) (61814389/10000000000) pt266.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (7844642979/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (992632317/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (6078111027/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (775241013/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (127208311/625000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (2097749603/10000000000) := imul_nn (127208311/625000000) (2097749603/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (788498587/5000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (20479153/125000000) := imul_nn (788498587/5000000000) (20479153/125000000) hp10 hs10 (by norm_num)
  have hS10 : (1358708799/5000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (3246208691/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (688690213/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (1202167397/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (4116505/16777216) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4194353/16777216) := rpow_mid 11 (by norm_num) rp226 rp227 h1 h2
  have hx11r : (68396365813637608699/2048000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (68428737399872568231/2048000000000000000) := imul_nn (68396365813637608699/2048000000000000000) (68428737399872568231/2048000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (2076949/1048576) (2093803/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (4073/2048) (8427/1048576) (by norm_num) hx11
  have hc11r : (-206626871/500000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1992755471/5000000000) := cos_encl2 _ (4073/2048) (isub (-206626871/500000000) (-1992755471/5000000000) (imul_py (-4059089723/10000000000) (-4058958639/10000000000) pt267.1 hd11.1 (by norm_num)) (imul_px (-73447697/10000000000) (73447697/10000000000) pt267.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (9106218641/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (183435129/200000000) := sin_encl2 _ (4073/2048) (iadd (9106218641/10000000000) (183435129/200000000) (imul_nn (9138839977/10000000000) (4569567557/5000000000) pt267.2 hd11.1 (by norm_num)) (imul_nx (-4077667/1250000000) (4077667/1250000000) pt267.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-206626871/500000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-1992755471/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (9106218641/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (183435129/200000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-41325857/400000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-244474049/2500000000) := imul_px (-41325857/400000000) (-244474049/2500000000) hp11 hc11 (by norm_num)
  have hi11 : (2234327469/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (22929659/100000000) := imul_nn (2234327469/10000000000) (22929659/100000000) hp11 hs11 (by norm_num)
  have hS11 : (1684271173/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (453662499/2000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (1461508841/5000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (3495133297/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (977973/4194304) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (1994291/8388608) := rpow_mid 12 (by norm_num) rp229 rp230 h1 h2
  have hx12r : (141756469650402582961/4096000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (70911781065025639541/2048000000000000000) := imul_nn (141756469650402582961/4096000000000000000) (70911781065025639541/2048000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (3347467/1048576) (3364853/1048576) hx12r (by norm_num)
  have hd12 := dtrig _ (6555/2048) (8693/1048576) (by norm_num) hx12
  have hc12r : (-1997488469/2000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9977307377/10000000000) := cos_encl2 _ (6555/2048) (isub (-1997488469/2000000000) (-9977307377/10000000000) (imul_py (-623909149/625000000) (-4991101669/5000000000) pt268.1 hd12.1 (by norm_num)) (imul_nx (-4895961/10000000000) (4895961/10000000000) pt268.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-42082737/625000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-50778707/1000000000) := sin_encl2 _ (6555/2048) (iadd (-42082737/625000000) (-50778707/1000000000) (imul_py (-590565579/10000000000) (-590545283/10000000000) pt268.2 hd12.1 (by norm_num)) (imul_nx (-82758213/10000000000) (82758213/10000000000) pt268.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-1997488469/2000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-9977307377/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-42082737/625000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-50778707/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-2374394701/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-2326378161/10000000000) := imul_px (-2374394701/10000000000) (-2326378161/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (-160074661/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-118399153/10000000000) := imul_px (-160074661/10000000000) (-118399153/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (-86265441/1250000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-29032833/5000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (2762943021/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (52761471/156250000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (933165/4194304) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (3808217/16777216) := rpow_mid 13 (by norm_num) rp232 rp233 h1 h2
  have hx13r : (146322665995054791153/4096000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (7319595981390536491/204800000000000000) := imul_nn (146322665995054791153/4096000000000000000) (7319595981390536491/204800000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (1129153/262144) (1133631/262144) hx13r (by norm_num)
  have hd13 := dtrig _ (8839/2048) (2239/262144) (by norm_num) hx13
  have hc13r : (-4925551/12500000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1891364279/5000000000) := cos_encl2 _ (8839/2048) (isub (-4925551/12500000) (-1891364279/5000000000) (imul_py (-3861655107/10000000000) (-3861514251/10000000000) pt269.1 hd13.1 (by norm_num)) (imul_nx (-78785693/10000000000) (78785693/10000000000) pt269.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-4628638949/5000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1148871977/1250000000) := sin_encl2 _ (8839/2048) (iadd (-4628638949/5000000000) (-1148871977/1250000000) (imul_py (-9224295087/10000000000) (-9223958627/10000000000) pt269.2 hd13.1 (by norm_num)) (imul_nx (-32982811/10000000000) (32982811/10000000000) pt269.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-4925551/12500000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-1891364279/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-4628638949/5000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-1148871977/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-894430497/10000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-841596101/10000000000) := imul_px (-894430497/10000000000) (-841596101/10000000000) hp13 hc13 (by norm_num)
  have hi13 : (-2101285641/10000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-2044843899/10000000000) := imul_px (-2101285641/10000000000) (-2044843899/10000000000) hp13 hs13 (by norm_num)
  have hS13 : (-63382161/400000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-899661767/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (33082869/500000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (266378049/2000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (1787023/8388608) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (3648505/16777216) := rpow_mid 14 (by norm_num) rp235 rp236 h1 h2
  have hx14r : (1881878793531351413/51200000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (9413847376907016203/256000000000000000) := imul_nn (1881878793531351413/51200000000000000) (9413847376907016203/256000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (1399683/262144) (1404285/262144) hx14r (by norm_num)
  have hd14 := dtrig _ (10953/2048) (2301/262144) (by norm_num) hx14
  have hc14r : (5867000667/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (300424147/500000000) := cos_encl2 _ (10953/2048) (isub (5867000667/10000000000) (300424147/500000000) (imul_nn (593762743/1000000000) (5937856177/10000000000) pt270.1 hd14.1 (by norm_num)) (imul_nx (-70626763/10000000000) (70626763/10000000000) pt270.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-4049176573/5000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1598760541/2000000000) := sin_encl2 _ (10953/2048) (iadd (-4049176573/5000000000) (-1598760541/2000000000) (imul_py (-804623291/1000000000) (-8045922941/10000000000) pt270.2 hd14.1 (by norm_num)) (imul_px (-13030059/2500000000) (13030059/2500000000) pt270.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (5867000667/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (300424147/500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-4049176573/5000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-1598760541/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (1249845639/10000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (653325917/5000000000) := imul_nn (1249845639/10000000000) (653325917/5000000000) hp14 hc14 (by norm_num)
  have hi14 : (-1761131403/10000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-1702917729/10000000000) := imul_px (-1761131403/10000000000) (-1702917729/10000000000) hp14 hs14 (by norm_num)
  have hS14 : (-167354193/5000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (406990067/10000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-1099474023/10000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (-92756871/2500000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (3432445/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (3505843/16777216) := rpow_mid 15 (by norm_num) rp238 rp239 h1 h2
  have hx15r : (154486139822224206737/4096000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (301873549175309683/8000000000000000) := imul_nn (154486139822224206737/4096000000000000000) (301873549175309683/8000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 6 (18063/1048576) (37233/1048576) hx15r (by norm_num)
  have hd15 := dtrig _ (27/1024) (9585/1048576) (by norm_num) hx15
  have hc15r : (4996848239/5000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (9998933997/10000000000) := cos_encl2 _ (27/1024) (isub (4996848239/5000000000) (9998933997/10000000000) (imul_nn (624756651/625000000) (9996524059/10000000000) pt271.1 hd15.1 (by norm_num)) (imul_px (-1204969/5000000000) (1204969/5000000000) pt271.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (172252399/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (71003847/2000000000) := sin_encl2 _ (27/1024) (iadd (172252399/10000000000) (71003847/2000000000) (imul_nn (263630309/10000000000) (10545653/400000000) pt271.2 hd15.1 (by norm_num)) (imul_px (-9137791/1000000000) (9137791/1000000000) pt271.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (4996848239/5000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (9998933997/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (172252399/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (71003847/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (2044607013/10000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (208942251/1000000000) := imul_nn (2044607013/10000000000) (208942251/1000000000) hp15 hc15 (by norm_num)
  have hi15 : (1762053/500000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (74186427/10000000000) := imul_nn (1762053/500000000) (74186427/10000000000) hp15 hs15 (by norm_num)
  have hS15 : (1709898627/10000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (2496412577/10000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-1064232963/10000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-296841057/10000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (3305069/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (1688723/8388608) := rpow_mid 16 (by norm_num) rp241 rp242 h1 h2
  have hx16r : (79083934418779609787/2048000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (19780341091645542753/512000000000000000) := imul_nn (79083934418779609787/2048000000000000000) (19780341091645542753/512000000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (480293/524288) (489947/524288) hx16r (by norm_num)
  have hd16 := dtrig _ (1895/2048) (4827/524288) (by norm_num) hx16
  have hc16r : (5942207561/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (6089549379/10000000000) := cos_encl2 _ (1895/2048) (isub (5942207561/10000000000) (6089549379/10000000000) (imul_nn (6015750983/10000000000) (6016005957/10000000000) pt272.1 hd16.1 (by norm_num)) (imul_px (-36771711/5000000000) (36771711/5000000000) pt272.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (1983060983/2500000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1005419809/1250000000) := sin_encl2 _ (1895/2048) (iadd (1983060983/2500000000) (1005419809/1250000000) (imul_nn (7987631927/10000000000) (7987970477/10000000000) pt272.2 hd16.1 (by norm_num)) (imul_px (-11077599/2000000000) (11077599/2000000000) pt272.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (5942207561/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (6089549379/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (1983060983/2500000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (1005419809/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (585299909/5000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (306474033/2500000000) := imul_nn (585299909/5000000000) (306474033/2500000000) hp16 hc16 (by norm_num)
  have hi16 : (6104031/39062500) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (1619220311/10000000000) := imul_nn (6104031/39062500) (1619220311/10000000000) hp16 hs16 (by norm_num)
  have hS16 : (576099689/2000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (3722308709/10000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (498398973/10000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (661189627/5000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (1594863/8388608) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (3261121/16777216) := rpow_mid 17 (by norm_num) rp244 rp245 h1 h2
  have hx17r : (40406580409580332493/1024000000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (80851409199357776607/2048000000000000000) := imul_nn (40406580409580332493/1024000000000000000) (80851409199357776607/2048000000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (922975/524288) (933025/524288) hx17r (by norm_num)
  have hd17 := dtrig _ (3625/2048) (5025/524288) (by norm_num) hx17
  have hc17r : (-518257031/2500000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-942520083/5000000000) := cos_encl2 _ (3625/2048) (isub (-518257031/2500000000) (-942520083/5000000000) (imul_py (-494769899/2500000000) (-989494347/5000000000) pt273.1 hd17.1 (by norm_num)) (imul_px (-5871783/625000000) (5871783/625000000) pt273.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (9782787509/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (491058721/500000000) := sin_encl2 _ (3625/2048) (iadd (9782787509/10000000000) (491058721/500000000) (imul_nn (9801755853/10000000000) (2450551519/2500000000) pt273.2 hd17.1 (by norm_num)) (imul_nx (-2371043/1250000000) (2371043/1250000000) pt273.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (-518257031/2500000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-942520083/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (9782787509/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (491058721/500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (-6296109/156250000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-8959713/250000000) := imul_px (-6296109/156250000) (-8959713/250000000) hp17 hc17 (by norm_num)
  have hi17 : (1859927873/10000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (1909019837/10000000000) := imul_nn (1859927873/10000000000) (1909019837/10000000000) hp17 hs17 (by norm_num)
  have hS17 : (2477547469/10000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (3363920189/10000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (1179163423/5000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (3231399091/10000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (3084667/16777216) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (197195/1048576) := rpow_mid 18 (by norm_num) rp247 rp248 h1 h2
  have hx18r : (20610879709081105441/512000000000000000) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (4124126942755420061/102400000000000000) := imul_nn (20610879709081105441/512000000000000000) (4124126942755420061/102400000000000000) hT hL18 (by norm_num)
  have hx18 := ared 6 (2680435/1048576) (2700685/1048576) hx18r (by norm_num)
  have hd18 := dtrig _ (5255/2048) (10125/1048576) (by norm_num) hx18
  have hc18r : (-1055102379/1250000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1667058761/2000000000) := cos_encl2 _ (5255/2048) (isub (-1055102379/1250000000) (-1667058761/2000000000) (imul_py (-1048531493/1250000000) (-8387860893/10000000000) pt274.1 hd18.1 (by norm_num)) (imul_px (-3285443/625000000) (3285443/625000000) pt274.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18r : (670344777/1250000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (2762502567/5000000000) := sin_encl2 _ (5255/2048) (iadd (670344777/1250000000) (2762502567/5000000000) (imul_nn (2721877389/5000000000) (1361002143/2500000000) pt274.2 hd18.1 (by norm_num)) (imul_nx (-40498281/5000000000) (40498281/5000000000) pt274.1 hd18.2 (by norm_num)) (by norm_num))
  have hc18 : (-1055102379/1250000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-1667058761/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc18r; exact hc18r
  have hs18 : (670344777/1250000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (2762502567/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs18r; exact hs18r
  have hr18 : (-1587378797/10000000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-766265563/5000000000) := imul_px (-1587378797/10000000000) (-766265563/5000000000) hp18 hc18 (by norm_num)
  have hi18 : (985999303/10000000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (1039031399/10000000000) := imul_nn (985999303/10000000000) (1039031399/10000000000) hp18 hs18 (by norm_num)
  have hS18 : (27817771/312500000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (1831389063/10000000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (3344326149/10000000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (427043049/1000000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (747119/4194304) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (382253/2097152) := rpow_mid 19 (by norm_num) rp250 rp251 h1 h2
  have hx19r : (167971410444454221453/4096000000000000000) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (10503181893562283429/256000000000000000) := imul_nn (167971410444454221453/4096000000000000000) (10503181893562283429/256000000000000000) hT hL19 (by norm_num)
  have hx19 := ared 6 (867573/262144) (872715/262144) hx19r (by norm_num)
  have hd19 := dtrig _ (3399/1024) (2571/262144) (by norm_num) hx19
  have hc19r : (-1971958549/2000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9824638011/10000000000) := cos_encl2 _ (3399/1024) (isub (-1971958549/2000000000) (-9824638011/10000000000) (imul_py (-4921226031/5000000000) (-4920989347/5000000000) pt275.1 hd19.1 (by norm_num)) (imul_nx (-17340683/10000000000) (17340683/10000000000) pt275.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19r : (-932309669/5000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1671472897/10000000000) := sin_encl2 _ (3399/1024) (iadd (-932309669/5000000000) (-1671472897/10000000000) (imul_py (-442022159/2500000000) (-1768003599/10000000000) pt275.2 hd19.1 (by norm_num)) (imul_nx (-48265351/5000000000) (48265351/5000000000) pt275.1 hd19.2 (by norm_num)) (by norm_num))
  have hc19 : (-1971958549/2000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-9824638011/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc19r; exact hc19r
  have hs19 : (-932309669/5000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-1671472897/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs19r; exact hs19r
  have hr19 : (-71886737/400000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-175003379/1000000000) := imul_px (-71886737/400000000) (-175003379/1000000000) hp19 hc19 (by norm_num)
  have hi19 : (-169934353/5000000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-37216817/1250000000) := imul_px (-169934353/5000000000) (-37216817/1250000000) hp19 hs19 (by norm_num)
  have hS19 : (-906999753/10000000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (81355273/10000000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (3004457443/10000000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (1986347977/5000000000) := SI_step 18 hI18 hi19 (by norm_num)
  have hL20 := logb20
  have hp20 : (2899995/16777216) ≤ (((20:ℕ)):ℝ)^(-σ) ∧ (((20:ℕ)):ℝ)^(-σ) ≤ (2968673/16777216) := rpow_mid 20 (by norm_num) rp253 rp254 h1 h2
  have hx20r : (170897539009380786303/4096000000000000000) ≤ t * Real.log (((20:ℕ)):ℝ) ∧ t * Real.log (((20:ℕ)):ℝ) ≤ (85489211890435810319/2048000000000000000) := imul_nn (170897539009380786303/4096000000000000000) (85489211890435810319/2048000000000000000) hT hL20 (by norm_num)
  have hx20 := ared 6 (4219163/1048576) (4240101/1048576) hx20r (by norm_num)
  have hd20 := dtrig _ (8261/2048) (10469/1048576) (by norm_num) hx20
  have hc20r : (-6355512289/10000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3099885013/5000000000) := cos_encl2 _ (8261/2048) (isub (-6355512289/10000000000) (-3099885013/5000000000) (imul_py (-3138898801/5000000000) (-6277484713/10000000000) pt276.1 hd20.1 (by norm_num)) (imul_nx (-77714687/10000000000) (77714687/10000000000) pt276.2 hd20.2 (by norm_num)) (by norm_num))
  have hs20r : (-7846587789/10000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1544168913/2000000000) := sin_encl2 _ (8261/2048) (iadd (-7846587789/10000000000) (-1544168913/2000000000) (imul_py (-3891955077/5000000000) (-38917611/50000000) pt276.2 hd20.1 (by norm_num)) (imul_nx (-12535527/2000000000) (12535527/2000000000) pt276.1 hd20.2 (by norm_num)) (by norm_num))
  have hc20 : (-6355512289/10000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ≤ (-3099885013/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc20r; exact hc20r
  have hs20 : (-7846587789/10000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ≤ (-1544168913/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs20r; exact hs20r
  have hr20 : (-281146731/2500000000) ≤ rr 20 σ t ∧ rr 20 σ t ≤ (-1071649913/10000000000) := imul_px (-281146731/2500000000) (-1071649913/10000000000) hp20 hc20 (by norm_num)
  have hi20 : (-1388427813/10000000000) ≤ ii 20 σ t ∧ ii 20 σ t ≤ (-166821559/1250000000) := imul_px (-1388427813/10000000000) (-166821559/1250000000) hp20 hs20 (by norm_num)
  have hS20 : (-2031586677/10000000000) ≤ SR 20 σ t ∧ SR 20 σ t ≤ (-12378683/125000000) := SR_step 19 hS19 hr20 (by norm_num)
  have hI20 : (161602963/1000000000) ≤ SI 20 σ t ∧ SI 20 σ t ≤ (1319061741/5000000000) := SI_step 19 hI19 hi20 (by norm_num)
  have hL21 := logb21
  have hp21 : (352283/2097152) ≤ (((21:ℕ)):ℝ)^(-σ) ∧ (((21:ℕ)):ℝ)^(-σ) ≤ (1443053/8388608) := rpow_mid 21 (by norm_num) rp256 rp257 h1 h2
  have hx21r : (173680871504754373607/4096000000000000000) ≤ t * Real.log (((21:ℕ)):ℝ) ∧ t * Real.log (((21:ℕ)):ℝ) ≤ (543009605033368249/12800000000000000) := imul_nn (173680871504754373607/4096000000000000000) (543009605033368249/12800000000000000) hT hL21 (by norm_num)
  have hx21 := ared 6 (1232925/262144) (1238243/262144) hx21r (by norm_num)
  have hd21 := dtrig _ (9653/2048) (2659/262144) (by norm_num) hx21
  have hc21r : (-22883501/2500000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (111332009/10000000000) := cos_encl2 _ (9653/2048) (isub (-22883501/2500000000) (111332009/10000000000) (imul_nn (9898747/10000000000) (4949629/5000000000) pt277.1 hd21.1 (by norm_num)) (imul_nx (-101432751/10000000000) (101432751/10000000000) pt277.2 hd21.2 (by norm_num)) (by norm_num))
  have hs21r : (-1250011939/1250000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4999690129/5000000000) := sin_encl2 _ (9653/2048) (iadd (-1250011939/1250000000) (-4999690129/5000000000) (imul_py (-9999995101/10000000000) (-9999480669/10000000000) pt277.2 hd21.1 (by norm_num)) (imul_px (-100411/10000000000) (100411/10000000000) pt277.1 hd21.2 (by norm_num)) (by norm_num))
  have hc21 : (-22883501/2500000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ≤ (111332009/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc21r; exact hc21r
  have hs21 : (-1250011939/1250000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ≤ (-4999690129/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs21r; exact hs21r
  have hr21 : (-15746167/10000000000) ≤ rr 21 σ t ∧ rr 21 σ t ≤ (766077/400000000) := imul_px (-15746167/10000000000) (766077/400000000) hp21 hc21 (by norm_num)
  have hi21 : (-86013483/500000000) ≤ ii 21 σ t ∧ ii 21 σ t ≤ (-83985607/500000000) := imul_px (-86013483/500000000) (-83985607/500000000) hp21 hs21 (by norm_num)
  have hS21 : (-511833211/2500000000) ≤ SR 21 σ t ∧ SR 21 σ t ≤ (-194228543/2000000000) := SR_step 20 hS20 hr21 (by norm_num)
  have hI21 : (-10424003/1000000000) ≤ SI 21 σ t ∧ SI 21 σ t ≤ (479205671/5000000000) := SI_step 20 hI20 hi21 (by norm_num)
  have hL22 := logb22
  have hp22 : (1371241/8388608) ≤ (((22:ℕ)):ℝ)^(-σ) ∧ (((22:ℕ)):ℝ)^(-σ) ≤ (175595/1048576) := rpow_mid 22 (by norm_num) rp279 rp280 h1 h2
  have hx22r : (176334698836678057531/4096000000000000000) ≤ t * Real.log (((22:ℕ)):ℝ) ∧ t * Real.log (((22:ℕ)):ℝ) ≤ (88209078491511861381/2048000000000000000) := imul_nn (176334698836678057531/4096000000000000000) (88209078491511861381/2048000000000000000) hT hL22 (by norm_num)
  have hx22 := ared 6 (5610847/1048576) (5632673/1048576) hx22r (by norm_num)
  have hd22 := dtrig _ (2745/512) (10913/1048576) (by norm_num) hx22
  have hc22r : (5960169281/10000000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (6126334133/10000000000) := cos_encl2 _ (2745/512) (isub (5960169281/10000000000) (6126334133/10000000000) (imul_nn (3021544029/5000000000) (1510853839/2500000000) pt278.1 hd22.1 (by norm_num)) (imul_nx (-82918777/10000000000) (82918777/10000000000) pt278.2 hd22.2 (by norm_num)) (by norm_num))
  have hs22r : (-2007537547/2500000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-197598141/250000000) := sin_encl2 _ (2745/512) (iadd (-2007537547/2500000000) (-197598141/250000000) (imul_py (-3983626829/5000000000) (-796682217/1000000000) pt278.2 hd22.1 (by norm_num)) (imul_px (-6289653/1000000000) (6289653/1000000000) pt278.1 hd22.2 (by norm_num)) (by norm_num))
  have hc22 : (5960169281/10000000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ≤ (6126334133/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc22r; exact hc22r
  have hs22 : (-2007537547/2500000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ≤ (-197598141/250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs22r; exact hs22r
  have hr22 : (974277077/10000000000) ≤ rr 22 σ t ∧ rr 22 σ t ≤ (51295931/500000000) := imul_nn (974277077/10000000000) (51295931/500000000) hp22 hc22 (by norm_num)
  have hi22 : (-1344732497/10000000000) ≤ ii 22 σ t ∧ ii 22 σ t ≤ (-16150157/125000000) := imul_px (-1344732497/10000000000) (-16150157/125000000) hp22 hs22 (by norm_num)
  have hS22 : (-1073055767/10000000000) ≤ SR 22 σ t ∧ SR 22 σ t ≤ (10955181/2000000000) := SR_step 21 hS21 hr22 (by norm_num)
  have hI22 : (-1448972527/10000000000) ≤ SI 22 σ t ∧ SI 22 σ t ≤ (-166800609/5000000000) := SI_step 21 hI21 hi22 (by norm_num)
  have hL23 := logb23
  have hp23 : (2671973/16777216) ≤ (((23:ℕ)):ℝ)^(-σ) ∧ (((23:ℕ)):ℝ)^(-σ) ≤ (2738239/16777216) := rpow_mid 23 (by norm_num) rp282 rp283 h1 h2
  have hx23r : (89435269268028183841/2048000000000000000) ≤ t * Real.log (((23:ℕ)):ℝ) ∧ t * Real.log (((23:ℕ)):ℝ) ≤ (89477598439995751239/2048000000000000000) := imul_nn (89435269268028183841/2048000000000000000) (89477598439995751239/2048000000000000000) hT hL23 (by norm_num)
  have hx23 := ared 6 (6260469/1048576) (6282507/1048576) hx23r (by norm_num)
  have hd23 := dtrig _ (12249/2048) (11019/1048576) (by norm_num) hx23
  have hc23r : (594684411/625000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (9578034649/10000000000) := cos_encl2 _ (12249/2048) (isub (594684411/625000000) (9578034649/10000000000) (imul_nn (9546229051/10000000000) (4773378087/5000000000) pt281.1 hd23.1 (by norm_num)) (imul_nx (-1251139/400000000) (1251139/400000000) pt281.2 hd23.2 (by norm_num)) (by norm_num))
  have hs23r : (-307680469/1000000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-575199091/2000000000) := sin_encl2 _ (12249/2048) (iadd (-307680469/1000000000) (-575199091/2000000000) (imul_py (-1488241123/5000000000) (-2976317899/10000000000) pt281.2 hd23.1 (by norm_num)) (imul_px (-25080611/2500000000) (25080611/2500000000) pt281.1 hd23.2 (by norm_num)) (by norm_num))
  have hc23 : (594684411/625000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ≤ (9578034649/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc23r; exact hc23r
  have hs23 : (-307680469/1000000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ≤ (-575199091/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs23r; exact hs23r
  have hr23 : (1515370073/10000000000) ≤ rr 23 σ t ∧ rr 23 σ t ≤ (1563247921/10000000000) := imul_nn (1515370073/10000000000) (1563247921/10000000000) hp23 hc23 (by norm_num)
  have hi23 : (-251085359/5000000000) ≤ ii 23 σ t ∧ ii 23 σ t ≤ (-57254599/1250000000) := imul_px (-251085359/5000000000) (-57254599/1250000000) hp23 hs23 (by norm_num)
  have hS23 : (221157153/5000000000) ≤ SR 23 σ t ∧ SR 23 σ t ≤ (809011913/5000000000) := SR_step 22 hS22 hr23 (by norm_num)
  have hI23 : (-390228649/2000000000) ≤ SI 23 σ t ∧ SI 23 σ t ≤ (-79163801/1000000000) := SI_step 22 hI22 hi23 (by norm_num)
  have e1 := imul_py (-341301901/5000000000) (-183145767/10000000000) hM hS23 (by norm_num)
  have e2 := imul_px (-27187390031/10000000000) (-11025530653/10000000000) hT hI23 (by norm_num)
  have e3 := icmul (34853511679/10000000000) (35954702183/10000000000) (((23:ℕ)):ℝ) (by positivity) hr23 (by norm_num)
  have hPR : (3491758923/5000000000) ≤ PRe 23 σ t ∧ PRe 23 σ t ≤ (24746025763/10000000000) := iadd (3491758923/5000000000) (24746025763/10000000000) (iadd (-27869993833/10000000000) (-560433821/500000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (6160328177/10000000000) (22545676721/10000000000) hT hS23 (by norm_num)
  have f2 := imul_nx (327787613/10000000000) (823138557/10000000000) hM hI23 (by norm_num)
  have f3 := icmul (-5774963257/5000000000) (-1316855777/1250000000) (((23:ℕ)):ℝ) (by positivity) hi23 (by norm_num)
  have hPI : (3968008959/2500000000) ≤ PIm 23 σ t ∧ PIm 23 σ t ≤ (16883907811/5000000000) := isub (3968008959/2500000000) (16883907811/5000000000) (isub (266859481/500000000) (5554472277/2500000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (37/64) ≤ σ ∧ σ ≤ (75/128) := ⟨h1, h2⟩
  have h2s : (5/32) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (11/64) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-659495217/10000000000) (-980403/15625000) hM hr23 (by norm_num)
  have u2 := imul_px (-6997287979/10000000000) (-6379302947/10000000000) hT hi23 (by norm_num)
  have hY := iadd (-1914195799/2500000000) (-7006760867/10000000000) u1 u2 (by norm_num)
  have v1 := imul_nn (21105301893/10000000000) (21782424767/10000000000) hT hr23 (by norm_num)
  have v2 := imul_nx (189655859/10000000000) (26481659/1250000000) hM hi23 (by norm_num)
  have hYI := isub (20893448621/10000000000) (5398192227/2500000000) v1 v2 (by norm_num)
  have hm := imul_py (-2471923829/10000000000) (-598449707/2500000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-972029172183/5000000000) (-971071820557/5000000000) hm hsq (by norm_num)
  have hwi := imul_nn (21761703491/10000000000) (5987300873/2500000000) hT h2s (by norm_num)
  have g1 := imul_py (-151952258257/5000000000) (-294306635121/10000000000) hw hr23 (by norm_num)
  have g2 := imul_px (-150332359/1250000000) (-199353217/2000000000) hwi hi23 (by norm_num)
  have hZ := iadd (-152553587693/5000000000) (-147651700603/5000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (164885171/500000000) (3743854257/10000000000) hwi hr23 (by norm_num)
  have g4 := imul_nx (88957324297/10000000000) (97624917463/10000000000) hw hi23 (by norm_num)
  have hZI := isub (-94327214043/10000000000) (-2130336751/250000000) g3 g4 (by norm_num)
  have hPR2 : (4690718749/5000000000) ≤ PRe2 23 σ t ∧ PRe2 23 σ t ≤ (13752238751/5000000000) := PRe2_encl 23 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (4733886113/10000000000) ≤ PIm2 23 σ t ∧ PIm2 23 σ t ≤ (2876543357/1250000000) := PIm2_encl 23 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (4690718749/5000000000)^2 ≤ PRe2 23 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (4733886113/10000000000)^2 ≤ PIm2 23 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 23 σ t (37/64) (75/128) (28537/2048) (2738239/16777216) (4690718749/5000000000) (4733886113/10000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp23.2 hdR hdI (by norm_num)

end RB2_H_c73
end EM

#print axioms EM.RB2_H_c73.tile0
#print axioms EM.RB2_H_c73.tile1
#print axioms EM.RB2_H_c73.tile2
#print axioms EM.RB2_H_c73.tile3
#print axioms EM.RB2_H_c73.tile4
#print axioms EM.RB2_H_c73.tile5
#print axioms EM.RB2_H_c73.tile6
#print axioms EM.RB2_H_c73.tile7
#print axioms EM.RB2_H_c73.tile8
#print axioms EM.RB2_H_c73.tile9
