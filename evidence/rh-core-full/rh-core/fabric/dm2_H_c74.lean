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
namespace RB2_H_c74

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

theorem pt0 : ((-2436105781/2500000000) ≤ Real.cos (3449/1024) ∧ Real.cos (3449/1024) ≤ (-9744423123/10000000000)) ∧ ((-1123189431/5000000000) ≤ Real.sin (3449/1024) ∧ Real.sin (3449/1024) ≤ (-2246378861/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp1 : (1389611/2097152) ≤ (((2:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 2 (by norm_num) (19/32) 76 128 (1389611/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp2 : (((2:ℕ)):ℝ)^(-((75/128):ℝ)) ≤ (11177257/16777216) :=
  rpow_hi 2 (by norm_num) (75/128) 75 128 (11177257/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt3 : ((-4584336363/5000000000) ≤ Real.cos (5593/2048) ∧ Real.cos (5593/2048) ≤ (-366746909/400000000)) ∧ ((3991921899/10000000000) ≤ Real.sin (5593/2048) ∧ Real.sin (5593/2048) ≤ (39919219/100000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp4 : (4369171/8388608) ≤ (((3:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 3 (by norm_num) (19/32) 76 128 (4369171/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp5 : (((3:ℕ)):ℝ)^(-((75/128):ℝ)) ≤ (4406835/8388608) :=
  rpow_hi 3 (by norm_num) (75/128) 75 128 (4406835/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt6 : ((8988695749/10000000000) ≤ Real.cos (929/2048) ∧ Real.cos (929/2048) ≤ (35954783/40000000)) ∧ ((2191081281/5000000000) ≤ Real.sin (929/2048) ∧ Real.sin (929/2048) ≤ (4382162563/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp7 : (7366253/16777216) ≤ (((4:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 4 (by norm_num) (19/32) 76 128 (7366253/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp8 : (((4:ℕ)):ℝ)^(-((75/128):ℝ)) ≤ (7446471/16777216) :=
  rpow_hi 4 (by norm_num) (75/128) 75 128 (7446471/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt9 : ((-9135148681/10000000000) ≤ Real.cos (1823/512) ∧ Real.cos (1823/512) ≤ (-228378717/250000000)) ∧ ((-2034026707/5000000000) ≤ Real.sin (1823/512) ∧ Real.sin (1823/512) ≤ (-4068053413/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp10 : (6452177/16777216) ≤ (((5:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 5 (by norm_num) (19/32) 76 128 (6452177/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp11 : (((5:ℕ)):ℝ)^(-((75/128):ℝ)) ≤ (3266911/8388608) :=
  rpow_hi 5 (by norm_num) (75/128) 75 128 (3266911/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt12 : ((9831079549/10000000000) ≤ Real.cos (12491/2048) ∧ Real.cos (12491/2048) ≤ (196621591/200000000)) ∧ ((-915133173/5000000000) ≤ Real.sin (12491/2048) ∧ Real.sin (12491/2048) ≤ (-366053269/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp13 : (5790185/16777216) ≤ (((6:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 6 (by norm_num) (19/32) 76 128 (5790185/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp14 : (((6:ℕ)):ℝ)^(-((75/128):ℝ)) ≤ (5871811/16777216) :=
  rpow_hi 6 (by norm_num) (75/128) 75 128 (5871811/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt15 : ((-3816733439/10000000000) ≤ Real.cos (4019/2048) ∧ Real.cos (4019/2048) ≤ (-1908366719/5000000000)) ∧ ((4621486391/5000000000) ≤ Real.sin (4019/2048) ∧ Real.sin (4019/2048) ≤ (9242972783/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp16 : (1320939/4194304) ≤ (((7:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 7 (by norm_num) (19/32) 76 128 (1320939/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp17 : (((7:ℕ)):ℝ)^(-((75/128):ℝ)) ≤ (1341175/4194304) :=
  rpow_hi 7 (by norm_num) (75/128) 75 128 (1341175/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt18 : ((-7774565737/10000000000) ≤ Real.cos (7827/2048) ∧ Real.cos (7827/2048) ≤ (-971820717/1250000000)) ∧ ((-3144683117/5000000000) ≤ Real.sin (7827/2048) ∧ Real.sin (7827/2048) ≤ (-6289366233/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp19 : (4881013/16777216) ≤ (((8:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 8 (by norm_num) (19/32) 76 128 (4881013/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp20 : (((8:ℕ)):ℝ)^(-((75/128):ℝ)) ≤ (4960961/16777216) :=
  rpow_hi 8 (by norm_num) (75/128) 75 128 (4960961/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt21 : ((681291191/1000000000) ≤ Real.cos (5593/1024) ∧ Real.cos (5593/1024) ≤ (6812911911/10000000000)) ∧ ((-228753909/312500000) ≤ Real.sin (5593/1024) ∧ Real.sin (5593/1024) ≤ (-7320125087/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp22 : (142229/524288) ≤ (((9:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 9 (by norm_num) (19/32) 76 128 (142229/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp23 : (((9:ℕ)):ℝ)^(-((75/128):ℝ)) ≤ (4630135/16777216) :=
  rpow_hi 9 (by norm_num) (75/128) 75 128 (4630135/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt24 : ((3993971839/5000000000) ≤ Real.cos (661/1024) ∧ Real.cos (661/1024) ≤ (7987943679/10000000000)) ∧ ((3008020769/5000000000) ≤ Real.sin (661/1024) ∧ Real.sin (661/1024) ≤ (6016041539/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp25 : (2137665/8388608) ≤ (((10:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 10 (by norm_num) (19/32) 76 128 (2137665/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp26 : (((10:ℕ)):ℝ)^(-((75/128):ℝ)) ≤ (1088235/4194304) :=
  rpow_hi 10 (by norm_num) (75/128) 75 128 (1088235/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt27 : ((-782261541/2000000000) ≤ Real.cos (505/256) ∧ Real.cos (505/256) ≤ (-488913463/1250000000)) ∧ ((920335113/1000000000) ≤ Real.sin (505/256) ∧ Real.sin (505/256) ≤ (9203351131/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp28 : (2020053/8388608) ≤ (((11:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 11 (by norm_num) (19/32) 76 128 (2020053/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp29 : (((11:ℕ)):ℝ)^(-((75/128):ℝ)) ≤ (2058255/8388608) :=
  rpow_hi 11 (by norm_num) (75/128) 75 128 (2058255/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt30 : ((-4995383013/5000000000) ≤ Real.cos (3261/1024) ∧ Real.cos (3261/1024) ≤ (-399630641/400000000)) ∧ ((-429644297/10000000000) ≤ Real.sin (3261/1024) ∧ Real.sin (3261/1024) ≤ (-53705537/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp31 : (1918341/8388608) ≤ (((12:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 12 (by norm_num) (19/32) 76 128 (1918341/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp32 : (((12:ℕ)):ℝ)^(-((75/128):ℝ)) ≤ (3911897/16777216) :=
  rpow_hi 12 (by norm_num) (75/128) 75 128 (3911897/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt33 : ((-2009362643/5000000000) ≤ Real.cos (2201/512) ∧ Real.cos (2201/512) ≤ (-803745057/2000000000)) ∧ ((-9156956213/10000000000) ≤ Real.sin (2201/512) ∧ Real.sin (2201/512) ≤ (-2289239053/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp34 : (3658607/16777216) ≤ (((13:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 13 (by norm_num) (19/32) 76 128 (3658607/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp35 : (((13:ℕ)):ℝ)^(-((75/128):ℝ)) ≤ (3732665/16777216) :=
  rpow_hi 13 (by norm_num) (75/128) 75 128 (3732665/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt36 : ((2899743457/5000000000) ≤ Real.cos (5459/1024) ∧ Real.cos (5459/1024) ≤ (1159897383/2000000000)) ∧ ((-8146530031/10000000000) ≤ Real.sin (5459/1024) ∧ Real.sin (5459/1024) ≤ (-814653003/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp37 : (437639/2097152) ≤ (((14:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 14 (by norm_num) (19/32) 76 128 (437639/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp38 : (((14:ℕ)):ℝ)^(-((75/128):ℝ)) ≤ (3574051/16777216) :=
  rpow_hi 14 (by norm_num) (75/128) 75 128 (3574051/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt39 : ((4999827003/5000000000) ≤ Real.cos (12885/2048) ∧ Real.cos (12885/2048) ≤ (9999654007/10000000000)) ∧ ((83185031/10000000000) ≤ Real.sin (12885/2048) ∧ Real.sin (12885/2048) ≤ (10398129/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp40 : (3360589/16777216) ≤ (((15:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 15 (by norm_num) (19/32) 76 128 (3360589/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp41 : (((15:ℕ)):ℝ)^(-((75/128):ℝ)) ≤ (1716225/8388608) :=
  rpow_hi 15 (by norm_num) (75/128) 75 128 (1716225/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt42 : ((6163176193/10000000000) ≤ Real.cos (1857/2048) ∧ Real.cos (1857/2048) ≤ (3081588097/5000000000)) ∧ ((314999071/400000000) ≤ Real.sin (1857/2048) ∧ Real.sin (1857/2048) ≤ (984372097/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp43 : (404281/2097152) ≤ (((16:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 16 (by norm_num) (19/32) 76 128 (404281/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp44 : (((16:ℕ)):ℝ)^(-((75/128):ℝ)) ≤ (1652537/8388608) :=
  rpow_hi 16 (by norm_num) (75/128) 75 128 (1652537/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt45 : ((-1792068943/10000000000) ≤ Real.cos (1793/1024) ∧ Real.cos (1793/1024) ≤ (-896034471/5000000000)) ∧ ((2459528523/2500000000) ≤ Real.sin (1793/1024) ∧ Real.sin (1793/1024) ≤ (9838114093/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp46 : (3119899/16777216) ≤ (((17:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 17 (by norm_num) (19/32) 76 128 (3119899/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp47 : (((17:ℕ)):ℝ)^(-((75/128):ℝ)) ≤ (3189731/16777216) :=
  rpow_hi 17 (by norm_num) (75/128) 75 128 (3189731/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt48 : ((-1656613447/2000000000) ≤ Real.cos (163/64) ∧ Real.cos (163/64) ≤ (-4141533617/5000000000)) ∧ ((2801374537/5000000000) ≤ Real.sin (163/64) ∧ Real.sin (163/64) ≤ (224109963/400000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp49 : (3015793/16777216) ≤ (((18:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 18 (by norm_num) (19/32) 76 128 (3015793/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp50 : (((18:ℕ)):ℝ)^(-((75/128):ℝ)) ≤ (24099/131072) :=
  rpow_hi 18 (by norm_num) (75/128) 75 128 (24099/131072) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt51 : ((-1234388201/1250000000) ≤ Real.cos (3379/1024) ∧ Real.cos (3379/1024) ≤ (-9875105607/10000000000)) ∧ ((-19694103/125000000) ≤ Real.sin (3379/1024) ∧ Real.sin (3379/1024) ≤ (-1575528239/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp52 : (730129/4194304) ≤ (((19:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 19 (by norm_num) (19/32) 76 128 (730129/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp53 : (((19:ℕ)):ℝ)^(-((75/128):ℝ)) ≤ (2988481/16777216) :=
  rpow_hi 19 (by norm_num) (75/128) 75 128 (2988481/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt54 : ((-4866669179/5000000000) ≤ Real.cos (1727/512) ∧ Real.cos (1727/512) ≤ (-9733338357/10000000000)) ∧ ((-458786417/2000000000) ≤ Real.sin (1727/512) ∧ Real.sin (1727/512) ≤ (-573483021/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt55 : ((-2299416063/2500000000) ≤ Real.cos (701/256) ∧ Real.cos (701/256) ≤ (-9197664251/10000000000)) ∧ ((3924662063/10000000000) ≤ Real.sin (701/256) ∧ Real.sin (701/256) ≤ (245291379/625000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt56 : ((8949833969/10000000000) ≤ Real.cos (947/2048) ∧ Real.cos (947/2048) ≤ (894983397/1000000000)) ∧ ((4460994499/10000000000) ≤ Real.sin (947/2048) ∧ Real.sin (947/2048) ≤ (8921989/20000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt57 : ((-9090922661/10000000000) ≤ Real.cos (3657/1024) ∧ Real.cos (3657/1024) ≤ (-454546133/500000000)) ∧ ((-2082974147/5000000000) ≤ Real.sin (3657/1024) ∧ Real.sin (3657/1024) ≤ (-4165948293/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt58 : ((9851852453/10000000000) ≤ Real.cos (12515/2048) ∧ Real.cos (12515/2048) ≤ (4925926227/5000000000)) ∧ ((-1714935347/10000000000) ≤ Real.sin (12515/2048) ∧ Real.sin (12515/2048) ≤ (-857467673/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt59 : ((-786753029/2000000000) ≤ Real.cos (4045/2048) ∧ Real.cos (4045/2048) ≤ (-491720643/1250000000)) ∧ ((9193774621/10000000000) ≤ Real.sin (4045/2048) ∧ Real.sin (4045/2048) ≤ (4596887311/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt60 : ((-3843927193/5000000000) ≤ Real.cos (7855/2048) ∧ Real.cos (7855/2048) ≤ (-1537570877/2000000000)) ∧ ((-3197534009/5000000000) ≤ Real.sin (7855/2048) ∧ Real.sin (7855/2048) ≤ (-6395068017/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt61 : ((6919405537/10000000000) ≤ Real.cos (701/128) ∧ Real.cos (701/128) ≤ (3459702769/5000000000)) ∧ ((-7219544793/10000000000) ≤ Real.sin (701/128) ∧ Real.sin (701/128) ≤ (-902443099/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt62 : ((7892971783/10000000000) ≤ Real.cos (677/1024) ∧ Real.cos (677/1024) ≤ (986621473/1250000000)) ∧ ((3070056857/5000000000) ≤ Real.sin (677/1024) ∧ Real.sin (677/1024) ≤ (1228022743/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt63 : ((-4059089723/10000000000) ≤ Real.cos (4073/2048) ∧ Real.cos (4073/2048) ≤ (-2029544861/5000000000)) ∧ ((9139135113/10000000000) ≤ Real.sin (4073/2048) ∧ Real.sin (4073/2048) ≤ (4569567557/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt64 : ((-623909149/625000000) ≤ Real.cos (6555/2048) ∧ Real.cos (6555/2048) ≤ (-9982546383/10000000000)) ∧ ((-590565579/10000000000) ≤ Real.sin (6555/2048) ∧ Real.sin (6555/2048) ≤ (-295282789/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt65 : ((-3861655107/10000000000) ≤ Real.cos (8839/2048) ∧ Real.cos (8839/2048) ≤ (-1930827553/5000000000)) ∧ ((-9224295087/10000000000) ≤ Real.sin (8839/2048) ∧ Real.sin (8839/2048) ≤ (-4612147543/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt66 : ((371116011/625000000) ≤ Real.cos (10953/2048) ∧ Real.cos (10953/2048) ≤ (5937856177/10000000000)) ∧ ((-804623291/1000000000) ≤ Real.sin (10953/2048) ∧ Real.sin (10953/2048) ≤ (-8046232909/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt67 : ((4998262029/5000000000) ≤ Real.cos (27/1024) ∧ Real.cos (27/1024) ≤ (9996524059/10000000000)) ∧ ((65910331/2500000000) ≤ Real.sin (27/1024) ∧ Real.sin (27/1024) ≤ (10545653/400000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt68 : ((1504001489/2500000000) ≤ Real.cos (1895/2048) ∧ Real.cos (1895/2048) ≤ (6016005957/10000000000)) ∧ ((1996992619/2500000000) ≤ Real.sin (1895/2048) ∧ Real.sin (1895/2048) ≤ (7987970477/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt69 : ((-494769899/2500000000) ≤ Real.cos (3625/2048) ∧ Real.cos (3625/2048) ≤ (-395815919/2000000000)) ∧ ((392088243/400000000) ≤ Real.sin (3625/2048) ∧ Real.sin (3625/2048) ≤ (2450551519/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt70 : ((-1048531493/1250000000) ≤ Real.cos (5255/2048) ∧ Real.cos (5255/2048) ≤ (-8388251943/10000000000)) ∧ ((5444008571/10000000000) ≤ Real.sin (5255/2048) ∧ Real.sin (5255/2048) ≤ (1361002143/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt71 : ((-4921226031/5000000000) ≤ Real.cos (3399/1024) ∧ Real.cos (3399/1024) ≤ (-9842452061/10000000000)) ∧ ((-442022159/2500000000) ≤ Real.sin (3399/1024) ∧ Real.sin (3399/1024) ≤ (-353617727/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt72 : ((-3138898801/5000000000) ≤ Real.cos (8261/2048) ∧ Real.cos (8261/2048) ≤ (-6277797601/10000000000)) ∧ ((-3891955077/5000000000) ≤ Real.sin (8261/2048) ∧ Real.sin (8261/2048) ≤ (-7783910153/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp73 : (2832911/16777216) ≤ (((20:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 20 (by norm_num) (19/32) 76 128 (2832911/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp74 : (((20:ℕ)):ℝ)^(-((75/128):ℝ)) ≤ (90625/524288) :=
  rpow_hi 20 (by norm_num) (75/128) 75 128 (90625/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt75 : ((9899257/10000000000) ≤ Real.cos (9653/2048) ∧ Real.cos (9653/2048) ≤ (4949629/5000000000)) ∧ ((-9999995101/10000000000) ≤ Real.sin (9653/2048) ∧ Real.sin (9653/2048) ≤ (-99999951/100000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp76 : (2752021/16777216) ≤ (((21:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 21 (by norm_num) (19/32) 76 128 (2752021/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp77 : (((21:ℕ)):ℝ)^(-((75/128):ℝ)) ≤ (2818269/16777216) :=
  rpow_hi 21 (by norm_num) (75/128) 75 128 (2818269/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt78 : ((-194463273/200000000) ≤ Real.cos (6917/2048) ∧ Real.cos (6917/2048) ≤ (-9723163649/10000000000)) ∧ ((-2336683257/10000000000) ≤ Real.sin (6917/2048) ∧ Real.sin (6917/2048) ≤ (-292085407/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp79 : (2794313/4194304) ≤ (((2:ℕ)):ℝ)^(-((75/128):ℝ)) :=
  rpow_lo 2 (by norm_num) (75/128) 75 128 (2794313/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp80 : (((2:ℕ)):ℝ)^(-((37/64):ℝ)) ≤ (2809487/4194304) :=
  rpow_hi 2 (by norm_num) (37/64) 74 128 (2809487/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt81 : ((-9226162379/10000000000) ≤ Real.cos (5623/2048) ∧ Real.cos (5623/2048) ≤ (-4613081189/5000000000)) ∧ ((3857191693/10000000000) ≤ Real.sin (5623/2048) ∧ Real.sin (5623/2048) ≤ (1928595847/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp82 : (8813665/16777216) ≤ (((3:ℕ)):ℝ)^(-((75/128):ℝ)) :=
  rpow_lo 3 (by norm_num) (75/128) 75 128 (8813665/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp83 : (((3:ℕ)):ℝ)^(-((37/64):ℝ)) ≤ (4444821/8388608) :=
  rpow_hi 3 (by norm_num) (37/64) 74 128 (4444821/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt84 : ((4454031617/5000000000) ≤ Real.cos (483/1024) ∧ Real.cos (483/1024) ≤ (1781612647/2000000000)) ∧ ((4543832019/10000000000) ≤ Real.sin (483/1024) ∧ Real.sin (483/1024) ≤ (227191601/500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp85 : (3723233/8388608) ≤ (((4:ℕ)):ℝ)^(-((75/128):ℝ)) :=
  rpow_lo 4 (by norm_num) (75/128) 75 128 (3723233/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp86 : (((4:ℕ)):ℝ)^(-((37/64):ℝ)) ≤ (3763779/8388608) :=
  rpow_hi 4 (by norm_num) (37/64) 74 128 (3763779/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt87 : ((-9045647607/10000000000) ≤ Real.cos (917/256) ∧ Real.cos (917/256) ≤ (-4522823803/5000000000)) ∧ ((-85267249/200000000) ≤ Real.sin (917/256) ∧ Real.sin (917/256) ≤ (-4263362449/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp88 : (6533817/16777216) ≤ (((5:ℕ)):ℝ)^(-((75/128):ℝ)) :=
  rpow_lo 5 (by norm_num) (75/128) 75 128 (6533817/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp89 : (((5:ℕ)):ℝ)^(-((37/64):ℝ)) ≤ (413531/1048576) :=
  rpow_hi 5 (by norm_num) (37/64) 74 128 (413531/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt90 : ((9872052191/10000000000) ≤ Real.cos (3135/512) ∧ Real.cos (3135/512) ≤ (308501631/312500000)) ∧ ((-398637173/2500000000) ≤ Real.sin (3135/512) ∧ Real.sin (3135/512) ≤ (-1594548691/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp91 : (2935903/8388608) ≤ (((6:ℕ)):ℝ)^(-((75/128):ℝ)) :=
  rpow_lo 6 (by norm_num) (75/128) 75 128 (2935903/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp92 : (((6:ℕ)):ℝ)^(-((37/64):ℝ)) ≤ (5954583/16777216) :=
  rpow_hi 6 (by norm_num) (37/64) 74 128 (5954583/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt93 : ((-4054626771/10000000000) ≤ Real.cos (509/256) ∧ Real.cos (509/256) ≤ (-405462677/1000000000)) ∧ ((9141116001/10000000000) ≤ Real.sin (509/256) ∧ Real.sin (509/256) ≤ (4570558001/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp94 : (5364695/16777216) ≤ (((7:ℕ)):ℝ)^(-((75/128):ℝ)) :=
  rpow_lo 7 (by norm_num) (75/128) 75 128 (5364695/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp95 : (((7:ℕ)):ℝ)^(-((37/64):ℝ)) ≤ (170215/524288) :=
  rpow_hi 7 (by norm_num) (37/64) 74 128 (170215/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt96 : ((-7599706043/10000000000) ≤ Real.cos (7883/2048) ∧ Real.cos (7883/2048) ≤ (-3799853021/5000000000)) ∧ ((-6499574453/10000000000) ≤ Real.sin (7883/2048) ∧ Real.sin (7883/2048) ≤ (-1624893613/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp97 : (1240239/4194304) ≤ (((8:ℕ)):ℝ)^(-((75/128):ℝ)) :=
  rpow_lo 8 (by norm_num) (75/128) 75 128 (1240239/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp98 : (((8:ℕ)):ℝ)^(-((37/64):ℝ)) ≤ (5042213/16777216) :=
  rpow_hi 8 (by norm_num) (37/64) 74 128 (5042213/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt99 : ((7020938309/10000000000) ≤ Real.cos (11245/2048) ∧ Real.cos (11245/2048) ≤ (702093831/1000000000)) ∧ ((-356042221/500000000) ≤ Real.sin (11245/2048) ∧ Real.sin (11245/2048) ≤ (-7120844419/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp100 : (2315065/8388608) ≤ (((9:ℕ)):ℝ)^(-((75/128):ℝ)) :=
  rpow_lo 9 (by norm_num) (75/128) 75 128 (2315065/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp101 : (((9:ℕ)):ℝ)^(-((37/64):ℝ)) ≤ (4710301/16777216) :=
  rpow_hi 9 (by norm_num) (37/64) 74 128 (4710301/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt102 : ((1559825991/2000000000) ≤ Real.cos (1385/2048) ∧ Real.cos (1385/2048) ≤ (1949782489/2500000000)) ∧ ((6258879447/10000000000) ≤ Real.sin (1385/2048) ∧ Real.sin (1385/2048) ≤ (782359931/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp103 : (4352935/16777216) ≤ (((10:ℕ)):ℝ)^(-((75/128):ℝ)) :=
  rpow_lo 10 (by norm_num) (75/128) 75 128 (4352935/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp104 : (((10:ℕ)):ℝ)^(-((37/64):ℝ)) ≤ (4431953/16777216) :=
  rpow_hi 10 (by norm_num) (37/64) 74 128 (4431953/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt105 : ((-2100693707/5000000000) ≤ Real.cos (4105/2048) ∧ Real.cos (4105/2048) ≤ (-4201387413/10000000000)) ∧ ((9074598823/10000000000) ≤ Real.sin (4105/2048) ∧ Real.sin (4105/2048) ≤ (1134324853/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp106 : (4116505/16777216) ≤ (((11:ℕ)):ℝ)^(-((75/128):ℝ)) :=
  rpow_lo 11 (by norm_num) (75/128) 75 128 (4116505/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp107 : (((11:ℕ)):ℝ)^(-((37/64):ℝ)) ≤ (4194353/16777216) :=
  rpow_hi 11 (by norm_num) (37/64) 74 128 (4194353/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt108 : ((-99713669/100000000) ≤ Real.cos (6589/2048) ∧ Real.cos (6589/2048) ≤ (-9971366899/10000000000)) ∧ ((-189050613/2500000000) ≤ Real.sin (6589/2048) ∧ Real.sin (6589/2048) ≤ (-756202451/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp109 : (977973/4194304) ≤ (((12:ℕ)):ℝ)^(-((75/128):ℝ)) :=
  rpow_lo 12 (by norm_num) (75/128) 75 128 (977973/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp110 : (((12:ℕ)):ℝ)^(-((37/64):ℝ)) ≤ (1994291/8388608) :=
  rpow_hi 12 (by norm_num) (37/64) 74 128 (1994291/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt111 : ((-3707992283/10000000000) ≤ Real.cos (8873/2048) ∧ Real.cos (8873/2048) ≤ (-1853996141/5000000000)) ∧ ((-9287130517/10000000000) ≤ Real.sin (8873/2048) ∧ Real.sin (8873/2048) ≤ (-2321782629/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp112 : (933165/4194304) ≤ (((13:ℕ)):ℝ)^(-((75/128):ℝ)) :=
  rpow_lo 13 (by norm_num) (75/128) 75 128 (933165/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp113 : (((13:ℕ)):ℝ)^(-((37/64):ℝ)) ≤ (3808217/16777216) :=
  rpow_hi 13 (by norm_num) (37/64) 74 128 (3808217/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt114 : ((6078369233/10000000000) ≤ Real.cos (10989/2048) ∧ Real.cos (10989/2048) ≤ (3039184617/5000000000)) ∧ ((-3970309417/5000000000) ≤ Real.sin (10989/2048) ∧ Real.sin (10989/2048) ≤ (-7940618833/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp115 : (1787023/8388608) ≤ (((14:ℕ)):ℝ)^(-((75/128):ℝ)) :=
  rpow_lo 14 (by norm_num) (75/128) 75 128 (1787023/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp116 : (((14:ℕ)):ℝ)^(-((37/64):ℝ)) ≤ (3648505/16777216) :=
  rpow_hi 14 (by norm_num) (37/64) 74 128 (3648505/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt117 : ((9990345601/10000000000) ≤ Real.cos (45/1024) ∧ Real.cos (45/1024) ≤ (4995172801/5000000000)) ∧ ((219655847/5000000000) ≤ Real.sin (45/1024) ∧ Real.sin (45/1024) ≤ (87862339/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp118 : (3432445/16777216) ≤ (((15:ℕ)):ℝ)^(-((75/128):ℝ)) :=
  rpow_lo 15 (by norm_num) (75/128) 75 128 (3432445/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp119 : (((15:ℕ)):ℝ)^(-((37/64):ℝ)) ≤ (3505843/16777216) :=
  rpow_hi 15 (by norm_num) (37/64) 74 128 (3505843/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt120 : ((1467679529/2500000000) ≤ Real.cos (483/512) ∧ Real.cos (483/512) ≤ (5870718117/10000000000)) ∧ ((809534859/1000000000) ≤ Real.sin (483/512) ∧ Real.sin (483/512) ≤ (8095348591/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp121 : (3305069/16777216) ≤ (((16:ℕ)):ℝ)^(-((75/128):ℝ)) :=
  rpow_lo 16 (by norm_num) (75/128) 75 128 (3305069/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp122 : (((16:ℕ)):ℝ)^(-((37/64):ℝ)) ≤ (1688723/8388608) :=
  rpow_hi 16 (by norm_num) (37/64) 74 128 (1688723/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt123 : ((-1080302683/5000000000) ≤ Real.cos (3663/2048) ∧ Real.cos (3663/2048) ≤ (-432121073/2000000000)) ∧ ((9763799693/10000000000) ≤ Real.sin (3663/2048) ∧ Real.sin (3663/2048) ≤ (4881899847/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp124 : (1594863/8388608) ≤ (((17:ℕ)):ℝ)^(-((75/128):ℝ)) :=
  rpow_lo 17 (by norm_num) (75/128) 75 128 (1594863/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp125 : (((17:ℕ)):ℝ)^(-((37/64):ℝ)) ≤ (3261121/16777216) :=
  rpow_hi 17 (by norm_num) (37/64) 74 128 (3261121/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt126 : ((-4245197437/5000000000) ≤ Real.cos (2647/1024) ∧ Real.cos (2647/1024) ≤ (-8490394873/10000000000)) ∧ ((5283293943/10000000000) ≤ Real.sin (2647/1024) ∧ Real.sin (2647/1024) ≤ (660411743/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp127 : (3084667/16777216) ≤ (((18:ℕ)):ℝ)^(-((75/128):ℝ)) :=
  rpow_lo 18 (by norm_num) (75/128) 75 128 (3084667/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp128 : (((18:ℕ)):ℝ)^(-((37/64):ℝ)) ≤ (197195/1048576) :=
  rpow_hi 18 (by norm_num) (37/64) 74 128 (197195/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt129 : ((-9806044037/10000000000) ≤ Real.cos (3419/1024) ∧ Real.cos (3419/1024) ≤ (-2451511009/2500000000)) ∧ ((-1959974581/10000000000) ≤ Real.sin (3419/1024) ∧ Real.sin (3419/1024) ≤ (-97998729/500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp130 : (747119/4194304) ≤ (((19:ℕ)):ℝ)^(-((75/128):ℝ)) :=
  rpow_lo 19 (by norm_num) (75/128) 75 128 (747119/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp131 : (((19:ℕ)):ℝ)^(-((37/64):ℝ)) ≤ (382253/2097152) :=
  rpow_hi 19 (by norm_num) (37/64) 74 128 (382253/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt132 : ((-6120719807/10000000000) ≤ Real.cos (4151/1024) ∧ Real.cos (4151/1024) ≤ (-3060359903/5000000000)) ∧ ((-988502569/1250000000) ≤ Real.sin (4151/1024) ∧ Real.sin (4151/1024) ≤ (-7908020551/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp133 : (2899995/16777216) ≤ (((20:ℕ)):ℝ)^(-((75/128):ℝ)) :=
  rpow_lo 20 (by norm_num) (75/128) 75 128 (2899995/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp134 : (((20:ℕ)):ℝ)^(-((37/64):ℝ)) ≤ (2968673/16777216) :=
  rpow_hi 20 (by norm_num) (37/64) 74 128 (2968673/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt135 : ((42015823/2000000000) ≤ Real.cos (4847/1024) ∧ Real.cos (4847/1024) ≤ (52519779/2500000000)) ∧ ((-1999558619/2000000000) ≤ Real.sin (4847/1024) ∧ Real.sin (4847/1024) ≤ (-4998896547/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp136 : (352283/2097152) ≤ (((21:ℕ)):ℝ)^(-((75/128):ℝ)) :=
  rpow_lo 21 (by norm_num) (75/128) 75 128 (352283/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp137 : (((21:ℕ)):ℝ)^(-((37/64):ℝ)) ≤ (1443053/8388608) :=
  rpow_hi 21 (by norm_num) (37/64) 74 128 (1443053/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt138 : ((124110481/200000000) ≤ Real.cos (5511/1024) ∧ Real.cos (5511/1024) ≤ (6205524051/10000000000)) ∧ ((-7841649779/10000000000) ≤ Real.sin (5511/1024) ∧ Real.sin (5511/1024) ≤ (-3920824889/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp139 : (1371241/8388608) ≤ (((22:ℕ)):ℝ)^(-((75/128):ℝ)) :=
  rpow_lo 22 (by norm_num) (75/128) 75 128 (1371241/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp140 : (((22:ℕ)):ℝ)^(-((37/64):ℝ)) ≤ (175595/1048576) :=
  rpow_hi 22 (by norm_num) (37/64) 74 128 (175595/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt141 : ((9605785563/10000000000) ≤ Real.cos (12291/2048) ∧ Real.cos (12291/2048) ≤ (2401446391/2500000000)) ∧ ((-556017399/2000000000) ≤ Real.sin (12291/2048) ∧ Real.sin (12291/2048) ≤ (-1390043497/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp142 : (2671973/16777216) ≤ (((23:ℕ)):ℝ)^(-((75/128):ℝ)) :=
  rpow_lo 23 (by norm_num) (75/128) 75 128 (2671973/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp143 : (((23:ℕ)):ℝ)^(-((37/64):ℝ)) ≤ (2738239/16777216) :=
  rpow_hi 23 (by norm_num) (37/64) 74 128 (2738239/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt144 : ((9518677271/10000000000) ≤ Real.cos (319/1024) ∧ Real.cos (319/1024) ≤ (1189834659/1250000000)) ∧ ((122603641/400000000) ≤ Real.sin (319/1024) ∧ Real.sin (319/1024) ≤ (1532545513/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp145 : (2606165/16777216) ≤ (((24:ℕ)):ℝ)^(-((75/128):ℝ)) :=
  rpow_lo 24 (by norm_num) (75/128) 75 128 (2606165/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp146 : (((24:ℕ)):ℝ)^(-((37/64):ℝ)) ≤ (333961/2097152) :=
  rpow_hi 24 (by norm_num) (37/64) 74 128 (333961/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt147 : ((6368650839/10000000000) ≤ Real.cos (1803/2048) ∧ Real.cos (1803/2048) ≤ (159216271/250000000)) ∧ ((3854876343/5000000000) ≤ Real.sin (1803/2048) ∧ Real.sin (1803/2048) ≤ (7709752687/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp148 : (318071/2097152) ≤ (((25:ℕ)):ℝ)^(-((75/128):ℝ)) :=
  rpow_lo 25 (by norm_num) (75/128) 75 128 (318071/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp149 : (((25:ℕ)):ℝ)^(-((37/64):ℝ)) ≤ (2609373/16777216) :=
  rpow_hi 25 (by norm_num) (37/64) 74 128 (2609373/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt150 : ((715288627/5000000000) ≤ Real.cos (2923/2048) ∧ Real.cos (2923/2048) ≤ (286115451/2000000000)) ∧ ((4948571731/5000000000) ≤ Real.sin (2923/2048) ∧ Real.sin (2923/2048) ≤ (9897143463/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp151 : (1243379/8388608) ≤ (((26:ℕ)):ℝ)^(-((75/128):ℝ)) :=
  rpow_lo 26 (by norm_num) (75/128) 75 128 (1243379/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp152 : (((26:ℕ)):ℝ)^(-((37/64):ℝ)) ≤ (2550873/16777216) :=
  rpow_hi 26 (by norm_num) (37/64) 74 128 (2550873/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt153 : ((-9712801169/10000000000) ≤ Real.cos (3463/1024) ∧ Real.cos (3463/1024) ≤ (-607050073/625000000)) ∧ ((-2379389303/10000000000) ≤ Real.sin (3463/1024) ∧ Real.sin (3463/1024) ≤ (-1189694651/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp154 : (2801889/4194304) ≤ (((2:ℕ)):ℝ)^(-((149/256):ℝ)) :=
  rpow_lo 2 (by norm_num) (149/256) 149 256 (2801889/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp155 : (((2:ℕ)):ℝ)^(-((37/64):ℝ)) ≤ (2809487/4194304) :=
  rpow_hi 2 (by norm_num) (37/64) 148 256 (2809487/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt156 : ((-9252314127/10000000000) ≤ Real.cos (5637/2048) ∧ Real.cos (5637/2048) ≤ (-4626157063/5000000000)) ∧ ((237127037/625000000) ≤ Real.sin (5637/2048) ∧ Real.sin (5637/2048) ≤ (3794032593/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp157 : (4425785/8388608) ≤ (((3:ℕ)):ℝ)^(-((149/256):ℝ)) :=
  rpow_lo 3 (by norm_num) (149/256) 149 256 (4425785/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp158 : (((3:ℕ)):ℝ)^(-((37/64):ℝ)) ≤ (4444821/8388608) :=
  rpow_hi 3 (by norm_num) (37/64) 148 256 (4444821/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt159 : ((1773105159/2000000000) ≤ Real.cos (985/2048) ∧ Real.cos (985/2048) ≤ (2216381449/2500000000)) ∧ ((4626278457/10000000000) ≤ Real.sin (985/2048) ∧ Real.sin (985/2048) ≤ (2313139229/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp160 : (1871725/4194304) ≤ (((4:ℕ)):ℝ)^(-((149/256):ℝ)) :=
  rpow_lo 4 (by norm_num) (149/256) 149 256 (1871725/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp161 : (((4:ℕ)):ℝ)^(-((37/64):ℝ)) ≤ (3763779/8388608) :=
  rpow_hi 4 (by norm_num) (37/64) 148 256 (3763779/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt162 : ((-9001456717/10000000000) ≤ Real.cos (7357/2048) ∧ Real.cos (7357/2048) ≤ (-2250364179/2500000000)) ∧ ((-2177944959/5000000000) ≤ Real.sin (7357/2048) ∧ Real.sin (7357/2048) ≤ (-4355889917/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp163 : (410939/1048576) ≤ (((5:ℕ)):ℝ)^(-((149/256):ℝ)) :=
  rpow_lo 5 (by norm_num) (149/256) 149 256 (410939/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp164 : (((5:ℕ)):ℝ)^(-((37/64):ℝ)) ≤ (413531/1048576) :=
  rpow_hi 5 (by norm_num) (37/64) 148 256 (413531/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt165 : ((9890060029/10000000000) ≤ Real.cos (3141/512) ∧ Real.cos (3141/512) ≤ (989006003/1000000000)) ∧ ((-73937687/500000000) ≤ Real.sin (3141/512) ∧ Real.sin (3141/512) ≤ (-1478753739/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp166 : (5913047/16777216) ≤ (((6:ℕ)):ℝ)^(-((149/256):ℝ)) :=
  rpow_lo 6 (by norm_num) (149/256) 149 256 (5913047/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp167 : (((6:ℕ)):ℝ)^(-((37/64):ℝ)) ≤ (5954583/16777216) :=
  rpow_hi 6 (by norm_num) (37/64) 148 256 (5954583/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt168 : ((-2085173119/5000000000) ≤ Real.cos (2049/1024) ∧ Real.cos (2049/1024) ≤ (-4170346237/10000000000)) ∧ ((9088905999/10000000000) ≤ Real.sin (2049/1024) ∧ Real.sin (2049/1024) ≤ (4544453/5000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp169 : (5405629/16777216) ≤ (((7:ℕ)):ℝ)^(-((149/256):ℝ)) :=
  rpow_lo 7 (by norm_num) (149/256) 149 256 (5405629/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp170 : (((7:ℕ)):ℝ)^(-((37/64):ℝ)) ≤ (170215/524288) :=
  rpow_hi 7 (by norm_num) (37/64) 148 256 (170215/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt171 : ((-234691787/312500000) ≤ Real.cos (7911/2048) ∧ Real.cos (7911/2048) ≤ (-7510137183/10000000000)) ∧ ((-3301433003/5000000000) ≤ Real.sin (7911/2048) ∧ Real.sin (7911/2048) ≤ (-1320573201/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp172 : (5001417/16777216) ≤ (((8:ℕ)):ℝ)^(-((149/256):ℝ)) :=
  rpow_lo 8 (by norm_num) (149/256) 149 256 (5001417/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp173 : (((8:ℕ)):ℝ)^(-((37/64):ℝ)) ≤ (5042213/16777216) :=
  rpow_hi 8 (by norm_num) (37/64) 148 256 (5042213/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt174 : ((1781122643/2500000000) ≤ Real.cos (11275/2048) ∧ Real.cos (11275/2048) ≤ (7124490573/10000000000)) ∧ ((-438577397/625000000) ≤ Real.sin (11275/2048) ∧ Real.sin (11275/2048) ≤ (-7017238351/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp175 : (4670041/16777216) ≤ (((9:ℕ)):ℝ)^(-((149/256):ℝ)) :=
  rpow_lo 9 (by norm_num) (149/256) 149 256 (4670041/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp176 : (((9:ℕ)):ℝ)^(-((37/64):ℝ)) ≤ (4710301/16777216) :=
  rpow_hi 9 (by norm_num) (37/64) 148 256 (4710301/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt177 : ((3851750611/5000000000) ≤ Real.cos (177/256) ∧ Real.cos (177/256) ≤ (7703501223/10000000000)) ∧ ((6376211171/10000000000) ≤ Real.sin (177/256) ∧ Real.sin (177/256) ≤ (1594052793/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp178 : (549033/2097152) ≤ (((10:ℕ)):ℝ)^(-((149/256):ℝ)) :=
  rpow_lo 10 (by norm_num) (149/256) 149 256 (549033/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp179 : (((10:ℕ)):ℝ)^(-((37/64):ℝ)) ≤ (4431953/16777216) :=
  rpow_hi 10 (by norm_num) (37/64) 148 256 (4431953/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt180 : ((-4342659397/10000000000) ≤ Real.cos (4137/2048) ∧ Real.cos (4137/2048) ≤ (-1085664849/2500000000)) ∧ ((9007847099/10000000000) ≤ Real.sin (4137/2048) ∧ Real.sin (4137/2048) ≤ (90078471/100000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp181 : (1038811/4194304) ≤ (((11:ℕ)):ℝ)^(-((149/256):ℝ)) :=
  rpow_lo 11 (by norm_num) (149/256) 149 256 (1038811/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp182 : (((11:ℕ)):ℝ)^(-((37/64):ℝ)) ≤ (4194353/16777216) :=
  rpow_hi 11 (by norm_num) (37/64) 148 256 (4194353/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt183 : ((-9957888081/10000000000) ≤ Real.cos (3311/1024) ∧ Real.cos (3311/1024) ≤ (-124473601/125000000)) ∧ ((-229192193/2500000000) ≤ Real.sin (3311/1024) ∧ Real.sin (3311/1024) ≤ (-916768771/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp184 : (123439/524288) ≤ (((12:ℕ)):ℝ)^(-((149/256):ℝ)) :=
  rpow_lo 12 (by norm_num) (149/256) 149 256 (123439/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp185 : (((12:ℕ)):ℝ)^(-((37/64):ℝ)) ≤ (1994291/8388608) :=
  rpow_hi 12 (by norm_num) (37/64) 148 256 (1994291/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt186 : ((-354874293/1000000000) ≤ Real.cos (2227/512) ∧ Real.cos (2227/512) ≤ (-3548742929/10000000000)) ∧ ((-4674570131/5000000000) ≤ Real.sin (2227/512) ∧ Real.sin (2227/512) ≤ (-9349140261/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp187 : (3770247/16777216) ≤ (((13:ℕ)):ℝ)^(-((149/256):ℝ)) :=
  rpow_lo 13 (by norm_num) (149/256) 149 256 (3770247/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp188 : (((13:ℕ)):ℝ)^(-((37/64):ℝ)) ≤ (3808217/16777216) :=
  rpow_hi 13 (by norm_num) (37/64) 148 256 (3808217/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt189 : ((6213178951/10000000000) ≤ Real.cos (689/128) ∧ Real.cos (689/128) ≤ (776647369/1250000000)) ∧ ((-7835585959/10000000000) ≤ Real.sin (689/128) ∧ Real.sin (689/128) ≤ (-3917792979/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp190 : (3611081/16777216) ≤ (((14:ℕ)):ℝ)^(-((149/256):ℝ)) :=
  rpow_lo 14 (by norm_num) (149/256) 149 256 (3611081/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp191 : (((14:ℕ)):ℝ)^(-((37/64):ℝ)) ≤ (3648505/16777216) :=
  rpow_hi 14 (by norm_num) (37/64) 148 256 (3648505/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt192 : ((4990389447/5000000000) ≤ Real.cos (127/2048) ∧ Real.cos (127/2048) ≤ (1996155779/2000000000)) ∧ ((24788793/400000000) ≤ Real.sin (127/2048) ∧ Real.sin (127/2048) ≤ (309859913/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp193 : (3468947/16777216) ≤ (((15:ℕ)):ℝ)^(-((149/256):ℝ)) :=
  rpow_lo 15 (by norm_num) (149/256) 149 256 (3468947/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp194 : (((15:ℕ)):ℝ)^(-((37/64):ℝ)) ≤ (3505843/16777216) :=
  rpow_hi 15 (by norm_num) (37/64) 148 256 (3505843/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt195 : ((228780381/400000000) ≤ Real.cos (985/1024) ∧ Real.cos (985/1024) ≤ (2859754763/5000000000)) ∧ ((8202878201/10000000000) ≤ Real.sin (985/1024) ∧ Real.sin (985/1024) ≤ (4101439101/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp196 : (3341059/16777216) ≤ (((16:ℕ)):ℝ)^(-((149/256):ℝ)) :=
  rpow_lo 16 (by norm_num) (149/256) 149 256 (3341059/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp197 : (((16:ℕ)):ℝ)^(-((37/64):ℝ)) ≤ (1688723/8388608) :=
  rpow_hi 16 (by norm_num) (37/64) 148 256 (1688723/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt198 : ((-2341387311/10000000000) ≤ Real.cos (3701/2048) ∧ Real.cos (3701/2048) ≤ (-234138731/1000000000)) ∧ ((9722031961/10000000000) ≤ Real.sin (3701/2048) ∧ Real.sin (3701/2048) ≤ (4861015981/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp199 : (403153/2097152) ≤ (((17:ℕ)):ℝ)^(-((149/256):ℝ)) :=
  rpow_lo 17 (by norm_num) (149/256) 149 256 (403153/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp200 : (((17:ℕ)):ℝ)^(-((37/64):ℝ)) ≤ (3261121/16777216) :=
  rpow_hi 17 (by norm_num) (37/64) 148 256 (3261121/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt201 : ((-4294729493/5000000000) ≤ Real.cos (5333/2048) ∧ Real.cos (5333/2048) ≤ (-1717891797/2000000000)) ∧ ((2560331733/5000000000) ≤ Real.sin (5333/2048) ∧ Real.sin (5333/2048) ≤ (5120663467/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp202 : (779923/4194304) ≤ (((18:ℕ)):ℝ)^(-((149/256):ℝ)) :=
  rpow_lo 18 (by norm_num) (149/256) 149 256 (779923/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp203 : (((18:ℕ)):ℝ)^(-((37/64):ℝ)) ≤ (197195/1048576) :=
  rpow_hi 18 (by norm_num) (37/64) 148 256 (197195/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt204 : ((-4883472303/5000000000) ≤ Real.cos (6877/2048) ∧ Real.cos (6877/2048) ≤ (-1953388921/2000000000)) ∧ ((-1073172059/5000000000) ≤ Real.sin (6877/2048) ∧ Real.sin (6877/2048) ≤ (-2146344117/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp205 : (377881/2097152) ≤ (((19:ℕ)):ℝ)^(-((149/256):ℝ)) :=
  rpow_lo 19 (by norm_num) (149/256) 149 256 (377881/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp206 : (((19:ℕ)):ℝ)^(-((37/64):ℝ)) ≤ (382253/2097152) :=
  rpow_hi 19 (by norm_num) (37/64) 148 256 (382253/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp207 : (2794313/4194304) ≤ (((2:ℕ)):ℝ)^(-((75/128):ℝ)) :=
  rpow_lo 2 (by norm_num) (75/128) 150 256 (2794313/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp208 : (((2:ℕ)):ℝ)^(-((149/256):ℝ)) ≤ (11207561/16777216) :=
  rpow_hi 2 (by norm_num) (149/256) 149 256 (11207561/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp209 : (8813665/16777216) ≤ (((3:ℕ)):ℝ)^(-((75/128):ℝ)) :=
  rpow_lo 3 (by norm_num) (75/128) 150 256 (8813665/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp210 : (((3:ℕ)):ℝ)^(-((149/256):ℝ)) ≤ (8851575/16777216) :=
  rpow_hi 3 (by norm_num) (149/256) 149 256 (8851575/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp211 : (3723233/8388608) ≤ (((4:ℕ)):ℝ)^(-((75/128):ℝ)) :=
  rpow_lo 4 (by norm_num) (75/128) 150 256 (3723233/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp212 : (((4:ℕ)):ℝ)^(-((149/256):ℝ)) ≤ (7486905/16777216) :=
  rpow_hi 4 (by norm_num) (149/256) 149 256 (7486905/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp213 : (6533817/16777216) ≤ (((5:ℕ)):ℝ)^(-((75/128):ℝ)) :=
  rpow_lo 5 (by norm_num) (75/128) 150 256 (6533817/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp214 : (((5:ℕ)):ℝ)^(-((149/256):ℝ)) ≤ (6575029/16777216) :=
  rpow_hi 5 (by norm_num) (149/256) 149 256 (6575029/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp215 : (2935903/8388608) ≤ (((6:ℕ)):ℝ)^(-((75/128):ℝ)) :=
  rpow_lo 6 (by norm_num) (75/128) 150 256 (2935903/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp216 : (((6:ℕ)):ℝ)^(-((149/256):ℝ)) ≤ (1478263/4194304) :=
  rpow_hi 6 (by norm_num) (149/256) 149 256 (1478263/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp217 : (5364695/16777216) ≤ (((7:ℕ)):ℝ)^(-((75/128):ℝ)) :=
  rpow_lo 7 (by norm_num) (75/128) 150 256 (5364695/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp218 : (((7:ℕ)):ℝ)^(-((149/256):ℝ)) ≤ (2702817/8388608) :=
  rpow_hi 7 (by norm_num) (149/256) 149 256 (2702817/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp219 : (1240239/4194304) ≤ (((8:ℕ)):ℝ)^(-((75/128):ℝ)) :=
  rpow_lo 8 (by norm_num) (75/128) 150 256 (1240239/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp220 : (((8:ℕ)):ℝ)^(-((149/256):ℝ)) ≤ (2500711/8388608) :=
  rpow_hi 8 (by norm_num) (149/256) 149 256 (2500711/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp221 : (2315065/8388608) ≤ (((9:ℕ)):ℝ)^(-((75/128):ℝ)) :=
  rpow_lo 9 (by norm_num) (75/128) 150 256 (2315065/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp222 : (((9:ℕ)):ℝ)^(-((149/256):ℝ)) ≤ (2335023/8388608) :=
  rpow_hi 9 (by norm_num) (149/256) 149 256 (2335023/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp223 : (4352935/16777216) ≤ (((10:ℕ)):ℝ)^(-((75/128):ℝ)) :=
  rpow_lo 10 (by norm_num) (75/128) 150 256 (4352935/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp224 : (((10:ℕ)):ℝ)^(-((149/256):ℝ)) ≤ (4392269/16777216) :=
  rpow_hi 10 (by norm_num) (149/256) 149 256 (4392269/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp225 : (4116505/16777216) ≤ (((11:ℕ)):ℝ)^(-((75/128):ℝ)) :=
  rpow_lo 11 (by norm_num) (75/128) 150 256 (4116505/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp226 : (((11:ℕ)):ℝ)^(-((149/256):ℝ)) ≤ (4155249/16777216) :=
  rpow_hi 11 (by norm_num) (149/256) 149 256 (4155249/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp227 : (977973/4194304) ≤ (((12:ℕ)):ℝ)^(-((75/128):ℝ)) :=
  rpow_lo 12 (by norm_num) (75/128) 150 256 (977973/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp228 : (((12:ℕ)):ℝ)^(-((149/256):ℝ)) ≤ (3950053/16777216) :=
  rpow_hi 12 (by norm_num) (149/256) 149 256 (3950053/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp229 : (933165/4194304) ≤ (((13:ℕ)):ℝ)^(-((75/128):ℝ)) :=
  rpow_lo 13 (by norm_num) (75/128) 150 256 (933165/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp230 : (((13:ℕ)):ℝ)^(-((149/256):ℝ)) ≤ (942563/4194304) :=
  rpow_hi 13 (by norm_num) (149/256) 149 256 (942563/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp231 : (1787023/8388608) ≤ (((14:ℕ)):ℝ)^(-((75/128):ℝ)) :=
  rpow_lo 14 (by norm_num) (75/128) 150 256 (1787023/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp232 : (((14:ℕ)):ℝ)^(-((149/256):ℝ)) ≤ (1805543/8388608) :=
  rpow_hi 14 (by norm_num) (149/256) 149 256 (1805543/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp233 : (3432445/16777216) ≤ (((15:ℕ)):ℝ)^(-((75/128):ℝ)) :=
  rpow_lo 15 (by norm_num) (75/128) 150 256 (3432445/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp234 : (((15:ℕ)):ℝ)^(-((149/256):ℝ)) ≤ (433619/2097152) :=
  rpow_hi 15 (by norm_num) (149/256) 149 256 (433619/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp235 : (3305069/16777216) ≤ (((16:ℕ)):ℝ)^(-((75/128):ℝ)) :=
  rpow_lo 16 (by norm_num) (75/128) 150 256 (3305069/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp236 : (((16:ℕ)):ℝ)^(-((149/256):ℝ)) ≤ (417633/2097152) :=
  rpow_hi 16 (by norm_num) (149/256) 149 256 (417633/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp237 : (1594863/8388608) ≤ (((17:ℕ)):ℝ)^(-((75/128):ℝ)) :=
  rpow_lo 17 (by norm_num) (75/128) 150 256 (1594863/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp238 : (((17:ℕ)):ℝ)^(-((149/256):ℝ)) ≤ (3225229/16777216) :=
  rpow_hi 17 (by norm_num) (149/256) 149 256 (3225229/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp239 : (3084667/16777216) ≤ (((18:ℕ)):ℝ)^(-((75/128):ℝ)) :=
  rpow_lo 18 (by norm_num) (75/128) 150 256 (3084667/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp240 : (((18:ℕ)):ℝ)^(-((149/256):ℝ)) ≤ (3119697/16777216) :=
  rpow_hi 18 (by norm_num) (149/256) 149 256 (3119697/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp241 : (747119/4194304) ≤ (((19:ℕ)):ℝ)^(-((75/128):ℝ)) :=
  rpow_lo 19 (by norm_num) (75/128) 150 256 (747119/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp242 : (((19:ℕ)):ℝ)^(-((149/256):ℝ)) ≤ (3023053/16777216) :=
  rpow_hi 19 (by norm_num) (149/256) 149 256 (3023053/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp243 : (2677047/16777216) ≤ (((22:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 22 (by norm_num) (19/32) 76 128 (2677047/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp244 : (((22:ℕ)):ℝ)^(-((75/128):ℝ)) ≤ (2742487/16777216) :=
  rpow_hi 22 (by norm_num) (75/128) 75 128 (2742487/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp245 : (2607315/16777216) ≤ (((23:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 23 (by norm_num) (19/32) 76 128 (2607315/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp246 : (((23:ℕ)):ℝ)^(-((75/128):ℝ)) ≤ (1335989/8388608) :=
  rpow_hi 23 (by norm_num) (75/128) 75 128 (1335989/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt247 : ((-5965108703/10000000000) ≤ Real.cos (4171/1024) ∧ Real.cos (4171/1024) ≤ (-2982554351/5000000000)) ∧ ((-8026049973/10000000000) ≤ Real.sin (4171/1024) ∧ Real.sin (4171/1024) ≤ (-2006512493/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt248 : ((410174781/10000000000) ≤ Real.cos (9735/2048) ∧ Real.cos (9735/2048) ≤ (205087391/5000000000)) ∧ ((-2497896073/2500000000) ≤ Real.sin (9735/2048) ∧ Real.sin (9735/2048) ≤ (-9991584291/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt249 : ((3182511489/5000000000) ≤ Real.cos (1383/256) ∧ Real.cos (1383/256) ≤ (6365022979/10000000000)) ∧ ((-7712748051/10000000000) ≤ Real.sin (1383/256) ∧ Real.sin (1383/256) ≤ (-154254961/200000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt250 : ((4830387593/5000000000) ≤ Real.cos (12333/2048) ∧ Real.cos (12333/2048) ≤ (9660775187/10000000000)) ∧ ((-2582522563/10000000000) ≤ Real.sin (12333/2048) ∧ Real.sin (12333/2048) ≤ (-1291261281/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt251 : ((9452229051/10000000000) ≤ Real.cos (681/2048) ∧ Real.cos (681/2048) ≤ (2363057263/2500000000)) ∧ ((1632127903/5000000000) ≤ Real.sin (681/2048) ∧ Real.sin (681/2048) ≤ (3264255807/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp252 : (2542255/16777216) ≤ (((24:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 24 (by norm_num) (19/32) 76 128 (2542255/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp253 : (((24:ℕ)):ℝ)^(-((75/128):ℝ)) ≤ (1303085/8388608) :=
  rpow_hi 24 (by norm_num) (75/128) 75 128 (1303085/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt254 : ((1550388651/2500000000) ≤ Real.cos (1847/2048) ∧ Real.cos (1847/2048) ≤ (1240310921/2000000000)) ∧ ((980598673/1250000000) ≤ Real.sin (1847/2048) ∧ Real.sin (1847/2048) ≤ (1568957877/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp255 : (77543/524288) ≤ (((25:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 25 (by norm_num) (19/32) 76 128 (77543/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp256 : (((25:ℕ)):ℝ)^(-((75/128):ℝ)) ≤ (2544573/16777216) :=
  rpow_hi 25 (by norm_num) (75/128) 75 128 (2544573/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt257 : ((15220369/125000000) ≤ Real.cos (2967/2048) ∧ Real.cos (2967/2048) ≤ (1217629521/10000000000)) ∧ ((992559209/1000000000) ≤ Real.sin (2967/2048) ∧ Real.sin (2967/2048) ≤ (9925592091/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp258 : (2424259/16777216) ≤ (((26:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 26 (by norm_num) (19/32) 76 128 (2424259/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp259 : (((26:ℕ)):ℝ)^(-((75/128):ℝ)) ≤ (2486763/16777216) :=
  rpow_hi 26 (by norm_num) (75/128) 75 128 (2486763/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt260 : ((-9783414687/10000000000) ≤ Real.cos (6861/2048) ∧ Real.cos (6861/2048) ≤ (-4891707343/5000000000)) ∧ ((-2069975139/10000000000) ≤ Real.sin (6861/2048) ∧ Real.sin (6861/2048) ≤ (-1034987569/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp261 : (11056851/16777216) ≤ (((2:ℕ)):ℝ)^(-((77/128):ℝ)) :=
  rpow_lo 2 (by norm_num) (77/128) 77 128 (11056851/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp262 : (((2:ℕ)):ℝ)^(-((19/32):ℝ)) ≤ (11116893/16777216) :=
  rpow_hi 2 (by norm_num) (19/32) 76 128 (11116893/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt263 : ((-4524941269/5000000000) ≤ Real.cos (2767/1024) ∧ Real.cos (2767/1024) ≤ (-9049882537/10000000000)) ∧ ((531795691/1250000000) ≤ Real.sin (2767/1024) ∧ Real.sin (2767/1024) ≤ (4254365529/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp264 : (4331831/8388608) ≤ (((3:ℕ)):ℝ)^(-((77/128):ℝ)) :=
  rpow_lo 3 (by norm_num) (77/128) 77 128 (4331831/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp265 : (((3:ℕ)):ℝ)^(-((19/32):ℝ)) ≤ (8738347/16777216) :=
  rpow_hi 3 (by norm_num) (19/32) 76 128 (8738347/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt266 : ((9143112751/10000000000) ≤ Real.cos (427/1024) ∧ Real.cos (427/1024) ≤ (571444547/625000000)) ∧ ((4050122123/10000000000) ≤ Real.sin (427/1024) ∧ Real.sin (427/1024) ≤ (1012530531/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp267 : (910863/2097152) ≤ (((4:ℕ)):ℝ)^(-((77/128):ℝ)) :=
  rpow_lo 4 (by norm_num) (77/128) 77 128 (910863/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp268 : (((4:ℕ)):ℝ)^(-((19/32):ℝ)) ≤ (3683129/8388608) :=
  rpow_hi 4 (by norm_num) (19/32) 76 128 (3683129/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt269 : ((-1859933633/2000000000) ≤ Real.cos (7205/2048) ∧ Real.cos (7205/2048) ≤ (-2324917041/2500000000)) ∧ ((-367643469/1000000000) ≤ Real.sin (7205/2048) ∧ Real.sin (7205/2048) ≤ (-3676434689/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp270 : (6371557/16777216) ≤ (((5:ℕ)):ℝ)^(-((77/128):ℝ)) :=
  rpow_lo 5 (by norm_num) (77/128) 77 128 (6371557/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp271 : (((5:ℕ)):ℝ)^(-((19/32):ℝ)) ≤ (3226091/8388608) :=
  rpow_hi 5 (by norm_num) (19/32) 76 128 (3226091/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt272 : ((486725923/500000000) ≤ Real.cos (12395/2048) ∧ Real.cos (12395/2048) ≤ (9734518461/10000000000)) ∧ ((-457783807/2000000000) ≤ Real.sin (12395/2048) ∧ Real.sin (12395/2048) ≤ (-1144459517/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp273 : (5709697/16777216) ≤ (((6:ℕ)):ℝ)^(-((77/128):ℝ)) :=
  rpow_lo 6 (by norm_num) (77/128) 77 128 (5709697/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp274 : (((6:ℕ)):ℝ)^(-((19/32):ℝ)) ≤ (2895095/8388608) :=
  rpow_hi 6 (by norm_num) (19/32) 76 128 (2895095/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt275 : ((-417255371/1250000000) ≤ Real.cos (1957/1024) ∧ Real.cos (1957/1024) ≤ (-3338042967/10000000000)) ∧ ((1885284797/2000000000) ≤ Real.sin (1957/1024) ∧ Real.sin (1957/1024) ≤ (4713211993/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp276 : (5204037/16777216) ≤ (((7:ℕ)):ℝ)^(-((77/128):ℝ)) :=
  rpow_lo 7 (by norm_num) (77/128) 77 128 (5204037/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp277 : (((7:ℕ)):ℝ)^(-((19/32):ℝ)) ≤ (5283761/16777216) :=
  rpow_hi 7 (by norm_num) (19/32) 76 128 (5283761/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt278 : ((-8106721147/10000000000) ≤ Real.cos (7715/2048) ∧ Real.cos (7715/2048) ≤ (-4053360573/5000000000)) ∧ ((-1171000807/2000000000) ≤ Real.sin (7715/2048) ∧ Real.sin (7715/2048) ≤ (-2927502017/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp279 : (4802359/16777216) ≤ (((8:ℕ)):ℝ)^(-((77/128):ℝ)) :=
  rpow_lo 8 (by norm_num) (77/128) 77 128 (4802359/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp280 : (((8:ℕ)):ℝ)^(-((19/32):ℝ)) ≤ (2440509/8388608) :=
  rpow_hi 8 (by norm_num) (19/32) 76 128 (2440509/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt281 : ((1275262823/2000000000) ≤ Real.cos (11067/2048) ∧ Real.cos (11067/2048) ≤ (1594078529/2500000000)) ∧ ((-1540683203/2000000000) ≤ Real.sin (11067/2048) ∧ Real.sin (11067/2048) ≤ (-3851708007/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp282 : (1118467/4194304) ≤ (((9:ℕ)):ℝ)^(-((77/128):ℝ)) :=
  rpow_lo 9 (by norm_num) (77/128) 77 128 (1118467/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp283 : (((9:ℕ)):ℝ)^(-((19/32):ℝ)) ≤ (4551333/16777216) :=
  rpow_hi 9 (by norm_num) (19/32) 76 128 (4551333/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt284 : ((1667467311/2000000000) ≤ Real.cos (599/1024) ∧ Real.cos (599/1024) ≤ (2084334139/2500000000)) ∧ ((110433363/200000000) ≤ Real.sin (599/1024) ∧ Real.sin (599/1024) ≤ (5521668151/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp285 : (4199109/16777216) ≤ (((10:ℕ)):ℝ)^(-((77/128):ℝ)) :=
  rpow_lo 10 (by norm_num) (77/128) 77 128 (4199109/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp286 : (((10:ℕ)):ℝ)^(-((19/32):ℝ)) ≤ (4275335/16777216) :=
  rpow_hi 10 (by norm_num) (19/32) 76 128 (4275335/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt287 : ((-3324231153/10000000000) ≤ Real.cos (3911/2048) ∧ Real.cos (3911/2048) ≤ (-207764447/625000000)) ∧ ((9431303581/10000000000) ≤ Real.sin (3911/2048) ∧ Real.sin (3911/2048) ≤ (4715651791/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp288 : (3965125/16777216) ≤ (((11:ℕ)):ℝ)^(-((77/128):ℝ)) :=
  rpow_lo 11 (by norm_num) (77/128) 77 128 (3965125/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp289 : (((11:ℕ)):ℝ)^(-((19/32):ℝ)) ≤ (4040111/16777216) :=
  rpow_hi 11 (by norm_num) (19/32) 76 128 (4040111/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt290 : ((-9997368827/10000000000) ≤ Real.cos (6387/2048) ∧ Real.cos (6387/2048) ≤ (-4998684413/5000000000)) ∧ ((114691489/5000000000) ≤ Real.sin (6387/2048) ∧ Real.sin (6387/2048) ≤ (229382979/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp291 : (3762917/16777216) ≤ (((12:ℕ)):ℝ)^(-((77/128):ℝ)) :=
  rpow_lo 12 (by norm_num) (77/128) 77 128 (3762917/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp292 : (((12:ℕ)):ℝ)^(-((19/32):ℝ)) ≤ (3836687/16777216) :=
  rpow_hi 12 (by norm_num) (19/32) 76 128 (3836687/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt293 : ((-925231997/2000000000) ≤ Real.cos (4333/1024) ∧ Real.cos (4333/1024) ≤ (-289134999/625000000)) ∧ ((-4432793809/5000000000) ≤ Real.sin (4333/1024) ∧ Real.sin (4333/1024) ≤ (-8865587617/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp294 : (3586023/16777216) ≤ (((13:ℕ)):ℝ)^(-((77/128):ℝ)) :=
  rpow_lo 13 (by norm_num) (77/128) 77 128 (3586023/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp295 : (((13:ℕ)):ℝ)^(-((19/32):ℝ)) ≤ (914653/4194304) :=
  rpow_hi 13 (by norm_num) (19/32) 76 128 (914653/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt296 : ((1304248047/2500000000) ≤ Real.cos (10775/2048) ∧ Real.cos (10775/2048) ≤ (5216992189/10000000000)) ∧ ((-8531294891/10000000000) ≤ Real.sin (10775/2048) ∧ Real.sin (10775/2048) ≤ (-853129489/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp297 : (3429667/16777216) ≤ (((14:ℕ)):ℝ)^(-((77/128):ℝ)) :=
  rpow_lo 14 (by norm_num) (77/128) 77 128 (3429667/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp298 : (((14:ℕ)):ℝ)^(-((19/32):ℝ)) ≤ (3501117/16777216) :=
  rpow_hi 14 (by norm_num) (19/32) 76 128 (3501117/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt299 : ((4990090077/5000000000) ≤ Real.cos (12739/2048) ∧ Real.cos (12739/2048) ≤ (1996036031/2000000000)) ∧ ((-314644279/5000000000) ≤ Real.sin (12739/2048) ∧ Real.sin (12739/2048) ≤ (-629288557/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp300 : (3290237/16777216) ≤ (((15:ℕ)):ℝ)^(-((77/128):ℝ)) :=
  rpow_lo 15 (by norm_num) (77/128) 77 128 (3290237/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp301 : (((15:ℕ)):ℝ)^(-((19/32):ℝ)) ≤ (1680297/8388608) :=
  rpow_hi 15 (by norm_num) (19/32) 76 128 (1680297/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt302 : ((1679825539/2500000000) ≤ Real.cos (427/512) ∧ Real.cos (427/512) ≤ (6719302157/10000000000)) ∧ ((3703072323/5000000000) ≤ Real.sin (427/512) ∧ Real.sin (427/512) ≤ (7406144647/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp303 : (3164945/16777216) ≤ (((16:ℕ)):ℝ)^(-((77/128):ℝ)) :=
  rpow_lo 16 (by norm_num) (77/128) 77 128 (3164945/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp304 : (((16:ℕ)):ℝ)^(-((19/32):ℝ)) ≤ (3234253/16777216) :=
  rpow_hi 16 (by norm_num) (19/32) 76 128 (3234253/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt305 : ((-4887111839/5000000000) ≤ Real.cos (3435/1024) ∧ Real.cos (3435/1024) ≤ (-9774223677/10000000000)) ∧ ((-1056474267/5000000000) ≤ Real.sin (3435/1024) ∧ Real.sin (3435/1024) ≤ (-2112948533/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt306 : ((-9078753439/10000000000) ≤ Real.cos (1387/512) ∧ Real.cos (1387/512) ≤ (-4539376719/5000000000)) ∧ ((16376571/39062500) ≤ Real.sin (1387/512) ∧ Real.sin (1387/512) ≤ (4192402177/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt307 : ((1138143181/1250000000) ≤ Real.cos (873/2048) ∧ Real.cos (873/2048) ≤ (9105145449/10000000000)) ∧ ((4134770413/10000000000) ≤ Real.sin (873/2048) ∧ Real.sin (873/2048) ≤ (2067385207/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt308 : ((-4629819707/5000000000) ≤ Real.cos (7227/2048) ∧ Real.cos (7227/2048) ≤ (-9259639413/10000000000)) ∧ ((-3776119429/10000000000) ≤ Real.sin (7227/2048) ∧ Real.sin (7227/2048) ≤ (-944029857/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt309 : ((9760672707/10000000000) ≤ Real.cos (12419/2048) ∧ Real.cos (12419/2048) ≤ (2440168177/2500000000)) ∧ ((-543672023/2500000000) ≤ Real.sin (12419/2048) ∧ Real.sin (12419/2048) ≤ (-2174688091/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt310 : ((-3457442157/10000000000) ≤ Real.cos (985/512) ∧ Real.cos (985/512) ≤ (-864360539/2500000000)) ∧ ((4691644001/5000000000) ≤ Real.sin (985/512) ∧ Real.sin (985/512) ≤ (9383288003/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt311 : ((-1605183423/2000000000) ≤ Real.cos (7743/2048) ∧ Real.cos (7743/2048) ≤ (-4012958557/5000000000)) ∧ ((-298264373/500000000) ≤ Real.sin (7743/2048) ∧ Real.sin (7743/2048) ≤ (-5965287459/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt312 : ((1622117249/2500000000) ≤ Real.cos (11097/2048) ∧ Real.cos (11097/2048) ≤ (6488468997/10000000000)) ∧ ((-1521837969/2000000000) ≤ Real.sin (11097/2048) ∧ Real.sin (11097/2048) ≤ (-1902297461/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt313 : ((8252804701/10000000000) ≤ Real.cos (1229/2048) ∧ Real.cos (1229/2048) ≤ (4126402351/5000000000)) ∧ ((2823615349/5000000000) ≤ Real.sin (1229/2048) ∧ Real.sin (1229/2048) ≤ (5647230699/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt314 : ((-1735591747/5000000000) ≤ Real.cos (3943/2048) ∧ Real.cos (3943/2048) ≤ (-3471183493/10000000000)) ∧ ((2344553331/2500000000) ≤ Real.sin (3943/2048) ∧ Real.sin (3943/2048) ≤ (375128533/400000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt315 : ((-9999799103/10000000000) ≤ Real.cos (6421/2048) ∧ Real.cos (6421/2048) ≤ (-4999899551/5000000000)) ∧ ((7923381/1250000000) ≤ Real.sin (6421/2048) ∧ Real.sin (6421/2048) ≤ (63387049/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt316 : ((-4478346641/10000000000) ≤ Real.cos (2175/512) ∧ Real.cos (2175/512) ≤ (-55979333/125000000)) ∧ ((-8941163871/10000000000) ≤ Real.sin (2175/512) ∧ Real.sin (2175/512) ≤ (-894116387/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt317 : ((5366142653/10000000000) ≤ Real.cos (10811/2048) ∧ Real.cos (10811/2048) ≤ (2683071327/5000000000)) ∧ ((-4219138331/5000000000) ≤ Real.sin (10811/2048) ∧ Real.sin (10811/2048) ≤ (-8438276661/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt318 : ((4994849723/5000000000) ≤ Real.cos (12775/2048) ∧ Real.cos (12775/2048) ≤ (9989699447/10000000000)) ∧ ((-453767519/10000000000) ≤ Real.sin (12775/2048) ∧ Real.sin (12775/2048) ≤ (-226883759/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt319 : ((6584410473/10000000000) ≤ Real.cos (1745/2048) ∧ Real.cos (1745/2048) ≤ (3292205237/5000000000)) ∧ ((3763161527/5000000000) ≤ Real.sin (1745/2048) ∧ Real.sin (1745/2048) ≤ (1505264611/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp320 : (10997137/16777216) ≤ (((2:ℕ)):ℝ)^(-((39/64):ℝ)) :=
  rpow_lo 2 (by norm_num) (39/64) 78 128 (10997137/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp321 : (((2:ℕ)):ℝ)^(-((77/128):ℝ)) ≤ (1382107/2097152) :=
  rpow_hi 2 (by norm_num) (77/128) 77 128 (1382107/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp322 : (8589621/16777216) ≤ (((3:ℕ)):ℝ)^(-((39/64):ℝ)) :=
  rpow_lo 3 (by norm_num) (39/64) 78 128 (8589621/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp323 : (((3:ℕ)):ℝ)^(-((77/128):ℝ)) ≤ (8663667/16777216) :=
  rpow_hi 3 (by norm_num) (77/128) 77 128 (8663667/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp324 : (7208409/16777216) ≤ (((4:ℕ)):ℝ)^(-((39/64):ℝ)) :=
  rpow_lo 4 (by norm_num) (39/64) 78 128 (7208409/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp325 : (((4:ℕ)):ℝ)^(-((77/128):ℝ)) ≤ (7286909/16777216) :=
  rpow_hi 4 (by norm_num) (77/128) 77 128 (7286909/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp326 : (786493/2097152) ≤ (((5:ℕ)):ℝ)^(-((39/64):ℝ)) :=
  rpow_lo 5 (by norm_num) (39/64) 78 128 (786493/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp327 : (((5:ℕ)):ℝ)^(-((77/128):ℝ)) ≤ (3185781/8388608) :=
  rpow_hi 5 (by norm_num) (77/128) 77 128 (3185781/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp328 : (5630329/16777216) ≤ (((6:ℕ)):ℝ)^(-((39/64):ℝ)) :=
  rpow_lo 6 (by norm_num) (39/64) 78 128 (5630329/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp329 : (((6:ℕ)):ℝ)^(-((77/128):ℝ)) ≤ (2854851/8388608) :=
  rpow_hi 6 (by norm_num) (77/128) 77 128 (2854851/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp330 : (2562761/8388608) ≤ (((7:ℕ)):ℝ)^(-((39/64):ℝ)) :=
  rpow_lo 7 (by norm_num) (39/64) 78 128 (2562761/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp331 : (((7:ℕ)):ℝ)^(-((77/128):ℝ)) ≤ (2602021/8388608) :=
  rpow_hi 7 (by norm_num) (77/128) 77 128 (2602021/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp332 : (1181243/4194304) ≤ (((8:ℕ)):ℝ)^(-((39/64):ℝ)) :=
  rpow_lo 8 (by norm_num) (39/64) 78 128 (1181243/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp333 : (((8:ℕ)):ℝ)^(-((77/128):ℝ)) ≤ (1200591/4194304) :=
  rpow_hi 8 (by norm_num) (77/128) 77 128 (1200591/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp334 : (2198863/8388608) ≤ (((9:ℕ)):ℝ)^(-((39/64):ℝ)) :=
  rpow_lo 9 (by norm_num) (39/64) 78 128 (2198863/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp335 : (((9:ℕ)):ℝ)^(-((77/128):ℝ)) ≤ (4473873/16777216) :=
  rpow_hi 9 (by norm_num) (77/128) 77 128 (4473873/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp336 : (4124247/16777216) ≤ (((10:ℕ)):ℝ)^(-((39/64):ℝ)) :=
  rpow_lo 10 (by norm_num) (39/64) 78 128 (4124247/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp337 : (((10:ℕ)):ℝ)^(-((77/128):ℝ)) ≤ (2099557/8388608) :=
  rpow_hi 10 (by norm_num) (77/128) 77 128 (2099557/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp338 : (3891535/16777216) ≤ (((11:ℕ)):ℝ)^(-((39/64):ℝ)) :=
  rpow_lo 11 (by norm_num) (39/64) 78 128 (3891535/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp339 : (((11:ℕ)):ℝ)^(-((77/128):ℝ)) ≤ (1982565/8388608) :=
  rpow_hi 11 (by norm_num) (77/128) 77 128 (1982565/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp340 : (3690571/16777216) ≤ (((12:ℕ)):ℝ)^(-((39/64):ℝ)) :=
  rpow_lo 12 (by norm_num) (39/64) 78 128 (3690571/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp341 : (((12:ℕ)):ℝ)^(-((77/128):ℝ)) ≤ (1881461/8388608) :=
  rpow_hi 12 (by norm_num) (77/128) 77 128 (1881461/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp342 : (3514879/16777216) ≤ (((13:ℕ)):ℝ)^(-((39/64):ℝ)) :=
  rpow_lo 13 (by norm_num) (39/64) 78 128 (3514879/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp343 : (((13:ℕ)):ℝ)^(-((77/128):ℝ)) ≤ (896507/4194304) :=
  rpow_hi 13 (by norm_num) (77/128) 77 128 (896507/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp344 : (3359679/16777216) ≤ (((14:ℕ)):ℝ)^(-((39/64):ℝ)) :=
  rpow_lo 14 (by norm_num) (39/64) 78 128 (3359679/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp345 : (((14:ℕ)):ℝ)^(-((77/128):ℝ)) ≤ (428709/2097152) :=
  rpow_hi 14 (by norm_num) (77/128) 77 128 (428709/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp346 : (1610679/8388608) ≤ (((15:ℕ)):ℝ)^(-((39/64):ℝ)) :=
  rpow_lo 15 (by norm_num) (39/64) 78 128 (1610679/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp347 : (((15:ℕ)):ℝ)^(-((77/128):ℝ)) ≤ (1645121/8388608) :=
  rpow_hi 15 (by norm_num) (77/128) 77 128 (1645121/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile0 (σ t : ℝ) (h1 : (75/128) ≤ σ) (h2 : σ ≤ (19/32)) (h3 : (14255/1024) ≤ t) (h4 : t ≤ (57047/4096)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (14255/1024) ≤ t ∧ t ≤ (57047/4096) := ⟨h3, h4⟩
  have hM : (-53/128) ≤ σ - 1 ∧ σ - 1 ≤ (-13/32) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (1389611/2097152) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11177257/16777216) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2r : (988081305886874457/102400000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (19770983604726948599/2048000000000000000) := imul_nn (988081305886874457/102400000000000000) (19770983604726948599/2048000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (882301/262144) (883587/262144) hx2r (by norm_num)
  have hd2 := dtrig _ (3449/1024) (643/262144) (by norm_num) hx2
  have hc2r : (-2437483289/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9738883777/10000000000) := cos_encl2 _ (3449/1024) (isub (-2437483289/2500000000) (-9738883777/10000000000) (imul_py (-2436105781/2500000000) (-9744393809/10000000000) pt0.1 hd2.1 (by norm_num)) (imul_nx (-344377/625000000) (344377/625000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-1135140237/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2222470491/10000000000) := sin_encl2 _ (3449/1024) (iadd (-1135140237/5000000000) (-2222470491/10000000000) (imul_py (-1123189431/5000000000) (-2246372103/10000000000) pt0.2 hd2.1 (by norm_num)) (imul_nx (-5975403/2500000000) (5975403/2500000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-2437483289/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-9738883777/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-1135140237/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-2222470491/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-649556569/1000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-6453161251/10000000000) := imul_px (-649556569/1000000000) (-6453161251/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (-18906227/125000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-1472649307/10000000000) := imul_px (-18906227/125000000) (-1472649307/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (350443431/1000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (3546838749/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-18906227/125000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-1472649307/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (4369171/8388608) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4406835/8388608) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3r : (1566071817495062239/102400000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (62672535231700385953/4096000000000000000) := imul_nn (1566071817495062239/102400000000000000) (62672535231700385953/4096000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (2859779/1048576) (2867453/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (5593/2048) (3837/1048576) (by norm_num) hx3
  have hc3r : (-57395501/62500000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4577001953/5000000000) := cos_encl2 _ (5593/2048) (isub (-57395501/62500000) (-4577001953/5000000000) (imul_py (-4584336363/5000000000) (-458430567/500000000) pt3.1 hd3.1 (by norm_num)) (imul_px (-7303717/5000000000) (7303717/5000000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (3958344721/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (4025472351/10000000000) := sin_encl2 _ (5593/2048) (iadd (3958344721/10000000000) (4025472351/10000000000) (imul_nn (997973793/2500000000) (39919219/100000000) pt3.2 hd3.1 (by norm_num)) (imul_nx (-33550451/10000000000) (33550451/10000000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-57395501/62500000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-4577001953/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (3958344721/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (4025472351/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-603038079/1250000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-238391211/500000000) := imul_px (-603038079/1250000000) (-238391211/500000000) hp3 hc3 (by norm_num)
  have hi3 : (2061687107/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (2114724213/10000000000) := imul_nn (2061687107/10000000000) (2114724213/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (-659935161/5000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-1220985471/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (549188947/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (321037453/5000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (7366253/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (7446471/16777216) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4r : (1976162611775074629/102400000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (3954196720942856833/204800000000000000) := imul_nn (1976162611775074629/102400000000000000) (3954196720942856833/204800000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (470711/1048576) (480585/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (929/2048) (4937/1048576) (by norm_num) hx4
  have hc4r : (71743709/80000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9009328243/10000000000) := cos_encl2 _ (929/2048) (isub (71743709/80000000) (9009328243/10000000000) (imul_nn (4494298059/5000000000) (35954783/40000000) pt6.1 hd4.1 (by norm_num)) (imul_px (-20632493/10000000000) (20632493/10000000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (2169896301/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4424483951/10000000000) := sin_encl2 _ (929/2048) (iadd (2169896301/5000000000) (4424483951/10000000000) (imul_nn (438211399/1000000000) (4382162563/10000000000) pt6.2 hd4.1 (by norm_num)) (imul_px (-10580347/2500000000) (10580347/2500000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (71743709/80000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (9009328243/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (2169896301/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (4424483951/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (3937500057/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (3998738617/10000000000) := imul_nn (3937500057/10000000000) (3998738617/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (238180237/1250000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (9818909/50000000) := imul_nn (238180237/1250000000) (9818909/50000000) hp4 hs4 (by norm_num)
  have hS4 : (523525947/2000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (1388876573/5000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (2454630843/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (1302928353/5000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (6452177/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3266911/8388608) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5r : (4588507488346959117/204800000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (9181360459067887453/409600000000000000) := imul_nn (4588507488346959117/204800000000000000) (9181360459067887453/409600000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3727913/1048576) (3739095/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (1823/512) (5591/1048576) (by norm_num) hx5
  have hc5r : (-4578419757/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-911332799/1000000000) := cos_encl2 _ (1823/512) (isub (-4578419757/5000000000) (-911332799/1000000000) (imul_py (-9135148681/10000000000) (-9135018823/10000000000) pt9.1 hd5.1 (by norm_num)) (imul_nx (-21690833/10000000000) (21690833/10000000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-1029190491/2500000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-803857407/2000000000) := sin_encl2 _ (1823/512) (iadd (-1029190491/2500000000) (-803857407/2000000000) (imul_py (-2034026707/5000000000) (-813599117/2000000000) pt9.2 hd5.1 (by norm_num)) (imul_nx (-974171/200000000) (974171/200000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-4578419757/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-911332799/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-1029190491/2500000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-803857407/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-1783047899/5000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-3504801109/10000000000) := imul_px (-1783047899/5000000000) (-3504801109/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (-801628527/5000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-772868137/5000000000) := imul_px (-801628527/5000000000) (-772868137/5000000000) hp5 hs5 (by norm_num)
  have hS5 : (-948466063/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-727047963/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (851373789/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (66257527/625000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (5790185/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (5871811/16777216) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6r : (5108306246766521971/204800000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (20442900488220725083/819200000000000000) := imul_nn (5108306246766521971/204800000000000000) (20442900488220725083/819200000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (6389059/1048576) (6401725/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (12491/2048) (6333/1048576) (by norm_num) hx6
  have hc6r : (9819846131/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9842133663/10000000000) := cos_encl2 _ (12491/2048) (isub (9819846131/10000000000) (9842133663/10000000000) (imul_nn (2457725061/2500000000) (196621591/200000000) pt12.1 hd6.1 (by norm_num)) (imul_nx (-11054113/10000000000) (11054113/10000000000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-944821163/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1770856983/10000000000) := sin_encl2 _ (12491/2048) (iadd (-944821163/5000000000) (-1770856983/10000000000) (imul_py (-915133173/5000000000) (-1830232963/10000000000) pt12.2 hd6.1 (by norm_num)) (imul_px (-2968799/500000000) (2968799/500000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (9819846131/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (9842133663/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-944821163/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-1770856983/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (3389044151/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (344462089/1000000000) := imul_nn (3389044151/10000000000) (344462089/1000000000) hp6 hc6 (by norm_num)
  have hi6 : (-165337661/2500000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-305580781/5000000000) := imul_px (-165337661/2500000000) (-305580781/5000000000) hp6 hs6 (by norm_num)
  have hS6 : (305072261/1250000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (2717572927/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (38004629/2000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (44895887/1000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (1320939/4194304) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (1341175/4194304) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7r : (5547789834954034529/204800000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (27752084068302317397/1024000000000000000) := imul_nn (5547789834954034529/204800000000000000) (27752084068302317397/1024000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (2050905/1048576) (2064551/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (4019/2048) (6823/1048576) (by norm_num) hx7
  have hc7r : (-3876876723/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3756509353/10000000000) := cos_encl2 _ (4019/2048) (isub (-3876876723/10000000000) (-3756509353/10000000000) (imul_py (-3816733439/10000000000) (-3816652637/10000000000) pt15.1 hd7.1 (by norm_num)) (imul_px (-15035821/2500000000) (15035821/2500000000) pt15.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (9217941929/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (4633903981/5000000000) := sin_encl2 _ (4019/2048) (iadd (9217941929/10000000000) (4633903981/5000000000) (imul_nn (2310694277/2500000000) (9242972783/10000000000) pt15.2 hd7.1 (by norm_num)) (imul_nx (-24835179/10000000000) (24835179/10000000000) pt15.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-3876876723/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-3756509353/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (9217941929/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (4633903981/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-9917393/80000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-118306153/1000000000) := imul_px (-9917393/80000000) (-118306153/1000000000) hp7 hc7 (by norm_num)
  have hi7 : (2903065441/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (2963483893/10000000000) := imul_nn (2903065441/10000000000) (2963483893/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (1200903963/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (1534511397/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (1546544293/5000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (3412442763/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (4881013/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (4960961/16777216) := rpow_mid 8 (by norm_num) rp19 rp20 h1 h2
  have hx8r : (5928487835326546751/204800000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (118625901628260433169/4096000000000000000) := imul_nn (5928487835326546751/204800000000000000) (118625901628260433169/4096000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (500025/131072) (501831/131072) hx8r (by norm_num)
  have hd8 := dtrig _ (7827/2048) (903/131072) (by norm_num) hx8
  have hc8r : (-390894767/500000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-773105163/1000000000) := cos_encl2 _ (7827/2048) (isub (-390894767/500000000) (-773105163/1000000000) (imul_py (-7774565737/10000000000) (-7774381233/10000000000) pt18.1 hd8.1 (by norm_num)) (imul_nx (-43329603/10000000000) (43329603/10000000000) pt18.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-6342927887/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6235655323/10000000000) := sin_encl2 _ (7827/2048) (iadd (-6342927887/10000000000) (-6235655323/10000000000) (imul_py (-3144683117/5000000000) (-393076061/625000000) pt18.2 hd8.1 (by norm_num)) (imul_nx (-53561653/10000000000) (53561653/10000000000) pt18.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-390894767/500000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-773105163/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-6342927887/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-6235655323/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-577930717/2500000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-2249202937/10000000000) := imul_px (-577930717/2500000000) (-2249202937/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (-1875580423/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-72565829/400000000) := imul_px (-1875580423/10000000000) (-72565829/400000000) hp8 hs8 (by norm_num)
  have hS8 : (-222163781/2000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-35734577/500000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (1217508163/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (799148519/5000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (142229/524288) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (4630135/16777216) := rpow_mid 9 (by norm_num) rp22 rp23 h1 h2
  have hx9r : (1566071817495723671/51200000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (125345070463350171217/4096000000000000000) := imul_nn (1566071817495723671/51200000000000000) (125345070463350171217/4096000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (2859779/524288) (2867453/524288) hx9r (by norm_num)
  have hd9 := dtrig _ (5593/1024) (3837/524288) (by norm_num) hx9
  have hc9r : (3379578573/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (6866484223/10000000000) := cos_encl2 _ (5593/1024) (isub (3379578573/5000000000) (6866484223/10000000000) (imul_nn (3406364729/5000000000) (6812911911/10000000000) pt21.1 hd9.1 (by norm_num)) (imul_nx (-6696539/1250000000) (6696539/1250000000) pt21.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-3684992681/5000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3635034389/5000000000) := sin_encl2 _ (5593/1024) (iadd (-3684992681/5000000000) (-3635034389/5000000000) (imul_py (-228753909/312500000) (-1829982263/2500000000) pt21.2 hd9.1 (by norm_num)) (imul_px (-24930137/5000000000) (24930137/5000000000) pt21.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (3379578573/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (6866484223/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-3684992681/5000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-3635034389/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (1833626101/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (1894995507/10000000000) := imul_nn (1833626101/10000000000) (1894995507/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (-2033950519/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-493056589/2500000000) := imul_px (-2033950519/10000000000) (-493056589/2500000000) hp9 hs9 (by norm_num)
  have hS9 : (180701799/2500000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (1180303967/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-204110589/2500000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-186964659/5000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2137665/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (1088235/4194304) := rpow_mid 10 (by norm_num) rp25 rp26 h1 h2
  have hx10r : (656467010012335661/20480000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (65677785900041114043/2048000000000000000) := imul_nn (656467010012335661/20480000000000000) (65677785900041114043/2048000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (668681/1048576) (685047/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (661/1024) (8183/1048576) (by norm_num) hx10
  have hc10r : (7940751751/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (502180773/625000000) := cos_encl2 _ (661/1024) (isub (7940751751/10000000000) (502180773/625000000) (imul_nn (199692511/250000000) (7987943679/10000000000) pt24.1 hd10.1 (by norm_num)) (imul_px (-46948689/10000000000) (46948689/10000000000) pt24.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (5953521097/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1519594697/2500000000) := sin_encl2 _ (661/1024) (iadd (5953521097/10000000000) (1519594697/2500000000) (imul_nn (3007929173/5000000000) (6016041539/10000000000) pt24.2 hd10.1 (by norm_num)) (imul_px (-62337249/10000000000) (62337249/10000000000) pt24.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (7940751751/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (502180773/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (5953521097/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (1519594697/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (505884501/2500000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (416939311/2000000000) := imul_nn (505884501/2500000000) (416939311/2000000000) hp10 hc10 (by norm_num)
  have hi10 : (758566479/5000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (788534229/5000000000) := imul_nn (758566479/5000000000) (788534229/5000000000) hp10 hs10 (by norm_num)
  have hS10 : (6865863/25000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (1632500261/5000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (350345301/5000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (60156957/500000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (2020053/8388608) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (2058255/8388608) := rpow_mid 11 (by norm_num) rp28 rp29 h1 h2
  have hx11r : (3418199711372742167/102400000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (136792731627379556361/4096000000000000000) := imul_nn (3418199711372742167/102400000000000000) (136792731627379556361/4096000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (64375/32768) (64905/32768) hx11r (by norm_num)
  have hd11 := dtrig _ (505/256) (265/32768) (by norm_num) hx11
  have hc11r : (-1992868331/5000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3836750843/10000000000) := cos_encl2 _ (505/256) (isub (-1992868331/5000000000) (-3836750843/10000000000) (imul_py (-782261541/2000000000) (-19555899/50000000) pt27.1 hd11.1 (by norm_num)) (imul_px (-74428957/10000000000) (74428957/10000000000) pt27.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (1834283761/2000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (288593203/312500000) := sin_encl2 _ (505/256) (iadd (1834283761/2000000000) (288593203/312500000) (imul_nn (920305017/1000000000) (9203351131/10000000000) pt27.2 hd11.1 (by norm_num)) (imul_nx (-6326273/2000000000) (6326273/2000000000) pt27.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-1992868331/5000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-3836750843/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (1834283761/2000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (288593203/312500000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-955032/9765625) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-230981113/2500000000) := imul_px (-955032/9765625) (-230981113/2500000000) hp11 hc11 (by norm_num)
  have hi11 : (276070119/1250000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (566481021/2500000000) := imul_nn (276070119/1250000000) (566481021/2500000000) hp11 hs11 (by norm_num)
  have hS11 : (110524527/625000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (234107607/1000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (1454625777/5000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (433632903/1250000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (1918341/8388608) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (3911897/16777216) := rpow_mid 12 (by norm_num) rp31 rp32 h1 h2
  have hx12r : (7084468858542916613/204800000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (141756469650506978971/4096000000000000000) := imul_nn (7084468858542916613/204800000000000000) (141756469650506978971/4096000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (1665245/524288) (1674019/524288) hx12r (by norm_num)
  have hd12 := dtrig _ (3261/1024) (4387/524288) (by norm_num) hx12
  have hc12r : (-2498590273/2500000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9986821203/10000000000) := cos_encl2 _ (3261/1024) (isub (-2498590273/2500000000) (-9986821203/10000000000) (imul_py (-4995383013/5000000000) (-9990416269/10000000000) pt30.1 hd12.1 (by norm_num)) (imul_nx (-1797533/5000000000) (1797533/5000000000) pt30.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-32077651/625000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-10813473/312500000) := sin_encl2 _ (3261/1024) (iadd (-32077651/625000000) (-10813473/312500000) (imul_py (-429644297/10000000000) (-85925851/2000000000) pt30.2 hd12.1 (by norm_num)) (imul_nx (-83598119/10000000000) (83598119/10000000000) pt30.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-2498590273/2500000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-9986821203/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-32077651/625000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-10813473/312500000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-2330357503/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-142739181/625000000) := imul_px (-2330357503/10000000000) (-142739181/625000000) hp12 hc12 (by norm_num)
  have hi12 : (-59835657/5000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-79131807/10000000000) := imul_px (-59835657/5000000000) (-79131807/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (-561965071/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (28624587/5000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (34869753/125000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (3389931417/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (3658607/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (3732665/16777216) := rpow_mid 13 (by norm_num) rp34 rp35 h1 h2
  have hx13r : (7312670618120167749/204800000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (14632266599515924421/409600000000000000) := imul_nn (7312670618120167749/204800000000000000) (14632266599515924421/409600000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (4498673/1048576) (4516623/1048576) hx13r (by norm_num)
  have hd13 := dtrig _ (2201/512) (8975/1048576) (by norm_num) hx13
  have hc13r : (-4097101753/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3940201611/10000000000) := cos_encl2 _ (2201/512) (isub (-4097101753/10000000000) (-3940201611/10000000000) (imul_py (-2009362643/5000000000) (-2009289039/5000000000) pt33.1 hd13.1 (by norm_num)) (imul_nx (-78376467/10000000000) (78376467/10000000000) pt33.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-1838270679/2000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9122223609/10000000000) := sin_encl2 _ (2201/512) (iadd (-1838270679/2000000000) (-9122223609/10000000000) (imul_py (-9156956213/10000000000) (-9156620791/10000000000) pt33.2 hd13.1 (by norm_num)) (imul_nx (-17198591/5000000000) (17198591/5000000000) pt33.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-4097101753/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-3940201611/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-1838270679/2000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-9122223609/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-911540289/10000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-859239649/10000000000) := imul_px (-911540289/10000000000) (-859239649/10000000000) hp13 hc13 (by norm_num)
  have hi13 : (-408986129/2000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-994641517/5000000000) := imul_px (-408986129/2000000000) (-994641517/5000000000) hp13 hs13 (by norm_num)
  have hS13 : (-18418817/125000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-32079619/400000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (148929919/2000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (1400648383/10000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (437639/2097152) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (3574051/16777216) := rpow_mid 14 (by norm_num) rp37 rp38 h1 h2
  have hx14r : (94049405584130329/2560000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (18818787935326577893/512000000000000000) := imul_nn (94049405584130329/2560000000000000) (18818787935326577893/512000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (2790323/524288) (2799693/524288) hx14r (by norm_num)
  have hd14 := dtrig _ (5459/1024) (4685/524288) (by norm_num) hx14
  have hc14r : (2863229279/5000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1468070931/2500000000) := cos_encl2 _ (5459/1024) (isub (2863229279/5000000000) (1468070931/2500000000) (imul_nn (5799255367/10000000000) (1159897383/2000000000) pt36.1 hd14.1 (by norm_num)) (imul_nx (-72796809/10000000000) (72796809/10000000000) pt36.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-8198353831/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-505898811/625000000) := sin_encl2 _ (5459/1024) (iadd (-8198353831/10000000000) (-505898811/625000000) (imul_py (-8146530031/10000000000) (-1018275597/1250000000) pt36.2 hd14.1 (by norm_num)) (imul_px (-259119/50000000) (259119/50000000) pt36.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (2863229279/5000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (1468070931/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-8198353831/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-505898811/625000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (11950119/100000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (1250972839/10000000000) := imul_nn (11950119/100000000) (1250972839/10000000000) hp14 hc14 (by norm_num)
  have hi14 : (-1746495647/10000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-844577979/5000000000) := imul_px (-1746495647/10000000000) (-844577979/5000000000) hp14 hs14 (by norm_num)
  have hS14 : (-13924673/500000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (112245591/2500000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-250461513/2500000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (-11540303/400000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (3360589/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (1716225/8388608) := rpow_mid 15 (by norm_num) rp40 rp41 h1 h2
  have hx15r : (7720651123339723621/204800000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (603461483680971773/16000000000000000) := imul_nn (7720651123339723621/204800000000000000) (603461483680971773/16000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 5 (6587743/1048576) (6606497/1048576) hx15r (by norm_num)
  have hd15 := dtrig _ (12885/2048) (9377/1048576) (by norm_num) hx15
  have hc15r : (9998510277/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (5000198949/5000000000) := cos_encl2 _ (12885/2048) (isub (9998510277/10000000000) (5000198949/5000000000) (imul_nn (1249906771/1250000000) (9999654007/10000000000) pt39.1 hd15.1 (by norm_num)) (imul_px (-743891/10000000000) (743891/10000000000) pt39.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (-6241243/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (172607979/10000000000) := sin_encl2 _ (12885/2048) (iadd (-6241243/10000000000) (172607979/10000000000) (imul_nn (10397713/1250000000) (10398129/1250000000) pt39.2 hd15.1 (by norm_num)) (imul_px (-89422947/10000000000) (89422947/10000000000) pt39.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (9998510277/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (5000198949/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (-6241243/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (172607979/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (1001384367/5000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (511495259/2500000000) := imul_nn (1001384367/5000000000) (511495259/2500000000) hp15 hc15 (by norm_num)
  have hi15 : (-39903/312500000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (35313861/10000000000) := imul_px (-39903/312500000) (35313861/10000000000) hp15 hs15 (by norm_num)
  have hS15 : (862137637/5000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (12474817/50000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-250780737/2500000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-126596857/5000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (404281/2097152) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (1652537/8388608) := rpow_mid 16 (by norm_num) rp43 rp44 h1 h2
  have hx16r : (3952325223551469271/102400000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (39541967209415960943/1024000000000000000) := imul_nn (3952325223551469271/102400000000000000) (39541967209415960943/1024000000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (940969/1048576) (960599/1048576) hx16r (by norm_num)
  have hd16 := dtrig _ (1857/2048) (9815/1048576) (by norm_num) hx16
  have hc16r : (6089193947/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1247377689/2000000000) := cos_encl2 _ (1857/2048) (isub (6089193947/10000000000) (1247377689/2000000000) (imul_nn (3081453099/5000000000) (3081588097/5000000000) pt42.1 hd16.1 (by norm_num)) (imul_px (-73712251/10000000000) (73712251/10000000000) pt42.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (7816942529/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (7932666037/10000000000) := sin_encl2 _ (1857/2048) (iadd (7816942529/10000000000) (7932666037/10000000000) (imul_nn (787463179/1000000000) (984372097/1250000000) pt42.2 hd16.1 (by norm_num)) (imul_px (-57689261/10000000000) (57689261/10000000000) pt42.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (6089193947/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (1247377689/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (7816942529/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (7932666037/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (1173851689/10000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (153581633/1250000000) := imul_nn (1173851689/10000000000) (153581633/1250000000) hp16 hc16 (by norm_num)
  have hi16 : (1506920501/10000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (781358727/5000000000) := imul_nn (1506920501/10000000000) (781358727/5000000000) hp16 hs16 (by norm_num)
  have hS16 : (2898126963/10000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (232726029/625000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (503797553/10000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (65476187/500000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (3119899/16777216) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (3189731/16777216) := rpow_mid 17 (by norm_num) rp46 rp47 h1 h2
  have hx17r : (2019372810975397969/51200000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (161626321638426011217/4096000000000000000) := imul_nn (2019372810975397969/51200000000000000) (161626321638426011217/4096000000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (1826101/1048576) (1845963/1048576) hx17r (by norm_num)
  have hd17 := dtrig _ (1793/1024) (9931/1048576) (by norm_num) hx17
  have hc17r : (-235655641/1250000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1698812383/10000000000) := cos_encl2 _ (1793/1024) (isub (-235655641/1250000000) (-1698812383/10000000000) (imul_py (-1792068943/10000000000) (-223998571/1250000000) pt45.1 hd17.1 (by norm_num)) (imul_px (-18635237/2000000000) (18635237/2000000000) pt45.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (9820700281/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (985508667/1000000000) := sin_encl2 _ (1793/1024) (iadd (9820700281/10000000000) (985508667/1000000000) (imul_nn (4918836429/5000000000) (9838114093/10000000000) pt45.2 hd17.1 (by norm_num)) (imul_nx (-16972577/10000000000) (16972577/10000000000) pt45.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (-235655641/1250000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-1698812383/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (9820700281/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (985508667/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (-358428051/10000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-315911951/10000000000) := imul_px (-358428051/10000000000) (-315911951/10000000000) hp17 hc17 (by norm_num)
  have hi17 : (365252411/2000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (1873676507/10000000000) := imul_nn (365252411/2000000000) (1873676507/10000000000) hp17 hs17 (by norm_num)
  have hS17 : (79365591/312500000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (3407704513/10000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (291257451/1250000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (3183200247/10000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (3015793/16777216) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (24099/131072) := rpow_mid 18 (by norm_num) rp49 rp50 h1 h2
  have hx18r : (1030056235219910453/25600000000000000) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (8244351883637679091/204800000000000000) := imul_nn (1030056235219910453/25600000000000000) (8244351883637679091/204800000000000000) hT hL18 (by norm_num)
  have hx18 := ared 6 (1330239/524288) (1340353/524288) hx18r (by norm_num)
  have hd18 := dtrig _ (163/64) (5057/524288) (by norm_num) hx18
  have hc18r : (-8337108339/10000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4114320411/5000000000) := cos_encl2 _ (163/64) (isub (-8337108339/10000000000) (-4114320411/5000000000) (imul_py (-1656613447/2000000000) (-4141340963/5000000000) pt48.1 hd18.1 (by norm_num)) (imul_px (-3377569/625000000) (3377569/625000000) pt48.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18r : (5522594437/10000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (2841321543/5000000000) := sin_encl2 _ (163/64) (iadd (5522594437/10000000000) (2841321543/5000000000) (imul_nn (43769441/78125000) (224109963/400000000) pt48.2 hd18.1 (by norm_num)) (imul_nx (-79894011/10000000000) (79894011/10000000000) pt48.1 hd18.2 (by norm_num)) (by norm_num))
  have hc18 : (-8337108339/10000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-4114320411/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc18r; exact hc18r
  have hs18 : (5522594437/10000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (2841321543/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs18r; exact hs18r
  have hr18 : (-1532867233/10000000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-369785389/2500000000) := imul_px (-1532867233/10000000000) (-369785389/2500000000) hp18 hc18 (by norm_num)
  have hi18 : (15511179/156250000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (65300949/625000000) := imul_nn (15511179/156250000) (65300949/625000000) hp18 hs18 (by norm_num)
  have hS18 : (1006831679/10000000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (1928562957/10000000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (415346883/1250000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (4228015431/10000000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (730129/4194304) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (2988481/16777216) := rpow_mid 19 (by norm_num) rp52 rp53 h1 h2
  have hx19r : (8394595529600837649/204800000000000000) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (20996426305569877099/512000000000000000) := imul_nn (8394595529600837649/204800000000000000) (20996426305569877099/512000000000000000) hT hL19 (by norm_num)
  have hx19 := ared 6 (1724943/524288) (1735153/524288) hx19r (by norm_num)
  have hd19 := dtrig _ (3379/1024) (5105/524288) (by norm_num) hx19
  have hc19r : (-197808931/200000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4929648269/5000000000) := cos_encl2 _ (3379/1024) (isub (-197808931/200000000) (-4929648269/5000000000) (imul_py (-1234388201/1250000000) (-246865937/250000000) pt51.1 hd19.1 (by norm_num)) (imul_nx (-7670471/5000000000) (7670471/5000000000) pt51.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19r : (-167168229/1000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1479299501/10000000000) := sin_encl2 _ (3379/1024) (iadd (-167168229/1000000000) (-1479299501/10000000000) (imul_py (-19694103/125000000) (-1575453551/10000000000) pt51.2 hd19.1 (by norm_num)) (imul_nx (-1923081/200000000) (1923081/200000000) pt51.1 hd19.2 (by norm_num)) (by norm_num))
  have hc19 : (-197808931/200000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-4929648269/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc19r; exact hc19r
  have hs19 : (-167168229/1000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-1479299501/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs19r; exact hs19r
  have hr19 : (-1761759019/10000000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-858135023/5000000000) := imul_px (-1761759019/10000000000) (-858135023/5000000000) hp19 hc19 (by norm_num)
  have hi19 : (-148886167/5000000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-257511011/10000000000) := imul_px (-148886167/5000000000) (-257511011/10000000000) hp19 hs19 (by norm_num)
  have hS19 : (-37746367/500000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (212292911/10000000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (302500273/1000000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (198525221/500000000) := SI_step 18 hI18 hi19 (by norm_num)
  have e1 := imul_nx (-43951267/5000000000) (156293551/5000000000) hM hS19 (by norm_num)
  have e2 := imul_nn (42110755777/10000000000) (864049399/156250000) hT hI19 (by norm_num)
  have e3 := icmul (-33473421361/10000000000) (-16304565437/5000000000) (((19:ℕ)):ℝ) (by positivity) hr19 (by norm_num)
  have hPR : (4274715941/5000000000) ≤ PRe 19 σ t ∧ PRe 19 σ t ≤ (5750654441/2500000000) := iadd (4274715941/5000000000) (5750654441/2500000000) (iadd (42022853243/10000000000) (27805874319/5000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-2628560789/2500000000) (591341489/2000000000) hT hS19 (by norm_num)
  have f2 := imul_py (-1644036987/10000000000) (-1228907359/10000000000) hM hI19 (by norm_num)
  have f3 := icmul (-2828837173/5000000000) (-4892709209/10000000000) (((19:ℕ)):ℝ) (by positivity) hi19 (by norm_num)
  have hPI : (-1098156647/2500000000) ≤ PIm 19 σ t ∧ PIm 19 σ t ≤ (5129209389/5000000000) := isub (-1098156647/2500000000) (5129209389/5000000000) (isub (-9285335797/10000000000) (287546527/625000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (75/128) ≤ σ ∧ σ ≤ (19/32) := ⟨h1, h2⟩
  have h2s : (11/64) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (3/16) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (348617353/5000000000) (91184793/1250000000) hM hr19 (by norm_num)
  have u2 := imul_px (-2073610637/5000000000) (-358478463/1000000000) hT hi19 (by norm_num)
  have hY := iadd (-431248321/1250000000) (-1427653143/5000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-24536881533/10000000000) (-23892021001/10000000000) hT hr19 (by norm_num)
  have v2 := imul_nx (13076731/1250000000) (61648179/5000000000) hM hi19 (by norm_num)
  have hYI := isub (-24660177891/10000000000) (-23996634849/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-1229248047/5000000000) (-2380371093/10000000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-1942208338381/10000000000) (-485073626041/2500000000) hm hsq (by norm_num)
  have hwi := imul_nn (23926544189/10000000000) (2611404419/1000000000) hT h2s (by norm_num)
  have g1 := imul_nx (333006933791/10000000000) (85542576423/2500000000) hw hr19 (by norm_num)
  have g2 := imul_px (-777603989/10000000000) (-308067429/5000000000) hwi hi19 (by norm_num)
  have hZ := iadd (166114664901/5000000000) (170777085417/5000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-575083161/1250000000) (-4106441109/10000000000) hwi hr19 (by norm_num)
  have g4 := imul_nx (2498235997/500000000) (14458397751/2500000000) hw hi19 (by norm_num)
  have hZI := isub (-15608564073/2500000000) (-54071161049/10000000000) g3 g4 (by norm_num)
  have hPR2 : (1429278901/1250000000) ≤ PRe2 19 σ t ∧ PRe2 19 σ t ≤ (26225655657/10000000000) := PRe2_encl 19 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (3665928189/5000000000) ≤ PIm2 19 σ t ∧ PIm2 19 σ t ≤ (22351353509/10000000000) := PIm2_encl 19 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (1429278901/1250000000)^2 ≤ PRe2 19 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (3665928189/5000000000)^2 ≤ PIm2 19 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 19 σ t (75/128) (19/32) (57047/4096) (2988481/16777216) (1429278901/1250000000) (3665928189/5000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp19.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile1 (σ t : ℝ) (h1 : (75/128) ≤ σ) (h2 : σ ≤ (19/32)) (h3 : (57047/4096) ≤ t) (h4 : t ≤ (28537/2048)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (57047/4096) ≤ t ∧ t ≤ (28537/2048) := ⟨h3, h4⟩
  have hM : (-53/128) ≤ σ - 1 ∧ σ - 1 ≤ (-13/32) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (1389611/2097152) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11177257/16777216) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2r : (19770983604675035829/2048000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (9890170545832259929/1024000000000000000) := imul_nn (19770983604675035829/2048000000000000000) (9890170545832259929/1024000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (3534345/1048576) (3539447/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (1727/512) (2551/1048576) (by norm_num) hx2
  have hc2r : (-973891909/1000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-486386441/500000000) := cos_encl2 _ (1727/512) (isub (-973891909/1000000000) (-486386441/500000000) (imul_py (-4866669179/5000000000) (-608331847/625000000) pt54.1 hd2.1 (by norm_num)) (imul_nx (-1395183/2500000000) (1395183/2500000000) pt54.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-2317611577/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2270245803/10000000000) := sin_encl2 _ (1727/512) (iadd (-2317611577/10000000000) (-2270245803/10000000000) (imul_py (-458786417/2000000000) (-458785059/2000000000) pt54.2 hd2.1 (by norm_num)) (imul_nx (-5919873/2500000000) (5919873/2500000000) pt54.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-973891909/1000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-486386441/500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-2317611577/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-2270245803/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-3244113969/5000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-3222884887/5000000000) := imul_px (-3244113969/5000000000) (-3222884887/5000000000) hp2 hc2 (by norm_num)
  have hi2 : (-1544030919/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-1504306097/10000000000) := imul_px (-1544030919/10000000000) (-1504306097/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (1755886031/5000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (1777115113/5000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-1544030919/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-1504306097/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (4369171/8388608) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4406835/8388608) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3r : (31336267615798251683/2048000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (31351098881747224463/2048000000000000000) := imul_nn (31336267615798251683/2048000000000000000) (31351098881747224463/2048000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (716843/262144) (718805/262144) hx3r (by norm_num)
  have hd3 := dtrig _ (701/256) (981/262144) (by norm_num) hx3
  have hc3r : (-4606175597/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4591456453/5000000000) := cos_encl2 _ (701/256) (isub (-4606175597/5000000000) (-4591456453/5000000000) (imul_py (-2299416063/2500000000) (-1149699981/1250000000) pt55.1 hd3.1 (by norm_num)) (imul_px (-7343471/5000000000) (7343471/5000000000) pt55.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (3890214917/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (3959081729/10000000000) := sin_encl2 _ (701/256) (iadd (3890214917/10000000000) (3959081729/10000000000) (imul_nn (1962317291/5000000000) (245291379/625000000) pt55.2 hd3.1 (by norm_num)) (imul_nx (-6883933/2000000000) (6883933/2000000000) pt55.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-4606175597/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-4591456453/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (3890214917/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (3959081729/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-4839576683/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-4782881351/10000000000) := imul_px (-4839576683/10000000000) (-4782881351/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (2026201987/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (2079846851/10000000000) := imul_nn (2026201987/10000000000) (2079846851/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (-1327804621/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-9829209/80000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (120542767/2500000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (287770377/5000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (7366253/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (7446471/16777216) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4r : (39541967209376598513/2048000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1978034109165184943/102400000000000000) := imul_nn (39541967209376598513/2048000000000000000) (1978034109165184943/102400000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (239923/524288) (244941/524288) hx4r (by norm_num)
  have hd4 := dtrig _ (947/2048) (2509/524288) (by norm_num) hx4
  have hc4r : (8928383229/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (2242795557/2500000000) := cos_encl2 _ (947/2048) (isub (8928383229/10000000000) (2242795557/2500000000) (imul_nn (8949731487/10000000000) (894983397/1000000000) pt56.1 hd4.1 (by norm_num)) (imul_px (-10674129/5000000000) (10674129/5000000000) pt56.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (276132103/625000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4503824269/10000000000) := sin_encl2 _ (947/2048) (iadd (276132103/625000000) (4503824269/10000000000) (imul_nn (4460943417/10000000000) (8921989/20000000) pt56.2 hd4.1 (by norm_num)) (imul_px (-42829769/10000000000) (42829769/10000000000) pt56.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (8928383229/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (2242795557/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (276132103/625000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (4503824269/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (3920121773/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (3981807727/10000000000) := imul_nn (3920121773/10000000000) (3981807727/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (1939829761/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (399799309/2000000000) := imul_nn (1939829761/10000000000) (399799309/2000000000) hp4 hs4 (by norm_num)
  have hS4 : (81009911/312500000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (1376578301/5000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (2422000829/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (2574537299/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (6452177/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3266911/8388608) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5r : (91813604590574877849/4096000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (4592852970715730963/204800000000000000) := imul_nn (91813604590574877849/4096000000000000000) (4592852970715730963/204800000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (233693/65536) (234403/65536) hx5r (by norm_num)
  have hd5 := dtrig _ (3657/1024) (355/65536) (by norm_num) hx5
  have hc5r : (-4556744531/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9068222883/10000000000) := cos_encl2 _ (3657/1024) (isub (-4556744531/5000000000) (-9068222883/10000000000) (imul_py (-9090922661/10000000000) (-2272697321/2500000000) pt57.1 hd5.1 (by norm_num)) (imul_nx (-22566401/10000000000) (22566401/10000000000) pt57.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-2107596321/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-164665713/400000000) := sin_encl2 _ (3657/1024) (iadd (-2107596321/5000000000) (-164665713/400000000) (imul_py (-2082974147/5000000000) (-4165887173/10000000000) pt57.2 hd5.1 (by norm_num)) (imul_nx (-12311087/2500000000) (12311087/2500000000) pt57.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-4556744531/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-9068222883/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-2107596321/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-164665713/400000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-887303283/2500000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-17437273/50000000) := imul_px (-887303283/2500000000) (-17437273/50000000) hp5 hc5 (by norm_num)
  have hi5 : (-1641590501/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-1583177337/10000000000) := imul_px (-1641590501/10000000000) (-1583177337/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (-47844799/500000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-367148999/5000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (97551291/1250000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (495679981/5000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (5790185/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (5871811/16777216) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6r : (102214502440999571687/4096000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (10226287994677280693/409600000000000000) := imul_nn (102214502440999571687/4096000000000000000) (10226287994677280693/409600000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (3200625/524288) (3207055/524288) hx6r (by norm_num)
  have hd6 := dtrig _ (12515/2048) (3215/524288) (by norm_num) hx6
  have hc6r : (9841151023/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4931184327/5000000000) := cos_encl2 _ (12515/2048) (isub (9841151023/10000000000) (4931184327/5000000000) (imul_nn (9851667223/10000000000) (4925926227/5000000000) pt58.1 hd6.1 (by norm_num)) (imul_nx (-52581/50000000) (52581/50000000) pt58.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-1775348147/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-827245151/5000000000) := sin_encl2 _ (12515/2048) (iadd (-1775348147/10000000000) (-827245151/5000000000) (imul_py (-1714935347/10000000000) (-857451551/5000000000) pt58.2 hd6.1 (by norm_num)) (imul_px (-18879/3125000) (18879/3125000) pt58.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (9841151023/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (4931184327/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-1775348147/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-827245151/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (3396396937/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (1725851439/5000000000) := imul_nn (3396396937/10000000000) (1725851439/5000000000) hp6 hc6 (by norm_num)
  have hi6 : (-621349143/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-571000869/10000000000) := imul_px (-621349143/10000000000) (-571000869/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (2439500957/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (33967561/125000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (31812237/2000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (420359093/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (1320939/4194304) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (1341175/4194304) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7r : (111008336273105158813/4096000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (13882609480904223387/512000000000000000) := imul_nn (111008336273105158813/4096000000000000000) (13882609480904223387/512000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (2064079/1048576) (2078001/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (4045/2048) (6961/1048576) (by norm_num) hx7
  have hc7r : (-1997399133/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1936322671/5000000000) := cos_encl2 _ (4045/2048) (isub (-1997399133/5000000000) (-1936322671/5000000000) (imul_py (-786753029/2000000000) (-3933678463/10000000000) pt59.1 hd7.1 (by norm_num)) (imul_px (-61033121/10000000000) (61033121/10000000000) pt59.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (9167457629/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (2304972257/2500000000) := sin_encl2 _ (4045/2048) (iadd (9167457629/10000000000) (2304972257/2500000000) (imul_nn (1838714407/2000000000) (4596887311/5000000000) pt59.2 hd7.1 (by norm_num)) (imul_nx (-13057203/5000000000) (13057203/5000000000) pt59.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-1997399133/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-1936322671/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (9167457629/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (2304972257/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-31934521/250000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-60981849/500000000) := imul_px (-31934521/250000000) (-60981849/500000000) hp7 hc7 (by norm_num)
  have hi7 : (2887166097/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (589632257/2000000000) := imul_nn (2887166097/10000000000) (589632257/2000000000) hp7 hs7 (by norm_num)
  have hS7 : (1162120117/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (14977679/100000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (1523113641/5000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (1684260189/5000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (4881013/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (4960961/16777216) := rpow_mid 8 (by norm_num) rp19 rp20 h1 h2
  have hx8r : (118625901628156265347/4096000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (59341023274942906399/2048000000000000000) := imul_nn (118625901628156265347/4096000000000000000) (59341023274942906399/2048000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (4014499/1048576) (4029021/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (7855/2048) (7261/1048576) (by norm_num) hx8
  have hc8r : (-7732137861/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7643386591/10000000000) := cos_encl2 _ (7855/2048) (isub (-7732137861/10000000000) (-7643386591/10000000000) (imul_py (-3843927193/5000000000) (-3843835033/5000000000) pt60.1 hd8.1 (by norm_num)) (imul_nx (-1771339/400000000) (1771339/400000000) pt60.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-161207589/250000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6341679151/10000000000) := sin_encl2 _ (7855/2048) (iadd (-161207589/250000000) (-6341679151/10000000000) (imul_py (-3197534009/5000000000) (-6394914693/10000000000) pt60.2 hd8.1 (by norm_num)) (imul_nx (-26617771/5000000000) (26617771/5000000000) pt60.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-7732137861/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-7643386591/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-161207589/250000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-6341679151/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-2286364697/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-444739691/2000000000) := imul_px (-2286364697/10000000000) (-444739691/2000000000) hp8 hc8 (by norm_num)
  have hi8 : (-953369811/5000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-461247837/2500000000) := imul_px (-953369811/5000000000) (-461247837/2500000000) hp8 hs8 (by norm_num)
  have hS8 : (-56212229/500000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-145186111/2000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (56974383/500000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (152352903/1000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (142229/524288) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (4630135/16777216) := rpow_mid 9 (by norm_num) rp22 rp23 h1 h2
  have hx9r : (31336267615811486587/1024000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (62702197763469136607/2048000000000000000) := imul_nn (31336267615811486587/1024000000000000000) (62702197763469136607/2048000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (5734745/1048576) (5750439/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (701/128) (7847/1048576) (by norm_num) hx9
  have hc9r : (6865184447/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (55787463/80000000) := cos_encl2 _ (701/128) (isub (6865184447/10000000000) (55787463/80000000) (imul_nn (864901473/1250000000) (3459702769/5000000000) pt61.1 hd9.1 (by norm_num)) (imul_nx (-54027337/10000000000) (54027337/10000000000) pt61.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-7271326043/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1433512277/2000000000) := sin_encl2 _ (701/128) (iadd (-7271326043/10000000000) (-1433512277/2000000000) (imul_py (-7219544793/10000000000) (-1443868527/2000000000) pt61.2 hd9.1 (by norm_num)) (imul_px (-1657/320000) (1657/320000) pt61.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (6865184447/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (55787463/80000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-7271326043/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-1433512277/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (931194609/5000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (962255467/5000000000) := imul_nn (931194609/5000000000) (962255467/5000000000) hp9 hc9 (by norm_num)
  have hi9 : (-2006722761/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-1944418121/10000000000) := imul_px (-2006722761/10000000000) (-1944418121/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (369072319/5000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (1198580379/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-867235101/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-420889091/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2137665/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (1088235/4194304) := rpow_mid 10 (by norm_num) rp25 rp26 h1 h2
  have hx10r : (13135557179997794617/409600000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (32854435399398272853/1024000000000000000) := imul_nn (13135557179997794617/409600000000000000) (32854435399398272853/1024000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (171259/262144) (175365/262144) hx10r (by norm_num)
  have hd10 := dtrig _ (677/1024) (2053/262144) (by norm_num) hx10
  have hc10r : (7844642979/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (992632317/1250000000) := cos_encl2 _ (677/1024) (isub (7844642979/10000000000) (992632317/1250000000) (imul_nn (7892729731/10000000000) (986621473/1250000000) pt62.1 hd10.1 (by norm_num)) (imul_px (-1502711/312500000) (1502711/312500000) pt62.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (6078111027/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (775241013/1250000000) := sin_encl2 _ (677/1024) (iadd (6078111027/10000000000) (775241013/1250000000) (imul_nn (767490677/1250000000) (1228022743/2000000000) pt62.2 hd10.1 (by norm_num)) (imul_px (-61814389/10000000000) (61814389/10000000000) pt62.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (7844642979/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (992632317/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (6078111027/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (775241013/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (1999046651/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (257543857/1250000000) := imul_nn (1999046651/10000000000) (257543857/1250000000) hp10 hc10 (by norm_num)
  have hi10 : (1548882151/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (1609124001/10000000000) := imul_nn (1548882151/10000000000) (1609124001/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (2737191289/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (651786247/2000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (13632941/200000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (118823491/1000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (2020053/8388608) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (2058255/8388608) := rpow_mid 11 (by norm_num) rp28 rp29 h1 h2
  have hx11r : (68396365813637608699/2048000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (68428737399872568231/2048000000000000000) := imul_nn (68396365813637608699/2048000000000000000) (68428737399872568231/2048000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (2076949/1048576) (2093803/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (4073/2048) (8427/1048576) (by norm_num) hx11
  have hc11r : (-206626871/500000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1992755471/5000000000) := cos_encl2 _ (4073/2048) (isub (-206626871/500000000) (-1992755471/5000000000) (imul_py (-4059089723/10000000000) (-4058958639/10000000000) pt63.1 hd11.1 (by norm_num)) (imul_px (-73447697/10000000000) (73447697/10000000000) pt63.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (9106218641/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (183435129/200000000) := sin_encl2 _ (4073/2048) (iadd (9106218641/10000000000) (183435129/200000000) (imul_nn (9138839977/10000000000) (4569567557/5000000000) pt63.2 hd11.1 (by norm_num)) (imul_nx (-4077667/1250000000) (4077667/1250000000) pt63.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-206626871/500000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-1992755471/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (9106218641/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (183435129/200000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-50698613/500000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-191949447/2000000000) := imul_px (-50698613/500000000) (-191949447/2000000000) hp11 hc11 (by norm_num)
  have hi11 : (428293/1953125) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (450082149/2000000000) := imul_nn (428293/1953125) (450082149/2000000000) hp11 hs11 (by norm_num)
  have hS11 : (1723219029/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (143699/625000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (287450721/1000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (687729131/2000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (1918341/8388608) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (3911897/16777216) := rpow_mid 12 (by norm_num) rp31 rp32 h1 h2
  have hx12r : (141756469650402582961/4096000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (70911781065025639541/2048000000000000000) := imul_nn (141756469650402582961/4096000000000000000) (70911781065025639541/2048000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (3347467/1048576) (3364853/1048576) hx12r (by norm_num)
  have hd12 := dtrig _ (6555/2048) (8693/1048576) (by norm_num) hx12
  have hc12r : (-1997488469/2000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9977307377/10000000000) := cos_encl2 _ (6555/2048) (isub (-1997488469/2000000000) (-9977307377/10000000000) (imul_py (-623909149/625000000) (-4991101669/5000000000) pt64.1 hd12.1 (by norm_num)) (imul_nx (-4895961/10000000000) (4895961/10000000000) pt64.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-42082737/625000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-50778707/1000000000) := sin_encl2 _ (6555/2048) (iadd (-42082737/625000000) (-50778707/1000000000) (imul_py (-590565579/10000000000) (-590545283/10000000000) pt64.2 hd12.1 (by norm_num)) (imul_nx (-82758213/10000000000) (82758213/10000000000) pt64.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-1997488469/2000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-9977307377/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-42082737/625000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-50778707/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-1164372139/5000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-456330247/2000000000) := imul_px (-1164372139/5000000000) (-456330247/2000000000) hp12 hc12 (by norm_num)
  have hi12 : (-31399409/2000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-29030703/2500000000) := imul_px (-31399409/2000000000) (-29030703/2500000000) hp12 hs12 (by norm_num)
  have hS12 : (-605525249/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (3506553/2000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (543502033/2000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (3322522843/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (3658607/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (3732665/16777216) := rpow_mid 13 (by norm_num) rp34 rp35 h1 h2
  have hx13r : (146322665995054791153/4096000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (7319595981390536491/204800000000000000) := imul_nn (146322665995054791153/4096000000000000000) (7319595981390536491/204800000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (1129153/262144) (1133631/262144) hx13r (by norm_num)
  have hd13 := dtrig _ (8839/2048) (2239/262144) (by norm_num) hx13
  have hc13r : (-4925551/12500000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1891364279/5000000000) := cos_encl2 _ (8839/2048) (isub (-4925551/12500000) (-1891364279/5000000000) (imul_py (-3861655107/10000000000) (-3861514251/10000000000) pt65.1 hd13.1 (by norm_num)) (imul_nx (-78785693/10000000000) (78785693/10000000000) pt65.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-4628638949/5000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1148871977/1250000000) := sin_encl2 _ (8839/2048) (iadd (-4628638949/5000000000) (-1148871977/1250000000) (imul_py (-9224295087/10000000000) (-9223958627/10000000000) pt65.2 hd13.1 (by norm_num)) (imul_nx (-32982811/10000000000) (32982811/10000000000) pt65.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-4925551/12500000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-1891364279/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-4628638949/5000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-1148871977/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-876685707/10000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-164979901/2000000000) := imul_px (-876685707/10000000000) (-164979901/2000000000) hp13 hc13 (by norm_num)
  have hi13 : (-2059597803/10000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-1002137913/5000000000) := imul_px (-2059597803/10000000000) (-1002137913/5000000000) hp13 hs13 (by norm_num)
  have hS13 : (-370552739/2500000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-40368337/500000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (328956181/5000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (1318247017/10000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (437639/2097152) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (3574051/16777216) := rpow_mid 14 (by norm_num) rp37 rp38 h1 h2
  have hx14r : (1881878793531351413/51200000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (9413847376907016203/256000000000000000) := imul_nn (1881878793531351413/51200000000000000) (9413847376907016203/256000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (1399683/262144) (1404285/262144) hx14r (by norm_num)
  have hd14 := dtrig _ (10953/2048) (2301/262144) (by norm_num) hx14
  have hc14r : (5867000667/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (300424147/500000000) := cos_encl2 _ (10953/2048) (isub (5867000667/10000000000) (300424147/500000000) (imul_nn (593762743/1000000000) (5937856177/10000000000) pt66.1 hd14.1 (by norm_num)) (imul_nx (-70626763/10000000000) (70626763/10000000000) pt66.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-4049176573/5000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1598760541/2000000000) := sin_encl2 _ (10953/2048) (iadd (-4049176573/5000000000) (-1598760541/2000000000) (imul_py (-804623291/1000000000) (-8045922941/10000000000) pt66.2 hd14.1 (by norm_num)) (imul_px (-13030059/2500000000) (13030059/2500000000) pt66.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (5867000667/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (300424147/500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-4049176573/5000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-1598760541/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (153042573/1250000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (1279987363/10000000000) := imul_nn (153042573/1250000000) (1279987363/10000000000) hp14 hc14 (by norm_num)
  have hi14 : (-1725192497/10000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-1668167029/10000000000) := imul_px (-1725192497/10000000000) (-1668167029/10000000000) hp14 hs14 (by norm_num)
  have hS14 : (-64467593/2500000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (472620623/10000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-213456027/2000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (-87480003/2500000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (3360589/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (1716225/8388608) := rpow_mid 15 (by norm_num) rp40 rp41 h1 h2
  have hx15r : (154486139822224206737/4096000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (301873549175309683/8000000000000000) := imul_nn (154486139822224206737/4096000000000000000) (301873549175309683/8000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 6 (18063/1048576) (37233/1048576) hx15r (by norm_num)
  have hd15 := dtrig _ (27/1024) (9585/1048576) (by norm_num) hx15
  have hc15r : (4996848239/5000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (9998933997/10000000000) := cos_encl2 _ (27/1024) (isub (4996848239/5000000000) (9998933997/10000000000) (imul_nn (624756651/625000000) (9996524059/10000000000) pt67.1 hd15.1 (by norm_num)) (imul_px (-1204969/5000000000) (1204969/5000000000) pt67.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (172252399/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (71003847/2000000000) := sin_encl2 _ (27/1024) (iadd (172252399/10000000000) (71003847/2000000000) (imul_nn (263630309/10000000000) (10545653/400000000) pt67.2 hd15.1 (by norm_num)) (imul_px (-9137791/1000000000) (9137791/1000000000) pt67.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (4996848239/5000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (9998933997/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (172252399/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (71003847/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (1000902249/5000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (2045681537/10000000000) := imul_nn (1000902249/5000000000) (2045681537/10000000000) hp15 hc15 (by norm_num)
  have hi15 : (34503311/10000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (72633373/10000000000) := imul_nn (34503311/10000000000) (72633373/10000000000) hp15 hs15 (by norm_num)
  have hS15 : (871967063/5000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (31478777/125000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-129097103/1250000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-277286639/10000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (404281/2097152) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (1652537/8388608) := rpow_mid 16 (by norm_num) rp43 rp44 h1 h2
  have hx16r : (79083934418779609787/2048000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (19780341091645542753/512000000000000000) := imul_nn (79083934418779609787/2048000000000000000) (19780341091645542753/512000000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (480293/524288) (489947/524288) hx16r (by norm_num)
  have hd16 := dtrig _ (1895/2048) (4827/524288) (by norm_num) hx16
  have hc16r : (5942207561/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (6089549379/10000000000) := cos_encl2 _ (1895/2048) (isub (5942207561/10000000000) (6089549379/10000000000) (imul_nn (6015750983/10000000000) (6016005957/10000000000) pt68.1 hd16.1 (by norm_num)) (imul_px (-36771711/5000000000) (36771711/5000000000) pt68.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (1983060983/2500000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1005419809/1250000000) := sin_encl2 _ (1895/2048) (iadd (1983060983/2500000000) (1005419809/1250000000) (imul_nn (7987631927/10000000000) (7987970477/10000000000) pt68.2 hd16.1 (by norm_num)) (imul_px (-11077599/2000000000) (11077599/2000000000) pt68.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (5942207561/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (6089549379/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (1983060983/2500000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (1005419809/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (1145516211/10000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (599813799/5000000000) := imul_nn (1145516211/10000000000) (599813799/5000000000) hp16 hc16 (by norm_num)
  have hi16 : (1529147867/10000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (49516363/312500000) := imul_nn (1529147867/10000000000) (49516363/312500000) hp16 hs16 (by norm_num)
  have hS16 : (2889450337/10000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (1858964879/5000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (496371043/10000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (1307236977/10000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (3119899/16777216) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (3189731/16777216) := rpow_mid 17 (by norm_num) rp46 rp47 h1 h2
  have hx17r : (40406580409580332493/1024000000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (80851409199357776607/2048000000000000000) := imul_nn (40406580409580332493/1024000000000000000) (80851409199357776607/2048000000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (922975/524288) (933025/524288) hx17r (by norm_num)
  have hd17 := dtrig _ (3625/2048) (5025/524288) (by norm_num) hx17
  have hc17r : (-518257031/2500000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-942520083/5000000000) := cos_encl2 _ (3625/2048) (isub (-518257031/2500000000) (-942520083/5000000000) (imul_py (-494769899/2500000000) (-989494347/5000000000) pt69.1 hd17.1 (by norm_num)) (imul_px (-5871783/625000000) (5871783/625000000) pt69.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (9782787509/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (491058721/500000000) := sin_encl2 _ (3625/2048) (iadd (9782787509/10000000000) (491058721/500000000) (imul_nn (9801755853/10000000000) (2450551519/2500000000) pt69.2 hd17.1 (by norm_num)) (imul_nx (-2371043/1250000000) (2371043/1250000000) pt69.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (-518257031/2500000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-942520083/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (9782787509/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (491058721/500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (-394129877/10000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-175271479/5000000000) := imul_px (-394129877/10000000000) (-175271479/5000000000) hp17 hc17 (by norm_num)
  have hi17 : (1819211779/10000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (373445803/2000000000) := imul_nn (1819211779/10000000000) (373445803/2000000000) hp17 hs17 (by norm_num)
  have hS17 : (124766023/500000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (8418467/25000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (1157791411/5000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (396808249/1250000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (3015793/16777216) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (24099/131072) := rpow_mid 18 (by norm_num) rp49 rp50 h1 h2
  have hx18r : (20610879709081105441/512000000000000000) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (4124126942755420061/102400000000000000) := imul_nn (20610879709081105441/512000000000000000) (4124126942755420061/102400000000000000) hT hL18 (by norm_num)
  have hx18 := ared 6 (2680435/1048576) (2700685/1048576) hx18r (by norm_num)
  have hd18 := dtrig _ (5255/2048) (10125/1048576) (by norm_num) hx18
  have hc18r : (-1055102379/1250000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1667058761/2000000000) := cos_encl2 _ (5255/2048) (isub (-1055102379/1250000000) (-1667058761/2000000000) (imul_py (-1048531493/1250000000) (-8387860893/10000000000) pt70.1 hd18.1 (by norm_num)) (imul_px (-3285443/625000000) (3285443/625000000) pt70.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18r : (670344777/1250000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (2762502567/5000000000) := sin_encl2 _ (5255/2048) (iadd (670344777/1250000000) (2762502567/5000000000) (imul_nn (2721877389/5000000000) (1361002143/2500000000) pt70.2 hd18.1 (by norm_num)) (imul_nx (-40498281/5000000000) (40498281/5000000000) pt70.1 hd18.2 (by norm_num)) (by norm_num))
  have hc18 : (-1055102379/1250000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-1667058761/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc18r; exact hc18r
  have hs18 : (670344777/1250000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (2762502567/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs18r; exact hs18r
  have hr18 : (-775967781/5000000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-46822281/312500000) := imul_px (-775967781/5000000000) (-46822281/312500000) hp18 hc18 (by norm_num)
  have hi18 : (963984053/10000000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (1015831747/10000000000) := imul_nn (963984053/10000000000) (1015831747/10000000000) hp18 hs18 (by norm_num)
  have hS18 : (471692449/5000000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (116817113/625000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (5247307/16000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (4190297739/10000000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (730129/4194304) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (2988481/16777216) := rpow_mid 19 (by norm_num) rp52 rp53 h1 h2
  have hx19r : (167971410444454221453/4096000000000000000) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (10503181893562283429/256000000000000000) := imul_nn (167971410444454221453/4096000000000000000) (10503181893562283429/256000000000000000) hT hL19 (by norm_num)
  have hx19 := ared 6 (867573/262144) (872715/262144) hx19r (by norm_num)
  have hd19 := dtrig _ (3399/1024) (2571/262144) (by norm_num) hx19
  have hc19r : (-1971958549/2000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9824638011/10000000000) := cos_encl2 _ (3399/1024) (isub (-1971958549/2000000000) (-9824638011/10000000000) (imul_py (-4921226031/5000000000) (-4920989347/5000000000) pt71.1 hd19.1 (by norm_num)) (imul_nx (-17340683/10000000000) (17340683/10000000000) pt71.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19r : (-932309669/5000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1671472897/10000000000) := sin_encl2 _ (3399/1024) (iadd (-932309669/5000000000) (-1671472897/10000000000) (imul_py (-442022159/2500000000) (-1768003599/10000000000) pt71.2 hd19.1 (by norm_num)) (imul_nx (-48265351/5000000000) (48265351/5000000000) pt71.1 hd19.2 (by norm_num)) (by norm_num))
  have hc19 : (-1971958549/2000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-9824638011/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc19r; exact hc19r
  have hs19 : (-932309669/5000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-1671472897/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs19r; exact hs19r
  have hr19 : (-878149369/5000000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-1710236817/10000000000) := imul_px (-878149369/5000000000) (-1710236817/10000000000) hp19 hc19 (by norm_num)
  have hi19 : (-332139699/10000000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-36370481/1250000000) := imul_px (-332139699/10000000000) (-36370481/1250000000) hp19 hs19 (by norm_num)
  have hS19 : (-10161423/125000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (158836991/10000000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (368428397/1250000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (3899333891/10000000000) := SI_step 18 hI18 hi19 (by norm_num)
  have hL20 := logb20
  have hp20 : (2832911/16777216) ≤ (((20:ℕ)):ℝ)^(-σ) ∧ (((20:ℕ)):ℝ)^(-σ) ≤ (90625/524288) := rpow_mid 20 (by norm_num) rp73 rp74 h1 h2
  have hx20r : (170897539009380786303/4096000000000000000) ≤ t * Real.log (((20:ℕ)):ℝ) ∧ t * Real.log (((20:ℕ)):ℝ) ≤ (85489211890435810319/2048000000000000000) := imul_nn (170897539009380786303/4096000000000000000) (85489211890435810319/2048000000000000000) hT hL20 (by norm_num)
  have hx20 := ared 6 (4219163/1048576) (4240101/1048576) hx20r (by norm_num)
  have hd20 := dtrig _ (8261/2048) (10469/1048576) (by norm_num) hx20
  have hc20r : (-6355512289/10000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3099885013/5000000000) := cos_encl2 _ (8261/2048) (isub (-6355512289/10000000000) (-3099885013/5000000000) (imul_py (-3138898801/5000000000) (-6277484713/10000000000) pt72.1 hd20.1 (by norm_num)) (imul_nx (-77714687/10000000000) (77714687/10000000000) pt72.2 hd20.2 (by norm_num)) (by norm_num))
  have hs20r : (-7846587789/10000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1544168913/2000000000) := sin_encl2 _ (8261/2048) (iadd (-7846587789/10000000000) (-1544168913/2000000000) (imul_py (-3891955077/5000000000) (-38917611/50000000) pt72.2 hd20.1 (by norm_num)) (imul_nx (-12535527/2000000000) (12535527/2000000000) pt72.1 hd20.2 (by norm_num)) (by norm_num))
  have hc20 : (-6355512289/10000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ≤ (-3099885013/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc20r; exact hc20r
  have hs20 : (-7846587789/10000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ≤ (-1544168913/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs20r; exact hs20r
  have hr20 : (-17165193/156250000) ≤ rr 20 σ t ∧ rr 20 σ t ≤ (-1046860021/10000000000) := imul_px (-17165193/156250000) (-1046860021/10000000000) hp20 hc20 (by norm_num)
  have hi20 : (-678154963/5000000000) ≤ ii 20 σ t ∧ ii 20 σ t ≤ (-162962567/1250000000) := imul_px (-678154963/5000000000) (-162962567/1250000000) hp20 hs20 (by norm_num)
  have hS20 : (-119467887/625000000) ≤ SR 20 σ t ∧ SR 20 σ t ≤ (-88802303/1000000000) := SR_step 19 hS19 hr20 (by norm_num)
  have hI20 : (6364469/40000000) ≤ SI 20 σ t ∧ SI 20 σ t ≤ (519126671/2000000000) := SI_step 19 hI19 hi20 (by norm_num)
  have hL21 := logb21
  have hp21 : (2752021/16777216) ≤ (((21:ℕ)):ℝ)^(-σ) ∧ (((21:ℕ)):ℝ)^(-σ) ≤ (2818269/16777216) := rpow_mid 21 (by norm_num) rp76 rp77 h1 h2
  have hx21r : (173680871504754373607/4096000000000000000) ≤ t * Real.log (((21:ℕ)):ℝ) ∧ t * Real.log (((21:ℕ)):ℝ) ≤ (543009605033368249/12800000000000000) := imul_nn (173680871504754373607/4096000000000000000) (543009605033368249/12800000000000000) hT hL21 (by norm_num)
  have hx21 := ared 6 (1232925/262144) (1238243/262144) hx21r (by norm_num)
  have hd21 := dtrig _ (9653/2048) (2659/262144) (by norm_num) hx21
  have hc21r : (-22883501/2500000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (111332009/10000000000) := cos_encl2 _ (9653/2048) (isub (-22883501/2500000000) (111332009/10000000000) (imul_nn (9898747/10000000000) (4949629/5000000000) pt75.1 hd21.1 (by norm_num)) (imul_nx (-101432751/10000000000) (101432751/10000000000) pt75.2 hd21.2 (by norm_num)) (by norm_num))
  have hs21r : (-1250011939/1250000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4999690129/5000000000) := sin_encl2 _ (9653/2048) (iadd (-1250011939/1250000000) (-4999690129/5000000000) (imul_py (-9999995101/10000000000) (-9999480669/10000000000) pt75.2 hd21.1 (by norm_num)) (imul_px (-100411/10000000000) (100411/10000000000) pt75.1 hd21.2 (by norm_num)) (by norm_num))
  have hc21 : (-22883501/2500000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ≤ (111332009/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc21r; exact hc21r
  have hs21 : (-1250011939/1250000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ≤ (-4999690129/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs21r; exact hs21r
  have hr21 : (-7688029/5000000000) ≤ rr 21 σ t ∧ rr 21 σ t ≤ (3740353/2000000000) := imul_px (-7688029/5000000000) (3740353/2000000000) hp21 hc21 (by norm_num)
  have hi21 : (-1679835271/10000000000) ≤ ii 21 σ t ∧ ii 21 σ t ≤ (-820115341/5000000000) := imul_px (-1679835271/10000000000) (-820115341/5000000000) hp21 hs21 (by norm_num)
  have hS21 : (-7707449/40000000) ≤ SR 21 σ t ∧ SR 21 σ t ≤ (-173864253/2000000000) := SR_step 20 hS20 hr21 (by norm_num)
  have hI21 : (-88718021/10000000000) ≤ SI 21 σ t ∧ SI 21 σ t ≤ (955402673/10000000000) := SI_step 20 hI20 hi21 (by norm_num)
  have e1 := imul_nx (353161763/10000000000) (797841401/10000000000) hM hS21 (by norm_num)
  have e2 := imul_px (-1236204183/10000000000) (13312659219/10000000000) hT hI21 (by norm_num)
  have e3 := icmul (-161448609/5000000000) (78547413/2000000000) (((21:ℕ)):ℝ) (by positivity) hr21 (by norm_num)
  have hPR : (-602969819/5000000000) ≤ PRe 21 σ t ∧ PRe 21 σ t ≤ (2900647537/2000000000) := iadd (-602969819/5000000000) (2900647537/2000000000) (iadd (-44152121/500000000) (705525031/500000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-5369811331/2000000000) (-3026865857/2500000000) hT hS21 (by norm_num)
  have f2 := imul_nx (-19779821/500000000) (18367403/5000000000) hM hI21 (by norm_num)
  have f3 := icmul (-35276540691/10000000000) (-17222422161/5000000000) (((21:ℕ)):ℝ) (by positivity) hi21 (by norm_num)
  have hPI : (7559052861/10000000000) ≤ PIm 21 σ t ∧ PIm 21 σ t ≤ (23564673683/10000000000) := isub (7559052861/10000000000) (23564673683/10000000000) (isub (-26885791461/10000000000) (-91498961/78125000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (75/128) ≤ σ ∧ σ ≤ (19/32) := ⟨h1, h2⟩
  have h2s : (11/64) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (3/16) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (-77437/100000000) (127333/200000000) hM hr21 (by norm_num)
  have u2 := imul_px (-11703481233/5000000000) (-4568859361/2000000000) hT hi21 (by norm_num)
  have hY := iadd (-11707353083/5000000000) (-4567586031/2000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-107125627/5000000000) (32573991/1250000000) hT hr21 (by norm_num)
  have v2 := imul_nx (333171857/5000000000) (86944599/1250000000) hM hi21 (by norm_num)
  have hYI := isub (-454904023/5000000000) (-202875893/5000000000) v1 v2 (by norm_num)
  have hm := imul_py (-1229248047/5000000000) (-2380371093/10000000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-1944044916631/10000000000) (-1942130213379/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (299223423/125000000) (26126403809/10000000000) hT h2s (by norm_num)
  have g1 := imul_nx (-3635707119/10000000000) (149458737/500000000) hw hr21 (by norm_num)
  have g2 := imul_px (-4388805463/10000000000) (-3926363513/10000000000) hwi hi21 (by norm_num)
  have hZ := iadd (-4012256291/5000000000) (-937188773/10000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-40172111/10000000000) (48860987/10000000000) hwi hr21 (by norm_num)
  have g4 := imul_nx (159277078221/5000000000) (326567521937/10000000000) hw hi21 (by norm_num)
  have hZI := isub (-10206490439/312500000) (-63701059091/2000000000) g3 g4 (by norm_num)
  have hPR2 : (2036236427/2000000000) ≤ PRe2 21 σ t ∧ PRe2 21 σ t ≤ (5241374353/2000000000) := PRe2_encl 21 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (1616466619/2500000000) ≤ PIm2 21 σ t ∧ PIm2 21 σ t ≤ (5688916951/2500000000) := PIm2_encl 21 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (2036236427/2000000000)^2 ≤ PRe2 21 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (1616466619/2500000000)^2 ≤ PIm2 21 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 21 σ t (75/128) (19/32) (28537/2048) (2818269/16777216) (2036236427/2000000000) (1616466619/2500000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp21.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile2 (σ t : ℝ) (h1 : (37/64) ≤ σ) (h2 : σ ≤ (75/128)) (h3 : (28537/2048) ≤ t) (h4 : t ≤ (57101/4096)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (28537/2048) ≤ t ∧ t ≤ (57101/4096) := ⟨h3, h4⟩
  have hM : (-27/64) ≤ σ - 1 ∧ σ - 1 ≤ (-53/128) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2794313/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (2809487/4194304) := rpow_mid 2 (by norm_num) rp79 rp80 h1 h2
  have hx2r : (9890170545806291259/1024000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (19789698578602091117/2048000000000000000) := imul_nn (9890170545806291259/1024000000000000000) (19789698578602091117/2048000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (1769539/524288) (1771965/524288) hx2r (by norm_num)
  have hd2 := dtrig _ (6917/2048) (1213/524288) (by norm_num) hx2
  have hc2r : (-9728569833/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4858865721/5000000000) := cos_encl2 _ (6917/2048) (isub (-9728569833/10000000000) (-4858865721/5000000000) (imul_py (-194463273/200000000) (-77785101/80000000) pt78.1 hd2.1 (by norm_num)) (imul_nx (-5406183/10000000000) (5406183/10000000000) pt78.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-294897363/1250000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-462836271/2000000000) := sin_encl2 _ (6917/2048) (iadd (-294897363/1250000000) (-462836271/2000000000) (imul_py (-2336683257/10000000000) (-1168338501/5000000000) pt78.2 hd2.1 (by norm_num)) (imul_nx (-22495647/10000000000) (22495647/10000000000) pt78.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-9728569833/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-4858865721/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-294897363/1250000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-462836271/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-6516525859/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-3237054741/5000000000) := imul_px (-6516525859/10000000000) (-3237054741/5000000000) hp2 hc2 (by norm_num)
  have hi2 : (-1580258003/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-770872479/5000000000) := imul_px (-1580258003/10000000000) (-770872479/5000000000) hp2 hs2 (by norm_num)
  have hS2 : (3483474141/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (1762945259/5000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-1580258003/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-770872479/5000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (8813665/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4444821/8388608) := rpow_mid 3 (by norm_num) rp82 rp83 h1 h2
  have hx3r : (15675549440847629293/1024000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (62731860295288511899/4096000000000000000) := imul_nn (15675549440847629293/1024000000000000000) (62731860295288511899/4096000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (1437483/524288) (1441493/524288) hx3r (by norm_num)
  have hd3 := dtrig _ (5623/2048) (2005/524288) (by norm_num) hx3
  have hc3r : (-9240913183/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2302836027/2500000000) := cos_encl2 _ (5623/2048) (isub (-9240913183/10000000000) (-2302836027/2500000000) (imul_py (-9226162379/10000000000) (-144157733/156250000) pt81.1 hd3.1 (by norm_num)) (imul_px (-3687701/2500000000) (3687701/2500000000) pt81.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (3821880483/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (1946237349/5000000000) := sin_encl2 _ (5623/2048) (iadd (3821880483/10000000000) (1946237349/5000000000) (imul_nn (3857163487/10000000000) (1928595847/5000000000) pt81.2 hd3.1 (by norm_num)) (imul_nx (-8820751/2500000000) (8820751/2500000000) pt81.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-9240913183/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-2302836027/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (3821880483/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (1946237349/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-2448213397/5000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-2419522439/5000000000) := imul_px (-2448213397/5000000000) (-2419522439/5000000000) hp3 hc3 (by norm_num)
  have hi3 : (2007769003/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (2062482033/10000000000) := imul_nn (2007769003/10000000000) (2062482033/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (-1412952653/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-32828859/250000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (427511/10000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (20829483/400000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (3723233/8388608) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (3763779/8388608) := rpow_mid 4 (by norm_num) rp85 rp86 h1 h2
  have hx4r : (19780341091625852223/1024000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (3957939715717882939/204800000000000000) := imul_nn (19780341091625852223/1024000000000000000) (3957939715717882939/204800000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (61215/131072) (62433/131072) hx4r (by norm_num)
  have hd4 := dtrig _ (483/1024) (609/131072) (by norm_num) hx4
  have hc4r : (4443427533/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (558073453/625000000) := cos_encl2 _ (483/1024) (isub (4443427533/5000000000) (558073453/625000000) (imul_nn (8907967079/10000000000) (1781612647/2000000000) pt84.1 hd4.1 (by norm_num)) (imul_px (-21112013/10000000000) (21112013/10000000000) pt84.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (2251196713/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (2292610783/5000000000) := sin_encl2 _ (483/1024) (iadd (2251196713/5000000000) (2292610783/5000000000) (imul_nn (1135945743/2500000000) (227191601/500000000) pt84.2 hd4.1 (by norm_num)) (imul_px (-20694773/5000000000) (20694773/5000000000) pt84.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (4443427533/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (558073453/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (2251196713/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (2292610783/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (3944376951/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (4006319319/10000000000) := imul_nn (3944376951/10000000000) (4006319319/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (1998360131/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (1028642693/5000000000) := imul_nn (1998360131/10000000000) (1028642693/5000000000) hp4 hs4 (by norm_num)
  have hS4 : (1265712149/5000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (2693164959/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (2425871131/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (2578022461/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (6533817/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (413531/1048576) := rpow_mid 5 (by norm_num) rp88 rp89 h1 h2
  have hx5r : (45928529707105286679/2048000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (9190051423795036399/409600000000000000) := imul_nn (45928529707105286679/2048000000000000000) (9190051423795036399/409600000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3750213/1048576) (3761851/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (917/256) (5819/1048576) (by norm_num) hx5
  have hc5r : (-9069306843/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2255462271/2500000000) := cos_encl2 _ (917/256) (isub (-9069306843/10000000000) (-2255462271/2500000000) (imul_py (-9045647607/10000000000) (-56534427/62500000) pt87.1 hd5.1 (by norm_num)) (imul_nx (-5914809/2500000000) (5914809/2500000000) pt87.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-2156780323/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-842619721/2000000000) := sin_encl2 _ (917/256) (iadd (-2156780323/5000000000) (-842619721/2000000000) (imul_py (-85267249/200000000) (-4263296801/10000000000) pt87.2 hd5.1 (by norm_num)) (imul_nx (-12549549/2500000000) (12549549/2500000000) pt87.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-9069306843/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-2255462271/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-2156780323/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-842619721/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-1788348927/5000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-1756760803/5000000000) := imul_px (-1788348927/5000000000) (-1756760803/5000000000) hp5 hc5 (by norm_num)
  have hi5 : (-425288927/2500000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-164077373/1000000000) := imul_px (-425288927/2500000000) (-164077373/1000000000) hp5 hs5 (by norm_num)
  have hS5 : (-261318389/2500000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-820356647/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (724715423/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (937248731/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (2935903/8388608) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (5954583/16777216) := rpow_mid 6 (by norm_num) rp91 rp92 h1 h2
  have hx6r : (51131439973334351977/2048000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (20462251490488397689/819200000000000000) := imul_nn (51131439973334351977/2048000000000000000) (20462251490488397689/819200000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (6414103/1048576) (6426857/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (3135/512) (6377/1048576) (by norm_num) hx6
  have hc6r : (39448689/40000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (988174957/1000000000) := cos_encl2 _ (3135/512) (isub (39448689/40000000) (988174957/1000000000) (imul_nn (2467967407/2500000000) (308501631/312500000) pt90.1 hd6.1 (by norm_num)) (imul_nx (-4848689/5000000000) (4848689/5000000000) pt90.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-1654586379/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-383620379/2500000000) := sin_encl2 _ (3135/512) (iadd (-1654586379/10000000000) (-383620379/2500000000) (imul_py (-398637173/2500000000) (-1594519203/10000000000) pt90.2 hd6.1 (by norm_num)) (imul_px (-60037687/10000000000) (60037687/10000000000) pt90.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (39448689/40000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (988174957/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-1654586379/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-383620379/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (3451631199/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (876809627/2500000000) := imul_nn (3451631199/10000000000) (876809627/2500000000) hp6 hc6 (by norm_num)
  have hi6 : (-587247129/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-107409689/2000000000) := imul_px (-587247129/10000000000) (-107409689/2000000000) hp6 hs6 (by norm_num)
  have hS6 : (2406357643/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (2686881861/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (68734147/5000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (200100143/5000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (5364695/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (170215/524288) := rpow_mid 7 (by norm_num) rp94 rp95 h1 h2
  have hx7r : (55530437923564813523/2048000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (27778353855314576151/1024000000000000000) := imul_nn (55530437923564813523/2048000000000000000) (27778353855314576151/1024000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (259749/131072) (261467/131072) hx7r (by norm_num)
  have hd7 := dtrig _ (509/256) (859/131072) (by norm_num) hx7
  have hc7r : (-822906889/2000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1997316011/5000000000) := cos_encl2 _ (509/256) (isub (-822906889/2000000000) (-1997316011/5000000000) (imul_py (-4054626771/10000000000) (-253408731/625000000) pt93.1 hd7.1 (by norm_num)) (imul_px (-29953837/5000000000) (29953837/5000000000) pt93.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (9114347089/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (9167688607/10000000000) := sin_encl2 _ (509/256) (iadd (9114347089/10000000000) (9167688607/10000000000) (imul_nn (4570459847/5000000000) (4570558001/5000000000) pt93.2 hd7.1 (by norm_num)) (imul_nx (-5314521/2000000000) (5314521/2000000000) pt93.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-822906889/2000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-1997316011/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (9114347089/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (9167688607/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-1335822069/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-127732649/1000000000) := imul_px (-1335822069/10000000000) (-127732649/1000000000) hp7 hc7 (by norm_num)
  have hi7 : (22768831/78125000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (1488187901/5000000000) := imul_nn (22768831/78125000) (1488187901/5000000000) hp7 hs7 (by norm_num)
  have hS7 : (535267787/5000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (1409555371/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (1525939331/5000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (422072011/1250000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (1240239/4194304) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (5042213/16777216) := rpow_mid 8 (by norm_num) rp97 rp98 h1 h2
  have hx8r : (59341023274890797837/2048000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (118738191471511192427/4096000000000000000) := imul_nn (59341023274890797837/2048000000000000000) (118738191471511192427/4096000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (2014399/524288) (2021697/524288) hx8r (by norm_num)
  have hd8 := dtrig _ (7883/2048) (3649/524288) (by norm_num) hx8
  have hc8r : (-764494253/1000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-472142843/625000000) := cos_encl2 _ (7883/2048) (isub (-764494253/1000000000) (-472142843/625000000) (imul_py (-7599706043/10000000000) (-303980879/400000000) pt96.1 hd8.1 (by norm_num)) (imul_nx (-45236487/10000000000) (45236487/10000000000) pt96.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-6552467763/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-161163093/250000000) := sin_encl2 _ (7883/2048) (iadd (-6552467763/10000000000) (-161163093/250000000) (imul_py (-6499574453/10000000000) (-649941703/1000000000) pt96.2 hd8.1 (by norm_num)) (imul_nx (-5289331/1000000000) (5289331/1000000000) pt96.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-764494253/1000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-472142843/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-6552467763/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-161163093/250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-229760579/1000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-2233772153/10000000000) := imul_px (-229760579/1000000000) (-2233772153/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (-492318543/2500000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-1906211407/10000000000) := imul_px (-492318543/2500000000) (-1906211407/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (-153383777/1250000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-412108391/5000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (108260449/1000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (1470364681/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (2315065/8388608) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (4710301/16777216) := rpow_mid 9 (by norm_num) rp100 rp101 h1 h2
  have hx9r : (15675549440854249877/512000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (125463720590526375211/4096000000000000000) := imul_nn (15675549440854249877/512000000000000000) (125463720590526375211/4096000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (5749751/1048576) (5765129/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (11245/2048) (7689/1048576) (by norm_num) hx9
  have hc9r : (696853381/1000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (7073154051/10000000000) := cos_encl2 _ (11245/2048) (isub (696853381/1000000000) (7073154051/10000000000) (imul_nn (7020749551/10000000000) (702093831/1000000000) pt99.1 hd9.1 (by norm_num)) (imul_nx (-52215741/10000000000) (52215741/10000000000) pt99.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-717232757/1000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-282766793/400000000) := sin_encl2 _ (11245/2048) (iadd (-717232757/1000000000) (-282766793/400000000) (imul_py (-356042221/500000000) (-284826119/400000000) pt99.2 hd9.1 (by norm_num)) (imul_px (-1029663/200000000) (1029663/200000000) pt99.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (696853381/1000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (7073154051/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-717232757/1000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-282766793/400000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (240394603/1250000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (1985829151/10000000000) := imul_nn (240394603/1250000000) (1985829151/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (-1006836347/5000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-78037203/400000000) := imul_px (-1006836347/5000000000) (-78037203/400000000) hp9 hs9 (by norm_num)
  have hS9 : (43505413/625000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (1161612369/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-232767051/2500000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-240282697/5000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (4352935/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (4431953/16777216) := rpow_mid 10 (by norm_num) rp103 rp104 h1 h2
  have hx10r : (6570887079874438007/204800000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (65739955697551977369/2048000000000000000) := imul_nn (6570887079874438007/204800000000000000) (65739955697551977369/2048000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (700951/1048576) (717289/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (1385/2048) (8169/1048576) (by norm_num) hx10
  have hc10r : (1937533267/2500000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (7847890167/10000000000) := cos_encl2 _ (1385/2048) (isub (1937533267/2500000000) (7847890167/10000000000) (imul_nn (7798893279/10000000000) (1949782489/2500000000) pt102.1 hd10.1 (by norm_num)) (imul_px (-48760211/10000000000) (48760211/10000000000) pt102.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (6197929879/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (6319639081/10000000000) := sin_encl2 _ (1385/2048) (iadd (6197929879/10000000000) (6319639081/10000000000) (imul_nn (782336189/1250000000) (782359931/1250000000) pt102.2 hd10.1 (by norm_num)) (imul_px (-60759633/10000000000) (60759633/10000000000) pt102.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (1937533267/2500000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (7847890167/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (6197929879/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (6319639081/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (1005405947/5000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (2073137783/10000000000) := imul_nn (1005405947/5000000000) (2073137783/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (1608084791/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (1669427359/10000000000) := imul_nn (1608084791/10000000000) (1669427359/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (1353449251/5000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (404343769/1250000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (677016587/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (237772393/2000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (4116505/16777216) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4194353/16777216) := rpow_mid 11 (by norm_num) rp106 rp107 h1 h2
  have hx11r : (34214368699910187029/1024000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (136922217972110716563/4096000000000000000) := imul_nn (34214368699910187029/1024000000000000000) (136922217972110716563/4096000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (2093411/1048576) (2110109/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (4105/2048) (8349/1048576) (by norm_num) hx11
  have hc11r : (-4273641429/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-206450011/500000000) := cos_encl2 _ (4105/2048) (isub (-4273641429/10000000000) (-206450011/500000000) (imul_py (-2100693707/5000000000) (-840250847/2000000000) pt105.1 hd11.1 (by norm_num)) (imul_px (-14450803/2000000000) (14450803/2000000000) pt105.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (9040858771/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1138506403/1250000000) := sin_encl2 _ (4105/2048) (iadd (9040858771/10000000000) (1138506403/1250000000) (imul_nn (9074311171/10000000000) (1134324853/1250000000) pt105.2 hd11.1 (by norm_num)) (imul_nx (-83631/25000000) (83631/25000000) pt105.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-4273641429/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-206450011/500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (9040858771/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (1138506403/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-1068422839/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-101310313/1000000000) := imul_px (-1068422839/10000000000) (-101310313/1000000000) hp11 hc11 (by norm_num)
  have hi11 : (2218290587/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (142314963/625000000) := imul_nn (2218290587/10000000000) (142314963/625000000) hp11 hs11 (by norm_num)
  have hS11 : (1638475663/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (1110823511/5000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (1447653587/5000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (3465901373/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (977973/4194304) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (1994291/8388608) := rpow_mid 12 (by norm_num) rp109 rp110 h1 h2
  have hx12r : (70911781064973416831/2048000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (141890654609595579193/4096000000000000000) := imul_nn (70911781064973416831/2048000000000000000) (141890654609595579193/4096000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (3364841/1048576) (3382295/1048576) hx12r (by norm_num)
  have hd12 := dtrig _ (6589/2048) (8727/1048576) (by norm_num) hx12
  have hc12r : (-9977660559/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9964727893/10000000000) := cos_encl2 _ (6589/2048) (isub (-9977660559/10000000000) (-9964727893/10000000000) (imul_py (-99713669/100000000) (-623188847/625000000) pt108.1 hd12.1 (by norm_num)) (imul_nx (-6293659/10000000000) (6293659/10000000000) pt108.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-167838261/2000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-673187407/10000000000) := sin_encl2 _ (6589/2048) (iadd (-167838261/2000000000) (-673187407/10000000000) (imul_py (-189050613/2500000000) (-37808813/500000000) pt108.2 hd12.1 (by norm_num)) (imul_nx (-82988853/10000000000) (82988853/10000000000) pt108.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-9977660559/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-9964727893/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-167838261/2000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-673187407/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-2372069199/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-2323445041/10000000000) := imul_px (-2372069199/10000000000) (-2323445041/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (-99753837/5000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-156965043/10000000000) := imul_px (-99753837/5000000000) (-156965043/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (-11462399/156250000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-101798019/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (5391599/20000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (330893633/1000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (933165/4194304) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (3808217/16777216) := rpow_mid 13 (by norm_num) rp112 rp113 h1 h2
  have hx13r : (73195959813853113663/2048000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (14646117326046221543/409600000000000000) := imul_nn (73195959813853113663/2048000000000000000) (14646117326046221543/409600000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (4533871/1048576) (4552081/1048576) hx13r (by norm_num)
  have hd13 := dtrig _ (8873/2048) (9105/1048576) (by norm_num) hx13
  have hc13r : (-1894317169/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3627210439/10000000000) := cos_encl2 _ (8873/2048) (isub (-1894317169/5000000000) (-3627210439/10000000000) (imul_py (-3707992283/10000000000) (-1853926247/5000000000) pt111.1 hd13.1 (by norm_num)) (imul_nx (-16128411/2000000000) (16128411/2000000000) pt111.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-9319327773/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1156822893/1250000000) := sin_encl2 _ (8873/2048) (iadd (-9319327773/10000000000) (-1156822893/1250000000) (imul_py (-9287130517/10000000000) (-23216951/25000000) pt111.2 hd13.1 (by norm_num)) (imul_nx (-4024657/1250000000) (4024657/1250000000) pt111.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-1894317169/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-3627210439/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-9319327773/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-1156822893/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-42998617/500000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-806995827/10000000000) := imul_px (-42998617/500000000) (-806995827/10000000000) hp13 hc13 (by norm_num)
  have hi13 : (-1057685091/5000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-128687219/625000000) := imul_px (-1057685091/5000000000) (-128687219/625000000) hp13 hs13 (by norm_num)
  have hS13 : (-398391469/2500000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-454396923/5000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (290214659/5000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (624970413/5000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (1787023/8388608) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (3648505/16777216) := rpow_mid 14 (by norm_num) rp115 rp116 h1 h2
  have hx14r : (941384737690048123/25600000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (18836601572301486919/512000000000000000) := imul_nn (941384737690048123/25600000000000000) (18836601572301486919/512000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (702141/131072) (704451/131072) hx14r (by norm_num)
  have hd14 := dtrig _ (10989/2048) (1155/131072) (by norm_num) hx14
  have hc14r : (46938757/78125000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (768542697/1250000000) := cos_encl2 _ (10989/2048) (isub (46938757/78125000) (768542697/1250000000) (imul_nn (3039066619/5000000000) (3039184617/5000000000) pt114.1 hd14.1 (by norm_num)) (imul_nx (-34986171/5000000000) (34986171/5000000000) pt114.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-1998545281/2500000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3943374123/5000000000) := sin_encl2 _ (10989/2048) (iadd (-1998545281/2500000000) (-3943374123/5000000000) (imul_py (-3970309417/5000000000) (-992538817/1250000000) pt114.2 hd14.1 (by norm_num)) (imul_px (-5356229/1000000000) (5356229/1000000000) pt114.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (46938757/78125000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (768542697/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-1998545281/2500000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-3943374123/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (1279916967/10000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (133706659/1000000000) := imul_nn (1279916967/10000000000) (133706659/1000000000) hp14 hc14 (by norm_num)
  have hi14 : (-869238669/5000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-336022389/2000000000) := imul_px (-869238669/5000000000) (-336022389/2000000000) hp14 hs14 (by norm_num)
  have hS14 : (-313648909/10000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (53534093/1250000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-57902401/500000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (-430171119/10000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (3432445/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (3505843/16777216) := rpow_mid 15 (by norm_num) rp118 rp119 h1 h2
  have hx15r : (77279628588826970527/2048000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (604032713020266959/16000000000000000) := imul_nn (77279628588826970527/2048000000000000000) (604032713020266959/16000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 6 (36647/1048576) (55513/1048576) hx15r (by norm_num)
  have hd15 := dtrig _ (45/1024) (9433/1048576) (by norm_num) hx15
  have hc15r : (9985989297/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1998859531/2000000000) := cos_encl2 _ (45/1024) (isub (9985989297/10000000000) (1998859531/2000000000) (imul_nn (199798827/200000000) (4995172801/5000000000) pt117.1 hd15.1 (by norm_num)) (imul_px (-3952053/10000000000) (3952053/10000000000) pt117.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (349420669/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (529184943/10000000000) := sin_encl2 _ (45/1024) (iadd (349420669/10000000000) (529184943/10000000000) (imul_nn (439293917/10000000000) (87862339/2000000000) pt117.2 hd15.1 (by norm_num)) (imul_px (-2808539/312500000) (2808539/312500000) pt117.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (9985989297/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (1998859531/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (349420669/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (529184943/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (510757551/2500000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (2088453679/10000000000) := imul_nn (510757551/2500000000) (2088453679/10000000000) hp15 hc15 (by norm_num)
  have hi15 : (71487857/10000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (55290441/5000000000) := imul_nn (71487857/10000000000) (55290441/5000000000) hp15 hs15 (by norm_num)
  have hS15 : (345876259/2000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (2516726423/10000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-1086560163/10000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-319590237/10000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (3305069/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (1688723/8388608) := rpow_mid 16 (by norm_num) rp121 rp122 h1 h2
  have hx16r : (39560682183264917077/1024000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (39579397157166210069/1024000000000000000) := imul_nn (39560682183264917077/1024000000000000000) (39579397157166210069/1024000000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (61215/65536) (62433/65536) hx16r (by norm_num)
  have hd16 := dtrig _ (483/512) (609/65536) (by norm_num) hx16
  have hc16r : (5795237783/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (2972972487/5000000000) := cos_encl2 _ (483/512) (isub (5795237783/10000000000) (2972972487/5000000000) (imul_nn (9172601/15625000) (5870718117/10000000000) pt120.1 hd16.1 (by norm_num)) (imul_px (-75226857/10000000000) (75226857/10000000000) pt120.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (2010111203/2500000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (4074951421/5000000000) := sin_encl2 _ (483/512) (iadd (2010111203/2500000000) (4074951421/5000000000) (imul_nn (8094999063/10000000000) (8095348591/10000000000) pt120.2 hd16.1 (by norm_num)) (imul_px (-54554251/10000000000) (54554251/10000000000) pt120.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (5795237783/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (2972972487/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (2010111203/2500000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (4074951421/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (142705893/1250000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (598493459/5000000000) := imul_nn (142705893/1250000000) (598493459/5000000000) hp16 hc16 (by norm_num)
  have hi16 : (316789447/2000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (820334457/5000000000) := imul_nn (316789447/2000000000) (820334457/5000000000) hp16 hs16 (by norm_num)
  have hS16 : (2871028439/10000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (3713713341/10000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (7771673/156250000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (1321078677/10000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (1594863/8388608) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (3261121/16777216) := rpow_mid 17 (by norm_num) rp124 rp125 h1 h2
  have hx17r : (20212852299826352803/512000000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (161779315159005095211/4096000000000000000) := imul_nn (20212852299826352803/512000000000000000) (161779315159005095211/4096000000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (1865533/1048576) (1885379/1048576) hx17r (by norm_num)
  have hd17 := dtrig _ (3663/2048) (9923/1048576) (by norm_num) hx17
  have hc17r : (-70406351/312500000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2068110753/10000000000) := cos_encl2 _ (3663/2048) (isub (-70406351/312500000) (-2068110753/10000000000) (imul_py (-1080302683/5000000000) (-2160508619/10000000000) pt123.1 hd17.1 (by norm_num)) (imul_px (-46198933/5000000000) (46198933/5000000000) pt123.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (9742916019/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (9784246173/10000000000) := sin_encl2 _ (3663/2048) (iadd (9742916019/10000000000) (9784246173/10000000000) (imul_nn (4881681249/5000000000) (4881899847/5000000000) pt123.2 hd17.1 (by norm_num)) (imul_nx (-20446479/10000000000) (20446479/10000000000) pt123.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (-70406351/312500000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-2068110753/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (9742916019/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (9784246173/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (-43793417/1000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-78638871/2000000000) := imul_px (-43793417/1000000000) (-78638871/2000000000) hp17 hc17 (by norm_num)
  have hi17 : (926173703/5000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (9509209/50000000) := imul_nn (926173703/5000000000) (9509209/50000000) hp17 hs17 (by norm_num)
  have hS17 : (2433094269/10000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (1660259493/5000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (1174867239/5000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (3222920477/10000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (3084667/16777216) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (197195/1048576) := rpow_mid 18 (by norm_num) rp127 rp128 h1 h2
  have hx18r : (10310317356882000911/256000000000000000) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (8252155887384001153/204800000000000000) := imul_nn (10310317356882000911/256000000000000000) (8252155887384001153/204800000000000000) hT hL18 (by norm_num)
  have hx18 := ared 6 (2700393/1048576) (2720663/1048576) hx18r (by norm_num)
  have hd18 := dtrig _ (2647/1024) (10135/1048576) (by norm_num) hx18
  have hc18r : (-1708292099/2000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4219466329/5000000000) := cos_encl2 _ (2647/1024) (isub (-1708292099/2000000000) (-4219466329/5000000000) (imul_py (-4245197437/5000000000) (-8489998279/10000000000) pt126.1 hd18.1 (by norm_num)) (imul_px (-51065621/10000000000) (51065621/10000000000) pt126.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18r : (1040196667/2000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1341339441/2500000000) := sin_encl2 _ (2647/1024) (iadd (1040196667/2000000000) (1341339441/2500000000) (imul_nn (1056609431/2000000000) (660411743/1250000000) pt126.2 hd18.1 (by norm_num)) (imul_nx (-4103191/500000000) (4103191/500000000) pt126.1 hd18.2 (by norm_num)) (by norm_num))
  have hc18 : (-1708292099/2000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-4219466329/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc18r; exact hc18r
  have hs18 : (1040196667/2000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (1341339441/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs18r; exact hs18r
  have hr18 : (-1606305411/10000000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-310317243/2000000000) := imul_px (-1606305411/10000000000) (-310317243/2000000000) hp18 hc18 (by norm_num)
  have hi18 : (14941489/156250000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (201801629/2000000000) := imul_nn (14941489/156250000) (201801629/2000000000) hp18 hs18 (by norm_num)
  have hS18 : (413394429/5000000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (1768932771/10000000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (1652994887/5000000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (2115964311/5000000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (747119/4194304) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (382253/2097152) := rpow_mid 19 (by norm_num) rp130 rp131 h1 h2
  have hx19r : (84025455148445844963/2048000000000000000) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (21016301268679256617/512000000000000000) := imul_nn (84025455148445844963/2048000000000000000) (21016301268679256617/512000000000000000) hT hL19 (by norm_num)
  have hx19 := ared 6 (872661/262144) (877867/262144) hx19r (by norm_num)
  have hd19 := dtrig _ (3419/1024) (2603/262144) (by norm_num) hx19
  have hc19r : (-9825505913/10000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9786098731/10000000000) := cos_encl2 _ (3419/1024) (isub (-9825505913/10000000000) (-9786098731/10000000000) (imul_py (-9806044037/10000000000) (-9805560607/10000000000) pt129.1 hd19.1 (by norm_num)) (imul_nx (-4865469/2500000000) (4865469/2500000000) pt129.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19r : (-411469047/2000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1862507301/10000000000) := sin_encl2 _ (3419/1024) (iadd (-411469047/2000000000) (-1862507301/10000000000) (imul_py (-1959974581/10000000000) (-391975591/2000000000) pt129.2 hd19.1 (by norm_num)) (imul_nx (-48685327/5000000000) (48685327/5000000000) pt129.1 hd19.2 (by norm_num)) (by norm_num))
  have hc19 : (-9825505913/10000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-9786098731/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc19r; exact hc19r
  have hs19 : (-411469047/2000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-1862507301/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs19r; exact hs19r
  have hr19 : (-1790918881/10000000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-1743168901/10000000000) := imul_px (-1790918881/10000000000) (-1743168901/10000000000) hp19 hc19 (by norm_num)
  have hi19 : (-14999893/400000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-331762931/10000000000) := imul_px (-14999893/400000000) (-331762931/10000000000) hp19 hs19 (by norm_num)
  have hS19 : (-964130023/10000000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (2576387/1000000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (2930992449/10000000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (3900165691/10000000000) := SI_step 18 hI18 hi19 (by norm_num)
  have hL20 := logb20
  have hp20 : (2899995/16777216) ≤ (((20:ℕ)):ℝ)^(-σ) ∧ (((20:ℕ)):ℝ)^(-σ) ≤ (2968673/16777216) := rpow_mid 20 (by norm_num) rp133 rp134 h1 h2
  have hx20r : (85489211890383359313/2048000000000000000) ≤ t * Real.log (((20:ℕ)):ℝ) ∧ t * Real.log (((20:ℕ)):ℝ) ≤ (171059308552257602587/4096000000000000000) := imul_nn (85489211890383359313/2048000000000000000) (171059308552257602587/4096000000000000000) hT hL20 (by norm_num)
  have hx20 := ared 6 (530011/131072) (532645/131072) hx20r (by norm_num)
  have hd20 := dtrig _ (4151/1024) (1317/131072) (by norm_num) hx20
  have hc20r : (-6200178907/10000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-604095173/1000000000) := cos_encl2 _ (4151/1024) (isub (-6200178907/10000000000) (-604095173/1000000000) (imul_py (-6120719807/10000000000) (-612041083/1000000000) pt132.1 hd20.1 (by norm_num)) (imul_nx (-794591/100000000) (794591/100000000) pt132.2 hd20.2 (by norm_num)) (by norm_num))
  have hs20r : (-796952101/1000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7846120893/10000000000) := sin_encl2 _ (4151/1024) (iadd (-796952101/1000000000) (-7846120893/10000000000) (imul_py (-988502569/1250000000) (-7907621351/10000000000) pt132.2 hd20.1 (by norm_num)) (imul_nx (-30750229/5000000000) (30750229/5000000000) pt132.1 hd20.2 (by norm_num)) (by norm_num))
  have hc20 : (-6200178907/10000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ≤ (-604095173/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc20r; exact hc20r
  have hs20 : (-796952101/1000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ≤ (-7846120893/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs20r; exact hs20r
  have hr20 : (-219420239/2000000000) ≤ rr 20 σ t ∧ rr 20 σ t ≤ (-1044197667/10000000000) := imul_px (-219420239/2000000000) (-1044197667/10000000000) hp20 hc20 (by norm_num)
  have hi20 : (-1410180441/10000000000) ≤ ii 20 σ t ∧ ii 20 σ t ≤ (-678113441/5000000000) := imul_px (-1410180441/10000000000) (-678113441/5000000000) hp20 hs20 (by norm_num)
  have hS20 : (-1030615609/5000000000) ≤ SR 20 σ t ∧ SR 20 σ t ≤ (-1018433797/10000000000) := SR_step 19 hS19 hr20 (by norm_num)
  have hI20 : (190101501/1250000000) ≤ SI 20 σ t ∧ SI 20 σ t ≤ (2543938809/10000000000) := SI_step 19 hI19 hi20 (by norm_num)
  have hL21 := logb21
  have hp21 : (352283/2097152) ≤ (((21:ℕ)):ℝ)^(-σ) ∧ (((21:ℕ)):ℝ)^(-σ) ≤ (1443053/8388608) := rpow_mid 21 (by norm_num) rp136 rp137 h1 h2
  have hx21r : (86881536805286440297/2048000000000000000) ≤ t * Real.log (((21:ℕ)):ℝ) ∧ t * Real.log (((21:ℕ)):ℝ) ≤ (1086532973228102477/25600000000000000) := imul_nn (86881536805286440297/2048000000000000000) (1086532973228102477/25600000000000000) hT hL21 (by norm_num)
  have hx21 := ared 6 (4952641/1048576) (4974015/1048576) hx21r (by norm_num)
  have hd21 := dtrig _ (4847/1024) (10687/1048576) (by norm_num) hx21
  have hc21r : (108171521/10000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (155987899/5000000000) := cos_encl2 _ (4847/1024) (isub (108171521/10000000000) (155987899/5000000000) (imul_nn (210068203/10000000000) (52519779/2500000000) pt135.1 hd21.1 (by norm_num)) (imul_nx (-50948341/5000000000) (50948341/5000000000) pt135.2 hd21.2 (by norm_num)) (by norm_num))
  have hs21r : (-1999986841/2000000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4997566361/5000000000) := sin_encl2 _ (4847/1024) (iadd (-1999986841/2000000000) (-4997566361/5000000000) (imul_py (-1999558619/2000000000) (-1249659229/1250000000) pt135.2 hd21.1 (by norm_num)) (imul_px (-214111/1000000000) (214111/1000000000) pt135.1 hd21.2 (by norm_num)) (by norm_num))
  have hc21 : (108171521/10000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ≤ (155987899/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc21r; exact hc21r
  have hs21 : (-1999986841/2000000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ≤ (-4997566361/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs21r; exact hs21r
  have hr21 : (18170827/10000000000) ≤ rr 21 σ t ∧ rr 21 σ t ≤ (26833869/5000000000) := imul_nn (18170827/10000000000) (26833869/5000000000) hp21 hc21 (by norm_num)
  have hi21 : (-1720241911/10000000000) ≤ ii 21 σ t ∧ ii 21 σ t ≤ (-209874829/1250000000) := imul_px (-1720241911/10000000000) (-209874829/1250000000) hp21 hs21 (by norm_num)
  have hS21 : (-2043060391/10000000000) ≤ SR 21 σ t ∧ SR 21 σ t ≤ (-964766059/10000000000) := SR_step 20 hS20 hr21 (by norm_num)
  have hI21 : (-199429903/10000000000) ≤ SI 21 σ t ∧ SI 21 σ t ≤ (864940177/10000000000) := SI_step 20 hI20 hi21 (by norm_num)
  have hL22 := logb22
  have hp22 : (1371241/8388608) ≤ (((22:ℕ)):ℝ)^(-σ) ∧ (((22:ℕ)):ℝ)^(-σ) ≤ (175595/1048576) := rpow_mid 22 (by norm_num) rp139 rp140 h1 h2
  have hx22r : (88209078491459353301/2048000000000000000) ≤ t * Real.log (((22:ℕ)):ℝ) ∧ t * Real.log (((22:ℕ)):ℝ) ≤ (176501615129264421513/4096000000000000000) := imul_nn (88209078491459353301/2048000000000000000) (176501615129264421513/4096000000000000000) hT hL22 (by norm_num)
  have hx22 := ared 6 (2816245/524288) (2827019/524288) hx22r (by norm_num)
  have hd22 := dtrig _ (5511/1024) (5387/524288) (by norm_num) hx22
  have hc22r : (3062312207/5000000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (3143048059/5000000000) := cos_encl2 _ (5511/1024) (isub (3062312207/5000000000) (3143048059/5000000000) (imul_nn (6205196481/10000000000) (6205524051/10000000000) pt138.1 hd22.1 (by norm_num)) (imul_nx (-80572067/10000000000) (80572067/10000000000) pt138.2 hd22.2 (by norm_num)) (by norm_num))
  have hs22r : (-3952705419/5000000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-243046087/312500000) := sin_encl2 _ (5511/1024) (iadd (-3952705419/5000000000) (-243046087/312500000) (imul_py (-7841649779/10000000000) (-7841235843/10000000000) pt138.2 hd22.1 (by norm_num)) (imul_px (-63761059/10000000000) (63761059/10000000000) pt138.1 hd22.2 (by norm_num)) (by norm_num))
  have hc22 : (3062312207/5000000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ≤ (3143048059/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc22r; exact hc22r
  have hs22 : (-3952705419/5000000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ≤ (-243046087/312500000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs22r; exact hs22r
  have hr22 : (195539/1953125) ≤ rr 22 σ t ∧ rr 22 σ t ≤ (65792027/625000000) := imul_nn (195539/1953125) (65792027/625000000) hp22 hc22 (by norm_num)
  have hi22 : (-132384359/1000000000) ≤ ii 22 σ t ∧ ii 22 σ t ≤ (-1271342313/10000000000) := imul_px (-132384359/1000000000) (-1271342313/10000000000) hp22 hs22 (by norm_num)
  have hS22 : (-1041900711/10000000000) ≤ SR 22 σ t ∧ SR 22 σ t ≤ (87906373/10000000000) := SR_step 21 hS21 hr22 (by norm_num)
  have hI22 : (-1523273493/10000000000) ≤ SI 22 σ t ∧ SI 22 σ t ≤ (-50800267/1250000000) := SI_step 21 hI21 hi22 (by norm_num)
  have hL23 := logb23
  have hp23 : (2671973/16777216) ≤ (((23:ℕ)):ℝ)^(-σ) ∧ (((23:ℕ)):ℝ)^(-σ) ≤ (2738239/16777216) := rpow_mid 23 (by norm_num) rp142 rp143 h1 h2
  have hx23r : (44738799219971607311/1024000000000000000) ≤ t * Real.log (((23:ℕ)):ℝ) ∧ t * Real.log (((23:ℕ)):ℝ) ≤ (179039855223821613747/4096000000000000000) := imul_nn (44738799219971607311/1024000000000000000) (179039855223821613747/4096000000000000000) hT hL23 (by norm_num)
  have hx23 := ared 6 (3141071/524288) (3151921/524288) hx23r (by norm_num)
  have hd23 := dtrig _ (12291/2048) (5425/524288) (by norm_num) hx23
  have hc23r : (9576504747/10000000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (9634552143/10000000000) := cos_encl2 _ (12291/2048) (isub (9576504747/10000000000) (9634552143/10000000000) (imul_nn (4802635663/5000000000) (2401446391/2500000000) pt141.1 hd23.1 (by norm_num)) (imul_nx (-28766579/10000000000) (28766579/10000000000) pt141.2 hd23.2 (by norm_num)) (by norm_num))
  have hs23r : (-1439740789/5000000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2680543581/10000000000) := sin_encl2 _ (12291/2048) (iadd (-1439740789/5000000000) (-2680543581/10000000000) (imul_py (-556017399/2000000000) (-694984541/2500000000) pt141.2 hd23.1 (by norm_num)) (imul_px (-99394583/10000000000) (99394583/10000000000) pt141.1 hd23.2 (by norm_num)) (by norm_num))
  have hc23 : (9576504747/10000000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ≤ (9634552143/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc23r; exact hc23r
  have hs23 : (-1439740789/5000000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ≤ (-2680543581/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs23r; exact hs23r
  have hr23 : (1525173313/10000000000) ≤ rr 23 σ t ∧ rr 23 σ t ≤ (1572472241/10000000000) := imul_nn (1525173313/10000000000) (1572472241/10000000000) hp23 hc23 (by norm_num)
  have hi23 : (-93993053/2000000000) ≤ ii 23 σ t ∧ ii 23 σ t ≤ (-85381747/2000000000) := imul_px (-93993053/2000000000) (-85381747/2000000000) hp23 hs23 (by norm_num)
  have hS23 : (241636301/5000000000) ≤ SR 23 σ t ∧ SR 23 σ t ≤ (830189307/5000000000) := SR_step 22 hS22 hr23 (by norm_num)
  have hI23 : (-996619379/5000000000) ≤ SI 23 σ t ∧ SI 23 σ t ≤ (-833310871/10000000000) := SI_step 22 hI22 hi23 (by norm_num)
  have hL24 := logb24
  have hp24 : (2606165/16777216) ≤ (((24:ℕ)):ℝ)^(-σ) ∧ (((24:ℕ)):ℝ)^(-σ) ≤ (333961/2097152) := rpow_mid 24 (by norm_num) rp145 rp146 h1 h2
  have hx24r : (90692122156612367537/2048000000000000000) ≤ t * Real.log (((24:ℕ)):ℝ) ∧ t * Real.log (((24:ℕ)):ℝ) ≤ (181470051766749284143/4096000000000000000) := imul_nn (90692122156612367537/2048000000000000000) (181470051766749284143/4096000000000000000) hT hL24 (by norm_num)
  have hx24 := ared 7 (78895/262144) (84433/262144) hx24r (by norm_num)
  have hd24 := dtrig _ (319/1024) (2769/262144) (by norm_num) hx24
  have hc24r : (1185721251/1250000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (1193881689/1250000000) := cos_encl2 _ (319/1024) (isub (1185721251/1250000000) (1193881689/1250000000) (imul_nn (1189768281/1250000000) (1189834659/1250000000) pt144.1 hd24.1 (by norm_num)) (imul_px (-404703/125000000) (404703/125000000) pt144.2 hd24.2 (by norm_num)) (by norm_num))
  have hs24r : (118575009/400000000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (395704479/1250000000) := sin_encl2 _ (319/1024) (iadd (118575009/400000000) (395704479/1250000000) (imul_nn (3064920031/10000000000) (1532545513/5000000000) pt144.2 hd24.1 (by norm_num)) (imul_px (-50272403/5000000000) (50272403/5000000000) pt144.1 hd24.2 (by norm_num)) (by norm_num))
  have hc24 : (1185721251/1250000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ≤ (1193881689/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc24r; exact hc24r
  have hs24 : (118575009/400000000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ≤ (395704479/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs24r; exact hs24r
  have hr24 : (73675757/500000000) ≤ rr 24 σ t ∧ rr 24 σ t ≤ (1520957653/10000000000) := imul_nn (73675757/500000000) (1520957653/10000000000) hp24 hc24 (by norm_num)
  have hi24 : (460484681/10000000000) ≤ ii 24 σ t ∧ ii 24 σ t ≤ (504111723/10000000000) := imul_nn (460484681/10000000000) (504111723/10000000000) hp24 hs24 (by norm_num)
  have hS24 : (978393871/5000000000) ≤ SR 24 σ t ∧ SR 24 σ t ≤ (3181336267/10000000000) := SR_step 23 hS23 hr24 (by norm_num)
  have hI24 : (-1532754077/10000000000) ≤ SI 24 σ t ∧ SI 24 σ t ≤ (-82299787/2500000000) := SI_step 23 hI23 hi24 (by norm_num)
  have hL25 := logb25
  have hp25 : (318071/2097152) ≤ (((25:ℕ)):ℝ)^(-σ) ∧ (((25:ℕ)):ℝ)^(-σ) ≤ (2609373/16777216) := rpow_mid 25 (by norm_num) rp148 rp149 h1 h2
  have hx25r : (11482132426779610559/256000000000000000) ≤ t * Real.log (((25:ℕ)):ℝ) ∧ t * Real.log (((25:ℕ)):ℝ) ≤ (183801028475850421999/4096000000000000000) := imul_nn (11482132426779610559/256000000000000000) (183801028475850421999/4096000000000000000) hT hL25 (by norm_num)
  have hx25 := ared 7 (227995/262144) (233573/262144) hx25r (by norm_num)
  have hd25 := dtrig _ (1803/2048) (2789/262144) (by norm_num) hx25
  have hc25r : (1571566217/2500000000) ≤ Real.cos (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (6450676369/10000000000) := cos_encl2 _ (1803/2048) (isub (1571566217/2500000000) (6450676369/10000000000) (imul_nn (6368290397/10000000000) (159216271/250000000) pt147.1 hd25.1 (by norm_num)) (imul_px (-82025529/10000000000) (82025529/10000000000) pt147.2 hd25.2 (by norm_num)) (by norm_num))
  have hs25r : (1910389763/2500000000) ≤ Real.sin (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (3888754989/5000000000) := sin_encl2 _ (1803/2048) (iadd (1910389763/2500000000) (3888754989/5000000000) (imul_nn (7709316343/10000000000) (7709752687/10000000000) pt147.2 hd25.1 (by norm_num)) (imul_px (-67757291/10000000000) (67757291/10000000000) pt147.1 hd25.2 (by norm_num)) (by norm_num))
  have hc25 : (1571566217/2500000000) ≤ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ≤ (6450676369/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc25r; exact hc25r
  have hs25 : (1910389763/2500000000) ≤ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ≤ (3888754989/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs25r; exact hs25r
  have hr25 : (953425671/10000000000) ≤ rr 25 σ t ∧ rr 25 σ t ≤ (1003278539/10000000000) := imul_nn (953425671/10000000000) (1003278539/10000000000) hp25 hc25 (by norm_num)
  have hi25 : (579490263/5000000000) ≤ ii 25 σ t ∧ ii 25 σ t ≤ (604820983/5000000000) := imul_nn (579490263/5000000000) (604820983/5000000000) hp25 hs25 (by norm_num)
  have hS25 : (2910213413/10000000000) ≤ SR 25 σ t ∧ SR 25 σ t ≤ (2092307403/5000000000) := SR_step 24 hS24 hr25 (by norm_num)
  have hI25 : (-373773551/10000000000) ≤ SI 25 σ t ∧ SI 25 σ t ≤ (440221409/5000000000) := SI_step 24 hI24 hi25 (by norm_num)
  have hL26 := logb26
  have hp26 : (1243379/8388608) ≤ (((26:ℕ)):ℝ)^(-σ) ∧ (((26:ℕ)):ℝ)^(-σ) ≤ (2550873/16777216) := rpow_mid 26 (by norm_num) rp151 rp152 h1 h2
  have hx26r : (92976300905492064369/2048000000000000000) ≤ t * Real.log (((26:ℕ)):ℝ) ∧ t * Real.log (((26:ℕ)):ℝ) ≤ (186040570417615977481/4096000000000000000) := imul_nn (92976300905492064369/2048000000000000000) (186040570417615977481/4096000000000000000) hT hL26 (by norm_num)
  have hx26 := ared 7 (1485079/1048576) (1508073/1048576) hx26r (by norm_num)
  have hd26 := dtrig _ (2923/2048) (11497/1048576) (by norm_num) hx26
  have hc26r : (660987543/5000000000) ≤ Real.cos (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (192386679/1250000000) := cos_encl2 _ (2923/2048) (isub (660987543/5000000000) (192386679/1250000000) (imul_nn (1430491263/10000000000) (286115451/2000000000) pt150.1 hd26.1 (by norm_num)) (imul_px (-108516177/10000000000) (108516177/10000000000) pt150.2 hd26.2 (by norm_num)) (by norm_num))
  have hs26r : (9880863141/10000000000) ≤ Real.sin (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (2478207219/2500000000) := sin_encl2 _ (2923/2048) (iadd (9880863141/10000000000) (2478207219/2500000000) (imul_nn (4948274277/5000000000) (9897143463/10000000000) pt150.2 hd26.1 (by norm_num)) (imul_px (-15685413/10000000000) (15685413/10000000000) pt150.1 hd26.2 (by norm_num)) (by norm_num))
  have hc26 : (660987543/5000000000) ≤ Real.cos (t * Real.log (((26:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((26:ℕ)):ℝ)) ≤ (192386679/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc26r; exact hc26r
  have hs26 : (9880863141/10000000000) ≤ Real.sin (t * Real.log (((26:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((26:ℕ)):ℝ)) ≤ (2478207219/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs26r; exact hs26r
  have hr26 : (195946223/10000000000) ≤ rr 26 σ t ∧ rr 26 σ t ≤ (29251217/1250000000) := imul_nn (195946223/10000000000) (29251217/1250000000) hp26 hc26 (by norm_num)
  have hi26 : (1464564529/10000000000) ≤ ii 26 σ t ∧ ii 26 σ t ≤ (301436991/2000000000) := imul_nn (1464564529/10000000000) (301436991/2000000000) hp26 hs26 (by norm_num)
  have hS26 : (776539909/2500000000) ≤ SR 26 σ t ∧ SR 26 σ t ≤ (2209312271/5000000000) := SR_step 25 hS25 hr26 (by norm_num)
  have hI26 : (545395489/5000000000) ≤ SI 26 σ t ∧ SI 26 σ t ≤ (2387627773/10000000000) := SI_step 25 hI25 hi26 (by norm_num)
  have e1 := imul_py (-1864107229/10000000000) (-40192007/312500000) hM hS26 (by norm_num)
  have e2 := imul_nn (7599585483/5000000000) (33285140007/10000000000) hT hI26 (by norm_num)
  have e3 := icmul (2547300899/5000000000) (380265821/625000000) (((26:ℕ)):ℝ) (by positivity) hr26 (by norm_num)
  have hPR : (3685933107/2000000000) ≤ PRe 26 σ t ∧ PRe 26 σ t ≤ (38083248919/10000000000) := iadd (3685933107/2000000000) (38083248919/10000000000) (iadd (13335063737/10000000000) (31998995783/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (4328148317/1000000000) (61598603509/10000000000) hT hS26 (by norm_num)
  have f2 := imul_py (-1007280467/10000000000) (-451655639/10000000000) hM hI26 (by norm_num)
  have f3 := icmul (19039338877/5000000000) (3918680883/1000000000) (((26:ℕ)):ℝ) (by positivity) hi26 (by norm_num)
  have hPI : (4546329979/10000000000) ≤ PIm 26 σ t ∧ PIm 26 σ t ≤ (12263603111/5000000000) := isub (4546329979/10000000000) (12263603111/5000000000) (isub (43733138809/10000000000) (7825735497/1250000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (37/64) ≤ σ ∧ σ ≤ (75/128) := ⟨h1, h2⟩
  have h2s : (5/32) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (11/64) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-49361429/5000000000) (-40566991/5000000000) hM hr26 (by norm_num)
  have u2 := imul_nn (20407362287/10000000000) (21011173857/10000000000) hT hi26 (by norm_num)
  have hY := iadd (20308639429/10000000000) (167440319/80000000) u1 u2 (by norm_num)
  have v1 := imul_nn (341291343/1250000000) (3262253403/10000000000) hT hr26 (by norm_num)
  have v2 := imul_py (-635843653/10000000000) (-485137/8000000) hM hi26 (by norm_num)
  have hYI := isub (1668375997/5000000000) (121815533/312500000) v1 v2 (by norm_num)
  have hm := imul_py (-2471923829/10000000000) (-598449707/2500000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-1945895791651/10000000000) (-485995054841/2500000000) hm hsq (by norm_num)
  have hwi := imul_nn (21772003173/10000000000) (23960533143/10000000000) hT h2s (by norm_num)
  have g1 := imul_py (-45535856049/10000000000) (-38091558157/10000000000) hw hr26 (by norm_num)
  have g2 := imul_nn (3188650357/10000000000) (3611295507/10000000000) hwi hi26 (by norm_num)
  have hZ := iadd (-10586801423/2500000000) (-689605253/200000000) g1 g2 (by norm_num)
  have g3 := imul_nn (213307089/5000000000) (140174951/2500000000) hwi hr26 (by norm_num)
  have g4 := imul_py (-146641243059/5000000000) (-56941689487/2000000000) hw hi26 (by norm_num)
  have hZI := isub (285135061613/10000000000) (146921592961/5000000000) g3 g4 (by norm_num)
  have hPR2 : (7828917373/10000000000) ≤ PRe2 26 σ t ∧ PRe2 26 σ t ≤ (27818415543/10000000000) := PRe2_encl 26 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (3511175879/10000000000) ≤ PIm2 26 σ t ∧ PIm2 26 σ t ≤ (23800635309/10000000000) := PIm2_encl 26 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (7828917373/10000000000)^2 ≤ PRe2 26 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (3511175879/10000000000)^2 ≤ PIm2 26 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 26 σ t (37/64) (75/128) (57101/4096) (2550873/16777216) (7828917373/10000000000) (3511175879/10000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp26.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile3 (σ t : ℝ) (h1 : (37/64) ≤ σ) (h2 : σ ≤ (149/256)) (h3 : (57101/4096) ≤ t) (h4 : t ≤ (7141/512)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (57101/4096) ≤ t ∧ t ≤ (7141/512) := ⟨h3, h4⟩
  have hM : (-27/64) ≤ σ - 1 ∧ σ - 1 ≤ (-107/256) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2801889/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (2809487/4194304) := rpow_mid 2 (by norm_num) rp154 rp155 h1 h2
  have hx2r : (19789698578550129207/2048000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (2474882008192457797/256000000000000000) := imul_nn (19789698578550129207/2048000000000000000) (2474882008192457797/256000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (3543503/1048576) (3548721/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (3463/1024) (2609/1048576) (by norm_num) hx2
  have hc2r : (-4859360707/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9706850857/10000000000) := cos_encl2 _ (3463/1024) (isub (-4859360707/5000000000) (-9706850857/10000000000) (imul_py (-9712801169/10000000000) (-4856385551/5000000000) pt153.1 hd2.1 (by norm_num)) (imul_nx (-1184049/2000000000) (1184049/2000000000) pt153.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-2403556077/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1177607581/5000000000) := sin_encl2 _ (3463/1024) (iadd (-2403556077/10000000000) (-1177607581/5000000000) (imul_py (-2379389303/10000000000) (-148711371/625000000) pt153.2 hd2.1 (by norm_num)) (imul_nx (-12083387/5000000000) (12083387/5000000000) pt153.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-4859360707/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-9706850857/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-2403556077/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-1177607581/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-3254964527/5000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-6484393749/10000000000) := imul_px (-3254964527/5000000000) (-6484393749/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (-804991669/5000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-1573336471/10000000000) := imul_px (-804991669/5000000000) (-1573336471/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (1745035473/5000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (3515606251/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-804991669/5000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-1573336471/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (4425785/8388608) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4444821/8388608) := rpow_mid 3 (by norm_num) rp157 rp158 h1 h2
  have hx3r : (31365930147592265489/2048000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (7845190353385321859/512000000000000000) := imul_nn (31365930147592265489/2048000000000000000) (7845190353385321859/512000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (1441065/524288) (1445079/524288) hx3r (by norm_num)
  have hd3 := dtrig _ (5637/2048) (2007/524288) (by norm_num) hx3
  have hc3r : (-9266837869/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-288678831/312500000) := cos_encl2 _ (5637/2048) (isub (-9266837869/10000000000) (-288678831/312500000) (imul_py (-9252314127/10000000000) (-4626123167/5000000000) pt156.1 hd3.1 (by norm_num)) (imul_px (-7261871/5000000000) (7261871/5000000000) pt156.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (3758586483/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (3829450903/10000000000) := sin_encl2 _ (5637/2048) (iadd (3758586483/10000000000) (3829450903/10000000000) (imul_nn (3794004793/10000000000) (3794032593/10000000000) pt156.2 hd3.1 (by norm_num)) (imul_nx (-3541831/1000000000) (3541831/1000000000) pt156.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-9266837869/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-288678831/312500000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (3758586483/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (3829450903/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-4910163351/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-2436886673/5000000000) := imul_px (-4910163351/10000000000) (-2436886673/5000000000) hp3 hc3 (by norm_num)
  have hi3 : (1983010253/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (507271999/2500000000) := imul_nn (1983010253/10000000000) (507271999/2500000000) hp3 hs3 (by norm_num)
  have hS3 : (-284018481/2000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-271633419/2000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (74605383/2000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (18230061/400000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (1871725/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (3763779/8388608) := rpow_mid 4 (by norm_num) rp160 rp161 h1 h2
  have hx4r : (39579397157126810379/2048000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (494976401638174499/25600000000000000) := imul_nn (39579397157126810379/2048000000000000000) (494976401638174499/25600000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (499457/1048576) (509183/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (985/2048) (4863/1048576) (by norm_num) hx4
  have hc4r : (8843975077/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (2221745293/2500000000) := cos_encl2 _ (985/2048) (isub (8843975077/10000000000) (2221745293/2500000000) (imul_nn (8865430453/10000000000) (2216381449/2500000000) pt159.1 hd4.1 (by norm_num)) (imul_px (-1340961/625000000) (1340961/625000000) pt159.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (2292556447/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4667394269/10000000000) := sin_encl2 _ (985/2048) (iadd (2292556447/5000000000) (4667394269/10000000000) (imul_nn (925245741/2000000000) (2313139229/5000000000) pt159.2 hd4.1 (by norm_num)) (imul_px (-41115811/10000000000) (41115811/10000000000) pt159.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (8843975077/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (2221745293/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (2292556447/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (4667394269/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (1973329693/5000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (398738779/1000000000) := imul_nn (1973329693/5000000000) (398738779/1000000000) hp4 hc4 (by norm_num)
  have hi4 : (1023062519/5000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (1047077211/5000000000) := imul_nn (1023062519/5000000000) (1047077211/5000000000) hp4 hs4 (by norm_num)
  have hS4 : (2526566981/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (525844139/2000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (2419151953/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (2549905947/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (410939/1048576) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (413531/1048576) := rpow_mid 5 (by norm_num) rp163 rp164 h1 h2
  have hx5r : (91900514237846268867/4096000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1149299613269826359/51200000000000000) := imul_nn (91900514237846268867/4096000000000000000) (1149299613269826359/51200000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3761099/1048576) (3772469/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (7357/2048) (5685/1048576) (by norm_num) hx5
  have hc5r : (-4512536389/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8977708359/10000000000) := cos_encl2 _ (7357/2048) (isub (-4512536389/5000000000) (-8977708359/10000000000) (imul_py (-9001456717/10000000000) (-450066221/500000000) pt162.1 hd5.1 (by norm_num)) (imul_nx (-23616061/10000000000) (23616061/10000000000) pt162.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-4404692563/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4307023253/10000000000) := sin_encl2 _ (7357/2048) (iadd (-4404692563/10000000000) (-4307023253/10000000000) (imul_py (-2177944959/5000000000) (-2177912949/5000000000) pt162.2 hd5.1 (by norm_num)) (imul_nx (-9760529/2000000000) (9760529/2000000000) pt162.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-4512536389/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-8977708359/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-4404692563/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-4307023253/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-3559253093/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-3518381591/10000000000) := imul_px (-3559253093/10000000000) (-3518381591/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (-1737095757/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-1687930897/10000000000) := imul_px (-1737095757/10000000000) (-1687930897/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (-32271441/312500000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-13893139/156250000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (170514049/2500000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (17239501/200000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (5913047/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (5954583/16777216) := rpow_mid 6 (by norm_num) rp166 rp167 h1 h2
  have hx6r : (102311257452337836221/4096000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (2558990873952779249/102400000000000000) := imul_nn (102311257452337836221/4096000000000000000) (2558990873952779249/102400000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (6426487/1048576) (6439049/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (3141/512) (6281/1048576) (by norm_num) hx6
  have hc6r : (4940512411/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9898917807/10000000000) := cos_encl2 _ (3141/512) (isub (4940512411/5000000000) (9898917807/10000000000) (imul_nn (9889882599/10000000000) (989006003/1000000000) pt165.1 hd6.1 (by norm_num)) (imul_nx (-8857777/10000000000) (8857777/10000000000) pt165.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-1537995481/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-354871367/2500000000) := sin_encl2 _ (3141/512) (iadd (-1537995481/10000000000) (-354871367/2500000000) (imul_py (-73937687/500000000) (-1478727209/10000000000) pt165.2 hd6.1 (by norm_num)) (imul_px (-59241741/10000000000) (59241741/10000000000) pt165.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (4940512411/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (9898917807/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-1537995481/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-354871367/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (696503689/2000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (109791621/312500000) := imul_nn (696503689/2000000000) (109791621/312500000) hp6 hc6 (by norm_num)
  have hi6 : (-272933297/5000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-500290649/10000000000) := imul_px (-272933297/5000000000) (-500290649/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (2449832333/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (82005343/312500000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (68094801/5000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (361684401/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (5405629/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (170215/524288) := rpow_mid 7 (by norm_num) rp169 rp170 h1 h2
  have hx7r : (111113415421154095279/4096000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (3473936093602588191/128000000000000000) := imul_nn (111113415421154095279/4096000000000000000) (3473936093602588191/128000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (1045721/524288) (1052455/524288) hx7r (by norm_num)
  have hd7 := dtrig _ (2049/1024) (3367/524288) (by norm_num) hx7
  have hc7r : (-2114357791/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2055945447/5000000000) := cos_encl2 _ (2049/1024) (isub (-2114357791/5000000000) (-2055945447/5000000000) (imul_py (-2085173119/5000000000) (-2085130119/5000000000) pt168.1 hd7.1 (by norm_num)) (imul_px (-912021/156250000) (912021/156250000) pt168.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (906193643/1000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (9115688143/10000000000) := sin_encl2 _ (2049/1024) (iadd (906193643/1000000000) (9115688143/10000000000) (imul_nn (9088718573/10000000000) (4544453/5000000) pt168.2 hd7.1 (by norm_num)) (imul_nx (-26782143/10000000000) (26782143/10000000000) pt168.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-2114357791/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-2055945447/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (906193643/1000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (9115688143/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-686446021/5000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-662426849/5000000000) := imul_px (-686446021/5000000000) (-662426849/5000000000) hp7 hc7 (by norm_num)
  have hi7 : (2919761321/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (591898673/2000000000) := imul_nn (2919761321/10000000000) (591898673/2000000000) hp7 hs7 (by norm_num)
  have hS7 : (1076940291/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (649658639/5000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (3055950923/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (1660588883/5000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5001417/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (5042213/16777216) := rpow_mid 8 (by norm_num) rp172 rp173 h1 h2
  have hx8r : (118738191471406926001/4096000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (14849292049142071507/512000000000000000) := imul_nn (118738191471406926001/4096000000000000000) (14849292049142071507/512000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (4043097/1048576) (4057767/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (7911/2048) (7335/1048576) (by norm_num) hx8
  have hc8r : (-188908139/250000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-373188253/500000000) := cos_encl2 _ (7911/2048) (isub (-188908139/250000000) (-373188253/500000000) (imul_py (-234691787/312500000) (-1877488359/2500000000) pt171.1 hd8.1 (by norm_num)) (imul_nx (-5773547/1250000000) (5773547/1250000000) pt171.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-3327700463/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-102346399/156250000) := sin_encl2 _ (7911/2048) (iadd (-3327700463/5000000000) (-102346399/156250000) (imul_py (-3301433003/5000000000) (-825338057/1250000000) pt171.2 hd8.1 (by norm_num)) (imul_nx (-1313373/250000000) (1313373/250000000) pt171.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-188908139/250000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-373188253/500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-3327700463/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-102346399/156250000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-1135486453/5000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-2225005713/10000000000) := imul_px (-1135486453/5000000000) (-2225005713/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (-1000104817/5000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-1952655867/10000000000) := imul_px (-1000104817/5000000000) (-1952655867/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (-238806523/2000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-185137687/2000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (1055741289/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (1368521899/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (4670041/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (4710301/16777216) := rpow_mid 9 (by norm_num) rp175 rp176 h1 h2
  have hx9r : (31365930147605512921/1024000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (15690380706764309651/512000000000000000) := imul_nn (31365930147605512921/1024000000000000000) (15690380706764309651/512000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (2815/512) (5645/1024) hx9r (by norm_num)
  have hd9 := dtrig _ (11275/2048) (15/2048) (by norm_num) hx9
  have hc9r : (7072903689/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (3587943181/5000000000) := cos_encl2 _ (11275/2048) (isub (7072903689/10000000000) (3587943181/5000000000) (imul_nn (3562149739/5000000000) (7124490573/10000000000) pt174.1 hd9.1 (by norm_num)) (imul_nx (-51395789/10000000000) (51395789/10000000000) pt174.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-44183873/62500000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3482434403/5000000000) := sin_encl2 _ (11275/2048) (iadd (-44183873/62500000) (-3482434403/5000000000) (imul_py (-438577397/625000000) (-3508525067/5000000000) pt174.2 hd9.1 (by norm_num)) (imul_px (-3261333/625000000) (3261333/625000000) pt174.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (7072903689/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (3587943181/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-44183873/62500000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-3482434403/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (1968786133/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (402934369/2000000000) := imul_nn (1968786133/10000000000) (402934369/2000000000) hp9 hc9 (by norm_num)
  have hi9 : (-396956141/2000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-48467849/250000000) := imul_px (-396956141/2000000000) (-48467849/250000000) hp9 hs9 (by norm_num)
  have hS9 : (387376759/5000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (108898341/1000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-116129927/1250000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-570192061/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (549033/2097152) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (4431953/16777216) := rpow_mid 10 (by norm_num) rp178 rp179 h1 h2
  have hx10r : (13147991139499957411/409600000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (8221380074538426129/256000000000000000) := imul_nn (13147991139499957411/409600000000000000) (8221380074538426129/256000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (716867/1048576) (733117/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (177/256) (8125/1048576) (by norm_num) hx10
  have hc10r : (956732903/1250000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (3876453979/5000000000) := cos_encl2 _ (177/256) (isub (956732903/1250000000) (3876453979/5000000000) (imul_nn (7703269959/10000000000) (7703501223/10000000000) pt177.1 hd10.1 (by norm_num)) (imul_px (-9881347/2000000000) (9881347/2000000000) pt177.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (3158164187/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (804487819/1250000000) := sin_encl2 _ (177/256) (iadd (3158164187/5000000000) (804487819/1250000000) (imul_nn (3188009877/5000000000) (1594052793/2500000000) pt177.2 hd10.1 (by norm_num)) (imul_px (-2984569/500000000) (2984569/500000000) pt177.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (956732903/1250000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (3876453979/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (3158164187/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (804487819/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (400755261/2000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (2048046809/10000000000) := imul_nn (400755261/2000000000) (2048046809/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (165361057/1000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (1700140097/10000000000) := imul_nn (165361057/1000000000) (1700140097/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (2778529823/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (3137030219/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (362285577/5000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (282487009/2500000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1038811/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4194353/16777216) := rpow_mid 11 (by norm_num) rp181 rp182 h1 h2
  have hx11r : (68461108986003139417/2048000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (17123370143059537083/512000000000000000) := imul_nn (68461108986003139417/2048000000000000000) (17123370143059537083/512000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (2109605/1048576) (2126683/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (4137/2048) (8539/1048576) (by norm_num) hx11
  have hc11r : (-35328113/80000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-170766427/400000000) := cos_encl2 _ (4137/2048) (isub (-35328113/80000000) (-170766427/400000000) (imul_py (-4342659397/10000000000) (-4342515403/10000000000) pt180.1 hd11.1 (by norm_num)) (imul_px (-9169341/1250000000) (9169341/1250000000) pt180.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (8972184297/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (4521605611/5000000000) := sin_encl2 _ (4137/2048) (iadd (8972184297/10000000000) (4521605611/5000000000) (imul_nn (9007548419/10000000000) (90078471/100000000) pt180.2 hd11.1 (by norm_num)) (imul_nx (-17682061/5000000000) (17682061/5000000000) pt180.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-35328113/80000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-170766427/400000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (8972184297/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (4521605611/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-1104016429/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-105735089/1000000000) := imul_px (-1104016429/10000000000) (-105735089/1000000000) hp11 hc11 (by norm_num)
  have hi11 : (277769677/1250000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (1130414609/5000000000) := imul_nn (277769677/1250000000) (1130414609/5000000000) hp11 hs11 (by norm_num)
  have hS11 : (837256697/5000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (2079679329/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (294672857/1000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (1695388627/5000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (123439/524288) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (1994291/8388608) := rpow_mid 12 (by norm_num) rp184 rp185 h1 h2
  have hx12r : (141890654609491084363/4096000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (17744718386142484913/512000000000000000) := imul_nn (141890654609491084363/4096000000000000000) (17744718386142484913/512000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (845431/262144) (849801/262144) hx12r (by norm_num)
  have hd12 := dtrig _ (3311/1024) (2185/262144) (by norm_num) hx12
  have hc12r : (-9965529453/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-388668/390625) := cos_encl2 _ (3311/1024) (isub (-9965529453/10000000000) (-388668/390625) (imul_py (-9957888081/10000000000) (-2489385543/2500000000) pt183.1 hd12.1 (by norm_num)) (imul_nx (-1910343/2500000000) (1910343/2500000000) pt183.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-9997689/100000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-833736797/10000000000) := sin_encl2 _ (3311/1024) (iadd (-9997689/100000000) (-833736797/10000000000) (imul_py (-229192193/2500000000) (-36669477/400000000) pt183.2 hd12.1 (by norm_num)) (imul_nx (-1296877/156250000) (1296877/156250000) pt183.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-9965529453/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-388668/390625) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-9997689/100000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-833736797/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-1184592587/5000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-1171308331/5000000000) := imul_px (-1184592587/5000000000) (-1171308331/5000000000) hp12 hc12 (by norm_num)
  have hi12 : (-237683073/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-98147999/5000000000) := imul_px (-237683073/10000000000) (-98147999/5000000000) hp12 hs12 (by norm_num)
  have hS12 : (-34733589/500000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-262937333/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (2709045497/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (399310157/1250000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (3770247/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (3808217/16777216) := rpow_mid 13 (by norm_num) rp187 rp188 h1 h2
  have hx13r : (146461173260357663499/4096000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (1831630336163921263/51200000000000000) := imul_nn (146461173260357663499/4096000000000000000) (1831630336163921263/51200000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (2275991/524288) (2284905/524288) hx13r (by norm_num)
  have hd13 := dtrig _ (2227/512) (4457/524288) (by norm_num) hx13
  have hc13r : (-1814110233/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1734568581/5000000000) := cos_encl2 _ (2227/512) (isub (-1814110233/5000000000) (-1734568581/5000000000) (imul_py (-354874293/1000000000) (-1774307349/5000000000) pt186.1 hd13.1 (by norm_num)) (imul_nx (-2483673/312500000) (2483673/312500000) pt186.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-4689654157/5000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9318634387/10000000000) := sin_encl2 _ (2227/512) (iadd (-4689654157/5000000000) (-9318634387/10000000000) (imul_py (-4674570131/5000000000) (-9348802439/10000000000) pt186.2 hd13.1 (by norm_num)) (imul_nx (-7542013/2500000000) (7542013/2500000000) pt186.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-1814110233/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-1734568581/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-4689654157/5000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-9318634387/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-823560409/10000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-194899797/2500000000) := imul_px (-823560409/10000000000) (-194899797/2500000000) hp13 hc13 (by norm_num)
  have hi13 : (-212898501/1000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-1047061483/5000000000) := imul_px (-212898501/1000000000) (-1047061483/5000000000) hp13 hs13 (by norm_num)
  have hS13 : (-1518232189/10000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-1042536521/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (580060487/10000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (110035829/1000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (3611081/16777216) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (3648505/16777216) := rpow_mid 14 (by norm_num) rp190 rp191 h1 h2
  have hx14r : (1883660157228841079/51200000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (2355688548848617679/64000000000000000) := imul_nn (1883660157228841079/51200000000000000) (2355688548848617679/64000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (2817477/524288) (2826811/524288) hx14r (by norm_num)
  have hd14 := dtrig _ (689/128) (4667/524288) (by norm_num) hx14
  have hc14r : (6143183567/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (3141464087/5000000000) := cos_encl2 _ (689/128) (isub (6143183567/10000000000) (3141464087/5000000000) (imul_nn (6212932789/10000000000) (776647369/1250000000) pt189.1 hd14.1 (by norm_num)) (imul_nx (-34874611/5000000000) (34874611/5000000000) pt189.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-7890893169/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1944992077/2500000000) := sin_encl2 _ (689/128) (iadd (-7890893169/10000000000) (-1944992077/2500000000) (imul_py (-7835585959/10000000000) (-3917637759/5000000000) pt189.2 hd14.1 (by norm_num)) (imul_px (-5530721/1000000000) (5530721/1000000000) pt189.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (6143183567/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (3141464087/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-7890893169/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-1944992077/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (1322241631/10000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (10674491/78125000) := imul_nn (1322241631/10000000000) (10674491/78125000) hp14 hc14 (by norm_num)
  have hi14 : (-1716015529/10000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-418634649/2500000000) := imul_px (-1716015529/10000000000) (-418634649/2500000000) hp14 hs14 (by norm_num)
  have hS14 : (-97995279/5000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (323798327/10000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-567977521/5000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (-287090153/5000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (3468947/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (3505843/16777216) := rpow_mid 15 (by norm_num) rp193 rp194 h1 h2
  have hx15r : (154632374533083675371/4096000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (75539790961239319/2000000000000000) := imul_nn (154632374533083675371/4096000000000000000) (75539790961239319/2000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 6 (55499/1048576) (74549/1048576) hx15r (by norm_num)
  have hd15 := dtrig _ (127/2048) (9525/1048576) (by norm_num) hx15
  have hc15r : (1994947547/2000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (4993204137/5000000000) := cos_encl2 _ (127/2048) (isub (1994947547/2000000000) (4993204137/5000000000) (imul_nn (4990183557/5000000000) (1996155779/2000000000) pt192.1 hd15.1 (by norm_num)) (imul_px (-5629379/10000000000) (5629379/10000000000) pt192.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (264515689/5000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (142076541/2000000000) := sin_encl2 _ (127/2048) (iadd (264515689/5000000000) (142076541/2000000000) (imul_nn (619694257/10000000000) (309859913/5000000000) pt192.2 hd15.1 (by norm_num)) (imul_px (-90662879/10000000000) (90662879/10000000000) pt192.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (1994947547/2000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (4993204137/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (264515689/5000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (142076541/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (82497207/400000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (1043402539/5000000000) := imul_nn (82497207/400000000) (1043402539/5000000000) hp15 hc15 (by norm_num)
  have hi15 : (109385359/10000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (74222393/5000000000) := imul_nn (109385359/10000000000) (74222393/5000000000) hp15 hs15 (by norm_num)
  have hS15 : (1866439617/10000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (482120681/2000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-1026569683/10000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-2660847/62500000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (3341059/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (1688723/8388608) := rpow_mid 16 (by norm_num) rp196 rp197 h1 h2
  have hx16r : (79158794314280058521/2048000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (4949764016380166829/128000000000000000) := imul_nn (79158794314280058521/2048000000000000000) (4949764016380166829/128000000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (499457/524288) (509183/524288) hx16r (by norm_num)
  have hd16 := dtrig _ (985/1024) (4863/524288) (by norm_num) hx16
  have hc16r : (5643178213/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (2897797401/5000000000) := cos_encl2 _ (985/1024) (isub (5643178213/10000000000) (2897797401/5000000000) (imul_nn (5719263489/10000000000) (2859754763/5000000000) pt195.1 hd16.1 (by norm_num)) (imul_px (-19021319/2500000000) (19021319/2500000000) pt195.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (8149474391/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (8255929149/10000000000) := sin_encl2 _ (985/1024) (iadd (8149474391/10000000000) (8255929149/10000000000) (imul_nn (4101262669/5000000000) (4101439101/5000000000) pt195.2 hd16.1 (by norm_num)) (imul_px (-53050947/10000000000) (53050947/10000000000) pt195.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (5643178213/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (2897797401/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (8149474391/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (8255929149/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (561898689/5000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (145839963/1250000000) := imul_nn (561898689/5000000000) (145839963/1250000000) hp16 hc16 (by norm_num)
  have hi16 : (1622907803/10000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (831006613/5000000000) := imul_nn (1622907803/10000000000) (831006613/5000000000) hp16 hs16 (by norm_num)
  have hS16 : (598047399/2000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (3577323109/10000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (14908453/250000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (618138853/5000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (403153/2097152) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (3261121/16777216) := rpow_mid 17 (by norm_num) rp199 rp200 h1 h2
  have hx17r : (40444828789725078719/1024000000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (20231976489911829651/512000000000000000) := imul_nn (40444828789725078719/1024000000000000000) (20231976489911829651/512000000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (1885111/1048576) (1904713/1048576) hx17r (by norm_num)
  have hd17 := dtrig _ (3701/2048) (9801/1048576) (by norm_num) hx17
  have hc17r : (-97290351/400000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2250413567/10000000000) := cos_encl2 _ (3701/2048) (isub (-97290351/400000000) (-2250413567/10000000000) (imul_py (-2341387311/10000000000) (-2341285031/10000000000) pt198.1 hd17.1 (by norm_num)) (imul_px (-11358933/1250000000) (11358933/1250000000) pt198.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (1939944483/2000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (9743916821/10000000000) := sin_encl2 _ (3701/2048) (iadd (1939944483/2000000000) (9743916821/10000000000) (imul_nn (4860803637/5000000000) (4861015981/5000000000) pt198.2 hd17.1 (by norm_num)) (imul_nx (-21884859/10000000000) (21884859/10000000000) pt198.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (-97290351/400000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-2250413567/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (1939944483/2000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (9743916821/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (-59097187/1250000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-432615747/10000000000) := imul_px (-59097187/1250000000) (-432615747/10000000000) hp17 hc17 (by norm_num)
  have hi17 : (932329223/5000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (1894002663/10000000000) := imul_nn (932329223/5000000000) (1894002663/10000000000) hp17 hs17 (by norm_num)
  have hS17 : (2517459499/10000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (1572353681/5000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (1230498283/5000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (3130280369/10000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (779923/4194304) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (197195/1048576) := rpow_mid 18 (by norm_num) rp202 rp203 h1 h2
  have hx18r : (20630389718446898203/512000000000000000) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (1032007236157145273/25600000000000000) := imul_nn (20630389718446898203/512000000000000000) (1032007236157145273/25600000000000000) hT hL18 (by norm_num)
  have hx18 := ared 6 (2720351/1048576) (2740641/1048576) hx18r (by norm_num)
  have hd18 := dtrig _ (5333/2048) (10145/1048576) (by norm_num) hx18
  have hc18r : (-4319500769/5000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-426975721/500000000) := cos_encl2 _ (5333/2048) (isub (-4319500769/5000000000) (-426975721/500000000) (imul_py (-4294729493/5000000000) (-2147264243/2500000000) pt201.1 hd18.1 (by norm_num)) (imul_px (-6192819/1250000000) (6192819/1250000000) pt201.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18r : (1259330141/2500000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (2601883353/5000000000) := sin_encl2 _ (5333/2048) (iadd (1259330141/2500000000) (2601883353/5000000000) (imul_nn (5120423803/10000000000) (5120663467/10000000000) pt201.2 hd18.1 (by norm_num)) (imul_nx (-83103239/10000000000) (83103239/10000000000) pt201.1 hd18.2 (by norm_num)) (by norm_num))
  have hc18 : (-4319500769/5000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-426975721/500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc18r; exact hc18r
  have hs18 : (1259330141/2500000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (2601883353/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs18r; exact hs18r
  have hr18 : (-1624648961/10000000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-1587906767/10000000000) := imul_px (-1624648961/10000000000) (-1587906767/10000000000) hp18 hc18 (by norm_num)
  have hi18 : (234170089/2500000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (489309681/5000000000) := imul_nn (234170089/2500000000) (489309681/5000000000) hp18 hs18 (by norm_num)
  have hS18 : (446405269/5000000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (311360119/2000000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (1698838461/5000000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (4108899731/10000000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (377881/2097152) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (382253/2097152) := rpow_mid 19 (by norm_num) rp205 rp206 h1 h2
  have hx19r : (168130410149329158399/4096000000000000000) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (2628279843779243297/64000000000000000) := imul_nn (168130410149329158399/4096000000000000000) (2628279843779243297/64000000000000000) hT hL19 (by norm_num)
  have hx19 := ared 6 (1755343/524288) (1765681/524288) hx19r (by norm_num)
  have hd19 := dtrig _ (6877/2048) (5169/524288) (by norm_num) hx19
  have hc19r : (-2447026399/2500000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9745308933/10000000000) := cos_encl2 _ (6877/2048) (isub (-2447026399/2500000000) (-9745308933/10000000000) (imul_py (-4883472303/5000000000) (-9766469923/10000000000) pt204.1 hd19.1 (by norm_num)) (imul_nx (-2116099/1000000000) (2116099/1000000000) pt204.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19r : (-280329657/1250000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-409989333/2000000000) := sin_encl2 _ (6877/2048) (iadd (-280329657/1250000000) (-409989333/2000000000) (imul_py (-1073172059/5000000000) (-2146239803/10000000000) pt204.2 hd19.1 (by norm_num)) (imul_nx (-48146569/5000000000) (48146569/5000000000) pt204.1 hd19.2 (by norm_num)) (by norm_num))
  have hc19 : (-2447026399/2500000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-9745308933/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc19r; exact hc19r
  have hs19 : (-280329657/1250000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-409989333/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs19r; exact hs19r
  have hr19 : (-892050917/5000000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-1755984823/10000000000) := imul_px (-892050917/5000000000) (-1755984823/10000000000) hp19 hc19 (by norm_num)
  have hi19 : (-51096369/1250000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-369375179/10000000000) := imul_px (-51096369/1250000000) (-369375179/10000000000) hp19 hs19 (by norm_num)
  have hS19 : (-27852853/312500000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (-49796057/2500000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (298890597/1000000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (467440569/1250000000) := SI_step 18 hI18 hi19 (by norm_num)
  have e1 := imul_nx (41626391/5000000000) (94003379/2500000000) hM hS19 (by norm_num)
  have e2 := imul_nn (4166736323/1000000000) (26078071119/5000000000) hT hI19 (by norm_num)
  have e3 := icmul (-16948967423/5000000000) (-33363711637/10000000000) (((19:ℕ)):ℝ) (by positivity) hr19 (by norm_num)
  have hPR : (3926340583/5000000000) ≤ PRe 19 σ t ∧ PRe 19 σ t ≤ (19168444117/10000000000) := iadd (3926340583/5000000000) (19168444117/10000000000) (iadd (10437654003/2500000000) (26266077877/5000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-2486215291/2000000000) (-1388381177/5000000000) hT hS19 (by norm_num)
  have f2 := imul_py (-1577611921/10000000000) (-312317323/2500000000) hM hI19 (by norm_num)
  have f3 := icmul (-970831011/1250000000) (-7018128401/10000000000) (((19:ℕ)):ℝ) (by positivity) hi19 (by norm_num)
  have hPI : (-2081839381/5000000000) ≤ PIm 19 σ t ∧ PIm 19 σ t ≤ (1313499531/2000000000) := isub (-2081839381/5000000000) (1313499531/2000000000) (isub (-11181807163/10000000000) (-1199150433/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (37/64) ≤ σ ∧ σ ≤ (149/256) := ⟨h1, h2⟩
  have h2s : (5/32) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (21/128) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (733946781/10000000000) (376333981/5000000000) hM hr19 (by norm_num)
  have u2 := imul_px (-712654631/1250000000) (-514933889/1000000000) hT hi19 (by norm_num)
  have hY := iadd (-4967290267/10000000000) (-274791933/625000000) u1 u2 (by norm_num)
  have v1 := imul_px (-24883342181/10000000000) (-1529975729/625000000) hT hr19 (by norm_num)
  have v2 := imul_nx (154387281/10000000000) (86225123/5000000000) hM hi19 (by norm_num)
  have hYI := isub (-25055792427/10000000000) (-4926799789/2000000000) v1 v2 (by norm_num)
  have hm := imul_py (-153465271/625000000) (-483276367/2000000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-6086617589/31250000) (-243230031207/1250000000) hm hsq (by norm_num)
  have hwi := imul_nn (2722787857/1250000000) (22882232667/10000000000) hT h2s (by norm_num)
  have g1 := imul_nx (341686594637/10000000000) (347492659309/10000000000) hw hr19 (by norm_num)
  have g2 := imul_px (-233839801/2500000000) (-804584201/10000000000) hwi hi19 (by norm_num)
  have hZ := iadd (340751235433/10000000000) (86672018777/2500000000) g1 g2 (by norm_num)
  have g3 := imul_px (-4082423327/10000000000) (-1912469661/5000000000) hwi hr19 (by norm_num)
  have g4 := imul_nx (17968627263/2500000000) (79617038923/10000000000) hw hi19 (by norm_num)
  have hZI := isub (-334797849/40000000) (-37849724187/5000000000) g3 g4 (by norm_num)
  have hPR2 : (1443192449/1250000000) ≤ PRe2 19 σ t ∧ PRe2 19 σ t ≤ (2896581373/1250000000) := PRe2_encl 19 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (1557243561/2000000000) ≤ PIm2 19 σ t ∧ PIm2 19 σ t ≤ (3752675749/2000000000) := PIm2_encl 19 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (1443192449/1250000000)^2 ≤ PRe2 19 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (1557243561/2000000000)^2 ≤ PIm2 19 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 19 σ t (37/64) (149/256) (7141/512) (382253/2097152) (1443192449/1250000000) (1557243561/2000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp19.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile4 (σ t : ℝ) (h1 : (149/256) ≤ σ) (h2 : σ ≤ (75/128)) (h3 : (57101/4096) ≤ t) (h4 : t ≤ (7141/512)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (57101/4096) ≤ t ∧ t ≤ (7141/512) := ⟨h3, h4⟩
  have hM : (-107/256) ≤ σ - 1 ∧ σ - 1 ≤ (-53/128) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2794313/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11207561/16777216) := rpow_mid 2 (by norm_num) rp207 rp208 h1 h2
  have hx2r : (19789698578550129207/2048000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (2474882008192457797/256000000000000000) := imul_nn (19789698578550129207/2048000000000000000) (2474882008192457797/256000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (3543503/1048576) (3548721/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (3463/1024) (2609/1048576) (by norm_num) hx2
  have hc2r : (-4859360707/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9706850857/10000000000) := cos_encl2 _ (3463/1024) (isub (-4859360707/5000000000) (-9706850857/10000000000) (imul_py (-9712801169/10000000000) (-4856385551/5000000000) pt153.1 hd2.1 (by norm_num)) (imul_nx (-1184049/2000000000) (1184049/2000000000) pt153.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-2403556077/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1177607581/5000000000) := sin_encl2 _ (3463/1024) (iadd (-2403556077/10000000000) (-1177607581/5000000000) (imul_py (-2379389303/10000000000) (-148711371/625000000) pt153.2 hd2.1 (by norm_num)) (imul_nx (-12083387/5000000000) (12083387/5000000000) pt153.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-4859360707/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-9706850857/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-2403556077/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-1177607581/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-1623081611/2500000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-6466860661/10000000000) := imul_px (-1623081611/2500000000) (-6466860661/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (-802815001/5000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-784541171/5000000000) := imul_px (-802815001/5000000000) (-784541171/5000000000) hp2 hs2 (by norm_num)
  have hS2 : (876918389/2500000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (3533139339/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-802815001/5000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-784541171/5000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (8813665/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (8851575/16777216) := rpow_mid 3 (by norm_num) rp209 rp210 h1 h2
  have hx3r : (31365930147592265489/2048000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (7845190353385321859/512000000000000000) := imul_nn (31365930147592265489/2048000000000000000) (7845190353385321859/512000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (1441065/524288) (1445079/524288) hx3r (by norm_num)
  have hd3 := dtrig _ (5637/2048) (2007/524288) (by norm_num) hx3
  have hc3r : (-9266837869/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-288678831/312500000) := cos_encl2 _ (5637/2048) (isub (-9266837869/10000000000) (-288678831/312500000) (imul_py (-9252314127/10000000000) (-4626123167/5000000000) pt156.1 hd3.1 (by norm_num)) (imul_px (-7261871/5000000000) (7261871/5000000000) pt156.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (3758586483/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (3829450903/10000000000) := sin_encl2 _ (5637/2048) (iadd (3758586483/10000000000) (3829450903/10000000000) (imul_nn (3794004793/10000000000) (3794032593/10000000000) pt156.2 hd3.1 (by norm_num)) (imul_nx (-3541831/1000000000) (3541831/1000000000) pt156.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-9266837869/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-288678831/312500000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (3758586483/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (3829450903/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-2444568587/5000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-4852902429/10000000000) := imul_px (-2444568587/5000000000) (-4852902429/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (987259213/5000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (2020399087/10000000000) := imul_nn (987259213/5000000000) (2020399087/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (-690731809/5000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-131976309/1000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (46111053/1250000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (90263349/2000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (3723233/8388608) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (7486905/16777216) := rpow_mid 4 (by norm_num) rp211 rp212 h1 h2
  have hx4r : (39579397157126810379/2048000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (494976401638174499/25600000000000000) := imul_nn (39579397157126810379/2048000000000000000) (494976401638174499/25600000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (499457/1048576) (509183/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (985/2048) (4863/1048576) (by norm_num) hx4
  have hc4r : (8843975077/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (2221745293/2500000000) := cos_encl2 _ (985/2048) (isub (8843975077/10000000000) (2221745293/2500000000) (imul_nn (8865430453/10000000000) (2216381449/2500000000) pt159.1 hd4.1 (by norm_num)) (imul_px (-1340961/625000000) (1340961/625000000) pt159.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (2292556447/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4667394269/10000000000) := sin_encl2 _ (985/2048) (iadd (2292556447/5000000000) (4667394269/10000000000) (imul_nn (925245741/2000000000) (2313139229/5000000000) pt159.2 hd4.1 (by norm_num)) (imul_px (-41115811/10000000000) (41115811/10000000000) pt159.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (8843975077/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (2221745293/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (2292556447/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (4667394269/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (3925344927/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (1982926839/5000000000) := imul_nn (3925344927/10000000000) (1982926839/5000000000) hp4 hc4 (by norm_num)
  have hi4 : (2035074667/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (2082844823/10000000000) := imul_nn (2035074667/10000000000) (2082844823/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (2543881309/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (661522647/2500000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (2403963091/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (79192549/312500000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (6533817/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (6575029/16777216) := rpow_mid 5 (by norm_num) rp213 rp214 h1 h2
  have hx5r : (91900514237846268867/4096000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1149299613269826359/51200000000000000) := imul_nn (91900514237846268867/4096000000000000000) (1149299613269826359/51200000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3761099/1048576) (3772469/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (7357/2048) (5685/1048576) (by norm_num) hx5
  have hc5r : (-4512536389/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8977708359/10000000000) := cos_encl2 _ (7357/2048) (isub (-4512536389/5000000000) (-8977708359/10000000000) (imul_py (-9001456717/10000000000) (-450066221/500000000) pt162.1 hd5.1 (by norm_num)) (imul_nx (-23616061/10000000000) (23616061/10000000000) pt162.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-4404692563/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4307023253/10000000000) := sin_encl2 _ (7357/2048) (iadd (-4404692563/10000000000) (-4307023253/10000000000) (imul_py (-2177944959/5000000000) (-2177912949/5000000000) pt162.2 hd5.1 (by norm_num)) (imul_nx (-9760529/2000000000) (9760529/2000000000) pt162.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-4512536389/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-8977708359/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-4404692563/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-4307023253/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-353694649/1000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-218520699/625000000) := imul_px (-353694649/1000000000) (-218520699/625000000) hp5 hc5 (by norm_num)
  have hi5 : (-345241801/2000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-838676147/5000000000) := imul_px (-345241801/2000000000) (-838676147/5000000000) hp5 hs5 (by norm_num)
  have hS5 : (-993065181/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-212560149/2500000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (338877043/5000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (428404637/5000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (2935903/8388608) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (1478263/4194304) := rpow_mid 6 (by norm_num) rp215 rp216 h1 h2
  have hx6r : (102311257452337836221/4096000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (2558990873952779249/102400000000000000) := imul_nn (102311257452337836221/4096000000000000000) (2558990873952779249/102400000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (6426487/1048576) (6439049/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (3141/512) (6281/1048576) (by norm_num) hx6
  have hc6r : (4940512411/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9898917807/10000000000) := cos_encl2 _ (3141/512) (isub (4940512411/5000000000) (9898917807/10000000000) (imul_nn (9889882599/10000000000) (989006003/1000000000) pt165.1 hd6.1 (by norm_num)) (imul_nx (-8857777/10000000000) (8857777/10000000000) pt165.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-1537995481/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-354871367/2500000000) := sin_encl2 _ (3141/512) (iadd (-1537995481/10000000000) (-354871367/2500000000) (imul_py (-73937687/500000000) (-1478727209/10000000000) pt165.2 hd6.1 (by norm_num)) (imul_px (-59241741/10000000000) (59241741/10000000000) pt165.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (4940512411/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (9898917807/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-1537995481/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-354871367/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (3458229353/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (348882769/1000000000) := imul_nn (3458229353/10000000000) (348882769/1000000000) hp6 hc6 (by norm_num)
  have hi6 : (-271029689/5000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-496801333/10000000000) := imul_px (-271029689/5000000000) (-496801333/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (616291043/2500000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (1319293547/5000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (33923677/2500000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (360007941/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (5364695/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (2702817/8388608) := rpow_mid 7 (by norm_num) rp217 rp218 h1 h2
  have hx7r : (111113415421154095279/4096000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (3473936093602588191/128000000000000000) := imul_nn (111113415421154095279/4096000000000000000) (3473936093602588191/128000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (1045721/524288) (1052455/524288) hx7r (by norm_num)
  have hd7 := dtrig _ (2049/1024) (3367/524288) (by norm_num) hx7
  have hc7r : (-2114357791/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2055945447/5000000000) := cos_encl2 _ (2049/1024) (isub (-2114357791/5000000000) (-2055945447/5000000000) (imul_py (-2085173119/5000000000) (-2085130119/5000000000) pt168.1 hd7.1 (by norm_num)) (imul_px (-912021/156250000) (912021/156250000) pt168.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (906193643/1000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (9115688143/10000000000) := sin_encl2 _ (2049/1024) (iadd (906193643/1000000000) (9115688143/10000000000) (imul_nn (9088718573/10000000000) (4544453/5000000) pt168.2 hd7.1 (by norm_num)) (imul_nx (-26782143/10000000000) (26782143/10000000000) pt168.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-2114357791/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-2055945447/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (906193643/1000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (9115688143/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-1362495943/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-657410637/5000000000) := imul_px (-1362495943/10000000000) (-657410637/5000000000) hp7 hc7 (by norm_num)
  have hi7 : (362206437/1250000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (2937082873/10000000000) := imul_nn (362206437/1250000000) (2937082873/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (1102668229/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (66188291/500000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (758336551/2500000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (1648545407/5000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (1240239/4194304) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (2500711/8388608) := rpow_mid 8 (by norm_num) rp219 rp220 h1 h2
  have hx8r : (118738191471406926001/4096000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (14849292049142071507/512000000000000000) := imul_nn (118738191471406926001/4096000000000000000) (14849292049142071507/512000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (4043097/1048576) (4057767/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (7911/2048) (7335/1048576) (by norm_num) hx8
  have hc8r : (-188908139/250000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-373188253/500000000) := cos_encl2 _ (7911/2048) (isub (-188908139/250000000) (-373188253/500000000) (imul_py (-234691787/312500000) (-1877488359/2500000000) pt171.1 hd8.1 (by norm_num)) (imul_nx (-5773547/1250000000) (5773547/1250000000) pt171.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-3327700463/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-102346399/156250000) := sin_encl2 _ (7911/2048) (iadd (-3327700463/5000000000) (-102346399/156250000) (imul_py (-3301433003/5000000000) (-825338057/1250000000) pt171.2 hd8.1 (by norm_num)) (imul_nx (-1313373/250000000) (1313373/250000000) pt171.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-188908139/250000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-373188253/500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-3327700463/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-102346399/156250000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-1126300481/5000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-2207005623/10000000000) := imul_px (-1126300481/5000000000) (-2207005623/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (-992014069/5000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-968429531/5000000000) := imul_px (-992014069/5000000000) (-968429531/5000000000) hp8 hs8 (by norm_num)
  have hS8 : (-1149932733/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-883239803/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (524659033/5000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (170028969/1250000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (2315065/8388608) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (2335023/8388608) := rpow_mid 9 (by norm_num) rp221 rp222 h1 h2
  have hx9r : (31365930147605512921/1024000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (15690380706764309651/512000000000000000) := imul_nn (31365930147605512921/1024000000000000000) (15690380706764309651/512000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (2815/512) (5645/1024) hx9r (by norm_num)
  have hd9 := dtrig _ (11275/2048) (15/2048) (by norm_num) hx9
  have hc9r : (7072903689/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (3587943181/5000000000) := cos_encl2 _ (11275/2048) (isub (7072903689/10000000000) (3587943181/5000000000) (imul_nn (3562149739/5000000000) (7124490573/10000000000) pt174.1 hd9.1 (by norm_num)) (imul_nx (-51395789/10000000000) (51395789/10000000000) pt174.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-44183873/62500000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3482434403/5000000000) := sin_encl2 _ (11275/2048) (iadd (-44183873/62500000) (-3482434403/5000000000) (imul_py (-438577397/625000000) (-3508525067/5000000000) pt174.2 hd9.1 (by norm_num)) (imul_px (-3261333/625000000) (3261333/625000000) pt174.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (7072903689/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (3587943181/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-44183873/62500000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-3482434403/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (1951960537/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (1997454131/10000000000) := imul_nn (1951960537/10000000000) (1997454131/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (-393563689/2000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-961072683/5000000000) := imul_px (-393563689/2000000000) (-961072683/5000000000) hp9 hs9 (by norm_num)
  have hS9 : (200506951/2500000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (139276791/1250000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-918500379/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-280956807/5000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (4352935/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (4392269/16777216) := rpow_mid 10 (by norm_num) rp223 rp224 h1 h2
  have hx10r : (13147991139499957411/409600000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (8221380074538426129/256000000000000000) := imul_nn (13147991139499957411/409600000000000000) (8221380074538426129/256000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (716867/1048576) (733117/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (177/256) (8125/1048576) (by norm_num) hx10
  have hc10r : (956732903/1250000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (3876453979/5000000000) := cos_encl2 _ (177/256) (isub (956732903/1250000000) (3876453979/5000000000) (imul_nn (7703269959/10000000000) (7703501223/10000000000) pt177.1 hd10.1 (by norm_num)) (imul_px (-9881347/2000000000) (9881347/2000000000) pt177.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (3158164187/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (804487819/1250000000) := sin_encl2 _ (177/256) (iadd (3158164187/5000000000) (804487819/1250000000) (imul_nn (3188009877/5000000000) (1594052793/2500000000) pt177.2 hd10.1 (by norm_num)) (imul_px (-2984569/500000000) (2984569/500000000) pt177.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (956732903/1250000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (3876453979/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (3158164187/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (804487819/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (496458547/2500000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (1014854231/5000000000) := imul_nn (496458547/2500000000) (1014854231/5000000000) hp10 hc10 (by norm_num)
  have hi10 : (163880389/1000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (168491693/1000000000) := imul_nn (163880389/1000000000) (168491693/1000000000) hp10 hs10 (by norm_num)
  have hS10 : (348482749/1250000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (314392279/1000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (720303511/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (280750829/2500000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (4116505/16777216) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4155249/16777216) := rpow_mid 11 (by norm_num) rp225 rp226 h1 h2
  have hx11r : (68461108986003139417/2048000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (17123370143059537083/512000000000000000) := imul_nn (68461108986003139417/2048000000000000000) (17123370143059537083/512000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (2109605/1048576) (2126683/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (4137/2048) (8539/1048576) (by norm_num) hx11
  have hc11r : (-35328113/80000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-170766427/400000000) := cos_encl2 _ (4137/2048) (isub (-35328113/80000000) (-170766427/400000000) (imul_py (-4342659397/10000000000) (-4342515403/10000000000) pt180.1 hd11.1 (by norm_num)) (imul_px (-9169341/1250000000) (9169341/1250000000) pt180.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (8972184297/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (4521605611/5000000000) := sin_encl2 _ (4137/2048) (iadd (8972184297/10000000000) (4521605611/5000000000) (imul_nn (9007548419/10000000000) (90078471/100000000) pt180.2 hd11.1 (by norm_num)) (imul_nx (-17682061/5000000000) (17682061/5000000000) pt180.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-35328113/80000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-170766427/400000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (8972184297/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (4521605611/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-136715459/1250000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-523746647/5000000000) := imul_px (-136715459/1250000000) (-523746647/5000000000) hp11 hc11 (by norm_num)
  have hi11 : (275180053/1250000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (1119875741/5000000000) := imul_nn (275180053/1250000000) (1119875741/5000000000) hp11 hs11 (by norm_num)
  have hS11 : (21176729/125000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (262053687/1250000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (584348787/2000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (1681377399/5000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (977973/4194304) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (3950053/16777216) := rpow_mid 12 (by norm_num) rp227 rp228 h1 h2
  have hx12r : (141890654609491084363/4096000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (17744718386142484913/512000000000000000) := imul_nn (141890654609491084363/4096000000000000000) (17744718386142484913/512000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (845431/262144) (849801/262144) hx12r (by norm_num)
  have hd12 := dtrig _ (3311/1024) (2185/262144) (by norm_num) hx12
  have hc12r : (-9965529453/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-388668/390625) := cos_encl2 _ (3311/1024) (isub (-9965529453/10000000000) (-388668/390625) (imul_py (-9957888081/10000000000) (-2489385543/2500000000) pt183.1 hd12.1 (by norm_num)) (imul_nx (-1910343/2500000000) (1910343/2500000000) pt183.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-9997689/100000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-833736797/10000000000) := sin_encl2 _ (3311/1024) (iadd (-9997689/100000000) (-833736797/10000000000) (imul_py (-229192193/2500000000) (-36669477/400000000) pt183.2 hd12.1 (by norm_num)) (imul_nx (-1296877/156250000) (1296877/156250000) pt183.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-9965529453/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-388668/390625) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-9997689/100000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-833736797/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-1173149631/5000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-2319987853/10000000000) := imul_px (-1173149631/5000000000) (-2319987853/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (-29423387/1250000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-194399851/10000000000) := imul_px (-29423387/1250000000) (-194399851/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (-326080471/5000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-223558357/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (2686356839/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (3168354947/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (933165/4194304) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (942563/4194304) := rpow_mid 13 (by norm_num) rp229 rp230 h1 h2
  have hx13r : (146461173260357663499/4096000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (1831630336163921263/51200000000000000) := imul_nn (146461173260357663499/4096000000000000000) (1831630336163921263/51200000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (2275991/524288) (2284905/524288) hx13r (by norm_num)
  have hd13 := dtrig _ (2227/512) (4457/524288) (by norm_num) hx13
  have hc13r : (-1814110233/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1734568581/5000000000) := cos_encl2 _ (2227/512) (isub (-1814110233/5000000000) (-1734568581/5000000000) (imul_py (-354874293/1000000000) (-1774307349/5000000000) pt186.1 hd13.1 (by norm_num)) (imul_nx (-2483673/312500000) (2483673/312500000) pt186.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-4689654157/5000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9318634387/10000000000) := sin_encl2 _ (2227/512) (iadd (-4689654157/5000000000) (-9318634387/10000000000) (imul_py (-4674570131/5000000000) (-9348802439/10000000000) pt186.2 hd13.1 (by norm_num)) (imul_nx (-7542013/2500000000) (7542013/2500000000) pt186.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-1814110233/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-1734568581/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-4689654157/5000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-9318634387/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-6369923/78125000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-771827073/10000000000) := imul_px (-6369923/78125000) (-771827073/10000000000) hp13 hc13 (by norm_num)
  have hi13 : (-263470083/1250000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-129577867/625000000) := imul_px (-263470083/1250000000) (-129577867/625000000) hp13 hs13 (by norm_num)
  have hS13 : (-733755543/5000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-99538543/1000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (23143847/400000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (43804363/400000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (1787023/8388608) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (1805543/8388608) := rpow_mid 14 (by norm_num) rp231 rp232 h1 h2
  have hx14r : (1883660157228841079/51200000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (2355688548848617679/64000000000000000) := imul_nn (1883660157228841079/51200000000000000) (2355688548848617679/64000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (2817477/524288) (2826811/524288) hx14r (by norm_num)
  have hd14 := dtrig _ (689/128) (4667/524288) (by norm_num) hx14
  have hc14r : (6143183567/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (3141464087/5000000000) := cos_encl2 _ (689/128) (isub (6143183567/10000000000) (3141464087/5000000000) (imul_nn (6212932789/10000000000) (776647369/1250000000) pt189.1 hd14.1 (by norm_num)) (imul_nx (-34874611/5000000000) (34874611/5000000000) pt189.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-7890893169/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1944992077/2500000000) := sin_encl2 _ (689/128) (iadd (-7890893169/10000000000) (-1944992077/2500000000) (imul_py (-7835585959/10000000000) (-3917637759/5000000000) pt189.2 hd14.1 (by norm_num)) (imul_px (-5530721/1000000000) (5530721/1000000000) pt189.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (6143183567/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (3141464087/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-7890893169/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-1944992077/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (1308680811/10000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (1352321743/10000000000) := imul_nn (1308680811/10000000000) (1352321743/10000000000) hp14 hc14 (by norm_num)
  have hi14 : (-339683221/2000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-1657364643/10000000000) := imul_px (-339683221/2000000000) (-1657364643/10000000000) hp14 hs14 (by norm_num)
  have hS14 : (-6353211/400000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (356936313/10000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-111981993/1000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (-35140973/625000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (3432445/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (433619/2097152) := rpow_mid 15 (by norm_num) rp233 rp234 h1 h2
  have hx15r : (154632374533083675371/4096000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (75539790961239319/2000000000000000) := imul_nn (154632374533083675371/4096000000000000000) (75539790961239319/2000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 6 (55499/1048576) (74549/1048576) hx15r (by norm_num)
  have hd15 := dtrig _ (127/2048) (9525/1048576) (by norm_num) hx15
  have hc15r : (1994947547/2000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (4993204137/5000000000) := cos_encl2 _ (127/2048) (isub (1994947547/2000000000) (4993204137/5000000000) (imul_nn (4990183557/5000000000) (1996155779/2000000000) pt192.1 hd15.1 (by norm_num)) (imul_px (-5629379/10000000000) (5629379/10000000000) pt192.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (264515689/5000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (142076541/2000000000) := sin_encl2 _ (127/2048) (iadd (264515689/5000000000) (142076541/2000000000) (imul_nn (619694257/10000000000) (309859913/5000000000) pt192.2 hd15.1 (by norm_num)) (imul_px (-90662879/10000000000) (90662879/10000000000) pt192.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (1994947547/2000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (4993204137/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (264515689/5000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (142076541/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (2040728251/10000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (412969243/2000000000) := imul_nn (2040728251/10000000000) (412969243/2000000000) hp15 hc15 (by norm_num)
  have hi15 : (6764647/625000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (146882743/10000000000) := imul_nn (6764647/625000000) (146882743/10000000000) hp15 hs15 (by norm_num)
  have hS15 : (235237247/1250000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (2365022/9765625) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-505792789/5000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-16614913/400000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (3305069/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (417633/2097152) := rpow_mid 16 (by norm_num) rp235 rp236 h1 h2
  have hx16r : (79158794314280058521/2048000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (4949764016380166829/128000000000000000) := imul_nn (79158794314280058521/2048000000000000000) (4949764016380166829/128000000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (499457/524288) (509183/524288) hx16r (by norm_num)
  have hd16 := dtrig _ (985/1024) (4863/524288) (by norm_num) hx16
  have hc16r : (5643178213/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (2897797401/5000000000) := cos_encl2 _ (985/1024) (isub (5643178213/10000000000) (2897797401/5000000000) (imul_nn (5719263489/10000000000) (2859754763/5000000000) pt195.1 hd16.1 (by norm_num)) (imul_px (-19021319/2500000000) (19021319/2500000000) pt195.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (8149474391/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (8255929149/10000000000) := sin_encl2 _ (985/1024) (iadd (8149474391/10000000000) (8255929149/10000000000) (imul_nn (4101262669/5000000000) (4101439101/5000000000) pt195.2 hd16.1 (by norm_num)) (imul_px (-53050947/10000000000) (53050947/10000000000) pt195.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (5643178213/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (2897797401/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (8149474391/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (8255929149/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (222338359/2000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (1154151747/10000000000) := imul_nn (222338359/2000000000) (1154151747/10000000000) hp16 hc16 (by norm_num)
  have hi16 : (321085157/2000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (328821989/2000000000) := imul_nn (321085157/2000000000) (328821989/2000000000) hp16 hs16 (by norm_num)
  have hS16 : (2993589771/10000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (143037371/400000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (593840207/10000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (7679607/62500000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (1594863/8388608) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (3225229/16777216) := rpow_mid 17 (by norm_num) rp237 rp238 h1 h2
  have hx17r : (40444828789725078719/1024000000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (20231976489911829651/512000000000000000) := imul_nn (40444828789725078719/1024000000000000000) (20231976489911829651/512000000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (1885111/1048576) (1904713/1048576) hx17r (by norm_num)
  have hd17 := dtrig _ (3701/2048) (9801/1048576) (by norm_num) hx17
  have hc17r : (-97290351/400000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2250413567/10000000000) := cos_encl2 _ (3701/2048) (isub (-97290351/400000000) (-2250413567/10000000000) (imul_py (-2341387311/10000000000) (-2341285031/10000000000) pt198.1 hd17.1 (by norm_num)) (imul_px (-11358933/1250000000) (11358933/1250000000) pt198.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (1939944483/2000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (9743916821/10000000000) := sin_encl2 _ (3701/2048) (iadd (1939944483/2000000000) (9743916821/10000000000) (imul_nn (4860803637/5000000000) (4861015981/5000000000) pt198.2 hd17.1 (by norm_num)) (imul_nx (-21884859/10000000000) (21884859/10000000000) pt198.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (-97290351/400000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-2250413567/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (1939944483/2000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (9743916821/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (-116893523/2500000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-427854219/10000000000) := imul_px (-116893523/2500000000) (-427854219/10000000000) hp17 hc17 (by norm_num)
  have hi17 : (184413533/1000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (187315721/1000000000) := imul_nn (184413533/1000000000) (187315721/1000000000) hp17 hs17 (by norm_num)
  have hS17 : (2526015679/10000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (393510007/1250000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (2437975537/10000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (310189433/1000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (3084667/16777216) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (3119697/16777216) := rpow_mid 18 (by norm_num) rp239 rp240 h1 h2
  have hx18r : (20630389718446898203/512000000000000000) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (1032007236157145273/25600000000000000) := imul_nn (20630389718446898203/512000000000000000) (1032007236157145273/25600000000000000) hT hL18 (by norm_num)
  have hx18 := ared 6 (2720351/1048576) (2740641/1048576) hx18r (by norm_num)
  have hd18 := dtrig _ (5333/2048) (10145/1048576) (by norm_num) hx18
  have hc18r : (-4319500769/5000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-426975721/500000000) := cos_encl2 _ (5333/2048) (isub (-4319500769/5000000000) (-426975721/500000000) (imul_py (-4294729493/5000000000) (-2147264243/2500000000) pt201.1 hd18.1 (by norm_num)) (imul_px (-6192819/1250000000) (6192819/1250000000) pt201.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18r : (1259330141/2500000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (2601883353/5000000000) := sin_encl2 _ (5333/2048) (iadd (1259330141/2500000000) (2601883353/5000000000) (imul_nn (5120423803/10000000000) (5120663467/10000000000) pt201.2 hd18.1 (by norm_num)) (imul_nx (-83103239/10000000000) (83103239/10000000000) pt201.1 hd18.2 (by norm_num)) (by norm_num))
  have hc18 : (-4319500769/5000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-426975721/500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc18r; exact hc18r
  have hs18 : (1259330141/2500000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (2601883353/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs18r; exact hs18r
  have hr18 : (-803204393/5000000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-785039613/5000000000) := imul_px (-803204393/5000000000) (-785039613/5000000000) hp18 hc18 (by norm_num)
  have hi18 : (46308209/500000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (967632257/10000000000) := imul_nn (46308209/500000000) (967632257/10000000000) hp18 hs18 (by norm_num)
  have hS18 : (919606893/10000000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (157800083/1000000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (3364139717/10000000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (4069526587/10000000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (747119/4194304) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (3023053/16777216) := rpow_mid 19 (by norm_num) rp241 rp242 h1 h2
  have hx19r : (168130410149329158399/4096000000000000000) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (2628279843779243297/64000000000000000) := imul_nn (168130410149329158399/4096000000000000000) (2628279843779243297/64000000000000000) hT hL19 (by norm_num)
  have hx19 := ared 6 (1755343/524288) (1765681/524288) hx19r (by norm_num)
  have hd19 := dtrig _ (6877/2048) (5169/524288) (by norm_num) hx19
  have hc19r : (-2447026399/2500000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9745308933/10000000000) := cos_encl2 _ (6877/2048) (isub (-2447026399/2500000000) (-9745308933/10000000000) (imul_py (-4883472303/5000000000) (-9766469923/10000000000) pt204.1 hd19.1 (by norm_num)) (imul_nx (-2116099/1000000000) (2116099/1000000000) pt204.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19r : (-280329657/1250000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-409989333/2000000000) := sin_encl2 _ (6877/2048) (iadd (-280329657/1250000000) (-409989333/2000000000) (imul_py (-1073172059/5000000000) (-2146239803/10000000000) pt204.2 hd19.1 (by norm_num)) (imul_nx (-48146569/5000000000) (48146569/5000000000) pt204.1 hd19.2 (by norm_num)) (by norm_num))
  have hc19 : (-2447026399/2500000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-9745308933/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc19r; exact hc19r
  have hs19 : (-280329657/1250000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-409989333/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs19r; exact hs19r
  have hr19 : (-881849587/5000000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-347180627/2000000000) := imul_px (-881849587/5000000000) (-347180627/2000000000) hp19 hc19 (by norm_num)
  have hi19 : (-404096323/10000000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-45643869/1250000000) := imul_px (-404096323/10000000000) (-45643869/1250000000) hp19 hs19 (by norm_num)
  have hS19 : (-844092281/10000000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (-31580461/2000000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (1480021697/5000000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (740875127/2000000000) := SI_step 18 hI18 hi19 (by norm_num)
  have e1 := imul_nx (65381423/10000000000) (88201049/2500000000) hM hS19 (by norm_num)
  have e2 := imul_nn (2579062467/625000000) (51665910957/10000000000) hT hI19 (by norm_num)
  have e3 := icmul (-16755142153/5000000000) (-6596431913/2000000000) (((19:ℕ)):ℝ) (by positivity) hr19 (by norm_num)
  have hPR : (7820096589/10000000000) ≤ PRe 19 σ t ∧ PRe 19 σ t ≤ (4759138897/2500000000) := iadd (7820096589/10000000000) (4759138897/2500000000) (iadd (8266076179/2000000000) (52018715153/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-1471597407/1250000000) (-220126453/1000000000) hT hS19 (by norm_num)
  have f2 := imul_py (-774156627/5000000000) (-1225642967/10000000000) hM hI19 (by norm_num)
  have f3 := icmul (-7677830137/10000000000) (-867233511/1250000000) (((19:ℕ)):ℝ) (by positivity) hi19 (by norm_num)
  have hPI : (-3609268201/10000000000) ≤ PIm 19 σ t ∧ PIm 19 σ t ≤ (7024878861/10000000000) := isub (-3609268201/10000000000) (7024878861/10000000000) (isub (-10547136289/10000000000) (-163237819/2500000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (149/256) ≤ σ ∧ σ ≤ (75/128) := ⟨h1, h2⟩
  have h2s : (21/128) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (11/64) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (718772391/10000000000) (36858557/500000000) hM hr19 (by norm_num)
  have u2 := imul_px (-1127207751/2000000000) (-5090450319/10000000000) hT hi19 (by norm_num)
  have hY := iadd (-1229316591/2500000000) (-4353279179/10000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-24598780863/10000000000) (-12099829701/5000000000) hT hr19 (by norm_num)
  have v2 := imul_nx (37798829/2500000000) (42224909/2500000000) hM hi19 (by norm_num)
  have hYI := isub (-24767680499/10000000000) (-12175427359/5000000000) v1 v2 (by norm_num)
  have hm := imul_py (-489807129/2000000000) (-301246643/1250000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-1947711219789/10000000000) (-389166768193/2000000000) hm hsq (by norm_num)
  have hwi := imul_nn (22871417999/10000000000) (23971862793/10000000000) hT h2s (by norm_num)
  have g1 := imul_nx (42222238309/1250000000) (171758833477/5000000000) hw hr19 (by norm_num)
  have g2 := imul_px (-484347081/5000000000) (-167030401/2000000000) hwi hi19 (by norm_num)
  have hZ := iadd (33680921231/1000000000) (342682514949/10000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-4227915461/10000000000) (-198512831/500000000) hwi hr19 (by norm_num)
  have g4 := imul_nx (35526153973/5000000000) (78706294219/10000000000) hw hi19 (by norm_num)
  have hZI := isub (-1036677621/125000000) (-37511282283/5000000000) g3 g4 (by norm_num)
  have hPR2 : (2294793913/2000000000) ≤ PRe2 19 σ t ∧ PRe2 19 σ t ≤ (22998182257/10000000000) := PRe2_encl 19 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (512650789/625000000) ≤ PIm2 19 σ t ∧ PIm2 19 σ t ≤ (2384959097/1250000000) := PIm2_encl 19 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (2294793913/2000000000)^2 ≤ PRe2 19 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (512650789/625000000)^2 ≤ PIm2 19 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 19 σ t (149/256) (75/128) (7141/512) (3023053/16777216) (2294793913/2000000000) (512650789/625000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp19.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile5 (σ t : ℝ) (h1 : (75/128) ≤ σ) (h2 : σ ≤ (19/32)) (h3 : (28537/2048) ≤ t) (h4 : t ≤ (57101/4096)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (28537/2048) ≤ t ∧ t ≤ (57101/4096) := ⟨h3, h4⟩
  have hM : (-53/128) ≤ σ - 1 ∧ σ - 1 ≤ (-13/32) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (1389611/2097152) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11177257/16777216) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2r : (9890170545806291259/1024000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (19789698578602091117/2048000000000000000) := imul_nn (9890170545806291259/1024000000000000000) (19789698578602091117/2048000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (1769539/524288) (1771965/524288) hx2r (by norm_num)
  have hd2 := dtrig _ (6917/2048) (1213/524288) (by norm_num) hx2
  have hc2r : (-9728569833/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4858865721/5000000000) := cos_encl2 _ (6917/2048) (isub (-9728569833/10000000000) (-4858865721/5000000000) (imul_py (-194463273/200000000) (-77785101/80000000) pt78.1 hd2.1 (by norm_num)) (imul_nx (-5406183/10000000000) (5406183/10000000000) pt78.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-294897363/1250000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-462836271/2000000000) := sin_encl2 _ (6917/2048) (iadd (-294897363/1250000000) (-462836271/2000000000) (imul_py (-2336683257/10000000000) (-1168338501/5000000000) pt78.2 hd2.1 (by norm_num)) (imul_nx (-22495647/10000000000) (22495647/10000000000) pt78.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-9728569833/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-4858865721/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-294897363/1250000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-462836271/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-6481333093/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-6439145329/10000000000) := imul_px (-6481333093/10000000000) (-6439145329/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (-314344751/2000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-1533418591/10000000000) := imul_px (-314344751/2000000000) (-1533418591/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (3518666907/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (3560854671/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-314344751/2000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-1533418591/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (4369171/8388608) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4406835/8388608) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3r : (15675549440847629293/1024000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (62731860295288511899/4096000000000000000) := imul_nn (15675549440847629293/1024000000000000000) (62731860295288511899/4096000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (1437483/524288) (1441493/524288) hx3r (by norm_num)
  have hd3 := dtrig _ (5623/2048) (2005/524288) (by norm_num) hx3
  have hc3r : (-9240913183/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2302836027/2500000000) := cos_encl2 _ (5623/2048) (isub (-9240913183/10000000000) (-2302836027/2500000000) (imul_py (-9226162379/10000000000) (-144157733/156250000) pt81.1 hd3.1 (by norm_num)) (imul_px (-3687701/2500000000) (3687701/2500000000) pt81.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (3821880483/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (1946237349/5000000000) := sin_encl2 _ (5623/2048) (iadd (3821880483/10000000000) (1946237349/5000000000) (imul_nn (3857163487/10000000000) (1928595847/5000000000) pt81.2 hd3.1 (by norm_num)) (imul_nx (-8820751/2500000000) (8820751/2500000000) pt81.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-9240913183/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-2302836027/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (3821880483/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (1946237349/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-2427290657/5000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-2398844811/5000000000) := imul_px (-2427290657/5000000000) (-2398844811/5000000000) hp3 hc3 (by norm_num)
  have hi3 : (995305143/5000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (1022427901/5000000000) := imul_nn (995305143/5000000000) (1022427901/5000000000) hp3 hs3 (by norm_num)
  have hS3 : (-1335914407/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-1236834951/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (418886531/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (511437211/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (7366253/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (7446471/16777216) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4r : (19780341091625852223/1024000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (3957939715717882939/204800000000000000) := imul_nn (19780341091625852223/1024000000000000000) (3957939715717882939/204800000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (61215/131072) (62433/131072) hx4r (by norm_num)
  have hd4 := dtrig _ (483/1024) (609/131072) (by norm_num) hx4
  have hc4r : (4443427533/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (558073453/625000000) := cos_encl2 _ (483/1024) (isub (4443427533/5000000000) (558073453/625000000) (imul_nn (8907967079/10000000000) (1781612647/2000000000) pt84.1 hd4.1 (by norm_num)) (imul_px (-21112013/10000000000) (21112013/10000000000) pt84.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (2251196713/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (2292610783/5000000000) := sin_encl2 _ (483/1024) (iadd (2251196713/5000000000) (2292610783/5000000000) (imul_nn (1135945743/2500000000) (227191601/500000000) pt84.2 hd4.1 (by norm_num)) (imul_px (-20694773/5000000000) (20694773/5000000000) pt84.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (4443427533/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (558073453/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (2251196713/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (2292610783/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (1950944149/5000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (396316317/1000000000) := imul_nn (1950944149/5000000000) (396316317/1000000000) hp4 hc4 (by norm_num)
  have hi4 : (494208471/2500000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (508781067/2500000000) := imul_nn (494208471/2500000000) (508781067/2500000000) hp4 hs4 (by norm_num)
  have hS4 : (2565973891/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (2726328219/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (479144083/2000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (2546561479/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (6452177/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3266911/8388608) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5r : (45928529707105286679/2048000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (9190051423795036399/409600000000000000) := imul_nn (45928529707105286679/2048000000000000000) (9190051423795036399/409600000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3750213/1048576) (3761851/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (917/256) (5819/1048576) (by norm_num) hx5
  have hc5r : (-9069306843/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2255462271/2500000000) := cos_encl2 _ (917/256) (isub (-9069306843/10000000000) (-2255462271/2500000000) (imul_py (-9045647607/10000000000) (-56534427/62500000) pt87.1 hd5.1 (by norm_num)) (imul_nx (-5914809/2500000000) (5914809/2500000000) pt87.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-2156780323/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-842619721/2000000000) := sin_encl2 _ (917/256) (iadd (-2156780323/5000000000) (-842619721/2000000000) (imul_py (-85267249/200000000) (-4263296801/10000000000) pt87.2 hd5.1 (by norm_num)) (imul_nx (-12549549/2500000000) (12549549/2500000000) pt87.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-9069306843/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-2255462271/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-2156780323/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-842619721/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-3532006537/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-3469620177/10000000000) := imul_px (-3532006537/10000000000) (-3469620177/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (-1679899541/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-1620272273/10000000000) := imul_px (-1679899541/10000000000) (-1620272273/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (-483016323/5000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-371645979/5000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (357910437/5000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (463144603/5000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (5790185/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (5871811/16777216) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6r : (51131439973334351977/2048000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (20462251490488397689/819200000000000000) := imul_nn (51131439973334351977/2048000000000000000) (20462251490488397689/819200000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (6414103/1048576) (6426857/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (3135/512) (6377/1048576) (by norm_num) hx6
  have hc6r : (39448689/40000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (988174957/1000000000) := cos_encl2 _ (3135/512) (isub (39448689/40000000) (988174957/1000000000) (imul_nn (2467967407/2500000000) (308501631/312500000) pt90.1 hd6.1 (by norm_num)) (imul_nx (-4848689/5000000000) (4848689/5000000000) pt90.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-1654586379/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-383620379/2500000000) := sin_encl2 _ (3135/512) (iadd (-1654586379/10000000000) (-383620379/2500000000) (imul_py (-398637173/2500000000) (-1594519203/10000000000) pt90.2 hd6.1 (by norm_num)) (imul_px (-60037687/10000000000) (60037687/10000000000) pt90.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (39448689/40000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (988174957/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-1654586379/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-383620379/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (3403651823/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (3458485951/10000000000) := imul_nn (3403651823/10000000000) (3458485951/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (-579084069/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-529583207/10000000000) := imul_px (-579084069/10000000000) (-529583207/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (2437619177/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (2715193993/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (27347361/2000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (396705999/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (1320939/4194304) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (1341175/4194304) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7r : (55530437923564813523/2048000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (27778353855314576151/1024000000000000000) := imul_nn (55530437923564813523/2048000000000000000) (27778353855314576151/1024000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (259749/131072) (261467/131072) hx7r (by norm_num)
  have hd7 := dtrig _ (509/256) (859/131072) (by norm_num) hx7
  have hc7r : (-822906889/2000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1997316011/5000000000) := cos_encl2 _ (509/256) (isub (-822906889/2000000000) (-1997316011/5000000000) (imul_py (-4054626771/10000000000) (-253408731/625000000) pt93.1 hd7.1 (by norm_num)) (imul_px (-29953837/5000000000) (29953837/5000000000) pt93.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (9114347089/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (9167688607/10000000000) := sin_encl2 _ (509/256) (iadd (9114347089/10000000000) (9167688607/10000000000) (imul_nn (4570459847/5000000000) (4570558001/5000000000) pt93.2 hd7.1 (by norm_num)) (imul_nx (-5314521/2000000000) (5314521/2000000000) pt93.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-822906889/2000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-1997316011/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (9114347089/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (9167688607/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-263133561/2000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-629027513/5000000000) := imul_px (-263133561/2000000000) (-629027513/5000000000) hp7 hc7 (by norm_num)
  have hi7 : (574087931/2000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (366433703/1250000000) := imul_nn (574087931/2000000000) (366433703/1250000000) hp7 hs7 (by norm_num)
  have hS7 : (280487843/2500000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (1457138967/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (150358823/500000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (3328175623/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (4881013/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (4960961/16777216) := rpow_mid 8 (by norm_num) rp19 rp20 h1 h2
  have hx8r : (59341023274890797837/2048000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (118738191471511192427/4096000000000000000) := imul_nn (59341023274890797837/2048000000000000000) (118738191471511192427/4096000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (2014399/524288) (2021697/524288) hx8r (by norm_num)
  have hd8 := dtrig _ (7883/2048) (3649/524288) (by norm_num) hx8
  have hc8r : (-764494253/1000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-472142843/625000000) := cos_encl2 _ (7883/2048) (isub (-764494253/1000000000) (-472142843/625000000) (imul_py (-7599706043/10000000000) (-303980879/400000000) pt96.1 hd8.1 (by norm_num)) (imul_nx (-45236487/10000000000) (45236487/10000000000) pt96.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-6552467763/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-161163093/250000000) := sin_encl2 _ (7883/2048) (iadd (-6552467763/10000000000) (-161163093/250000000) (imul_py (-6499574453/10000000000) (-649941703/1000000000) pt96.2 hd8.1 (by norm_num)) (imul_nx (-5289331/1000000000) (5289331/1000000000) pt96.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-764494253/1000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-472142843/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-6552467763/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-161163093/250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-2260581359/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-1098888089/5000000000) := imul_px (-2260581359/10000000000) (-1098888089/5000000000) hp8 hc8 (by norm_num)
  have hi8 : (-1937540593/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-1831537/9765625) := imul_px (-1937540593/10000000000) (-1831537/9765625) hp8 hs8 (by norm_num)
  have hS8 : (-1138629987/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-740637211/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (1069635867/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (290536347/2000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (142229/524288) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (4630135/16777216) := rpow_mid 9 (by norm_num) rp22 rp23 h1 h2
  have hx9r : (15675549440854249877/512000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (125463720590526375211/4096000000000000000) := imul_nn (15675549440854249877/512000000000000000) (125463720590526375211/4096000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (5749751/1048576) (5765129/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (11245/2048) (7689/1048576) (by norm_num) hx9
  have hc9r : (696853381/1000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (7073154051/10000000000) := cos_encl2 _ (11245/2048) (isub (696853381/1000000000) (7073154051/10000000000) (imul_nn (7020749551/10000000000) (702093831/1000000000) pt99.1 hd9.1 (by norm_num)) (imul_nx (-52215741/10000000000) (52215741/10000000000) pt99.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-717232757/1000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-282766793/400000000) := sin_encl2 _ (11245/2048) (iadd (-717232757/1000000000) (-282766793/400000000) (imul_py (-356042221/500000000) (-284826119/400000000) pt99.2 hd9.1 (by norm_num)) (imul_px (-1029663/200000000) (1029663/200000000) pt99.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (696853381/1000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (7073154051/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-717232757/1000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-282766793/400000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (1890425863/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (97601587/500000000) := imul_nn (1890425863/10000000000) (97601587/500000000) hp9 hc9 (by norm_num)
  have hi9 : (-395880281/2000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-191772643/1000000000) := imul_px (-395880281/2000000000) (-191772643/1000000000) hp9 hs9 (by norm_num)
  have hS9 : (187948969/2500000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (1211394529/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-454882769/5000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-93008939/2000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2137665/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (1088235/4194304) := rpow_mid 10 (by norm_num) rp25 rp26 h1 h2
  have hx10r : (6570887079874438007/204800000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (65739955697551977369/2048000000000000000) := imul_nn (6570887079874438007/204800000000000000) (65739955697551977369/2048000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (700951/1048576) (717289/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (1385/2048) (8169/1048576) (by norm_num) hx10
  have hc10r : (1937533267/2500000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (7847890167/10000000000) := cos_encl2 _ (1385/2048) (isub (1937533267/2500000000) (7847890167/10000000000) (imul_nn (7798893279/10000000000) (1949782489/2500000000) pt102.1 hd10.1 (by norm_num)) (imul_px (-48760211/10000000000) (48760211/10000000000) pt102.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (6197929879/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (6319639081/10000000000) := sin_encl2 _ (1385/2048) (iadd (6197929879/10000000000) (6319639081/10000000000) (imul_nn (782336189/1250000000) (782359931/1250000000) pt102.2 hd10.1 (by norm_num)) (imul_px (-60759633/10000000000) (60759633/10000000000) pt102.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (1937533267/2500000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (7847890167/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (6197929879/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (6319639081/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (394992547/2000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (254522227/1250000000) := imul_nn (394992547/2000000000) (254522227/1250000000) hp10 hc10 (by norm_num)
  have hi10 : (394853883/2500000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (819832377/5000000000) := imul_nn (394853883/2500000000) (819832377/5000000000) hp10 hs10 (by norm_num)
  have hS10 : (2726758611/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (649514469/2000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (334824997/5000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (1174620059/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (2020053/8388608) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (2058255/8388608) := rpow_mid 11 (by norm_num) rp28 rp29 h1 h2
  have hx11r : (34214368699910187029/1024000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (136922217972110716563/4096000000000000000) := imul_nn (34214368699910187029/1024000000000000000) (136922217972110716563/4096000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (2093411/1048576) (2110109/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (4105/2048) (8349/1048576) (by norm_num) hx11
  have hc11r : (-4273641429/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-206450011/500000000) := cos_encl2 _ (4105/2048) (isub (-4273641429/10000000000) (-206450011/500000000) (imul_py (-2100693707/5000000000) (-840250847/2000000000) pt105.1 hd11.1 (by norm_num)) (imul_px (-14450803/2000000000) (14450803/2000000000) pt105.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (9040858771/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1138506403/1250000000) := sin_encl2 _ (4105/2048) (iadd (9040858771/10000000000) (1138506403/1250000000) (imul_nn (9074311171/10000000000) (1134324853/1250000000) pt105.2 hd11.1 (by norm_num)) (imul_nx (-83631/25000000) (83631/25000000) pt105.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-4273641429/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-206450011/500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (9040858771/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (1138506403/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-1048593979/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-248575189/2500000000) := imul_px (-1048593979/10000000000) (-248575189/2500000000) hp11 hc11 (by norm_num)
  have hi11 : (217712091/1000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (279347479/1250000000) := imul_nn (217712091/1000000000) (279347479/1250000000) hp11 hs11 (by norm_num)
  have hS11 : (209770579/1250000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (2253271589/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (355846363/1250000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (3409399891/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (1918341/8388608) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (3911897/16777216) := rpow_mid 12 (by norm_num) rp31 rp32 h1 h2
  have hx12r : (70911781064973416831/2048000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (141890654609595579193/4096000000000000000) := imul_nn (70911781064973416831/2048000000000000000) (141890654609595579193/4096000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (3364841/1048576) (3382295/1048576) hx12r (by norm_num)
  have hd12 := dtrig _ (6589/2048) (8727/1048576) (by norm_num) hx12
  have hc12r : (-9977660559/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9964727893/10000000000) := cos_encl2 _ (6589/2048) (isub (-9977660559/10000000000) (-9964727893/10000000000) (imul_py (-99713669/100000000) (-623188847/625000000) pt108.1 hd12.1 (by norm_num)) (imul_nx (-6293659/10000000000) (6293659/10000000000) pt108.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-167838261/2000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-673187407/10000000000) := sin_encl2 _ (6589/2048) (iadd (-167838261/2000000000) (-673187407/10000000000) (imul_py (-189050613/2500000000) (-37808813/500000000) pt108.2 hd12.1 (by norm_num)) (imul_nx (-82988853/10000000000) (82988853/10000000000) pt108.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-9977660559/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-9964727893/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-167838261/2000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-673187407/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-1163231743/5000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-569693627/2500000000) := imul_px (-1163231743/5000000000) (-569693627/2500000000) hp12 hc12 (by norm_num)
  have hi12 : (-195671913/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-76973617/5000000000) := imul_px (-195671913/10000000000) (-76973617/5000000000) hp12 hs12 (by norm_num)
  have hS12 : (-324149427/5000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-25502919/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (2651098991/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (3255452657/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (3658607/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (3732665/16777216) := rpow_mid 13 (by norm_num) rp34 rp35 h1 h2
  have hx13r : (73195959813853113663/2048000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (14646117326046221543/409600000000000000) := imul_nn (73195959813853113663/2048000000000000000) (14646117326046221543/409600000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (4533871/1048576) (4552081/1048576) hx13r (by norm_num)
  have hd13 := dtrig _ (8873/2048) (9105/1048576) (by norm_num) hx13
  have hc13r : (-1894317169/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3627210439/10000000000) := cos_encl2 _ (8873/2048) (isub (-1894317169/5000000000) (-3627210439/10000000000) (imul_py (-3707992283/10000000000) (-1853926247/5000000000) pt111.1 hd13.1 (by norm_num)) (imul_nx (-16128411/2000000000) (16128411/2000000000) pt111.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-9319327773/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1156822893/1250000000) := sin_encl2 _ (8873/2048) (iadd (-9319327773/10000000000) (-1156822893/1250000000) (imul_py (-9287130517/10000000000) (-23216951/25000000) pt111.2 hd13.1 (by norm_num)) (imul_nx (-4024657/1250000000) (4024657/1250000000) pt111.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-1894317169/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-3627210439/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-9319327773/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-1156822893/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-210727793/2500000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-790985673/10000000000) := imul_px (-210727793/2500000000) (-790985673/10000000000) hp13 hc13 (by norm_num)
  have hi13 : (-1036701459/5000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-1009073337/5000000000) := imul_px (-1036701459/5000000000) (-1009073337/5000000000) hp13 hs13 (by norm_num)
  have hS13 : (-745605013/5000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-51030537/625000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (577696073/10000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (1237305983/10000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (437639/2097152) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (3574051/16777216) := rpow_mid 14 (by norm_num) rp37 rp38 h1 h2
  have hx14r : (941384737690048123/25600000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (18836601572301486919/512000000000000000) := imul_nn (941384737690048123/25600000000000000) (18836601572301486919/512000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (702141/131072) (704451/131072) hx14r (by norm_num)
  have hd14 := dtrig _ (10989/2048) (1155/131072) (by norm_num) hx14
  have hc14r : (46938757/78125000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (768542697/1250000000) := cos_encl2 _ (10989/2048) (isub (46938757/78125000) (768542697/1250000000) (imul_nn (3039066619/5000000000) (3039184617/5000000000) pt114.1 hd14.1 (by norm_num)) (imul_nx (-34986171/5000000000) (34986171/5000000000) pt114.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-1998545281/2500000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3943374123/5000000000) := sin_encl2 _ (10989/2048) (iadd (-1998545281/2500000000) (-3943374123/5000000000) (imul_py (-3970309417/5000000000) (-992538817/1250000000) pt114.2 hd14.1 (by norm_num)) (imul_px (-5356229/1000000000) (5356229/1000000000) pt114.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (46938757/78125000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (768542697/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-1998545281/2500000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-3943374123/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (626899129/5000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (654890727/5000000000) := imul_nn (626899129/5000000000) (654890727/5000000000) hp14 hc14 (by norm_num)
  have hi14 : (-1703000727/10000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-1645826633/10000000000) := imul_px (-1703000727/10000000000) (-1645826633/10000000000) hp14 hs14 (by norm_num)
  have hS14 : (-29676471/1250000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (246646431/5000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-562652327/5000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (-8170413/200000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (3360589/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (1716225/8388608) := rpow_mid 15 (by norm_num) rp40 rp41 h1 h2
  have hx15r : (77279628588826970527/2048000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (604032713020266959/16000000000000000) := imul_nn (77279628588826970527/2048000000000000000) (604032713020266959/16000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 6 (36647/1048576) (55513/1048576) hx15r (by norm_num)
  have hd15 := dtrig _ (45/1024) (9433/1048576) (by norm_num) hx15
  have hc15r : (9985989297/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1998859531/2000000000) := cos_encl2 _ (45/1024) (isub (9985989297/10000000000) (1998859531/2000000000) (imul_nn (199798827/200000000) (4995172801/5000000000) pt117.1 hd15.1 (by norm_num)) (imul_px (-3952053/10000000000) (3952053/10000000000) pt117.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (349420669/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (529184943/10000000000) := sin_encl2 _ (45/1024) (iadd (349420669/10000000000) (529184943/10000000000) (imul_nn (439293917/10000000000) (87862339/2000000000) pt117.2 hd15.1 (by norm_num)) (imul_px (-2808539/312500000) (2808539/312500000) pt117.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (9985989297/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (1998859531/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (349420669/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (529184943/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (2000260697/10000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (511183247/2500000000) := imul_nn (2000260697/10000000000) (511183247/2500000000) hp15 hc15 (by norm_num)
  have hi15 : (13998261/2000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (13533241/1250000000) := imul_nn (13998261/2000000000) (13533241/1250000000) hp15 hs15 (by norm_num)
  have hS15 : (1762848929/10000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (50760517/200000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-1055313349/10000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-150127361/5000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (404281/2097152) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (1652537/8388608) := rpow_mid 16 (by norm_num) rp43 rp44 h1 h2
  have hx16r : (39560682183264917077/1024000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (39579397157166210069/1024000000000000000) := imul_nn (39560682183264917077/1024000000000000000) (39579397157166210069/1024000000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (61215/65536) (62433/65536) hx16r (by norm_num)
  have hd16 := dtrig _ (483/512) (609/65536) (by norm_num) hx16
  have hc16r : (5795237783/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (2972972487/5000000000) := cos_encl2 _ (483/512) (isub (5795237783/10000000000) (2972972487/5000000000) (imul_nn (9172601/15625000) (5870718117/10000000000) pt120.1 hd16.1 (by norm_num)) (imul_px (-75226857/10000000000) (75226857/10000000000) pt120.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (2010111203/2500000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (4074951421/5000000000) := sin_encl2 _ (483/512) (iadd (2010111203/2500000000) (4074951421/5000000000) (imul_nn (8094999063/10000000000) (8095348591/10000000000) pt120.2 hd16.1 (by norm_num)) (imul_px (-54554251/10000000000) (54554251/10000000000) pt120.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (5795237783/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (2972972487/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (2010111203/2500000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (4074951421/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (17455999/156250000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (292834463/2500000000) := imul_nn (17455999/156250000) (292834463/2500000000) hp16 hc16 (by norm_num)
  have hi16 : (775003211/5000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (1605512619/10000000000) := imul_nn (775003211/5000000000) (1605512619/10000000000) hp16 hs16 (by norm_num)
  have hS16 : (576006573/2000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (1854681851/5000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (494693073/10000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (1305257897/10000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (3119899/16777216) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (3189731/16777216) := rpow_mid 17 (by norm_num) rp46 rp47 h1 h2
  have hx17r : (20212852299826352803/512000000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (161779315159005095211/4096000000000000000) := imul_nn (20212852299826352803/512000000000000000) (161779315159005095211/4096000000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (1865533/1048576) (1885379/1048576) hx17r (by norm_num)
  have hd17 := dtrig _ (3663/2048) (9923/1048576) (by norm_num) hx17
  have hc17r : (-70406351/312500000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2068110753/10000000000) := cos_encl2 _ (3663/2048) (isub (-70406351/312500000) (-2068110753/10000000000) (imul_py (-1080302683/5000000000) (-2160508619/10000000000) pt123.1 hd17.1 (by norm_num)) (imul_px (-46198933/5000000000) (46198933/5000000000) pt123.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (9742916019/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (9784246173/10000000000) := sin_encl2 _ (3663/2048) (iadd (9742916019/10000000000) (9784246173/10000000000) (imul_nn (4881681249/5000000000) (4881899847/5000000000) pt123.2 hd17.1 (by norm_num)) (imul_nx (-20446479/10000000000) (20446479/10000000000) pt123.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (-70406351/312500000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-2068110753/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (9742916019/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (9784246173/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (-85669449/2000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-384586851/10000000000) := imul_px (-85669449/2000000000) (-384586851/10000000000) hp17 hc17 (by norm_num)
  have hi17 : (1811797257/10000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (930104057/5000000000) := imul_nn (1811797257/10000000000) (930104057/5000000000) hp17 hs17 (by norm_num)
  have hS17 : (122584281/500000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (3324776851/10000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (230649033/1000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (3165466011/10000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (3015793/16777216) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (24099/131072) := rpow_mid 18 (by norm_num) rp49 rp50 h1 h2
  have hx18r : (10310317356882000911/256000000000000000) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (8252155887384001153/204800000000000000) := imul_nn (10310317356882000911/256000000000000000) (8252155887384001153/204800000000000000) hT hL18 (by norm_num)
  have hx18 := ared 6 (2700393/1048576) (2720663/1048576) hx18r (by norm_num)
  have hd18 := dtrig _ (2647/1024) (10135/1048576) (by norm_num) hx18
  have hc18r : (-1708292099/2000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4219466329/5000000000) := cos_encl2 _ (2647/1024) (isub (-1708292099/2000000000) (-4219466329/5000000000) (imul_py (-4245197437/5000000000) (-8489998279/10000000000) pt126.1 hd18.1 (by norm_num)) (imul_px (-51065621/10000000000) (51065621/10000000000) pt126.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18r : (1040196667/2000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1341339441/2500000000) := sin_encl2 _ (2647/1024) (iadd (1040196667/2000000000) (1341339441/2500000000) (imul_nn (1056609431/2000000000) (660411743/1250000000) pt126.2 hd18.1 (by norm_num)) (imul_nx (-4103191/500000000) (4103191/500000000) pt126.1 hd18.2 (by norm_num)) (by norm_num))
  have hc18 : (-1708292099/2000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-4219466329/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc18r; exact hc18r
  have hs18 : (1040196667/2000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (1341339441/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs18r; exact hs18r
  have hr18 : (-1570439579/10000000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-758471311/5000000000) := imul_px (-1570439579/10000000000) (-758471311/5000000000) hp18 hc18 (by norm_num)
  have hi18 : (467452083/5000000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (493239429/5000000000) := imul_nn (467452083/5000000000) (493239429/5000000000) hp18 hs18 (by norm_num)
  have hS18 : (881246041/10000000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (1807834229/10000000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (50646789/156250000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (4151944869/10000000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (730129/4194304) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (2988481/16777216) := rpow_mid 19 (by norm_num) rp52 rp53 h1 h2
  have hx19r : (84025455148445844963/2048000000000000000) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (21016301268679256617/512000000000000000) := imul_nn (84025455148445844963/2048000000000000000) (21016301268679256617/512000000000000000) hT hL19 (by norm_num)
  have hx19 := ared 6 (872661/262144) (877867/262144) hx19r (by norm_num)
  have hd19 := dtrig _ (3419/1024) (2603/262144) (by norm_num) hx19
  have hc19r : (-9825505913/10000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9786098731/10000000000) := cos_encl2 _ (3419/1024) (isub (-9825505913/10000000000) (-9786098731/10000000000) (imul_py (-9806044037/10000000000) (-9805560607/10000000000) pt129.1 hd19.1 (by norm_num)) (imul_nx (-4865469/2500000000) (4865469/2500000000) pt129.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19r : (-411469047/2000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1862507301/10000000000) := sin_encl2 _ (3419/1024) (iadd (-411469047/2000000000) (-1862507301/10000000000) (imul_py (-1959974581/10000000000) (-391975591/2000000000) pt129.2 hd19.1 (by norm_num)) (imul_nx (-48685327/5000000000) (48685327/5000000000) pt129.1 hd19.2 (by norm_num)) (by norm_num))
  have hc19 : (-9825505913/10000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-9786098731/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc19r; exact hc19r
  have hs19 : (-411469047/2000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-1862507301/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs19r; exact hs19r
  have hr19 : (-437547829/2500000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-1703528041/10000000000) := imul_px (-437547829/2500000000) (-1703528041/10000000000) hp19 hc19 (by norm_num)
  have hi19 : (-91617363/2500000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-162109207/5000000000) := imul_px (-91617363/2500000000) (-162109207/5000000000) hp19 hs19 (by norm_num)
  have hS19 : (-34757811/400000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (26076547/2500000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (718731261/2500000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (765545291/2000000000) := SI_step 18 hI18 hi19 (by norm_num)
  have hL20 := logb20
  have hp20 : (2832911/16777216) ≤ (((20:ℕ)):ℝ)^(-σ) ∧ (((20:ℕ)):ℝ)^(-σ) ≤ (90625/524288) := rpow_mid 20 (by norm_num) rp73 rp74 h1 h2
  have hx20r : (85489211890383359313/2048000000000000000) ≤ t * Real.log (((20:ℕ)):ℝ) ∧ t * Real.log (((20:ℕ)):ℝ) ≤ (171059308552257602587/4096000000000000000) := imul_nn (85489211890383359313/2048000000000000000) (171059308552257602587/4096000000000000000) hT hL20 (by norm_num)
  have hx20 := ared 6 (530011/131072) (532645/131072) hx20r (by norm_num)
  have hd20 := dtrig _ (4151/1024) (1317/131072) (by norm_num) hx20
  have hc20r : (-6200178907/10000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-604095173/1000000000) := cos_encl2 _ (4151/1024) (isub (-6200178907/10000000000) (-604095173/1000000000) (imul_py (-6120719807/10000000000) (-612041083/1000000000) pt132.1 hd20.1 (by norm_num)) (imul_nx (-794591/100000000) (794591/100000000) pt132.2 hd20.2 (by norm_num)) (by norm_num))
  have hs20r : (-796952101/1000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7846120893/10000000000) := sin_encl2 _ (4151/1024) (iadd (-796952101/1000000000) (-7846120893/10000000000) (imul_py (-988502569/1250000000) (-7907621351/10000000000) pt132.2 hd20.1 (by norm_num)) (imul_nx (-30750229/5000000000) (30750229/5000000000) pt132.1 hd20.2 (by norm_num)) (by norm_num))
  have hc20 : (-6200178907/10000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ≤ (-604095173/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc20r; exact hc20r
  have hs20 : (-796952101/1000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ≤ (-7846120893/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs20r; exact hs20r
  have hr20 : (-535861219/5000000000) ≤ rr 20 σ t ∧ rr 20 σ t ≤ (-1020042813/10000000000) := imul_px (-535861219/5000000000) (-1020042813/10000000000) hp20 hc20 (by norm_num)
  have hi20 : (-4304873/31250000) ≤ ii 20 σ t ∧ ii 20 σ t ≤ (-1324854027/10000000000) := imul_px (-4304873/31250000) (-1324854027/10000000000) hp20 hs20 (by norm_num)
  have hS20 : (-1940667713/10000000000) ≤ SR 20 σ t ∧ SR 20 σ t ≤ (-7325893/80000000) := SR_step 19 hS19 hr20 (by norm_num)
  have hI20 : (374341421/2500000000) ≤ SI 20 σ t ∧ SI 20 σ t ≤ (625718107/2500000000) := SI_step 19 hI19 hi20 (by norm_num)
  have hL21 := logb21
  have hp21 : (2752021/16777216) ≤ (((21:ℕ)):ℝ)^(-σ) ∧ (((21:ℕ)):ℝ)^(-σ) ≤ (2818269/16777216) := rpow_mid 21 (by norm_num) rp76 rp77 h1 h2
  have hx21r : (86881536805286440297/2048000000000000000) ≤ t * Real.log (((21:ℕ)):ℝ) ∧ t * Real.log (((21:ℕ)):ℝ) ≤ (1086532973228102477/25600000000000000) := imul_nn (86881536805286440297/2048000000000000000) (1086532973228102477/25600000000000000) hT hL21 (by norm_num)
  have hx21 := ared 6 (4952641/1048576) (4974015/1048576) hx21r (by norm_num)
  have hd21 := dtrig _ (4847/1024) (10687/1048576) (by norm_num) hx21
  have hc21r : (108171521/10000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (155987899/5000000000) := cos_encl2 _ (4847/1024) (isub (108171521/10000000000) (155987899/5000000000) (imul_nn (210068203/10000000000) (52519779/2500000000) pt135.1 hd21.1 (by norm_num)) (imul_nx (-50948341/5000000000) (50948341/5000000000) pt135.2 hd21.2 (by norm_num)) (by norm_num))
  have hs21r : (-1999986841/2000000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4997566361/5000000000) := sin_encl2 _ (4847/1024) (iadd (-1999986841/2000000000) (-4997566361/5000000000) (imul_py (-1999558619/2000000000) (-1249659229/1250000000) pt135.2 hd21.1 (by norm_num)) (imul_px (-214111/1000000000) (214111/1000000000) pt135.1 hd21.2 (by norm_num)) (by norm_num))
  have hc21 : (108171521/10000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ≤ (155987899/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc21r; exact hc21r
  have hs21 : (-1999986841/2000000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ≤ (-4997566361/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs21r; exact hs21r
  have hr21 : (4435931/2500000000) ≤ rr 21 σ t ∧ rr 21 σ t ≤ (10481259/2000000000) := imul_nn (4435931/2500000000) (10481259/2000000000) hp21 hc21 (by norm_num)
  have hi21 : (-839904087/5000000000) ≤ ii 21 σ t ∧ ii 21 σ t ≤ (-327906789/2000000000) := imul_px (-839904087/5000000000) (-327906789/2000000000) hp21 hs21 (by norm_num)
  have hS21 : (-1922923989/10000000000) ≤ SR 21 σ t ∧ SR 21 σ t ≤ (-86333033/1000000000) := SR_step 20 hS20 hr21 (by norm_num)
  have hI21 : (-18244249/1000000000) ≤ SI 21 σ t ∧ SI 21 σ t ≤ (863338483/10000000000) := SI_step 20 hI20 hi21 (by norm_num)
  have hL22 := logb22
  have hp22 : (2677047/16777216) ≤ (((22:ℕ)):ℝ)^(-σ) ∧ (((22:ℕ)):ℝ)^(-σ) ≤ (2742487/16777216) := rpow_mid 22 (by norm_num) rp243 rp244 h1 h2
  have hx22r : (88209078491459353301/2048000000000000000) ≤ t * Real.log (((22:ℕ)):ℝ) ∧ t * Real.log (((22:ℕ)):ℝ) ≤ (176501615129264421513/4096000000000000000) := imul_nn (88209078491459353301/2048000000000000000) (176501615129264421513/4096000000000000000) hT hL22 (by norm_num)
  have hx22 := ared 6 (2816245/524288) (2827019/524288) hx22r (by norm_num)
  have hd22 := dtrig _ (5511/1024) (5387/524288) (by norm_num) hx22
  have hc22r : (3062312207/5000000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (3143048059/5000000000) := cos_encl2 _ (5511/1024) (isub (3062312207/5000000000) (3143048059/5000000000) (imul_nn (6205196481/10000000000) (6205524051/10000000000) pt138.1 hd22.1 (by norm_num)) (imul_nx (-80572067/10000000000) (80572067/10000000000) pt138.2 hd22.2 (by norm_num)) (by norm_num))
  have hs22r : (-3952705419/5000000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-243046087/312500000) := sin_encl2 _ (5511/1024) (iadd (-3952705419/5000000000) (-243046087/312500000) (imul_py (-7841649779/10000000000) (-7841235843/10000000000) pt138.2 hd22.1 (by norm_num)) (imul_px (-63761059/10000000000) (63761059/10000000000) pt138.1 hd22.2 (by norm_num)) (by norm_num))
  have hc22 : (3062312207/5000000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ≤ (3143048059/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc22r; exact hc22r
  have hs22 : (-3952705419/5000000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ≤ (-243046087/312500000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs22r; exact hs22r
  have hr22 : (977272237/10000000000) ≤ rr 22 σ t ∧ rr 22 σ t ≤ (1027556473/10000000000) := imul_nn (977272237/10000000000) (1027556473/10000000000) hp22 hc22 (by norm_num)
  have hi22 : (-646128847/5000000000) ≤ ii 22 σ t ∧ ii 22 σ t ≤ (-1241008373/10000000000) := imul_px (-646128847/5000000000) (-1241008373/10000000000) hp22 hs22 (by norm_num)
  have hS22 : (-118206469/1250000000) ≤ SR 22 σ t ∧ SR 22 σ t ≤ (164226143/10000000000) := SR_step 21 hS21 hr22 (by norm_num)
  have hI22 : (-184337523/1250000000) ≤ SI 22 σ t ∧ SI 22 σ t ≤ (-37766989/1000000000) := SI_step 21 hI21 hi22 (by norm_num)
  have hL23 := logb23
  have hp23 : (2607315/16777216) ≤ (((23:ℕ)):ℝ)^(-σ) ∧ (((23:ℕ)):ℝ)^(-σ) ≤ (1335989/8388608) := rpow_mid 23 (by norm_num) rp245 rp246 h1 h2
  have hx23r : (44738799219971607311/1024000000000000000) ≤ t * Real.log (((23:ℕ)):ℝ) ∧ t * Real.log (((23:ℕ)):ℝ) ≤ (179039855223821613747/4096000000000000000) := imul_nn (44738799219971607311/1024000000000000000) (179039855223821613747/4096000000000000000) hT hL23 (by norm_num)
  have hx23 := ared 6 (3141071/524288) (3151921/524288) hx23r (by norm_num)
  have hd23 := dtrig _ (12291/2048) (5425/524288) (by norm_num) hx23
  have hc23r : (9576504747/10000000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (9634552143/10000000000) := cos_encl2 _ (12291/2048) (isub (9576504747/10000000000) (9634552143/10000000000) (imul_nn (4802635663/5000000000) (2401446391/2500000000) pt141.1 hd23.1 (by norm_num)) (imul_nx (-28766579/10000000000) (28766579/10000000000) pt141.2 hd23.2 (by norm_num)) (by norm_num))
  have hs23r : (-1439740789/5000000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2680543581/10000000000) := sin_encl2 _ (12291/2048) (iadd (-1439740789/5000000000) (-2680543581/10000000000) (imul_py (-556017399/2000000000) (-694984541/2500000000) pt141.2 hd23.1 (by norm_num)) (imul_px (-99394583/10000000000) (99394583/10000000000) pt141.1 hd23.2 (by norm_num)) (by norm_num))
  have hc23 : (9576504747/10000000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ≤ (9634552143/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc23r; exact hc23r
  have hs23 : (-1439740789/5000000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ≤ (-2680543581/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs23r; exact hs23r
  have hr23 : (1488266257/10000000000) ≤ rr 23 σ t ∧ rr 23 σ t ≤ (153442093/1000000000) := imul_nn (1488266257/10000000000) (153442093/1000000000) hp23 hc23 (by norm_num)
  have hi23 : (-229296429/5000000000) ≤ ii 23 σ t ∧ ii 23 σ t ≤ (-416578143/10000000000) := imul_px (-229296429/5000000000) (-416578143/10000000000) hp23 hs23 (by norm_num)
  have hS23 : (108522901/2000000000) ≤ SR 23 σ t ∧ SR 23 σ t ≤ (1698647073/10000000000) := SR_step 22 hS22 hr23 (by norm_num)
  have hI23 : (-966646521/5000000000) ≤ SI 23 σ t ∧ SI 23 σ t ≤ (-794248033/10000000000) := SI_step 22 hI22 hi23 (by norm_num)
  have e1 := imul_py (-351673027/5000000000) (-110218571/5000000000) hM hS23 (by norm_num)
  have e2 := imul_px (-26951407713/10000000000) (-2766779311/2500000000) hT hI23 (by norm_num)
  have e3 := icmul (34230123911/10000000000) (3529168139/1000000000) (((23:ℕ)):ℝ) (by positivity) hr23 (by norm_num)
  have hPR : (205480317/312500000) ≤ PRe 23 σ t ∧ PRe 23 σ t ≤ (6001031751/2500000000) := iadd (205480317/312500000) (6001031751/2500000000) (iadd (-27654753767/10000000000) (-5643777193/5000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (472552189/625000000) (11840142397/5000000000) hT hS23 (by norm_num)
  have f2 := imul_nx (322663263/10000000000) (800504151/10000000000) hM hI23 (by norm_num)
  have f3 := icmul (-5273817867/5000000000) (-9581297289/10000000000) (((23:ℕ)):ℝ) (by positivity) hi23 (by norm_num)
  have hPI : (8170814081/5000000000) ≤ PIm 23 σ t ∧ PIm 23 σ t ≤ (6781051453/2000000000) := isub (8170814081/5000000000) (6781051453/2000000000) (isub (6760330873/10000000000) (23357621531/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (75/128) ≤ σ ∧ σ ≤ (19/32) := ⟨h1, h2⟩
  have h2s : (11/64) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (3/16) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-635346167/10000000000) (-302304083/5000000000) hM hr23 (by norm_num)
  have u2 := imul_px (-3196546727/5000000000) (-181394813/312500000) hT hi23 (by norm_num)
  have hY := iadd (-7028439621/10000000000) (-3204621091/5000000000) u1 u2 (by norm_num)
  have v1 := imul_nn (20737624109/10000000000) (21390861701/10000000000) hT hr23 (by norm_num)
  have v2 := imul_nx (16923487/1000000000) (94943053/5000000000) hM hi23 (by norm_num)
  have hYI := isub (20547738003/10000000000) (21221626831/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-1229248047/5000000000) (-2380371093/10000000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-486470590979/2500000000) (-1943966791629/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (23949203491/10000000000) (6534690857/2500000000) hT h2s (by norm_num)
  have g1 := imul_py (-74645065663/2500000000) (-28931401807/1000000000) hw hr23 (by norm_num)
  have g2 := imul_px (-1198705023/10000000000) (-997671471/10000000000) hwi hi23 (by norm_num)
  have hZ := iadd (-11991158707/400000000) (-290311689541/10000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (3564279143/10000000000) (4010786569/10000000000) hwi hr23 (by norm_num)
  have g4 := imul_nx (80981407611/10000000000) (89236775461/10000000000) hw hi23 (by norm_num)
  have hZI := isub (-42836248159/5000000000) (-38485310521/5000000000) g3 g4 (by norm_num)
  have hPR2 : (1738767111/2000000000) ≤ PRe2 23 σ t ∧ PRe2 23 σ t ≤ (6616623217/2500000000) := PRe2_encl 23 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (108408143/200000000) ≤ PIm2 23 σ t ∧ PIm2 23 σ t ≤ (23352509203/10000000000) := PIm2_encl 23 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (1738767111/2000000000)^2 ≤ PRe2 23 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (108408143/200000000)^2 ≤ PIm2 23 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 23 σ t (75/128) (19/32) (57101/4096) (1335989/8388608) (1738767111/2000000000) (108408143/200000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp23.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile6 (σ t : ℝ) (h1 : (75/128) ≤ σ) (h2 : σ ≤ (19/32)) (h3 : (57101/4096) ≤ t) (h4 : t ≤ (7141/512)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (57101/4096) ≤ t ∧ t ≤ (7141/512) := ⟨h3, h4⟩
  have hM : (-53/128) ≤ σ - 1 ∧ σ - 1 ≤ (-13/32) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (1389611/2097152) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11177257/16777216) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2r : (19789698578550129207/2048000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (2474882008192457797/256000000000000000) := imul_nn (19789698578550129207/2048000000000000000) (2474882008192457797/256000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (3543503/1048576) (3548721/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (3463/1024) (2609/1048576) (by norm_num) hx2
  have hc2r : (-4859360707/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9706850857/10000000000) := cos_encl2 _ (3463/1024) (isub (-4859360707/5000000000) (-9706850857/10000000000) (imul_py (-9712801169/10000000000) (-4856385551/5000000000) pt153.1 hd2.1 (by norm_num)) (imul_nx (-1184049/2000000000) (1184049/2000000000) pt153.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-2403556077/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1177607581/5000000000) := sin_encl2 _ (3463/1024) (iadd (-2403556077/10000000000) (-1177607581/5000000000) (imul_py (-2379389303/10000000000) (-148711371/625000000) pt153.2 hd2.1 (by norm_num)) (imul_nx (-12083387/5000000000) (12083387/5000000000) pt153.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-4859360707/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-9706850857/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-2403556077/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-1177607581/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-1294954383/2000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-803991957/1250000000) := imul_px (-1294954383/2000000000) (-803991957/1250000000) hp2 hc2 (by norm_num)
  have hi2 : (-1601288557/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-1560608337/10000000000) := imul_px (-1601288557/10000000000) (-1560608337/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (705045617/2000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (446008043/1250000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-1601288557/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-1560608337/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (4369171/8388608) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4406835/8388608) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3r : (31365930147592265489/2048000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (7845190353385321859/512000000000000000) := imul_nn (31365930147592265489/2048000000000000000) (7845190353385321859/512000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (1441065/524288) (1445079/524288) hx3r (by norm_num)
  have hd3 := dtrig _ (5637/2048) (2007/524288) (by norm_num) hx3
  have hc3r : (-9266837869/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-288678831/312500000) := cos_encl2 _ (5637/2048) (isub (-9266837869/10000000000) (-288678831/312500000) (imul_py (-9252314127/10000000000) (-4626123167/5000000000) pt156.1 hd3.1 (by norm_num)) (imul_px (-7261871/5000000000) (7261871/5000000000) pt156.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (3758586483/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (3829450903/10000000000) := sin_encl2 _ (5637/2048) (iadd (3758586483/10000000000) (3829450903/10000000000) (imul_nn (3794004793/10000000000) (3794032593/10000000000) pt156.2 hd3.1 (by norm_num)) (imul_nx (-3541831/1000000000) (3541831/1000000000) pt156.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-9266837869/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-288678831/312500000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (3758586483/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (3829450903/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-4868200477/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-601428593/1250000000) := imul_px (-4868200477/10000000000) (-601428593/1250000000) hp3 hc3 (by norm_num)
  have hi3 : (1957643873/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (402349431/2000000000) := imul_nn (1957643873/10000000000) (402349431/2000000000) hp3 hs3 (by norm_num)
  have hS3 : (-167871549/1250000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-3108411/25000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (89088829/2500000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (225569409/5000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (7366253/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (7446471/16777216) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4r : (39579397157126810379/2048000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (494976401638174499/25600000000000000) := imul_nn (39579397157126810379/2048000000000000000) (494976401638174499/25600000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (499457/1048576) (509183/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (985/2048) (4863/1048576) (by norm_num) hx4
  have hc4r : (8843975077/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (2221745293/2500000000) := cos_encl2 _ (985/2048) (isub (8843975077/10000000000) (2221745293/2500000000) (imul_nn (8865430453/10000000000) (2216381449/2500000000) pt159.1 hd4.1 (by norm_num)) (imul_px (-1340961/625000000) (1340961/625000000) pt159.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (2292556447/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4667394269/10000000000) := sin_encl2 _ (985/2048) (iadd (2292556447/5000000000) (4667394269/10000000000) (imul_nn (925245741/2000000000) (2313139229/5000000000) pt159.2 hd4.1 (by norm_num)) (imul_px (-41115811/10000000000) (41115811/10000000000) pt159.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (8843975077/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (2221745293/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (2292556447/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (4667394269/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (1941530643/5000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (986108893/2500000000) := imul_nn (1941530643/5000000000) (986108893/2500000000) hp4 hc4 (by norm_num)
  have hi4 : (2013152933/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (41431923/200000000) := imul_nn (2013152933/10000000000) (41431923/200000000) hp4 hs4 (by norm_num)
  have hS4 : (1270044447/5000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (675267793/2500000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (2369508249/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (315341871/1250000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (6452177/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3266911/8388608) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5r : (91900514237846268867/4096000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1149299613269826359/51200000000000000) := imul_nn (91900514237846268867/4096000000000000000) (1149299613269826359/51200000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3761099/1048576) (3772469/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (7357/2048) (5685/1048576) (by norm_num) hx5
  have hc5r : (-4512536389/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8977708359/10000000000) := cos_encl2 _ (7357/2048) (isub (-4512536389/5000000000) (-8977708359/10000000000) (imul_py (-9001456717/10000000000) (-450066221/500000000) pt162.1 hd5.1 (by norm_num)) (imul_nx (-23616061/10000000000) (23616061/10000000000) pt162.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-4404692563/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4307023253/10000000000) := sin_encl2 _ (7357/2048) (iadd (-4404692563/10000000000) (-4307023253/10000000000) (imul_py (-2177944959/5000000000) (-2177912949/5000000000) pt162.2 hd5.1 (by norm_num)) (imul_nx (-9760529/2000000000) (9760529/2000000000) pt162.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-4512536389/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-8977708359/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-4404692563/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-4307023253/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-3514779751/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-69052891/200000000) := imul_px (-3514779751/10000000000) (-69052891/200000000) hp5 hc5 (by norm_num)
  have hi5 : (-857695257/5000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-414098447/2500000000) := imul_px (-857695257/5000000000) (-414098447/2500000000) hp5 hs5 (by norm_num)
  have hS5 : (-974690857/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-375786689/5000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (130823547/2000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (43317059/500000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (5790185/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (5871811/16777216) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6r : (102311257452337836221/4096000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (2558990873952779249/102400000000000000) := imul_nn (102311257452337836221/4096000000000000000) (2558990873952779249/102400000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (6426487/1048576) (6439049/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (3141/512) (6281/1048576) (by norm_num) hx6
  have hc6r : (4940512411/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9898917807/10000000000) := cos_encl2 _ (3141/512) (isub (4940512411/5000000000) (9898917807/10000000000) (imul_nn (9889882599/10000000000) (989006003/1000000000) pt165.1 hd6.1 (by norm_num)) (imul_nx (-8857777/10000000000) (8857777/10000000000) pt165.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-1537995481/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-354871367/2500000000) := sin_encl2 _ (3141/512) (iadd (-1537995481/10000000000) (-354871367/2500000000) (imul_py (-73937687/500000000) (-1478727209/10000000000) pt165.2 hd6.1 (by norm_num)) (imul_px (-59241741/10000000000) (59241741/10000000000) pt165.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (4940512411/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (9898917807/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-1537995481/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-354871367/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (3410158259/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (1732247307/5000000000) := imul_nn (3410158259/10000000000) (1732247307/5000000000) hp6 hc6 (by norm_num)
  have hi6 : (-269139373/5000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-9797911/200000000) := imul_px (-269139373/5000000000) (-9797911/200000000) hp6 hs6 (by norm_num)
  have hS6 : (1217733701/5000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (678230309/2500000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (115838989/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (37644563/1000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (1320939/4194304) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (1341175/4194304) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7r : (111113415421154095279/4096000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (3473936093602588191/128000000000000000) := imul_nn (111113415421154095279/4096000000000000000) (3473936093602588191/128000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (1045721/524288) (1052455/524288) hx7r (by norm_num)
  have hd7 := dtrig _ (2049/1024) (3367/524288) (by norm_num) hx7
  have hc7r : (-2114357791/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2055945447/5000000000) := cos_encl2 _ (2049/1024) (isub (-2114357791/5000000000) (-2055945447/5000000000) (imul_py (-2085173119/5000000000) (-2085130119/5000000000) pt168.1 hd7.1 (by norm_num)) (imul_px (-912021/156250000) (912021/156250000) pt168.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (906193643/1000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (9115688143/10000000000) := sin_encl2 _ (2049/1024) (iadd (906193643/1000000000) (9115688143/10000000000) (imul_nn (9088718573/10000000000) (4544453/5000000) pt168.2 hd7.1 (by norm_num)) (imul_nx (-26782143/10000000000) (26782143/10000000000) pt168.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-2114357791/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-2055945447/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (906193643/1000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (9115688143/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-338044621/2500000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-1294984113/10000000000) := imul_px (-338044621/2500000000) (-1294984113/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (2853933631/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (1457420951/5000000000) := imul_nn (2853933631/10000000000) (1457420951/5000000000) hp7 hs7 (by norm_num)
  have hS7 : (541644459/5000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (1417937123/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (148488631/500000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (822821883/2500000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (4881013/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (4960961/16777216) := rpow_mid 8 (by norm_num) rp19 rp20 h1 h2
  have hx8r : (118738191471406926001/4096000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (14849292049142071507/512000000000000000) := imul_nn (118738191471406926001/4096000000000000000) (14849292049142071507/512000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (4043097/1048576) (4057767/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (7911/2048) (7335/1048576) (by norm_num) hx8
  have hc8r : (-188908139/250000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-373188253/500000000) := cos_encl2 _ (7911/2048) (isub (-188908139/250000000) (-373188253/500000000) (imul_py (-234691787/312500000) (-1877488359/2500000000) pt171.1 hd8.1 (by norm_num)) (imul_nx (-5773547/1250000000) (5773547/1250000000) pt171.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-3327700463/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-102346399/156250000) := sin_encl2 _ (7911/2048) (iadd (-3327700463/5000000000) (-102346399/156250000) (imul_py (-3301433003/5000000000) (-825338057/1250000000) pt171.2 hd8.1 (by norm_num)) (imul_nx (-1313373/250000000) (1313373/250000000) pt171.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-188908139/250000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-373188253/500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-3327700463/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-102346399/156250000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-2234377647/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-135715061/625000000) := imul_px (-2234377647/10000000000) (-135715061/625000000) hp8 hc8 (by norm_num)
  have hi8 : (-39359551/200000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-952823837/5000000000) := imul_px (-39359551/200000000) (-952823837/5000000000) hp8 hs8 (by norm_num)
  have hS8 : (-1151088729/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-753503853/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (100179507/1000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (692819929/5000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (142229/524288) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (4630135/16777216) := rpow_mid 9 (by norm_num) rp22 rp23 h1 h2
  have hx9r : (31365930147605512921/1024000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (15690380706764309651/512000000000000000) := imul_nn (31365930147605512921/1024000000000000000) (15690380706764309651/512000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (2815/512) (5645/1024) hx9r (by norm_num)
  have hd9 := dtrig _ (11275/2048) (15/2048) (by norm_num) hx9
  have hc9r : (7072903689/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (3587943181/5000000000) := cos_encl2 _ (11275/2048) (isub (7072903689/10000000000) (3587943181/5000000000) (imul_nn (3562149739/5000000000) (7124490573/10000000000) pt174.1 hd9.1 (by norm_num)) (imul_nx (-51395789/10000000000) (51395789/10000000000) pt174.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-44183873/62500000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3482434403/5000000000) := sin_encl2 _ (11275/2048) (iadd (-44183873/62500000) (-3482434403/5000000000) (imul_py (-438577397/625000000) (-3508525067/5000000000) pt174.2 hd9.1 (by norm_num)) (imul_px (-3261333/625000000) (3261333/625000000) pt174.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (7072903689/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (3587943181/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-44183873/62500000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-3482434403/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (959369677/5000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (30943493/156250000) := imul_nn (959369677/5000000000) (30943493/156250000) hp9 hc9 (by norm_num)
  have hi9 : (-1951001137/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-94471581/500000000) := imul_px (-1951001137/10000000000) (-94471581/500000000) hp9 hs9 (by norm_num)
  have hS9 : (1228241/16000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (1226879699/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-949206067/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-251895881/5000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2137665/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (1088235/4194304) := rpow_mid 10 (by norm_num) rp25 rp26 h1 h2
  have hx10r : (13147991139499957411/409600000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (8221380074538426129/256000000000000000) := imul_nn (13147991139499957411/409600000000000000) (8221380074538426129/256000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (716867/1048576) (733117/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (177/256) (8125/1048576) (by norm_num) hx10
  have hc10r : (956732903/1250000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (3876453979/5000000000) := cos_encl2 _ (177/256) (isub (956732903/1250000000) (3876453979/5000000000) (imul_nn (7703269959/10000000000) (7703501223/10000000000) pt177.1 hd10.1 (by norm_num)) (imul_px (-9881347/2000000000) (9881347/2000000000) pt177.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (3158164187/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (804487819/1250000000) := sin_encl2 _ (177/256) (iadd (3158164187/5000000000) (804487819/1250000000) (imul_nn (3188009877/5000000000) (1594052793/2500000000) pt177.2 hd10.1 (by norm_num)) (imul_px (-2984569/500000000) (2984569/500000000) pt177.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (956732903/1250000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (3876453979/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (3158164187/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (804487819/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (1950430337/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (402306833/2000000000) := imul_nn (1950430337/10000000000) (402306833/2000000000) hp10 hc10 (by norm_num)
  have hi10 : (321917393/2000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (333965989/2000000000) := imul_nn (321917393/2000000000) (333965989/2000000000) hp10 hs10 (by norm_num)
  have hS10 : (1359040481/5000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (404801733/1250000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (330190449/5000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (1166038183/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (2020053/8388608) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (2058255/8388608) := rpow_mid 11 (by norm_num) rp28 rp29 h1 h2
  have hx11r : (68461108986003139417/2048000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (17123370143059537083/512000000000000000) := imul_nn (68461108986003139417/2048000000000000000) (17123370143059537083/512000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (2109605/1048576) (2126683/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (4137/2048) (8539/1048576) (by norm_num) hx11
  have hc11r : (-35328113/80000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-170766427/400000000) := cos_encl2 _ (4137/2048) (isub (-35328113/80000000) (-170766427/400000000) (imul_py (-4342659397/10000000000) (-4342515403/10000000000) pt180.1 hd11.1 (by norm_num)) (imul_px (-9169341/1250000000) (9169341/1250000000) pt180.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (8972184297/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (4521605611/5000000000) := sin_encl2 _ (4137/2048) (iadd (8972184297/10000000000) (4521605611/5000000000) (imul_nn (9007548419/10000000000) (90078471/100000000) pt180.2 hd11.1 (by norm_num)) (imul_nx (-17682061/5000000000) (17682061/5000000000) pt180.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-35328113/80000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-170766427/400000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (8972184297/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (4521605611/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-270881747/2500000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-1028052667/10000000000) := imul_px (-270881747/2500000000) (-1028052667/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (135036467/625000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (2218870487/10000000000) := imul_nn (135036467/625000000) (2218870487/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (817276987/5000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (2210361197/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (282096437/1000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (338490867/1000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (1918341/8388608) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (3911897/16777216) := rpow_mid 12 (by norm_num) rp31 rp32 h1 h2
  have hx12r : (141890654609491084363/4096000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (17744718386142484913/512000000000000000) := imul_nn (141890654609491084363/4096000000000000000) (17744718386142484913/512000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (845431/262144) (849801/262144) hx12r (by norm_num)
  have hd12 := dtrig _ (3311/1024) (2185/262144) (by norm_num) hx12
  have hc12r : (-9965529453/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-388668/390625) := cos_encl2 _ (3311/1024) (isub (-9965529453/10000000000) (-388668/390625) (imul_py (-9957888081/10000000000) (-2489385543/2500000000) pt183.1 hd12.1 (by norm_num)) (imul_nx (-1910343/2500000000) (1910343/2500000000) pt183.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-9997689/100000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-833736797/10000000000) := sin_encl2 _ (3311/1024) (iadd (-9997689/100000000) (-833736797/10000000000) (imul_py (-229192193/2500000000) (-36669477/400000000) pt183.2 hd12.1 (by norm_num)) (imul_nx (-1296877/156250000) (1296877/156250000) pt183.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-9965529453/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-388668/390625) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-9997689/100000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-833736797/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-2323634909/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-568845947/2500000000) := imul_px (-2323634909/10000000000) (-568845947/2500000000) hp12 hc12 (by norm_num)
  have hi12 : (-233113347/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-95331161/5000000000) := imul_px (-233113347/10000000000) (-95331161/5000000000) hp12 hs12 (by norm_num)
  have hS12 : (-137816187/2000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-65022591/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (2587851023/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (798561587/2500000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (3658607/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (3732665/16777216) := rpow_mid 13 (by norm_num) rp34 rp35 h1 h2
  have hx13r : (146461173260357663499/4096000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (1831630336163921263/51200000000000000) := imul_nn (146461173260357663499/4096000000000000000) (1831630336163921263/51200000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (2275991/524288) (2284905/524288) hx13r (by norm_num)
  have hd13 := dtrig _ (2227/512) (4457/524288) (by norm_num) hx13
  have hc13r : (-1814110233/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1734568581/5000000000) := cos_encl2 _ (2227/512) (isub (-1814110233/5000000000) (-1734568581/5000000000) (imul_py (-354874293/1000000000) (-1774307349/5000000000) pt186.1 hd13.1 (by norm_num)) (imul_nx (-2483673/312500000) (2483673/312500000) pt186.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-4689654157/5000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9318634387/10000000000) := sin_encl2 _ (2227/512) (iadd (-4689654157/5000000000) (-9318634387/10000000000) (imul_py (-4674570131/5000000000) (-9348802439/10000000000) pt186.2 hd13.1 (by norm_num)) (imul_nx (-7542013/2500000000) (7542013/2500000000) pt186.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-1814110233/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-1734568581/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-4689654157/5000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-9318634387/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-6457773/80000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-378257319/5000000000) := imul_px (-6457773/80000000) (-378257319/5000000000) hp13 hc13 (by norm_num)
  have hi13 : (-2086747639/10000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-1016057163/5000000000) := imul_px (-2086747639/10000000000) (-1016057163/5000000000) hp13 hs13 (by norm_num)
  have hS13 : (-9351891/62500000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-821537229/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (62637923/1250000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (581066011/5000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (437639/2097152) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (3574051/16777216) := rpow_mid 14 (by norm_num) rp37 rp38 h1 h2
  have hx14r : (1883660157228841079/51200000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (2355688548848617679/64000000000000000) := imul_nn (1883660157228841079/51200000000000000) (2355688548848617679/64000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (2817477/524288) (2826811/524288) hx14r (by norm_num)
  have hd14 := dtrig _ (689/128) (4667/524288) (by norm_num) hx14
  have hc14r : (6143183567/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (3141464087/5000000000) := cos_encl2 _ (689/128) (isub (6143183567/10000000000) (3141464087/5000000000) (imul_nn (6212932789/10000000000) (776647369/1250000000) pt189.1 hd14.1 (by norm_num)) (imul_nx (-34874611/5000000000) (34874611/5000000000) pt189.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-7890893169/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1944992077/2500000000) := sin_encl2 _ (689/128) (iadd (-7890893169/10000000000) (-1944992077/2500000000) (imul_py (-7835585959/10000000000) (-3917637759/5000000000) pt189.2 hd14.1 (by norm_num)) (imul_px (-5530721/1000000000) (5530721/1000000000) pt189.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (6143183567/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (3141464087/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-7890893169/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-1944992077/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (320493783/2500000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (669226221/5000000000) := imul_nn (320493783/2500000000) (669226221/5000000000) hp14 hc14 (by norm_num)
  have hi14 : (-168099729/1000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-405885881/2500000000) := imul_px (-168099729/1000000000) (-405885881/2500000000) hp14 hs14 (by norm_num)
  have hS14 : (-53581857/2500000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (516915213/10000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-589946953/5000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (-230705751/5000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (3360589/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (1716225/8388608) := rpow_mid 15 (by norm_num) rp40 rp41 h1 h2
  have hx15r : (154632374533083675371/4096000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (75539790961239319/2000000000000000) := imul_nn (154632374533083675371/4096000000000000000) (75539790961239319/2000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 6 (55499/1048576) (74549/1048576) hx15r (by norm_num)
  have hd15 := dtrig _ (127/2048) (9525/1048576) (by norm_num) hx15
  have hc15r : (1994947547/2000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (4993204137/5000000000) := cos_encl2 _ (127/2048) (isub (1994947547/2000000000) (4993204137/5000000000) (imul_nn (4990183557/5000000000) (1996155779/2000000000) pt192.1 hd15.1 (by norm_num)) (imul_px (-5629379/10000000000) (5629379/10000000000) pt192.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (264515689/5000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (142076541/2000000000) := sin_encl2 _ (127/2048) (iadd (264515689/5000000000) (142076541/2000000000) (imul_nn (619694257/10000000000) (309859913/5000000000) pt192.2 hd15.1 (by norm_num)) (imul_px (-90662879/10000000000) (90662879/10000000000) pt192.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (1994947547/2000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (4993204137/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (264515689/5000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (142076541/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (999003467/5000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (2043118899/10000000000) := imul_nn (999003467/5000000000) (2043118899/10000000000) hp15 hc15 (by norm_num)
  have hi15 : (13246067/1250000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (36334293/2500000000) := imul_nn (13246067/1250000000) (36334293/2500000000) hp15 hs15 (by norm_num)
  have hS15 : (891839753/5000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (40000533/156250000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-107392537/1000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-31607433/1000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (404281/2097152) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (1652537/8388608) := rpow_mid 16 (by norm_num) rp43 rp44 h1 h2
  have hx16r : (79158794314280058521/2048000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (4949764016380166829/128000000000000000) := imul_nn (79158794314280058521/2048000000000000000) (4949764016380166829/128000000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (499457/524288) (509183/524288) hx16r (by norm_num)
  have hd16 := dtrig _ (985/1024) (4863/524288) (by norm_num) hx16
  have hc16r : (5643178213/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (2897797401/5000000000) := cos_encl2 _ (985/1024) (isub (5643178213/10000000000) (2897797401/5000000000) (imul_nn (5719263489/10000000000) (2859754763/5000000000) pt195.1 hd16.1 (by norm_num)) (imul_px (-19021319/2500000000) (19021319/2500000000) pt195.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (8149474391/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (8255929149/10000000000) := sin_encl2 _ (985/1024) (iadd (8149474391/10000000000) (8255929149/10000000000) (imul_nn (4101262669/5000000000) (4101439101/5000000000) pt195.2 hd16.1 (by norm_num)) (imul_px (-53050947/10000000000) (53050947/10000000000) pt195.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (5643178213/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (2897797401/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (8149474391/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (8255929149/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (1087870469/10000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (285429801/2500000000) := imul_nn (1087870469/10000000000) (285429801/2500000000) hp16 hc16 (by norm_num)
  have hi16 : (157102473/1000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (406599891/2500000000) := imul_nn (157102473/1000000000) (406599891/2500000000) hp16 hs16 (by norm_num)
  have hS16 : (114861999/400000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (925438329/2500000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (3106871/62500000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (655162617/5000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (3119899/16777216) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (3189731/16777216) := rpow_mid 17 (by norm_num) rp46 rp47 h1 h2
  have hx17r : (40444828789725078719/1024000000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (20231976489911829651/512000000000000000) := imul_nn (40444828789725078719/1024000000000000000) (20231976489911829651/512000000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (1885111/1048576) (1904713/1048576) hx17r (by norm_num)
  have hd17 := dtrig _ (3701/2048) (9801/1048576) (by norm_num) hx17
  have hc17r : (-97290351/400000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2250413567/10000000000) := cos_encl2 _ (3701/2048) (isub (-97290351/400000000) (-2250413567/10000000000) (imul_py (-2341387311/10000000000) (-2341285031/10000000000) pt198.1 hd17.1 (by norm_num)) (imul_px (-11358933/1250000000) (11358933/1250000000) pt198.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (1939944483/2000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (9743916821/10000000000) := sin_encl2 _ (3701/2048) (iadd (1939944483/2000000000) (9743916821/10000000000) (imul_nn (4860803637/5000000000) (4861015981/5000000000) pt198.2 hd17.1 (by norm_num)) (imul_nx (-21884859/10000000000) (21884859/10000000000) pt198.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (-97290351/400000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-2250413567/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (1939944483/2000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (9743916821/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (-14450869/312500000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-13077749/312500000) := imul_px (-14450869/312500000) (-13077749/312500000) hp17 hc17 (by norm_num)
  have hi17 : (901882477/5000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (926270293/5000000000) := imul_nn (901882477/5000000000) (926270293/5000000000) hp17 hs17 (by norm_num)
  have hS17 : (2409122167/10000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (820816337/2500000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (1150432157/5000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (158143291/500000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (3015793/16777216) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (24099/131072) := rpow_mid 18 (by norm_num) rp49 rp50 h1 h2
  have hx18r : (20630389718446898203/512000000000000000) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (1032007236157145273/25600000000000000) := imul_nn (20630389718446898203/512000000000000000) (1032007236157145273/25600000000000000) hT hL18 (by norm_num)
  have hx18 := ared 6 (2720351/1048576) (2740641/1048576) hx18r (by norm_num)
  have hd18 := dtrig _ (5333/2048) (10145/1048576) (by norm_num) hx18
  have hc18r : (-4319500769/5000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-426975721/500000000) := cos_encl2 _ (5333/2048) (isub (-4319500769/5000000000) (-426975721/500000000) (imul_py (-4294729493/5000000000) (-2147264243/2500000000) pt201.1 hd18.1 (by norm_num)) (imul_px (-6192819/1250000000) (6192819/1250000000) pt201.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18r : (1259330141/2500000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (2601883353/5000000000) := sin_encl2 _ (5333/2048) (iadd (1259330141/2500000000) (2601883353/5000000000) (imul_nn (5120423803/10000000000) (5120663467/10000000000) pt201.2 hd18.1 (by norm_num)) (imul_nx (-83103239/10000000000) (83103239/10000000000) pt201.1 hd18.2 (by norm_num)) (by norm_num))
  have hc18 : (-4319500769/5000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-426975721/500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc18r; exact hc18r
  have hs18 : (1259330141/2500000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (2601883353/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs18r; exact hs18r
  have hr18 : (-1588373551/10000000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-383755681/2500000000) := imul_px (-1588373551/10000000000) (-383755681/2500000000) hp18 hc18 (by norm_num)
  have hi18 : (22637123/250000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (4783843/50000000) := imul_nn (22637123/250000000) (4783843/50000000) hp18 hs18 (by norm_num)
  have hS18 : (102593577/1250000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (27316291/156250000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (1603174617/5000000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (205981721/500000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (730129/4194304) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (2988481/16777216) := rpow_mid 19 (by norm_num) rp52 rp53 h1 h2
  have hx19r : (168130410149329158399/4096000000000000000) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (2628279843779243297/64000000000000000) := imul_nn (168130410149329158399/4096000000000000000) (2628279843779243297/64000000000000000) hT hL19 (by norm_num)
  have hx19 := ared 6 (1755343/524288) (1765681/524288) hx19r (by norm_num)
  have hd19 := dtrig _ (6877/2048) (5169/524288) (by norm_num) hx19
  have hc19r : (-2447026399/2500000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9745308933/10000000000) := cos_encl2 _ (6877/2048) (isub (-2447026399/2500000000) (-9745308933/10000000000) (imul_py (-4883472303/5000000000) (-9766469923/10000000000) pt204.1 hd19.1 (by norm_num)) (imul_nx (-2116099/1000000000) (2116099/1000000000) pt204.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19r : (-280329657/1250000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-409989333/2000000000) := sin_encl2 _ (6877/2048) (iadd (-280329657/1250000000) (-409989333/2000000000) (imul_py (-1073172059/5000000000) (-2146239803/10000000000) pt204.2 hd19.1 (by norm_num)) (imul_nx (-48146569/5000000000) (48146569/5000000000) pt204.1 hd19.2 (by norm_num)) (by norm_num))
  have hc19 : (-2447026399/2500000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-9745308933/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc19r; exact hc19r
  have hs19 : (-280329657/1250000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-409989333/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs19r; exact hs19r
  have hr19 : (-108970581/625000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-106026719/625000000) := imul_px (-108970581/625000000) (-106026719/625000000) hp19 hc19 (by norm_num)
  have hi19 : (-99868757/2500000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-356847169/10000000000) := imul_px (-99868757/2500000000) (-356847169/10000000000) hp19 hs19 (by norm_num)
  have hS19 : (-23069517/250000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (647689/125000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (1403437103/5000000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (3762787251/10000000000) := SI_step 18 hI18 hi19 (by norm_num)
  have hL20 := logb20
  have hp20 : (2832911/16777216) ≤ (((20:ℕ)):ℝ)^(-σ) ∧ (((20:ℕ)):ℝ)^(-σ) ≤ (90625/524288) := rpow_mid 20 (by norm_num) rp73 rp74 h1 h2
  have hx20r : (171059308552152650949/4096000000000000000) ≤ t * Real.log (((20:ℕ)):ℝ) ∧ t * Real.log (((20:ℕ)):ℝ) ≤ (21392524165455448067/512000000000000000) := imul_nn (171059308552152650949/4096000000000000000) (21392524165455448067/512000000000000000) hT hL20 (by norm_num)
  have hx20 := ared 6 (2130347/524288) (2140757/524288) hx20r (by norm_num)
  have hd20 := dtrig _ (4171/1024) (5205/524288) (by norm_num) hx20
  have hc20r : (-3022394659/5000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-47081073/80000000) := cos_encl2 _ (4171/1024) (isub (-3022394659/5000000000) (-47081073/80000000) (imul_py (-5965108703/10000000000) (-298240737/500000000) pt247.1 hd20.1 (by norm_num)) (imul_nx (-15936123/2000000000) (15936123/2000000000) pt247.2 hd20.2 (by norm_num)) (by norm_num))
  have hs20r : (-8085270079/10000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7966434341/10000000000) := sin_encl2 _ (4171/1024) (iadd (-8085270079/10000000000) (-7966434341/10000000000) (imul_py (-8026049973/10000000000) (-8025654447/10000000000) pt247.2 hd20.1 (by norm_num)) (imul_nx (-29610053/5000000000) (29610053/5000000000) pt247.1 hd20.2 (by norm_num)) (by norm_num))
  have hc20 : (-3022394659/5000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ≤ (-47081073/80000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc20r; exact hc20r
  have hs20 : (-8085270079/10000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ≤ (-7966434341/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs20r; exact hs20r
  have hr20 : (-1044862809/10000000000) ≤ rr 20 σ t ∧ rr 20 σ t ≤ (-198746457/2000000000) := imul_px (-1044862809/10000000000) (-198746457/2000000000) hp20 hc20 (by norm_num)
  have hi20 : (-349391747/2500000000) ≤ ii 20 σ t ∧ ii 20 σ t ≤ (-168146189/1250000000) := imul_px (-349391747/2500000000) (-168146189/1250000000) hp20 hs20 (by norm_num)
  have hS20 : (-1967643489/10000000000) ≤ SR 20 σ t ∧ SR 20 σ t ≤ (-188383433/2000000000) := SR_step 19 hS19 hr20 (by norm_num)
  have hI20 : (704653609/5000000000) ≤ SI 20 σ t ∧ SI 20 σ t ≤ (2417617739/10000000000) := SI_step 19 hI19 hi20 (by norm_num)
  have hL21 := logb21
  have hp21 : (2752021/16777216) ≤ (((21:ℕ)):ℝ)^(-σ) ∧ (((21:ℕ)):ℝ)^(-σ) ≤ (2818269/16777216) := rpow_mid 21 (by norm_num) rp76 rp77 h1 h2
  have hx21r : (173845275716391387581/4096000000000000000) ≤ t * Real.log (((21:ℕ)):ℝ) ∧ t * Real.log (((21:ℕ)):ℝ) ≤ (135880842048683557/3200000000000000) := imul_nn (173845275716391387581/4096000000000000000) (135880842048683557/3200000000000000) hT hL21 (by norm_num)
  have hx21 := ared 6 (4973581/1048576) (4995059/1048576) hx21r (by norm_num)
  have hd21 := dtrig _ (9735/2048) (10739/1048576) (by norm_num) hx21
  have hc21r : (307824373/10000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (256251839/5000000000) := cos_encl2 _ (9735/2048) (isub (307824373/10000000000) (256251839/5000000000) (imul_nn (410153269/10000000000) (205087391/5000000000) pt248.1 hd21.1 (by norm_num)) (imul_nx (-1598889/156250000) (1598889/156250000) pt248.2 hd21.2 (by norm_num)) (by norm_num))
  have hs21r : (-9995785101/10000000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-249671487/250000000) := sin_encl2 _ (9735/2048) (iadd (-9995785101/10000000000) (-249671487/250000000) (imul_py (-2497896073/2500000000) (-9991060289/10000000000) pt248.2 hd21.1 (by norm_num)) (imul_px (-4200809/10000000000) (4200809/10000000000) pt248.1 hd21.2 (by norm_num)) (by norm_num))
  have hc21 : (307824373/10000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ≤ (256251839/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc21r; exact hc21r
  have hs21 : (-9995785101/10000000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ≤ (-249671487/250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs21r; exact hs21r
  have hr21 : (50493427/10000000000) ≤ rr 21 σ t ∧ rr 21 σ t ≤ (43045677/5000000000) := imul_nn (50493427/10000000000) (43045677/5000000000) hp21 hc21 (by norm_num)
  have hi21 : (-2098889/12500000) ≤ ii 21 σ t ∧ ii 21 σ t ≤ (-1638176859/10000000000) := imul_px (-2098889/12500000) (-1638176859/10000000000) hp21 hs21 (by norm_num)
  have hS21 : (-958575031/5000000000) ≤ SR 21 σ t ∧ SR 21 σ t ≤ (-855825811/10000000000) := SR_step 20 hS20 hr21 (by norm_num)
  have hI21 : (-134901991/5000000000) ≤ SI 21 σ t ∧ SI 21 σ t ≤ (9743011/125000000) := SI_step 20 hI20 hi21 (by norm_num)
  have hL22 := logb22
  have hp22 : (2677047/16777216) ≤ (((22:ℕ)):ℝ)^(-σ) ∧ (((22:ℕ)):ℝ)^(-σ) ≤ (2742487/16777216) := rpow_mid 22 (by norm_num) rp243 rp244 h1 h2
  have hx22r : (176501615129159355673/4096000000000000000) ≤ t * Real.log (((22:ℕ)):ℝ) ∧ t * Real.log (((22:ℕ)):ℝ) ≤ (22073134159438140033/512000000000000000) := imul_nn (176501615129159355673/4096000000000000000) (22073134159438140033/512000000000000000) hT hL22 (by norm_num)
  have hx22 := ared 6 (5654025/1048576) (5675511/1048576) hx22r (by norm_num)
  have hd22 := dtrig _ (1383/256) (10743/1048576) (by norm_num) hx22
  have hc22r : (6285669323/10000000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (402752661/625000000) := cos_encl2 _ (1383/256) (isub (6285669323/10000000000) (402752661/625000000) (imul_nn (159117223/250000000) (6365022979/10000000000) pt249.1 hd22.1 (by norm_num)) (imul_nx (-79019597/10000000000) (79019597/10000000000) pt249.2 hd22.2 (by norm_num)) (by norm_num))
  have hs22r : (-7777959769/10000000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7647131541/10000000000) := sin_encl2 _ (1383/256) (iadd (-7777959769/10000000000) (-7647131541/10000000000) (imul_py (-7712748051/10000000000) (-7712343259/10000000000) pt249.2 hd22.1 (by norm_num)) (imul_px (-32605859/5000000000) (32605859/5000000000) pt249.1 hd22.2 (by norm_num)) (by norm_num))
  have hc22 : (6285669323/10000000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ≤ (402752661/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc22r; exact hc22r
  have hs22 : (-7777959769/10000000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ≤ (-7647131541/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs22r; exact hs22r
  have hr22 : (1002969277/10000000000) ≤ rr 22 σ t ∧ rr 22 σ t ≤ (210675037/2000000000) := imul_nn (1002969277/10000000000) (210675037/2000000000) hp22 hc22 (by norm_num)
  have hi22 : (-127142391/1000000000) ≤ ii 22 σ t ∧ ii 22 σ t ≤ (-1220210227/10000000000) := imul_px (-127142391/1000000000) (-1220210227/10000000000) hp22 hs22 (by norm_num)
  have hS22 : (-182836157/2000000000) ≤ SR 22 σ t ∧ SR 22 σ t ≤ (98774687/5000000000) := SR_step 21 hS21 hr22 (by norm_num)
  have hI22 : (-385306973/2500000000) ≤ SI 22 σ t ∧ SI 22 σ t ≤ (-440769347/10000000000) := SI_step 21 hI21 hi22 (by norm_num)
  have hL23 := logb23
  have hp23 : (2607315/16777216) ≤ (((23:ℕ)):ℝ)^(-σ) ∧ (((23:ℕ)):ℝ)^(-σ) ≤ (1335989/8388608) := rpow_mid 23 (by norm_num) rp245 rp246 h1 h2
  have hx23r : (89519927611858245403/2048000000000000000) ≤ t * Real.log (((23:ℕ)):ℝ) ∧ t * Real.log (((23:ℕ)):ℝ) ≤ (22390564195956465627/512000000000000000) := imul_nn (89519927611858245403/2048000000000000000) (22390564195956465627/512000000000000000) hT hL23 (by norm_num)
  have hx23 := ared 6 (1575873/262144) (1581375/262144) hx23r (by norm_num)
  have hd23 := dtrig _ (12333/2048) (2751/262144) (by norm_num) hx23
  have hc23r : (2408285407/2500000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (9687876779/10000000000) := cos_encl2 _ (12333/2048) (isub (2408285407/2500000000) (9687876779/10000000000) (imul_nn (483012161/500000000) (9660775187/10000000000) pt250.1 hd23.1 (by norm_num)) (imul_nx (-3387699/1250000000) (3387699/1250000000) pt250.2 hd23.2 (by norm_num)) (by norm_num))
  have hs23r : (-2683904981/10000000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1240498969/5000000000) := sin_encl2 _ (12333/2048) (iadd (-2683904981/10000000000) (-1240498969/5000000000) (imul_py (-2582522563/10000000000) (-645595089/2500000000) pt250.2 hd23.1 (by norm_num)) (imul_px (-50691209/5000000000) (50691209/5000000000) pt250.1 hd23.2 (by norm_num)) (by norm_num))
  have hc23 : (2408285407/2500000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ≤ (9687876779/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc23r; exact hc23r
  have hs23 : (-2683904981/10000000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ≤ (-1240498969/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs23r; exact hs23r
  have hr23 : (1497068087/10000000000) ≤ rr 23 σ t ∧ rr 23 σ t ≤ (771456767/5000000000) := imul_nn (1497068087/10000000000) (771456767/5000000000) hp23 hc23 (by norm_num)
  have hi23 : (-5343061/125000000) ≤ ii 23 σ t ∧ ii 23 σ t ≤ (-12048973/312500000) := imul_px (-5343061/125000000) (-12048973/312500000) hp23 hs23 (by norm_num)
  have hS23 : (291443651/5000000000) ≤ SR 23 σ t ∧ SR 23 σ t ≤ (435115727/2500000000) := SR_step 22 hS22 hr23 (by norm_num)
  have hI23 : (-492168193/2500000000) ≤ SI 23 σ t ∧ SI 23 σ t ≤ (-826336483/10000000000) := SI_step 22 hI22 hi23 (by norm_num)
  have hL24 := logb24
  have hp24 : (2542255/16777216) ≤ (((24:ℕ)):ℝ)^(-σ) ∧ (((24:ℕ)):ℝ)^(-σ) ≤ (1303085/8388608) := rpow_mid 24 (by norm_num) rp252 rp253 h1 h2
  have hx24r : (181470051766644104101/4096000000000000000) ≤ t * Real.log (((24:ℕ)):ℝ) ∧ t * Real.log (((24:ℕ)):ℝ) ≤ (22694482402521087863/512000000000000000) := imul_nn (181470051766644104101/4096000000000000000) (22694482402521087863/512000000000000000) hT hL24 (by norm_num)
  have hx24 := ared 7 (168773/524288) (179899/524288) hx24r (by norm_num)
  have hd24 := dtrig _ (681/2048) (5563/524288) (by norm_num) hx24
  have hc24r : (1883412263/2000000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (9486864701/10000000000) := cos_encl2 _ (681/2048) (isub (1883412263/2000000000) (9486864701/10000000000) (imul_nn (2362924241/2500000000) (2363057263/2500000000) pt251.1 hd24.1 (by norm_num)) (imul_px (-34635649/10000000000) (34635649/10000000000) pt251.2 hd24.2 (by norm_num)) (by norm_num))
  have hs24r : (197736151/625000000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (841137361/2500000000) := sin_encl2 _ (681/2048) (iadd (197736151/625000000) (841137361/2500000000) (imul_nn (3264072053/10000000000) (3264255807/10000000000) pt251.2 hd24.1 (by norm_num)) (imul_px (-100293637/10000000000) (100293637/10000000000) pt251.1 hd24.2 (by norm_num)) (by norm_num))
  have hc24 : (1883412263/2000000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ≤ (9486864701/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc24r; exact hc24r
  have hs24 : (197736151/625000000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ≤ (841137361/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs24r; exact hs24r
  have hr24 : (713484621/5000000000) ≤ rr 24 σ t ∧ rr 24 σ t ≤ (1473688017/10000000000) := imul_nn (713484621/5000000000) (1473688017/10000000000) hp24 hc24 (by norm_num)
  have hi24 : (95881599/2000000000) ≤ ii 24 σ t ∧ ii 24 σ t ≤ (522648563/10000000000) := imul_nn (95881599/2000000000) (522648563/10000000000) hp24 hs24 (by norm_num)
  have hS24 : (62808017/312500000) ≤ SR 24 σ t ∧ SR 24 σ t ≤ (128566037/400000000) := SR_step 23 hS23 hr24 (by norm_num)
  have hI24 : (-1489264777/10000000000) ≤ SI 24 σ t ∧ SI 24 σ t ≤ (-3796099/125000000) := SI_step 23 hI23 hi24 (by norm_num)
  have hL25 := logb25
  have hp25 : (77543/524288) ≤ (((25:ℕ)):ℝ)^(-σ) ∧ (((25:ℕ)):ℝ)^(-σ) ≤ (2544573/16777216) := rpow_mid 25 (by norm_num) rp255 rp256 h1 h2
  have hx25r : (22975128559468148107/512000000000000000) ≤ t * Real.log (((25:ℕ)):ℝ) ∧ t * Real.log (((25:ℕ)):ℝ) ≤ (22985992265390235959/512000000000000000) := imul_nn (22975128559468148107/512000000000000000) (22985992265390235959/512000000000000000) hT hL25 (by norm_num)
  have hx25 := ared 7 (233569/262144) (239263/262144) hx25r (by norm_num)
  have hd25 := dtrig _ (1847/2048) (2847/262144) (by norm_num) hx25
  have hc25r : (305799549/500000000) ≤ Real.cos (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (3143376247/5000000000) := cos_encl2 _ (1847/2048) (isub (305799549/500000000) (3143376247/5000000000) (imul_nn (6201188869/10000000000) (1240310921/2000000000) pt254.1 hd25.1 (by norm_num)) (imul_px (-85197889/10000000000) (85197889/10000000000) pt254.2 hd25.2 (by norm_num)) (by norm_num))
  have hs25r : (1944243777/2500000000) ≤ Real.sin (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (7912141017/10000000000) := sin_encl2 _ (1847/2048) (iadd (1944243777/2500000000) (7912141017/10000000000) (imul_nn (392216337/500000000) (1568957877/2000000000) pt254.2 hd25.1 (by norm_num)) (imul_px (-4209477/625000000) (4209477/625000000) pt254.1 hd25.2 (by norm_num)) (by norm_num))
  have hc25 : (305799549/500000000) ≤ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ≤ (3143376247/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc25r; exact hc25r
  have hs25 : (1944243777/2500000000) ≤ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ≤ (7912141017/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs25r; exact hs25r
  have hr25 : (452282227/5000000000) ≤ rr 25 σ t ∧ rr 25 σ t ≤ (476750751/5000000000) := imul_nn (452282227/5000000000) (476750751/5000000000) hp25 hc25 (by norm_num)
  have hi25 : (287556639/2500000000) ≤ ii 25 σ t ∧ ii 25 σ t ≤ (120002153/1000000000) := imul_nn (287556639/2500000000) (120002153/1000000000) hp25 hs25 (by norm_num)
  have hS25 : (1457210499/5000000000) ≤ SR 25 σ t ∧ SR 25 σ t ≤ (4167652427/10000000000) := SR_step 24 hS24 hr25 (by norm_num)
  have hI25 : (-339038221/10000000000) ≤ SI 25 σ t ∧ SI 25 σ t ≤ (89633361/1000000000) := SI_step 24 hI24 hi25 (by norm_num)
  have hL26 := logb26
  have hp26 : (2424259/16777216) ≤ (((26:ℕ)):ℝ)^(-σ) ∧ (((26:ℕ)):ℝ)^(-σ) ≤ (2486763/16777216) := rpow_mid 26 (by norm_num) rp258 rp259 h1 h2
  have hx26r : (186040570417510683237/4096000000000000000) ≤ t * Real.log (((26:ℕ)):ℝ) ∧ t * Real.log (((26:ℕ)):ℝ) ≤ (23266067378017822721/512000000000000000) := imul_nn (186040570417510683237/4096000000000000000) (23266067378017822721/512000000000000000) hT hL26 (by norm_num)
  have hx26 := ared 7 (1507599/1048576) (1530609/1048576) hx26r (by norm_num)
  have hd26 := dtrig _ (2967/2048) (11505/1048576) (by norm_num) hx26
  have hc26r : (554326201/5000000000) ≤ Real.cos (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (663266673/5000000000) := cos_encl2 _ (2967/2048) (isub (554326201/5000000000) (663266673/5000000000) (imul_nn (1217556227/10000000000) (1217629521/10000000000) pt257.1 hd26.1 (by norm_num)) (imul_px (-4356153/400000000) (4356153/400000000) pt257.2 hd26.2 (by norm_num)) (by norm_num))
  have hs26r : (4955817391/5000000000) ≤ Real.sin (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (9938951951/10000000000) := sin_encl2 _ (2967/2048) (iadd (4955817391/5000000000) (9938951951/10000000000) (imul_nn (4962497321/5000000000) (9925592091/10000000000) pt257.2 hd26.1 (by norm_num)) (imul_px (-667993/500000000) (667993/500000000) pt257.1 hd26.2 (by norm_num)) (by norm_num))
  have hc26 : (554326201/5000000000) ≤ Real.cos (t * Real.log (((26:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((26:ℕ)):ℝ)) ≤ (663266673/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc26r; exact hc26r
  have hs26 : (4955817391/5000000000) ≤ Real.sin (t * Real.log (((26:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((26:ℕ)):ℝ)) ≤ (9938951951/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs26r; exact hs26r
  have hr26 : (160197053/10000000000) ≤ rr 26 σ t ∧ rr 26 σ t ≤ (12288891/625000000) := imul_nn (160197053/10000000000) (12288891/625000000) hp26 hc26 (by norm_num)
  have hi26 : (1432202447/10000000000) ≤ ii 26 σ t ∧ ii 26 σ t ≤ (1473177551/10000000000) := imul_nn (1432202447/10000000000) (1473177551/10000000000) hp26 hs26 (by norm_num)
  have hS26 : (3074618051/10000000000) ≤ SR 26 σ t ∧ SR 26 σ t ≤ (4364274683/10000000000) := SR_step 25 hS25 hr26 (by norm_num)
  have hI26 : (546582113/5000000000) ≤ SI 26 σ t ∧ SI 26 σ t ≤ (2369511161/10000000000) := SI_step 25 hI25 hi26 (by norm_num)
  have e1 := imul_py (-903541243/5000000000) (-1249063583/10000000000) hM hS26 (by norm_num)
  have e2 := imul_nn (3047889183/2000000000) (8262050391/2500000000) hT hI26 (by norm_num)
  have e3 := icmul (2082561689/5000000000) (159755583/312500000) (((26:ℕ)):ℝ) (by positivity) hr26 (by norm_num)
  have hPR : (17597486807/10000000000) ≤ PRe 26 σ t ∧ PRe 26 σ t ≤ (36911316637/10000000000) := iadd (17597486807/10000000000) (36911316637/10000000000) (iadd (13432363429/10000000000) (31799137981/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (8572449479/2000000000) (12173939653/2000000000) hT hS26 (by norm_num)
  have f2 := imul_py (-245281429/2500000000) (-222048983/5000000000) hM hI26 (by norm_num)
  have f3 := icmul (18618631811/5000000000) (19151308163/5000000000) (((26:ℕ)):ℝ) (by positivity) hi26 (by norm_num)
  have hPI : (1000745807/2000000000) ≤ PIm 26 σ t ∧ PIm 26 σ t ≤ (24613560359/10000000000) := isub (1000745807/2000000000) (24613560359/10000000000) (isub (43306345361/10000000000) (61850823981/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (75/128) ≤ σ ∧ σ ≤ (19/32) := ⟨h1, h2⟩
  have h2s : (11/64) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (3/16) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-81413903/10000000000) (-16270013/2500000000) hM hr26 (by norm_num)
  have u2 := imul_nn (19965867169/10000000000) (20546798617/10000000000) hT hi26 (by norm_num)
  have hY := iadd (9942226633/5000000000) (4096343713/2000000000) u1 u2 (by norm_num)
  have v1 := imul_nn (139578429/625000000) (2742342833/10000000000) hT hr26 (by norm_num)
  have v2 := imul_py (-30499379/500000000) (-145458061/2500000000) hM hi26 (by norm_num)
  have hYI := isub (703771777/2500000000) (3352330413/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-1229248047/5000000000) (-2380371093/10000000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-973860340119/5000000000) (-972902119457/5000000000) hm hsq (by norm_num)
  have hwi := imul_nn (11980266571/5000000000) (26151123047/10000000000) hT h2s (by norm_num)
  have g1 := imul_py (-38296523421/10000000000) (-15585605239/5000000000) hw hr26 (by norm_num)
  have g2 := imul_nn (3431633419/10000000000) (3852524741/10000000000) hwi hi26 (by norm_num)
  have hZ := iadd (-17432445001/5000000000) (-27318685737/10000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (383840679/10000000000) (257094641/5000000000) hwi hr26 (by norm_num)
  have g4 := imul_py (-11477353527/400000000) (-55735711847/2000000000) hw hi26 (by norm_num)
  have hZI := isub (139531199957/5000000000) (287448027457/10000000000) g3 g4 (by norm_num)
  have hPR2 : (7244881081/10000000000) ≤ PRe2 26 σ t ∧ PRe2 26 σ t ≤ (13440765057/5000000000) := PRe2_encl 26 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (1055498649/2500000000) ≤ PIm2 26 σ t ∧ PIm2 26 σ t ≤ (12063662293/5000000000) := PIm2_encl 26 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (7244881081/10000000000)^2 ≤ PRe2 26 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (1055498649/2500000000)^2 ≤ PIm2 26 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 26 σ t (75/128) (19/32) (7141/512) (2486763/16777216) (7244881081/10000000000) (1055498649/2500000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp26.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile7 (σ t : ℝ) (h1 : (19/32) ≤ σ) (h2 : σ ≤ (77/128)) (h3 : (3557/256) ≤ t) (h4 : t ≤ (56939/4096)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (3557/256) ≤ t ∧ t ≤ (56939/4096) := ⟨h3, h4⟩
  have hM : (-13/32) ≤ σ - 1 ∧ σ - 1 ≤ (-51/128) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11056851/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11116893/16777216) := rpow_mid 2 (by norm_num) rp261 rp262 h1 h2
  have hx2r : (1232762260624206399/128000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (19733553656976663563/2048000000000000000) := imul_nn (1232762260624206399/128000000000000000) (19733553656976663563/2048000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (1755195/524288) (1757637/524288) hx2r (by norm_num)
  have hd2 := dtrig _ (6861/2048) (1221/524288) (by norm_num) hx2
  have hc2r : (-2447058849/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4889283723/5000000000) := cos_encl2 _ (6861/2048) (isub (-2447058849/2500000000) (-4889283723/5000000000) (imul_py (-9783414687/10000000000) (-1956677631/2000000000) pt260.1 hd2.1 (by norm_num)) (imul_nx (-4820709/10000000000) (4820709/10000000000) pt260.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-2092759467/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-511796299/2500000000) := sin_encl2 _ (6861/2048) (iadd (-2092759467/10000000000) (-511796299/2500000000) (imul_py (-2069975139/10000000000) (-517492381/2500000000) pt260.2 hd2.1 (by norm_num)) (imul_nx (-2848041/1250000000) (2848041/1250000000) pt260.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-2447058849/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-4889283723/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-2092759467/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-511796299/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-810733181/1250000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-6444463923/10000000000) := imul_px (-810733181/1250000000) (-6444463923/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (-346675263/2500000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-337294067/2500000000) := imul_px (-346675263/2500000000) (-337294067/2500000000) hp2 hs2 (by norm_num)
  have hS2 : (439266819/1250000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (3555536077/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-346675263/2500000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-337294067/2500000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (4331831/8388608) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (8738347/16777216) := rpow_mid 3 (by norm_num) rp264 rp265 h1 h2
  have hx3r : (1953881955394576073/128000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (62553885104524134061/4096000000000000000) := imul_nn (1953881955394576073/128000000000000000) (62553885104524134061/4096000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (707351/262144) (709353/262144) hx3r (by norm_num)
  have hd3 := dtrig _ (2767/1024) (1001/262144) (by norm_num) hx3
  have hc3r : (-2266531971/2500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2258392803/2500000000) := cos_encl2 _ (2767/1024) (isub (-2266531971/2500000000) (-2258392803/2500000000) (imul_py (-4524941269/5000000000) (-4524908279/5000000000) pt263.1 hd3.1 (by norm_num)) (imul_px (-8122673/5000000000) (8122673/5000000000) pt263.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (2109888713/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (2144461307/5000000000) := sin_encl2 _ (2767/1024) (iadd (2109888713/5000000000) (2144461307/5000000000) (imul_nn (4254334511/10000000000) (4254365529/10000000000) pt263.2 hd3.1 (by norm_num)) (imul_nx (-6911417/2000000000) (6911417/2000000000) pt263.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-2266531971/2500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-2258392803/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (2109888713/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (2144461307/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-4722057069/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-1166221613/2500000000) := imul_px (-4722057069/10000000000) (-1166221613/2500000000) hp3 hc3 (by norm_num)
  have hi3 : (544767459/2500000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (558467121/2500000000) := imul_nn (544767459/2500000000) (558467121/2500000000) hp3 hs3 (by norm_num)
  have hS3 : (-1207922517/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-8874803/80000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (49523049/625000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (110586527/1250000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (910863/2097152) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (3683129/8388608) := rpow_mid 4 (by norm_num) rp267 rp268 h1 h2
  have hx4r : (2465524521250066803/128000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (3946710731392804621/204800000000000000) := imul_nn (2465524521250066803/128000000000000000) (3946710731392804621/204800000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (216191/524288) (221057/524288) hx4r (by norm_num)
  have hd4 := dtrig _ (427/1024) (2433/524288) (by norm_num) hx4
  have hc4r : (9124219389/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (1832381533/2000000000) := cos_encl2 _ (427/1024) (isub (9124219389/10000000000) (1832381533/2000000000) (imul_nn (4571507151/5000000000) (571444547/625000000) pt266.1 hd4.1 (by norm_num)) (imul_px (-18794913/10000000000) (18794913/10000000000) pt266.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (4007649173/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (511568933/1250000000) := sin_encl2 _ (427/1024) (iadd (4007649173/10000000000) (511568933/1250000000) (imul_nn (4050078513/10000000000) (1012530531/2500000000) pt266.2 hd4.1 (by norm_num)) (imul_px (-2121467/500000000) (2121467/500000000) pt266.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (9124219389/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (1832381533/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (4007649173/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (511568933/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (198147627/500000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (4022656419/10000000000) := imul_nn (198147627/500000000) (4022656419/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (435163897/2500000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (1796888707/10000000000) := imul_nn (435163897/2500000000) (1796888707/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (2755030023/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (728326511/2500000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (633256093/2500000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (2681580923/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (6371557/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3226091/8388608) := rpow_mid 5 (by norm_num) rp270 rp271 h1 h2
  have hx5r : (5724770654524775019/256000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (9163978529613589561/409600000000000000) := imul_nn (5724770654524775019/256000000000000000) (9163978529613589561/409600000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (1841661/524288) (1847299/524288) hx5r (by norm_num)
  have hd5 := dtrig _ (7205/2048) (2819/524288) (by norm_num) hx5
  have hc5r : (-4659717839/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9279766223/10000000000) := cos_encl2 _ (7205/2048) (isub (-4659717839/5000000000) (-9279766223/10000000000) (imul_py (-1859933633/2000000000) (-1162441717/1250000000) pt269.1 hd5.1 (by norm_num)) (imul_nx (-19767513/10000000000) (19767513/10000000000) pt269.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-3726437293/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1813189471/5000000000) := sin_encl2 _ (7205/2048) (iadd (-3726437293/10000000000) (-1813189471/5000000000) (imul_py (-367643469/1000000000) (-735276309/2000000000) pt269.2 hd5.1 (by norm_num)) (imul_nx (-50002603/10000000000) (50002603/10000000000) pt269.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-4659717839/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-9279766223/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-3726437293/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-1813189471/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-896017181/2500000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-881054393/2500000000) := imul_px (-896017181/2500000000) (-881054393/2500000000) hp5 hc5 (by norm_num)
  have hi5 : (-286622663/2000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-43037683/312500000) := imul_px (-286622663/2000000000) (-43037683/312500000) hp5 hs5 (by norm_num)
  have hS5 : (-829038701/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-76363941/1250000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (1099911057/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (1304375067/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (5709697/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (2895095/8388608) := rpow_mid 6 (by norm_num) rp273 rp274 h1 h2
  have hx6r : (6373288432040869397/256000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (20404198483685379871/819200000000000000) := imul_nn (6373288432040869397/256000000000000000) (20404198483685379871/819200000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (6339795/1048576) (6352685/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (12395/2048) (6445/1048576) (by norm_num) hx6
  have hc6r : (4860132949/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (1218573393/1250000000) := cos_encl2 _ (12395/2048) (isub (4860132949/5000000000) (1218573393/1250000000) (imul_nn (9734334581/10000000000) (9734518461/10000000000) pt272.1 hd6.1 (by norm_num)) (imul_nx (-14068683/10000000000) (14068683/10000000000) pt272.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-2348751581/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2229043251/10000000000) := sin_encl2 _ (12395/2048) (iadd (-2348751581/10000000000) (-2229043251/10000000000) (imul_py (-457783807/2000000000) (-2288875797/10000000000) pt272.2 hd6.1 (by norm_num)) (imul_px (-29916273/5000000000) (29916273/5000000000) pt272.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (4860132949/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (1218573393/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-2348751581/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-2229043251/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (103376383/312500000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (3364454019/10000000000) := imul_nn (103376383/312500000) (3364454019/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (-202651589/2500000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-758597943/10000000000) := imul_px (-202651589/2500000000) (-758597943/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (495801111/2000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (2753542491/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (289304701/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (136444281/2500000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (5204037/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (5283761/16777216) := rpow_mid 7 (by norm_num) rp276 rp277 h1 h2
  have hx7r : (6921602400186426103/256000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (27699544494277799889/1024000000000000000) := imul_nn (6921602400186426103/256000000000000000) (27699544494277799889/1024000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (998593/524288) (1005375/524288) hx7r (by norm_num)
  have hd7 := dtrig _ (1957/1024) (3391/524288) (by norm_num) hx7
  have hc7r : (-27192091/80000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-163850237/500000000) := cos_encl2 _ (1957/1024) (isub (-27192091/80000000) (-163850237/500000000) (imul_py (-417255371/1250000000) (-3337973147/10000000000) pt275.1 hd7.1 (by norm_num)) (imul_px (-60968407/10000000000) (60968407/10000000000) pt275.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (9404636959/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (1889602769/2000000000) := sin_encl2 _ (1957/1024) (iadd (9404636959/10000000000) (1889602769/2000000000) (imul_nn (4713113409/5000000000) (4713211993/5000000000) pt275.2 hd7.1 (by norm_num)) (imul_nx (-21589859/10000000000) (21589859/10000000000) pt275.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-27192091/80000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-163850237/500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (9404636959/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (1889602769/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-535236709/5000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-1016476983/10000000000) := imul_px (-535236709/5000000000) (-1016476983/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (583435043/2000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (2975526279/10000000000) := imul_nn (583435043/2000000000) (2975526279/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (1408532137/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (434266377/2500000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (801619979/2500000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (3521303403/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (4802359/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (2440509/8388608) := rpow_mid 8 (by norm_num) rp279 rp280 h1 h2
  have hx8r : (7396573563751850857/256000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (118401321941758914653/4096000000000000000) := imul_nn (7396573563751850857/256000000000000000) (118401321941758914653/4096000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (3942773/1048576) (3957387/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (7715/2048) (7307/1048576) (by norm_num) hx8
  have hc8r : (-8147521733/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-504107733/625000000) := cos_encl2 _ (7715/2048) (isub (-8147521733/10000000000) (-504107733/625000000) (imul_py (-8106721147/10000000000) (-4053262157/5000000000) pt278.1 hd8.1 (by norm_num)) (imul_nx (-20400293/5000000000) (20400293/5000000000) pt278.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-5911495707/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2899185101/5000000000) := sin_encl2 _ (7715/2048) (iadd (-5911495707/10000000000) (-2899185101/5000000000) (imul_py (-1171000807/2000000000) (-2927430937/5000000000) pt278.2 hd8.1 (by norm_num)) (imul_nx (-7061459/1250000000) (7061459/1250000000) pt278.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-8147521733/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-504107733/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-5911495707/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-2899185101/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-2370369449/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-288594521/1250000000) := imul_px (-2370369449/10000000000) (-288594521/1250000000) hp8 hc8 (by norm_num)
  have hi8 : (-53744981/312500000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-331948463/2000000000) := imul_px (-53744981/312500000) (-331948463/2000000000) hp8 hs8 (by norm_num)
  have hS8 : (-3757177/39062500) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-28584533/500000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (371660131/2500000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (7271723/39062500) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (1118467/4194304) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (4551333/16777216) := rpow_mid 9 (by norm_num) rp282 rp283 h1 h2
  have hx9r : (1953881955395401297/64000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (125107770208997763229/4096000000000000000) := imul_nn (1953881955395401297/64000000000000000) (125107770208997763229/4096000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (2829301/524288) (2837003/524288) hx9r (by norm_num)
  have hd9 := dtrig _ (11067/2048) (3851/524288) (by norm_num) hx9
  have hc9r : (3159779489/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (1286579449/2000000000) := cos_encl2 _ (11067/2048) (isub (3159779489/5000000000) (1286579449/2000000000) (imul_nn (6376142107/10000000000) (1594078529/2500000000) pt281.1 hd9.1 (by norm_num)) (imul_nx (-56583129/10000000000) (56583129/10000000000) pt281.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-1550050263/2000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3828186453/5000000000) := sin_encl2 _ (11067/2048) (iadd (-1550050263/2000000000) (-3828186453/5000000000) (imul_py (-1540683203/2000000000) (-3851604103/5000000000) pt281.2 hd9.1 (by norm_num)) (imul_px (-468353/100000000) (468353/100000000) pt281.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (3159779489/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (1286579449/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-1550050263/2000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-3828186453/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (1685194533/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (1745120139/10000000000) := imul_nn (1685194533/10000000000) (1745120139/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (-525623181/2500000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-510418441/2500000000) := imul_px (-525623181/2500000000) (-510418441/2500000000) hp9 hs9 (by norm_num)
  have hS9 : (723357221/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (1173429479/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-3079261/50000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-45028169/2500000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (4199109/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (4275335/16777216) := rpow_mid 10 (by norm_num) rp285 rp286 h1 h2
  have hx10r : (819029517577649227/25600000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (65553446305019387391/2048000000000000000) := imul_nn (819029517577649227/25600000000000000) (65553446305019387391/2048000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (605367/1048576) (621385/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (599/1024) (8009/1048576) (by norm_num) hx10
  have hc10r : (4147459491/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (4189755467/5000000000) := cos_encl2 _ (599/1024) (isub (4147459491/5000000000) (4189755467/5000000000) (imul_nn (104213667/125000000) (2084334139/2500000000) pt284.1 hd10.1 (by norm_num)) (imul_px (-21087189/5000000000) (21087189/5000000000) pt284.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (682228337/1250000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (5585348541/10000000000) := sin_encl2 _ (599/1024) (iadd (682228337/1250000000) (5585348541/10000000000) (imul_nn (2760753543/5000000000) (5521668151/10000000000) pt284.2 hd10.1 (by norm_num)) (imul_px (-6368039/1000000000) (6368039/1000000000) pt284.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (4147459491/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (4189755467/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (682228337/1250000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (5585348541/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (519026353/2500000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (2135349297/10000000000) := imul_nn (519026353/2500000000) (2135349297/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (1366019797/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (711656693/5000000000) := imul_nn (1366019797/10000000000) (711656693/5000000000) hp10 hs10 (by norm_num)
  have hS10 : (2799462633/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (413597347/1250000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (750167597/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (124320071/1000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (3965125/16777216) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4040111/16777216) := rpow_mid 11 (by norm_num) rp288 rp289 h1 h2
  have hx11r : (4264656742670236369/128000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (136533758937917235957/4096000000000000000) := imul_nn (4264656742670236369/128000000000000000) (136533758937917235957/4096000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (1994077/1048576) (2010787/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (3911/2048) (8355/1048576) (by norm_num) hx11
  have hc11r : (-3399379299/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3248977481/10000000000) := cos_encl2 _ (3911/2048) (isub (-3399379299/10000000000) (-3248977481/10000000000) (imul_py (-3324231153/10000000000) (-3324125627/10000000000) pt287.1 hd11.1 (by norm_num)) (imul_px (-37574073/5000000000) (37574073/5000000000) pt287.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (9404516887/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (9457790887/10000000000) := sin_encl2 _ (3911/2048) (iadd (9404516887/10000000000) (9457790887/10000000000) (imul_nn (294718881/312500000) (4715651791/5000000000) pt287.2 hd11.1 (by norm_num)) (imul_nx (-5297461/2000000000) (5297461/2000000000) pt287.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-3399379299/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-3248977481/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (9404516887/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (9457790887/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-32744097/400000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-383931453/5000000000) := imul_px (-32744097/400000000) (-383931453/5000000000) hp11 hc11 (by norm_num)
  have hi11 : (2222662271/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (227752477/1000000000) := imul_nn (2222662271/10000000000) (227752477/1000000000) hp11 hs11 (by norm_num)
  have hS11 : (123803763/625000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (254091587/1000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (743207467/2500000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (88018137/250000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (3762917/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (3836687/16777216) := rpow_mid 12 (by norm_num) rp291 rp292 h1 h2
  have hx12r : (8838812953292583091/256000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (141488099732329778527/4096000000000000000) := imul_nn (8838812953292583091/256000000000000000) (141488099732329778527/4096000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (1630657/524288) (1639487/524288) hx12r (by norm_num)
  have hd12 := dtrig _ (6387/2048) (4415/524288) (by norm_num) hx12
  have hc12r : (-9999300449/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1999016547/2000000000) := cos_encl2 _ (6387/2048) (isub (-9999300449/10000000000) (-1999016547/2000000000) (imul_py (-9997368827/10000000000) (-9997014357/10000000000) pt290.1 hd12.1 (by norm_num)) (imul_px (-965811/5000000000) (965811/5000000000) pt290.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (72593779/5000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (62714053/2000000000) := sin_encl2 _ (6387/2048) (iadd (72593779/5000000000) (62714053/2000000000) (imul_nn (57343711/2500000000) (229382979/10000000000) pt290.2 hd12.1 (by norm_num)) (imul_nx (-42093643/5000000000) (42093643/5000000000) pt290.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-9999300449/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-1999016547/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (72593779/5000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (62714053/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-1143341841/5000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-224177043/1000000000) := imul_px (-1143341841/5000000000) (-224177043/1000000000) hp12 hc12 (by norm_num)
  have hi12 : (32563729/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (35854309/5000000000) := imul_nn (32563729/10000000000) (35854309/5000000000) hp12 hs12 (by norm_num)
  have hS12 : (-152911737/5000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (1869659/62500000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (3005393597/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (1796217049/5000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (3586023/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (914653/4194304) := rpow_mid 13 (by norm_num) rp294 rp295 h1 h2
  have hx13r : (9123524864487350643/256000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (14604565146455330177/409600000000000000) := imul_nn (9123524864487350643/256000000000000000) (14604565146455330177/409600000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (4427967/1048576) (4446017/1048576) hx13r (by norm_num)
  have hd13 := dtrig _ (4333/1024) (9025/1048576) (by norm_num) hx13
  have hc13r : (-2351232653/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-284355207/625000000) := cos_encl2 _ (4333/1024) (isub (-2351232653/5000000000) (-284355207/625000000) (imul_py (-925231997/2000000000) (-4625988633/10000000000) pt293.1 hd13.1 (by norm_num)) (imul_nx (-76305321/10000000000) (76305321/10000000000) pt293.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-2226351141/2500000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4412721147/5000000000) := sin_encl2 _ (4333/1024) (iadd (-2226351141/2500000000) (-4412721147/5000000000) (imul_py (-4432793809/5000000000) (-221631481/250000000) pt293.2 hd13.1 (by norm_num)) (imul_nx (-19908473/5000000000) (19908473/5000000000) pt293.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-2351232653/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-284355207/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-2226351141/2500000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-4412721147/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-1025467873/10000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-972465813/10000000000) := imul_px (-1025467873/10000000000) (-972465813/10000000000) hp13 hc13 (by norm_num)
  have hi13 : (-971001983/5000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-943191023/5000000000) := imul_px (-971001983/5000000000) (-943191023/5000000000) hp13 hs13 (by norm_num)
  have hS13 : (-1331291347/10000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-673320373/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (1063389631/10000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (426513013/2500000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (3429667/16777216) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (3501117/16777216) := rpow_mid 14 (by norm_num) rp297 rp298 h1 h2
  have hx14r : (117339086517976703/3200000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (18783160661376759841/512000000000000000) := imul_nn (117339086517976703/3200000000000000) (18783160661376759841/512000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (2753833/524288) (2762967/524288) hx14r (by norm_num)
  have hd14 := dtrig _ (10775/2048) (4567/524288) (by norm_num) hx14
  have hc14r : (5142479331/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1058261423/2000000000) := cos_encl2 _ (10775/2048) (isub (5142479331/10000000000) (1058261423/2000000000) (imul_nn (5216794257/10000000000) (5216992189/10000000000) pt296.1 hd14.1 (by norm_num)) (imul_nx (-37157463/5000000000) (37157463/5000000000) pt296.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-4288369693/5000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8485526721/10000000000) := sin_encl2 _ (10775/2048) (iadd (-4288369693/5000000000) (-8485526721/10000000000) (imul_py (-8531294891/10000000000) (-533185701/625000000) pt296.2 hd14.1 (by norm_num)) (imul_px (-9088899/2000000000) (9088899/2000000000) pt296.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (5142479331/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (1058261423/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-4288369693/5000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-8485526721/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (525623311/5000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (1104204971/10000000000) := imul_nn (525623311/5000000000) (1104204971/10000000000) hp14 hc14 (by norm_num)
  have hi14 : (-447454573/2500000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-86732301/500000000) := imul_px (-447454573/2500000000) (-86732301/500000000) hp14 hs14 (by norm_num)
  have hS14 : (-11201789/400000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (215442299/5000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-726428661/10000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (-1787123/625000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (3290237/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (1680297/8388608) := rpow_mid 15 (by norm_num) rp300 rp301 h1 h2
  have hx15r : (9632534565317220947/256000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (602319025002381401/16000000000000000) := imul_nn (9632534565317220947/256000000000000000) (602319025002381401/16000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 5 (6512871/1048576) (6531865/1048576) hx15r (by norm_num)
  have hd15 := dtrig _ (12739/2048) (9497/1048576) (by norm_num) hx15
  have hc15r : (9974071321/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (199717593/200000000) := cos_encl2 _ (12739/2048) (isub (9974071321/10000000000) (199717593/200000000) (imul_nn (155933919/156250000) (1996036031/2000000000) pt299.1 hd15.1 (by norm_num)) (imul_nx (-1139899/2000000000) (1139899/2000000000) pt299.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (-719679499/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-107774361/2000000000) := sin_encl2 _ (12739/2048) (iadd (-719679499/10000000000) (-107774361/2000000000) (imul_py (-314644279/5000000000) (-314631373/5000000000) pt299.2 hd15.1 (by norm_num)) (imul_px (-90390941/10000000000) (90390941/10000000000) pt299.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (9974071321/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (199717593/200000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (-719679499/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (-107774361/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (978024557/5000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (2000241711/10000000000) := imul_nn (978024557/5000000000) (2000241711/10000000000) hp15 hc15 (by norm_num)
  have hi15 : (-2883137/200000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (-21135997/2000000000) := imul_px (-2883137/200000000) (-21135997/2000000000) hp15 hs15 (by norm_num)
  have hS15 : (1676004389/10000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (2431126309/10000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-870585511/10000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-134273953/10000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (3164945/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (3234253/16777216) := rpow_mid 16 (by norm_num) rp303 rp304 h1 h2
  have hx16r : (4931049042501780497/128000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (39467107313915462691/1024000000000000000) := imul_nn (4931049042501780497/128000000000000000) (39467107313915462691/1024000000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (864765/1048576) (884227/1048576) hx16r (by norm_num)
  have hd16 := dtrig _ (427/512) (9731/1048576) (by norm_num) hx16
  have hc16r : (1662570569/2500000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (848504087/1250000000) := cos_encl2 _ (427/512) (isub (1662570569/2500000000) (848504087/1250000000) (imul_nn (1343802563/2000000000) (6719302157/10000000000) pt302.1 hd16.1 (by norm_num)) (imul_px (-68730539/10000000000) (68730539/10000000000) pt302.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (7343469229/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (7468501147/10000000000) := sin_encl2 _ (427/512) (iadd (7343469229/10000000000) (7468501147/10000000000) (imul_nn (7405825729/10000000000) (7406144647/10000000000) pt302.2 hd16.1 (by norm_num)) (imul_px (-124713/20000000) (124713/20000000) pt302.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (1662570569/2500000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (848504087/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (7343469229/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (7468501147/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (1254545309/10000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (654286597/5000000000) := imul_nn (1254545309/10000000000) (654286597/5000000000) hp16 hc16 (by norm_num)
  have hi16 : (277062371/2000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (1439751521/10000000000) := imul_nn (277062371/2000000000) (1439751521/10000000000) hp16 hs16 (by norm_num)
  have hS16 : (1465274849/5000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (3739699503/10000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (64340793/1250000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (20398087/156250000) := SI_step 15 hI15 hi16 (by norm_num)
  have e1 := imul_py (-379813231/2500000000) (-233528179/2000000000) hM hS16 (by norm_num)
  have e2 := imul_nn (7151881271/10000000000) (4536901077/2500000000) hT hI16 (by norm_num)
  have e3 := icmul (1254545309/625000000) (654286597/312500000) (((16:ℕ)):ℝ) (by positivity) hr16 (by norm_num)
  have hPR : (25705353291/10000000000) ≤ PRe 16 σ t ∧ PRe 16 σ t ≤ (37917134517/10000000000) := iadd (25705353291/10000000000) (37917134517/10000000000) (iadd (5632628347/10000000000) (16979963413/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (20359307179/5000000000) (1039720459/200000000) hT hS16 (by norm_num)
  have f2 := imul_py (-265175131/5000000000) (-205086277/10000000000) hM hI16 (by norm_num)
  have f3 := icmul (277062371/125000000) (1439751521/625000000) (((16:ℕ)):ℝ) (by positivity) hi16 (by norm_num)
  have hPI : (17887676299/10000000000) ≤ PIm 16 σ t ∧ PIm 16 σ t ≤ (7587845883/2500000000) := isub (17887676299/10000000000) (7587845883/2500000000) (isub (8184740127/2000000000) (13129093303/2500000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (19/32) ≤ σ ∧ σ ≤ (77/128) := ⟨h1, h2⟩
  have h2s : (3/16) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (13/64) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-531607861/10000000000) (-62482237/1250000000) hM hr16 (by norm_num)
  have u2 := imul_nn (962412943/500000000) (20014163051/10000000000) hT hi16 (by norm_num)
  have hY := iadd (18716650999/10000000000) (3902861031/2000000000) u1 u2 (by norm_num)
  have v1 := imul_nn (17431319/10000000) (9095318493/5000000000) hT hr16 (by norm_num)
  have v2 := imul_py (-36556191/625000000) (-4312189/78125000) hM hi16 (by norm_num)
  have hYI := isub (2247909899/1250000000) (9387768021/5000000000) v1 v2 (by norm_num)
  have hm := imul_py (-2443847657/10000000000) (-73928833/312500000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-1934856067301/10000000000) (-483236427307/2500000000) hm hsq (by norm_num)
  have hwi := imul_nn (26052246093/10000000000) (28236656189/10000000000) hT h2s (by norm_num)
  have g1 := imul_py (-31648759799/1250000000) (-121248398603/5000000000) hw hr16 (by norm_num)
  have g2 := imul_nn (451131067/1250000000) (406537687/1000000000) hwi hi16 (by norm_num)
  have hZ := iadd (-7799407183/312500000) (-14901963771/625000000) g1 g2 (by norm_num)
  have g3 := imul_nn (408546539/1250000000) (1847486569/5000000000) hwi hr16 (by norm_num)
  have g4 := imul_py (-139285598291/5000000000) (-133886630303/5000000000) hw hi16 (by norm_num)
  have hZI := isub (135520816459/5000000000) (7056654243/250000000) g3 g4 (by norm_num)
  have hPR2 : (2929659903/2000000000) ≤ PRe2 16 σ t ∧ PRe2 16 σ t ≤ (1707311169/625000000) := PRe2_encl 16 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (9911583449/10000000000) ≤ PIm2 16 σ t ∧ PIm2 16 σ t ≤ (22829880237/10000000000) := PIm2_encl 16 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (2929659903/2000000000)^2 ≤ PRe2 16 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (9911583449/10000000000)^2 ≤ PIm2 16 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 16 σ t (19/32) (77/128) (56939/4096) (3234253/16777216) (2929659903/2000000000) (9911583449/10000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp16.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile8 (σ t : ℝ) (h1 : (19/32) ≤ σ) (h2 : σ ≤ (77/128)) (h3 : (56939/4096) ≤ t) (h4 : t ≤ (28483/2048)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (56939/4096) ≤ t ∧ t ≤ (28483/2048) := ⟨h3, h4⟩
  have hM : (-13/32) ≤ σ - 1 ∧ σ - 1 ≤ (-51/128) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11056851/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11116893/16777216) := rpow_mid 2 (by norm_num) rp261 rp262 h1 h2
  have hx2r : (19733553656924849073/2048000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (9871455571957117411/1024000000000000000) := imul_nn (19733553656924849073/2048000000000000000) (9871455571957117411/1024000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (3514905/1048576) (3519975/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (3435/1024) (2535/1048576) (by norm_num) hx2
  have hc2r : (-2444832967/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9769086923/10000000000) := cos_encl2 _ (3435/1024) (isub (-2444832967/2500000000) (-9769086923/10000000000) (imul_py (-4887111839/5000000000) (-9774195113/10000000000) pt305.1 hd2.1 (by norm_num)) (imul_nx (-510819/1000000000) (510819/1000000000) pt305.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-42731567/200000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1044656271/5000000000) := sin_encl2 _ (3435/1024) (iadd (-42731567/200000000) (-1044656271/5000000000) (imul_py (-1056474267/5000000000) (-1056471179/5000000000) pt305.2 hd2.1 (by norm_num)) (imul_nx (-2953727/1250000000) (2953727/1250000000) pt305.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-2444832967/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-9769086923/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-42731567/200000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-1044656271/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-3239982903/5000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-3219107941/5000000000) := imul_px (-3239982903/5000000000) (-3219107941/5000000000) hp2 hc2 (by norm_num)
  have hi2 : (-1415736253/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-1376939861/10000000000) := imul_px (-1415736253/10000000000) (-1376939861/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (1760017097/5000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (1780892059/5000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-1415736253/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-1376939861/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (4331831/8388608) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (8738347/16777216) := rpow_mid 3 (by norm_num) rp264 rp265 h1 h2
  have hx3r : (31276942552210224071/2048000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (31291773818159098517/2048000000000000000) := imul_nn (31276942552210224071/2048000000000000000) (31291773818159098517/2048000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (2836555/1048576) (2844597/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (1387/512) (4021/1048576) (by norm_num) hx3
  have hc3r : (-9094830147/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9062609977/10000000000) := cos_encl2 _ (1387/512) (isub (-9094830147/10000000000) (-9062609977/10000000000) (imul_py (-9078753439/10000000000) (-1815737337/2000000000) pt306.1 hd3.1 (by norm_num)) (imul_px (-4019177/2500000000) (4019177/2500000000) pt306.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (4157556833/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (845443339/2000000000) := sin_encl2 _ (1387/512) (iadd (4157556833/10000000000) (845443339/2000000000) (imul_nn (4192371351/10000000000) (4192402177/10000000000) pt306.2 hd3.1 (by norm_num)) (imul_nx (-17407259/5000000000) (17407259/5000000000) pt306.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-9094830147/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-9062609977/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (4157556833/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (845443339/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-473700653/1000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-4679881911/10000000000) := imul_px (-473700653/1000000000) (-4679881911/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (429387893/2000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (1100864599/5000000000) := imul_nn (429387893/2000000000) (1100864599/5000000000) hp3 hs3 (by norm_num)
  have hS3 : (-76060771/625000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-1118097793/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (182800803/2500000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (824789337/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (910863/2097152) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (3683129/8388608) := rpow_mid 4 (by norm_num) rp267 rp268 h1 h2
  have hx4r : (39467107313876174781/2048000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1974291114390158837/102400000000000000) := imul_nn (39467107313876174781/2048000000000000000) (1974291114390158837/102400000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (110491/262144) (112997/262144) hx4r (by norm_num)
  have hd4 := dtrig _ (873/2048) (1253/262144) (by norm_num) hx4
  have hc4r : (2271319499/2500000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (912490889/1000000000) := cos_encl2 _ (873/2048) (isub (2271319499/2500000000) (912490889/1000000000) (imul_nn (9105041437/10000000000) (9105145449/10000000000) pt307.1 hd4.1 (by norm_num)) (imul_px (-19763441/10000000000) (19763441/10000000000) pt307.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (4091202263/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4178291331/10000000000) := sin_encl2 _ (873/2048) (iadd (4091202263/10000000000) (4178291331/10000000000) (imul_nn (206736159/500000000) (2067385207/5000000000) pt307.2 hd4.1 (by norm_num)) (imul_px (-43520917/10000000000) (43520917/10000000000) pt307.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (2271319499/2500000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (912490889/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (4091202263/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (4178291331/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (789207799/2000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (4006411619/10000000000) := imul_nn (789207799/2000000000) (4006411619/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (1776945479/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (1834533927/10000000000) := imul_nn (1776945479/10000000000) (1834533927/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (2729066659/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (1444156913/5000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (2508148691/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (20775963/78125000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (6371557/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3226091/8388608) := rpow_mid 5 (by norm_num) rp270 rp271 h1 h2
  have hx5r : (91639785296032095813/4096000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (4584162005988582017/204800000000000000) := imul_nn (91639785296032095813/4096000000000000000) (4584162005988582017/204800000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (1847295/524288) (1852929/524288) hx5r (by norm_num)
  have hd5 := dtrig _ (7227/2048) (2817/524288) (by norm_num) hx5
  have hc5r : (-2319982127/2500000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-461960833/500000000) := cos_encl2 _ (7227/2048) (isub (-2319982127/2500000000) (-461960833/500000000) (imul_py (-4629819707/5000000000) (-4629752877/5000000000) pt308.1 hd5.1 (by norm_num)) (imul_nx (-10144547/5000000000) (10144547/5000000000) pt308.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-1912935741/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-931578217/2500000000) := sin_encl2 _ (7227/2048) (iadd (-1912935741/5000000000) (-931578217/2500000000) (imul_py (-3776119429/10000000000) (-3776064921/10000000000) pt308.2 hd5.1 (by norm_num)) (imul_nx (-49752053/10000000000) (49752053/10000000000) pt308.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-2319982127/2500000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-461960833/500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-1912935741/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-931578217/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-223054691/625000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-1754408943/5000000000) := imul_px (-223054691/625000000) (-1754408943/5000000000) hp5 hc5 (by norm_num)
  have hi5 : (-1471353717/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-707579101/5000000000) := imul_px (-1471353717/10000000000) (-707579101/5000000000) hp5 hs5 (by norm_num)
  have hS5 : (-839808397/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-31025203/500000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (518397487/5000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (622082531/5000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (5709697/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (2895095/8388608) := rpow_mid 6 (by norm_num) rp273 rp274 h1 h2
  have hx6r : (102020992418323042619/4096000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (10206936992409608087/409600000000000000) := imul_nn (102020992418323042619/4096000000000000000) (10206936992409608087/409600000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (6352179/1048576) (6364877/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (12419/2048) (6349/1048576) (by norm_num) hx6
  have hc6r : (4873663157/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (488692009/500000000) := cos_encl2 _ (12419/2048) (isub (4873663157/5000000000) (488692009/500000000) (imul_nn (4880246893/5000000000) (2440168177/2500000000) pt309.1 hd6.1 (by norm_num)) (imul_nx (-822967/625000000) (822967/625000000) pt309.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-2233787777/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1057774271/5000000000) := sin_encl2 _ (12419/2048) (iadd (-2233787777/10000000000) (-1057774271/5000000000) (imul_py (-543672023/2500000000) (-2174648227/10000000000) pt309.2 hd6.1 (by norm_num)) (imul_px (-11819937/2000000000) (11819937/2000000000) pt309.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (4873663157/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (488692009/500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-2233787777/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-1057774271/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (1658626789/5000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (3373169403/10000000000) := imul_nn (1658626789/5000000000) (3373169403/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (-770929793/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-359986459/5000000000) := imul_px (-770929793/10000000000) (-359986459/5000000000) hp6 hs6 (by norm_num)
  have hS6 : (2477445181/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (2752665343/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (265865181/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (32762009/625000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (5204037/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (5283761/16777216) := rpow_mid 7 (by norm_num) rp276 rp277 h1 h2
  have hx7r : (110798177977007285881/4096000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (13856339693891964633/512000000000000000) := imul_nn (110798177977007285881/4096000000000000000) (13856339693891964633/512000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (251295/131072) (253025/131072) hx7r (by norm_num)
  have hd7 := dtrig _ (985/512) (865/131072) (by norm_num) hx7
  have hc7r : (-140774659/400000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-848860637/2500000000) := cos_encl2 _ (985/512) (isub (-140774659/400000000) (-848860637/2500000000) (imul_py (-3457442157/10000000000) (-1728683433/5000000000) pt310.1 hd7.1 (by norm_num)) (imul_px (-30962159/5000000000) (30962159/5000000000) pt310.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (4680133267/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (4703052569/5000000000) := sin_encl2 _ (985/512) (iadd (4680133267/5000000000) (4703052569/5000000000) (imul_nn (9383083669/10000000000) (9383288003/10000000000) pt310.2 hd7.1 (by norm_num)) (imul_nx (-4563427/2000000000) (4563427/2000000000) pt310.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-140774659/400000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-848860637/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (4680133267/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (4703052569/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-221675531/2000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-263303647/2500000000) := imul_px (-221675531/2000000000) (-263303647/2500000000) hp7 hc7 (by norm_num)
  have hi7 : (580682437/2000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (2962327689/10000000000) := imul_nn (580682437/2000000000) (2962327689/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (684533763/5000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (339890151/2000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (1584638683/5000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (3486519833/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (4802359/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (2440509/8388608) := rpow_mid 8 (by norm_num) rp279 rp280 h1 h2
  have hx8r : (118401321941654944039/4096000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (59228733431692147141/2048000000000000000) := imul_nn (118401321941654944039/4096000000000000000) (59228733431692147141/2048000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (1978573/524288) (1985843/524288) hx8r (by norm_num)
  have hd8 := dtrig _ (7743/2048) (3635/524288) (by norm_num) hx8
  have hc8r : (-201681893/250000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-998045701/1250000000) := cos_encl2 _ (7743/2048) (isub (-201681893/250000000) (-998045701/1250000000) (imul_py (-1605183423/2000000000) (-8025724213/10000000000) pt311.1 hd8.1 (by norm_num)) (imul_nx (-8271721/2000000000) (8271721/2000000000) pt311.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-376308303/625000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-5909498697/10000000000) := sin_encl2 _ (7743/2048) (iadd (-376308303/625000000) (-5909498697/10000000000) (imul_py (-298264373/500000000) (-1193028817/2000000000) pt311.2 hd8.1 (by norm_num)) (imul_nx (-13911347/2500000000) (13911347/2500000000) pt311.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-201681893/250000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-998045701/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-376308303/625000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-5909498697/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-293377921/1250000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-142841749/625000000) := imul_px (-293377921/1250000000) (-142841749/625000000) hp8 hc8 (by norm_num)
  have hi8 : (-875839043/5000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-845776029/5000000000) := imul_px (-875839043/5000000000) (-845776029/5000000000) hp8 hs8 (by norm_num)
  have hS8 : (-488977921/5000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-586017229/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (17719991/125000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (71798711/400000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (1118467/4194304) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (4551333/16777216) := rpow_mid 9 (by norm_num) rp282 rp283 h1 h2
  have hx9r : (31276942552223433919/1024000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (62583547636292932613/2048000000000000000) := imul_nn (31276942552223433919/1024000000000000000) (62583547636292932613/2048000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (5673997/1048576) (5689331/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (11097/2048) (7667/1048576) (by norm_num) hx9
  have hc9r : (1608164629/2500000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (6544106031/10000000000) := cos_encl2 _ (11097/2048) (isub (1608164629/2500000000) (6544106031/10000000000) (imul_nn (129765911/200000000) (6488468997/10000000000) pt312.1 hd9.1 (by norm_num)) (imul_nx (-27818517/5000000000) (27818517/5000000000) pt312.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-7656632369/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1512308783/2000000000) := sin_encl2 _ (11097/2048) (iadd (-7656632369/10000000000) (-1512308783/2000000000) (imul_py (-1521837969/2000000000) (-7608986439/10000000000) pt312.2 hd9.1 (by norm_num)) (imul_px (-11860631/2500000000) (11860631/2500000000) pt312.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (1608164629/2500000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (6544106031/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-7656632369/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-1512308783/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (171535403/1000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (443822231/2500000000) := imul_nn (171535403/1000000000) (443822231/2500000000) hp9 hc9 (by norm_num)
  have hi9 : (-1038547861/5000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-2016386351/10000000000) := imul_px (-1038547861/5000000000) (-2016386351/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (184349547/2500000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (237854339/2000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-329748221/5000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-13838661/625000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (4199109/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (4275335/16777216) := rpow_mid 10 (by norm_num) rp285 rp286 h1 h2
  have hx10r : (13110689260993469029/409600000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (32792265601887409527/1024000000000000000) := imul_nn (13110689260993469029/409600000000000000) (32792265601887409527/1024000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (621195/1048576) (637301/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (1229/2048) (8053/1048576) (by norm_num) hx10
  have hc10r : (820919093/1000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (8296175091/10000000000) := cos_encl2 _ (1229/2048) (isub (820919093/1000000000) (8296175091/10000000000) (imul_nn (8252561319/10000000000) (4126402351/5000000000) pt313.1 hd10.1 (by norm_num)) (imul_px (-43370389/10000000000) (43370389/10000000000) pt313.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (2791841559/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (2855305869/5000000000) := sin_encl2 _ (1229/2048) (iadd (2791841559/5000000000) (2855305869/5000000000) (imul_nn (5647064157/10000000000) (5647230699/10000000000) pt313.2 hd10.1 (by norm_num)) (imul_px (-63381039/10000000000) (63381039/10000000000) pt313.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (820919093/1000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (8296175091/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (2791841559/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (2855305869/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (2054648847/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (2114112839/10000000000) := imul_nn (2054648847/10000000000) (2114112839/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (349379987/2500000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (181904273/1250000000) := imul_nn (349379987/2500000000) (181904273/1250000000) hp10 hs10 (by norm_num)
  have hS10 : (558409407/2000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (1651692267/5000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (369011753/5000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (154226951/1250000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (3965125/16777216) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4040111/16777216) := rpow_mid 11 (by norm_num) rp288 rp289 h1 h2
  have hx11r : (68266879468906547263/2048000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (68299251055141408029/2048000000000000000) := imul_nn (68266879468906547263/2048000000000000000) (68299251055141408029/2048000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (2010395/1048576) (2027237/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (3943/2048) (8421/1048576) (by norm_num) hx11
  have hc11r : (-3546498907/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1697878071/5000000000) := cos_encl2 _ (3943/2048) (isub (-3546498907/10000000000) (-1697878071/5000000000) (imul_py (-1735591747/5000000000) (-694214311/2000000000) pt314.1 hd11.1 (by norm_num)) (imul_px (-75315413/10000000000) (75315413/10000000000) pt314.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (9350034201/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (9406090023/10000000000) := sin_encl2 _ (3943/2048) (iadd (9350034201/10000000000) (9406090023/10000000000) (imul_nn (9377910899/10000000000) (375128533/400000000) pt314.2 hd11.1 (by norm_num)) (imul_nx (-13938349/5000000000) (13938349/5000000000) pt314.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-3546498907/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-1697878071/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (9350034201/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (9406090023/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-854030207/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-160510511/2000000000) := imul_px (-854030207/10000000000) (-160510511/2000000000) hp11 hc11 (by norm_num)
  have hi11 : (27622323/125000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (2265074717/10000000000) := imul_nn (27622323/125000000) (2265074717/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (484504207/2500000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (2500831979/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (1473904673/5000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (139955613/400000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (3762917/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (3836687/16777216) := rpow_mid 12 (by norm_num) rp291 rp292 h1 h2
  have hx12r : (141488099732225580157/4096000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (70777596105937039319/2048000000000000000) := imul_nn (141488099732225580157/4096000000000000000) (70777596105937039319/2048000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (1639477/524288) (1648075/524288) hx12r (by norm_num)
  have hd12 := dtrig _ (6421/2048) (4299/524288) (by norm_num) hx12
  have hc12r : (-5000159429/5000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9998943179/10000000000) := cos_encl2 _ (6421/2048) (isub (-5000159429/5000000000) (-9998943179/10000000000) (imul_py (-9999799103/10000000000) (-4999731467/5000000000) pt315.1 hd12.1 (by norm_num)) (imul_px (-103951/2000000000) (103951/2000000000) pt315.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-9305177/5000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1817279/125000000) := sin_encl2 _ (6421/2048) (iadd (-9305177/5000000000) (1817279/125000000) (imul_nn (63384917/10000000000) (63387049/10000000000) pt315.2 hd12.1 (by norm_num)) (imul_nx (-81995271/10000000000) (81995271/10000000000) pt315.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-5000159429/5000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-9998943179/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-9305177/5000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (1817279/125000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-71466143/312500000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-2242636279/10000000000) := imul_px (-71466143/312500000) (-2242636279/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (-2127949/5000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (4155833/1250000000) := imul_px (-2127949/5000000000) (4155833/1250000000) hp12 hs12 (by norm_num)
  have hS12 : (-87224937/2500000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (2581957/100000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (367944181/1250000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (3532136989/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (3586023/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (914653/4194304) := rpow_mid 13 (by norm_num) rp294 rp295 h1 h2
  have hx13r : (146045651464449046461/4096000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (7305745254860239369/204800000000000000) := imul_nn (146045651464449046461/4096000000000000000) (7305745254860239369/204800000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (1111341/262144) (1115859/262144) hx13r (by norm_num)
  have hd13 := dtrig _ (2175/512) (2259/262144) (by norm_num) hx13
  have hc13r : (-4555396237/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4401130763/10000000000) := cos_encl2 _ (2175/512) (isub (-4555396237/10000000000) (-4401130763/10000000000) (imul_py (-4478346641/10000000000) (-4478180359/10000000000) pt316.1 hd13.1 (by norm_num)) (imul_nx (-19262399/2500000000) (19262399/2500000000) pt316.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-8979755581/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-556390011/625000000) := sin_encl2 _ (2175/512) (iadd (-8979755581/10000000000) (-556390011/625000000) (imul_py (-8941163871/10000000000) (-4470415943/5000000000) pt316.2 hd13.1 (by norm_num)) (imul_nx (-3859171/1000000000) (3859171/1000000000) pt316.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-4555396237/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-4401130763/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-8979755581/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-556390011/625000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-496698241/5000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-235178413/2500000000) := imul_px (-496698241/5000000000) (-235178413/2500000000) hp13 hc13 (by norm_num)
  have hi13 : (-122388607/625000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-118924819/625000000) := imul_px (-122388607/625000000) (-118924819/625000000) hp13 hs13 (by norm_num)
  have hS13 : (-134229623/1000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-10664343/156250000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (123166967/1250000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (325867977/2000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (3429667/16777216) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (3501117/16777216) := rpow_mid 14 (by norm_num) rp297 rp298 h1 h2
  have hx14r : (1878316066136372081/51200000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (9396033739932107177/256000000000000000) := imul_nn (1878316066136372081/51200000000000000) (9396033739932107177/256000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (2762961/524288) (2772271/524288) hx14r (by norm_num)
  have hd14 := dtrig _ (10811/2048) (4655/524288) (by norm_num) hx14
  have hc14r : (1322752537/2500000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (170033239/312500000) := cos_encl2 _ (10811/2048) (isub (1322752537/2500000000) (170033239/312500000) (imul_nn (2682965571/5000000000) (2683071327/5000000000) pt317.1 hd14.1 (by norm_num)) (imul_nx (-37460497/5000000000) (37460497/5000000000) pt317.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-2121480269/2500000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4195149823/5000000000) := sin_encl2 _ (10811/2048) (iadd (-2121480269/2500000000) (-4195149823/5000000000) (imul_py (-4219138331/5000000000) (-421897203/500000000) pt317.2 hd14.1 (by norm_num)) (imul_px (-23822207/5000000000) (23822207/5000000000) pt317.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (1322752537/2500000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (170033239/312500000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-2121480269/2500000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-4195149823/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (540804949/5000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (1135456589/10000000000) := imul_nn (540804949/5000000000) (1135456589/10000000000) hp14 hc14 (by norm_num)
  have hi14 : (-1770866069/10000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-1715179313/10000000000) := imul_px (-1770866069/10000000000) (-1715179313/10000000000) hp14 hs14 (by norm_num)
  have hS14 : (-65171583/2500000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (452938637/10000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-785530333/10000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (-21459857/2500000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (3290237/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (1680297/8388608) := rpow_mid 15 (by norm_num) rp300 rp301 h1 h2
  have hx15r : (154193670400505269469/4096000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (301302319836014497/8000000000000000) := imul_nn (154193670400505269469/4096000000000000000) (301302319836014497/8000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 5 (3265641/524288) (3275159/524288) hx15r (by norm_num)
  have hd15 := dtrig _ (12775/2048) (4759/524288) (by norm_num) hx15
  have hc15r : (9985169023/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1249227291/1250000000) := cos_encl2 _ (12775/2048) (isub (9985169023/10000000000) (1249227291/1250000000) (imul_nn (312165247/312500000) (9989699447/10000000000) pt318.1 hd15.1 (by norm_num)) (imul_nx (-4118881/10000000000) (4118881/10000000000) pt318.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (-272222371/5000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-363071601/10000000000) := sin_encl2 _ (12775/2048) (iadd (-272222371/5000000000) (-363071601/10000000000) (imul_py (-453767519/10000000000) (-56718603/1250000000) pt318.2 hd15.1 (by norm_num)) (imul_px (-90677223/10000000000) (90677223/10000000000) pt318.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (9985169023/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (1249227291/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (-272222371/5000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (-363071601/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (979112761/5000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (500457971/2500000000) := imul_nn (979112761/5000000000) (500457971/2500000000) hp15 hc15 (by norm_num)
  have hi15 : (-1090561/100000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (-8900401/1250000000) := imul_px (-1090561/100000000) (-8900401/1250000000) hp15 hs15 (by norm_num)
  have hS15 : (169753919/1000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (2454770521/10000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-894586433/10000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-39260659/2500000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (3164945/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (3234253/16777216) := rpow_mid 16 (by norm_num) rp303 rp304 h1 h2
  have hx16r : (78934214627778712319/2048000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (19742911143895293627/512000000000000000) := imul_nn (78934214627778712319/2048000000000000000) (19742911143895293627/512000000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (883773/1048576) (903107/1048576) hx16r (by norm_num)
  have hd16 := dtrig _ (1745/2048) (9667/1048576) (by norm_num) hx16
  have hc16r : (6514744209/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (6653796923/10000000000) := cos_encl2 _ (1745/2048) (isub (6514744209/10000000000) (6653796923/10000000000) (imul_nn (3292065329/5000000000) (3292205237/5000000000) pt319.1 hd16.1 (by norm_num)) (imul_px (-69386449/10000000000) (69386449/10000000000) pt319.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (3732650207/5000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1896756463/2500000000) := sin_encl2 _ (1745/2048) (iadd (3732650207/5000000000) (1896756463/2500000000) (imul_nn (7526003211/10000000000) (1505264611/2000000000) pt319.2 hd16.1 (by norm_num)) (imul_px (-60702797/10000000000) (60702797/10000000000) pt319.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (6514744209/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (6653796923/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (3732650207/5000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (1896756463/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (1228976673/10000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (1282695691/10000000000) := imul_nn (1228976673/10000000000) (1282695691/10000000000) hp16 hc16 (by norm_num)
  have hi16 : (5633179/40000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (1462600299/10000000000) := imul_nn (5633179/40000000) (1462600299/10000000000) hp16 hs16 (by norm_num)
  have hS16 : (2926515863/10000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (934366553/2500000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (513708317/10000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (1305557663/10000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have e1 := imul_py (-1518345649/10000000000) (-4554819/39062500) hM hS16 (by norm_num)
  have e2 := imul_nn (1785280631/2500000000) (1815732369/1000000000) hT hI16 (by norm_num)
  have e3 := icmul (1228976673/625000000) (1282695691/625000000) (((16:ℕ)):ℝ) (by positivity) hr16 (by norm_num)
  have hPR : (25286403643/10000000000) ≤ PRe 16 σ t ∧ PRe 16 σ t ≤ (18757210541/5000000000) := iadd (25286403643/10000000000) (18757210541/5000000000) (iadd (8996443/16000000) (8495645013/5000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (4068185711/1000000000) (10395922863/2000000000) hT hS16 (by norm_num)
  have f2 := imul_py (-530382801/10000000000) (-204680657/10000000000) hM hI16 (by norm_num)
  have f3 := icmul (5633179/2500000) (1462600299/625000000) (((16:ℕ)):ℝ) (by positivity) hi16 (by norm_num)
  have hPI : (17484932983/10000000000) ≤ PIm 16 σ t ∧ PIm 16 σ t ≤ (7494320279/2500000000) := isub (17484932983/10000000000) (7494320279/2500000000) (isub (40886537767/10000000000) (13127499279/2500000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (19/32) ≤ σ ∧ σ ≤ (77/128) := ⟨h1, h2⟩
  have h2s : (3/16) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (13/64) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-4168761/80000000) (-489670393/10000000000) hM hr16 (by norm_num)
  have u2 := imul_nn (9788439303/5000000000) (20341427889/10000000000) hT hi16 (by norm_num)
  have hY := iadd (19055783481/10000000000) (2481469687/1250000000) u1 u2 (by norm_num)
  have v1 := imul_nn (17084155953/10000000000) (8919682951/5000000000) hT hr16 (by norm_num)
  have v2 := imul_py (-148545343/2500000000) (-561117439/10000000000) hM hi16 (by norm_num)
  have hYI := isub (1102829587/625000000) (9216773637/5000000000) v1 v2 (by norm_num)
  have hm := imul_py (-2443847657/10000000000) (-73928833/312500000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-1891298017/9765625) (-1934777942299/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (1629037857/625000000) (28250045777/10000000000) hT h2s (by norm_num)
  have g1 := imul_py (-248418285241/10000000000) (-59444923963/2500000000) hw hr16 (by norm_num)
  have g2 := imul_nn (1835332369/5000000000) (4131852541/10000000000) hwi hi16 (by norm_num)
  have hZ := iadd (-244747620503/10000000000) (-233647843311/10000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (3203279241/10000000000) (3623621199/10000000000) hwi hr16 (by norm_num)
  have g4 := imul_py (-11330408633/400000000) (-54494752371/2000000000) hw hi16 (by norm_num)
  have hZI := isub (34459630137/1250000000) (8965119907/312500000) g3 g4 (by norm_num)
  have hPR2 : (1760724713/1250000000) ≤ PRe2 16 σ t ∧ PRe2 16 σ t ≤ (6692403373/2500000000) := PRe2_encl 16 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (2425994317/2500000000) ≤ PIm2 16 σ t ∧ PIm2 16 σ t ≤ (707775971/312500000) := PIm2_encl 16 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (1760724713/1250000000)^2 ≤ PRe2 16 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (2425994317/2500000000)^2 ≤ PIm2 16 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 16 σ t (19/32) (77/128) (28483/2048) (3234253/16777216) (1760724713/1250000000) (2425994317/2500000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp16.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile9 (σ t : ℝ) (h1 : (77/128) ≤ σ) (h2 : σ ≤ (39/64)) (h3 : (3557/256) ≤ t) (h4 : t ≤ (56939/4096)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (3557/256) ≤ t ∧ t ≤ (56939/4096) := ⟨h3, h4⟩
  have hM : (-51/128) ≤ σ - 1 ∧ σ - 1 ≤ (-25/64) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (10997137/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (1382107/2097152) := rpow_mid 2 (by norm_num) rp320 rp321 h1 h2
  have hx2r : (1232762260624206399/128000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (19733553656976663563/2048000000000000000) := imul_nn (1232762260624206399/128000000000000000) (19733553656976663563/2048000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (1755195/524288) (1757637/524288) hx2r (by norm_num)
  have hd2 := dtrig _ (6861/2048) (1221/524288) (by norm_num) hx2
  have hc2r : (-2447058849/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4889283723/5000000000) := cos_encl2 _ (6861/2048) (isub (-2447058849/2500000000) (-4889283723/5000000000) (imul_py (-9783414687/10000000000) (-1956677631/2000000000) pt260.1 hd2.1 (by norm_num)) (imul_nx (-4820709/10000000000) (4820709/10000000000) pt260.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-2092759467/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-511796299/2500000000) := sin_encl2 _ (6861/2048) (iadd (-2092759467/10000000000) (-511796299/2500000000) (imul_py (-2069975139/10000000000) (-517492381/2500000000) pt260.2 hd2.1 (by norm_num)) (imul_nx (-2848041/1250000000) (2848041/1250000000) pt260.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-2447058849/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-4889283723/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-2092759467/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-511796299/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-6450838403/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-1281931947/2000000000) := imul_px (-6450838403/10000000000) (-1281931947/2000000000) hp2 hc2 (by norm_num)
  have hi2 : (-689606073/5000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-670944931/5000000000) := imul_px (-689606073/5000000000) (-670944931/5000000000) hp2 hs2 (by norm_num)
  have hS2 : (3549161597/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (718068053/2000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-689606073/5000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-670944931/5000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (8589621/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (8663667/16777216) := rpow_mid 3 (by norm_num) rp322 rp323 h1 h2
  have hx3r : (1953881955394576073/128000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (62553885104524134061/4096000000000000000) := imul_nn (1953881955394576073/128000000000000000) (62553885104524134061/4096000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (707351/262144) (709353/262144) hx3r (by norm_num)
  have hd3 := dtrig _ (2767/1024) (1001/262144) (by norm_num) hx3
  have hc3r : (-2266531971/2500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2258392803/2500000000) := cos_encl2 _ (2767/1024) (isub (-2266531971/2500000000) (-2258392803/2500000000) (imul_py (-4524941269/5000000000) (-4524908279/5000000000) pt263.1 hd3.1 (by norm_num)) (imul_px (-8122673/5000000000) (8122673/5000000000) pt263.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (2109888713/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (2144461307/5000000000) := sin_encl2 _ (2767/1024) (iadd (2109888713/5000000000) (2144461307/5000000000) (imul_nn (4254334511/10000000000) (4254365529/10000000000) pt263.2 hd3.1 (by norm_num)) (imul_nx (-6911417/2000000000) (6911417/2000000000) pt263.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-2266531971/2500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-2258392803/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (2109888713/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (2144461307/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-4681701241/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-4625019609/10000000000) := imul_px (-4681701241/10000000000) (-4625019609/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (2160447167/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (221477731/1000000000) := imul_nn (2160447167/10000000000) (221477731/1000000000) hp3 hs3 (by norm_num)
  have hS3 : (-283134911/2500000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-64667459/625000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (781235021/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (109110931/1250000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (7208409/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (7286909/16777216) := rpow_mid 4 (by norm_num) rp324 rp325 h1 h2
  have hx4r : (2465524521250066803/128000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (3946710731392804621/204800000000000000) := imul_nn (2465524521250066803/128000000000000000) (3946710731392804621/204800000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (216191/524288) (221057/524288) hx4r (by norm_num)
  have hd4 := dtrig _ (427/1024) (2433/524288) (by norm_num) hx4
  have hc4r : (9124219389/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (1832381533/2000000000) := cos_encl2 _ (427/1024) (isub (9124219389/10000000000) (1832381533/2000000000) (imul_nn (4571507151/5000000000) (571444547/625000000) pt266.1 hd4.1 (by norm_num)) (imul_px (-18794913/10000000000) (18794913/10000000000) pt266.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (4007649173/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (511568933/1250000000) := sin_encl2 _ (427/1024) (iadd (4007649173/10000000000) (511568933/1250000000) (imul_nn (4050078513/10000000000) (1012530531/2500000000) pt266.2 hd4.1 (by norm_num)) (imul_px (-2121467/500000000) (2121467/500000000) pt266.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (9124219389/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (1832381533/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (4007649173/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (511568933/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (3920263359/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (795864909/2000000000) := imul_nn (3920263359/10000000000) (795864909/2000000000) hp4 hc4 (by norm_num)
  have hi4 : (860952567/5000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (1777532703/10000000000) := imul_nn (860952567/5000000000) (1777532703/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (557544743/2000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (2944645201/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (500628031/2000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (2650420151/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (786493/2097152) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3185781/8388608) := rpow_mid 5 (by norm_num) rp326 rp327 h1 h2
  have hx5r : (5724770654524775019/256000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (9163978529613589561/409600000000000000) := imul_nn (5724770654524775019/256000000000000000) (9163978529613589561/409600000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (1841661/524288) (1847299/524288) hx5r (by norm_num)
  have hd5 := dtrig _ (7205/2048) (2819/524288) (by norm_num) hx5
  have hc5r : (-4659717839/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9279766223/10000000000) := cos_encl2 _ (7205/2048) (isub (-4659717839/5000000000) (-9279766223/10000000000) (imul_py (-1859933633/2000000000) (-1162441717/1250000000) pt269.1 hd5.1 (by norm_num)) (imul_nx (-19767513/10000000000) (19767513/10000000000) pt269.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-3726437293/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1813189471/5000000000) := sin_encl2 _ (7205/2048) (iadd (-3726437293/10000000000) (-1813189471/5000000000) (imul_py (-367643469/1000000000) (-735276309/2000000000) pt269.2 hd5.1 (by norm_num)) (imul_nx (-50002603/10000000000) (50002603/10000000000) pt269.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-4659717839/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-9279766223/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-3726437293/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-1813189471/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-3539285793/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-1740091127/5000000000) := imul_px (-3539285793/10000000000) (-1740091127/5000000000) hp5 hc5 (by norm_num)
  have hi5 : (-1415206567/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-1359997583/10000000000) := imul_px (-1415206567/10000000000) (-1359997583/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (-375781039/5000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-535537053/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (271983397/2500000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (161302821/1250000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (5630329/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (2854851/8388608) := rpow_mid 6 (by norm_num) rp328 rp329 h1 h2
  have hx6r : (6373288432040869397/256000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (20404198483685379871/819200000000000000) := imul_nn (6373288432040869397/256000000000000000) (20404198483685379871/819200000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (6339795/1048576) (6352685/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (12395/2048) (6445/1048576) (by norm_num) hx6
  have hc6r : (4860132949/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (1218573393/1250000000) := cos_encl2 _ (12395/2048) (isub (4860132949/5000000000) (1218573393/1250000000) (imul_nn (9734334581/10000000000) (9734518461/10000000000) pt272.1 hd6.1 (by norm_num)) (imul_nx (-14068683/10000000000) (14068683/10000000000) pt272.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-2348751581/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2229043251/10000000000) := sin_encl2 _ (12395/2048) (iadd (-2348751581/10000000000) (-2229043251/10000000000) (imul_py (-457783807/2000000000) (-2288875797/10000000000) pt272.2 hd6.1 (by norm_num)) (imul_px (-29916273/5000000000) (29916273/5000000000) pt272.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (4860132949/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (1218573393/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-2348751581/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-2229043251/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (3262060581/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (414710697/1250000000) := imul_nn (3262060581/10000000000) (414710697/1250000000) hp6 hc6 (by norm_num)
  have hi6 : (-799338317/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-149610601/2000000000) := imul_px (-799338317/10000000000) (-149610601/2000000000) hp6 hs6 (by norm_num)
  have hS6 : (2510498503/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (2782148523/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (288595271/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (542369563/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (2562761/8388608) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (2602021/8388608) := rpow_mid 7 (by norm_num) rp330 rp331 h1 h2
  have hx7r : (6921602400186426103/256000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (27699544494277799889/1024000000000000000) := imul_nn (6921602400186426103/256000000000000000) (27699544494277799889/1024000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (998593/524288) (1005375/524288) hx7r (by norm_num)
  have hd7 := dtrig _ (1957/1024) (3391/524288) (by norm_num) hx7
  have hc7r : (-27192091/80000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-163850237/500000000) := cos_encl2 _ (1957/1024) (isub (-27192091/80000000) (-163850237/500000000) (imul_py (-417255371/1250000000) (-3337973147/10000000000) pt275.1 hd7.1 (by norm_num)) (imul_px (-60968407/10000000000) (60968407/10000000000) pt275.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (9404636959/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (1889602769/2000000000) := sin_encl2 _ (1957/1024) (iadd (9404636959/10000000000) (1889602769/2000000000) (imul_nn (4713113409/5000000000) (4713211993/5000000000) pt275.2 hd7.1 (by norm_num)) (imul_nx (-21589859/10000000000) (21589859/10000000000) pt275.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-27192091/80000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-163850237/500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (9404636959/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (1889602769/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-527161299/5000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-125142633/1250000000) := imul_px (-527161299/5000000000) (-125142633/1250000000) hp7 hc7 (by norm_num)
  have hi7 : (2873162843/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (1465316441/5000000000) := imul_nn (2873162843/10000000000) (1465316441/5000000000) hp7 hs7 (by norm_num)
  have hS7 : (291235181/2000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (1781007459/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (1580879057/5000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (694600489/2000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (1181243/4194304) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (1200591/4194304) := rpow_mid 8 (by norm_num) rp332 rp333 h1 h2
  have hx8r : (7396573563751850857/256000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (118401321941758914653/4096000000000000000) := imul_nn (7396573563751850857/256000000000000000) (118401321941758914653/4096000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (3942773/1048576) (3957387/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (7715/2048) (7307/1048576) (by norm_num) hx8
  have hc8r : (-8147521733/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-504107733/625000000) := cos_encl2 _ (7715/2048) (isub (-8147521733/10000000000) (-504107733/625000000) (imul_py (-8106721147/10000000000) (-4053262157/5000000000) pt278.1 hd8.1 (by norm_num)) (imul_nx (-20400293/5000000000) (20400293/5000000000) pt278.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-5911495707/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2899185101/5000000000) := sin_encl2 _ (7715/2048) (iadd (-5911495707/10000000000) (-2899185101/5000000000) (imul_py (-1171000807/2000000000) (-2927430937/5000000000) pt278.2 hd8.1 (by norm_num)) (imul_nx (-7061459/1250000000) (7061459/1250000000) pt278.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-8147521733/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-504107733/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-5911495707/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-2899185101/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-291521587/1250000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-567888003/2500000000) := imul_px (-291521587/1250000000) (-567888003/2500000000) hp8 hc8 (by norm_num)
  have hi8 : (-33842509/200000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-1632996609/10000000000) := imul_px (-33842509/200000000) (-1632996609/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (-875996791/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-490544553/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (183704083/1250000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (460001459/2500000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (2198863/8388608) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (4473873/16777216) := rpow_mid 9 (by norm_num) rp334 rp335 h1 h2
  have hx9r : (1953881955395401297/64000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (125107770208997763229/4096000000000000000) := imul_nn (1953881955395401297/64000000000000000) (125107770208997763229/4096000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (2829301/524288) (2837003/524288) hx9r (by norm_num)
  have hd9 := dtrig _ (11067/2048) (3851/524288) (by norm_num) hx9
  have hc9r : (3159779489/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (1286579449/2000000000) := cos_encl2 _ (11067/2048) (isub (3159779489/5000000000) (1286579449/2000000000) (imul_nn (6376142107/10000000000) (1594078529/2500000000) pt281.1 hd9.1 (by norm_num)) (imul_nx (-56583129/10000000000) (56583129/10000000000) pt281.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-1550050263/2000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3828186453/5000000000) := sin_encl2 _ (11067/2048) (iadd (-1550050263/2000000000) (-3828186453/5000000000) (imul_py (-1540683203/2000000000) (-3851604103/5000000000) pt281.2 hd9.1 (by norm_num)) (imul_px (-468353/100000000) (468353/100000000) pt281.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (3159779489/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (1286579449/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-1550050263/2000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-3828186453/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (82825687/500000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (1715419609/10000000000) := imul_nn (82825687/500000000) (1715419609/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (-1033355001/5000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-15679109/78125000) := imul_px (-1033355001/5000000000) (-15679109/78125000) hp9 hs9 (by norm_num)
  have hS9 : (780516949/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (76554691/625000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-298538669/5000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-41730029/2500000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (4124247/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (2099557/8388608) := rpow_mid 10 (by norm_num) rp336 rp337 h1 h2
  have hx10r : (819029517577649227/25600000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (65553446305019387391/2048000000000000000) := imul_nn (819029517577649227/25600000000000000) (65553446305019387391/2048000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (605367/1048576) (621385/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (599/1024) (8009/1048576) (by norm_num) hx10
  have hc10r : (4147459491/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (4189755467/5000000000) := cos_encl2 _ (599/1024) (isub (4147459491/5000000000) (4189755467/5000000000) (imul_nn (104213667/125000000) (2084334139/2500000000) pt284.1 hd10.1 (by norm_num)) (imul_px (-21087189/5000000000) (21087189/5000000000) pt284.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (682228337/1250000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (5585348541/10000000000) := sin_encl2 _ (599/1024) (iadd (682228337/1250000000) (5585348541/10000000000) (imul_nn (2760753543/5000000000) (5521668151/10000000000) pt284.2 hd10.1 (by norm_num)) (imul_px (-6368039/1000000000) (6368039/1000000000) pt284.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (4147459491/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (4189755467/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (682228337/1250000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (5585348541/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (127443279/625000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (1048640063/5000000000) := imul_nn (127443279/625000000) (1048640063/5000000000) hp10 hc10 (by norm_num)
  have hi10 : (1341666303/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (698969223/5000000000) := imul_nn (1341666303/10000000000) (698969223/5000000000) hp10 hs10 (by norm_num)
  have hS10 : (2819609413/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (1661077591/5000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (148917793/2000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (123101833/1000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (3891535/16777216) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (1982565/8388608) := rpow_mid 11 (by norm_num) rp338 rp339 h1 h2
  have hx11r : (4264656742670236369/128000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (136533758937917235957/4096000000000000000) := imul_nn (4264656742670236369/128000000000000000) (136533758937917235957/4096000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (1994077/1048576) (2010787/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (3911/2048) (8355/1048576) (by norm_num) hx11
  have hc11r : (-3399379299/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3248977481/10000000000) := cos_encl2 _ (3911/2048) (isub (-3399379299/10000000000) (-3248977481/10000000000) (imul_py (-3324231153/10000000000) (-3324125627/10000000000) pt287.1 hd11.1 (by norm_num)) (imul_px (-37574073/5000000000) (37574073/5000000000) pt287.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (9404516887/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (9457790887/10000000000) := sin_encl2 _ (3911/2048) (iadd (9404516887/10000000000) (9457790887/10000000000) (imul_nn (294718881/312500000) (4715651791/5000000000) pt287.2 hd11.1 (by norm_num)) (imul_nx (-5297461/2000000000) (5297461/2000000000) pt287.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-3399379299/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-3248977481/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (9404516887/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (9457790887/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-160681973/2000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-753611897/10000000000) := imul_px (-160681973/2000000000) (-753611897/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (136338199/625000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (2235255861/10000000000) := imul_nn (136338199/625000000) (2235255861/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (504049887/2500000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (513708657/2000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (2926000149/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (3466274191/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (3690571/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (1881461/8388608) := rpow_mid 12 (by norm_num) rp340 rp341 h1 h2
  have hx12r : (8838812953292583091/256000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (141488099732329778527/4096000000000000000) := imul_nn (8838812953292583091/256000000000000000) (141488099732329778527/4096000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (1630657/524288) (1639487/524288) hx12r (by norm_num)
  have hd12 := dtrig _ (6387/2048) (4415/524288) (by norm_num) hx12
  have hc12r : (-9999300449/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1999016547/2000000000) := cos_encl2 _ (6387/2048) (isub (-9999300449/10000000000) (-1999016547/2000000000) (imul_py (-9997368827/10000000000) (-9997014357/10000000000) pt290.1 hd12.1 (by norm_num)) (imul_px (-965811/5000000000) (965811/5000000000) pt290.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (72593779/5000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (62714053/2000000000) := sin_encl2 _ (6387/2048) (iadd (72593779/5000000000) (62714053/2000000000) (imul_nn (57343711/2500000000) (229382979/10000000000) pt290.2 hd12.1 (by norm_num)) (imul_nx (-42093643/5000000000) (42093643/5000000000) pt290.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-9999300449/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-1999016547/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (72593779/5000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (62714053/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-2242719391/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-1099335029/5000000000) := imul_px (-2242719391/10000000000) (-1099335029/5000000000) hp12 hc12 (by norm_num)
  have hi12 : (15968829/5000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (17582483/2500000000) := imul_nn (15968829/5000000000) (17582483/2500000000) hp12 hs12 (by norm_num)
  have hS12 : (-226519843/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (369873227/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (2957937807/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (3536604123/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (3514879/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (896507/4194304) := rpow_mid 13 (by norm_num) rp342 rp343 h1 h2
  have hx13r : (9123524864487350643/256000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (14604565146455330177/409600000000000000) := imul_nn (9123524864487350643/256000000000000000) (14604565146455330177/409600000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (4427967/1048576) (4446017/1048576) hx13r (by norm_num)
  have hd13 := dtrig _ (4333/1024) (9025/1048576) (by norm_num) hx13
  have hc13r : (-2351232653/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-284355207/625000000) := cos_encl2 _ (4333/1024) (isub (-2351232653/5000000000) (-284355207/625000000) (imul_py (-925231997/2000000000) (-4625988633/10000000000) pt293.1 hd13.1 (by norm_num)) (imul_nx (-76305321/10000000000) (76305321/10000000000) pt293.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-2226351141/2500000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4412721147/5000000000) := sin_encl2 _ (4333/1024) (iadd (-2226351141/2500000000) (-4412721147/5000000000) (imul_py (-4432793809/5000000000) (-221631481/250000000) pt293.2 hd13.1 (by norm_num)) (imul_nx (-19908473/5000000000) (19908473/5000000000) pt293.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-2351232653/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-284355207/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-2226351141/2500000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-4412721147/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-1005123393/10000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-476586411/5000000000) := imul_px (-1005123393/10000000000) (-476586411/5000000000) hp13 hc13 (by norm_num)
  have hi13 : (-1903476127/10000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-462239411/2500000000) := imul_px (-1903476127/10000000000) (-462239411/2500000000) hp13 hs13 (by norm_num)
  have hS13 : (-307910809/2500000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-116659919/2000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (13180771/125000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (1687646479/10000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (3359679/16777216) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (428709/2097152) := rpow_mid 14 (by norm_num) rp344 rp345 h1 h2
  have hx14r : (117339086517976703/3200000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (18783160661376759841/512000000000000000) := imul_nn (117339086517976703/3200000000000000) (18783160661376759841/512000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (2753833/524288) (2762967/524288) hx14r (by norm_num)
  have hd14 := dtrig _ (10775/2048) (4567/524288) (by norm_num) hx14
  have hc14r : (5142479331/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1058261423/2000000000) := cos_encl2 _ (10775/2048) (isub (5142479331/10000000000) (1058261423/2000000000) (imul_nn (5216794257/10000000000) (5216992189/10000000000) pt296.1 hd14.1 (by norm_num)) (imul_nx (-37157463/5000000000) (37157463/5000000000) pt296.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-4288369693/5000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8485526721/10000000000) := sin_encl2 _ (10775/2048) (iadd (-4288369693/5000000000) (-8485526721/10000000000) (imul_py (-8531294891/10000000000) (-533185701/625000000) pt296.2 hd14.1 (by norm_num)) (imul_px (-9088899/2000000000) (9088899/2000000000) pt296.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (5142479331/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (1058261423/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-4288369693/5000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-8485526721/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (205958841/2000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (135209023/1250000000) := imul_nn (205958841/2000000000) (135209023/1250000000) hp14 hc14 (by norm_num)
  have hi14 : (-1753294643/10000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-1699247713/10000000000) := imul_px (-1753294643/10000000000) (-1699247713/10000000000) hp14 hs14 (by norm_num)
  have hS14 : (-201849031/10000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (498372589/10000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-698832963/10000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (-5800617/5000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (1610679/8388608) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (1645121/8388608) := rpow_mid 15 (by norm_num) rp346 rp347 h1 h2
  have hx15r : (9632534565317220947/256000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (602319025002381401/16000000000000000) := imul_nn (9632534565317220947/256000000000000000) (602319025002381401/16000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 5 (6512871/1048576) (6531865/1048576) hx15r (by norm_num)
  have hd15 := dtrig _ (12739/2048) (9497/1048576) (by norm_num) hx15
  have hc15r : (9974071321/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (199717593/200000000) := cos_encl2 _ (12739/2048) (isub (9974071321/10000000000) (199717593/200000000) (imul_nn (155933919/156250000) (1996036031/2000000000) pt299.1 hd15.1 (by norm_num)) (imul_nx (-1139899/2000000000) (1139899/2000000000) pt299.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (-719679499/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-107774361/2000000000) := sin_encl2 _ (12739/2048) (iadd (-719679499/10000000000) (-107774361/2000000000) (imul_py (-314644279/5000000000) (-314631373/5000000000) pt299.2 hd15.1 (by norm_num)) (imul_px (-90390941/10000000000) (90390941/10000000000) pt299.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (9974071321/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (199717593/200000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (-719679499/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (-107774361/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (1915100481/10000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (1958367863/10000000000) := imul_nn (1915100481/10000000000) (1958367863/10000000000) hp15 hc15 (by norm_num)
  have hi15 : (-70569507/5000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (-103467643/10000000000) := imul_px (-70569507/5000000000) (-103467643/10000000000) hp15 hs15 (by norm_num)
  have hS15 : (34265029/200000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (614185113/2500000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-839971977/10000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-115068877/10000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have e1 := imul_py (-244714381/2500000000) (-669238847/10000000000) hM hS15 (by norm_num)
  have e2 := imul_px (-11676553809/10000000000) (-1598828107/10000000000) hT hI15 (by norm_num)
  have e3 := icmul (5745301443/2000000000) (5875103589/2000000000) (((15:ℕ)):ℝ) (by positivity) hr15 (by norm_num)
  have hPR : (8035547941/5000000000) ≤ PRe 15 σ t ∧ PRe 15 σ t ≤ (27107450991/10000000000) := iadd (8035547941/5000000000) (27107450991/10000000000) (iadd (-12655411333/10000000000) (-1134033477/5000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (23804825811/10000000000) (17075725659/5000000000) hT hS15 (by norm_num)
  have f2 := imul_nx (2247439/500000000) (66935267/2000000000) hM hI15 (by norm_num)
  have f3 := icmul (-211708521/1000000000) (-310402929/2000000000) (((15:ℕ)):ℝ) (by positivity) hi15 (by norm_num)
  have hPI : (25022164121/10000000000) ≤ PIm 15 σ t ∧ PIm 15 σ t ≤ (9055896937/2500000000) := isub (25022164121/10000000000) (9055896937/2500000000) (isub (5867537369/2500000000) (17053251269/5000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (77/128) ≤ σ ∧ σ ≤ (39/64) := ⟨h1, h2⟩
  have h2s : (13/64) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (7/32) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-195071799/2500000000) (-5984689/80000000) hM hr15 (by norm_num)
  have u2 := imul_px (-1961990801/10000000000) (-1437634399/10000000000) hT hi15 (by norm_num)
  have hY := iadd (-2742277997/10000000000) (-546430131/2500000000) u1 u2 (by norm_num)
  have v1 := imul_nn (665235587/250000000) (5444702527/2000000000) hT hr15 (by norm_num)
  have v2 := imul_nx (5052131/1250000000) (14058769/2500000000) hM hi15 (by norm_num)
  have hYI := isub (6638297101/2500000000) (27183095587/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-606994629/2500000000) (-469970703/2000000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-24185502477/125000000) (-1932929840087/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (28223266601/10000000000) (15204353333/5000000000) hT h2s (by norm_num)
  have g1 := imul_py (-94728221603/2500000000) (-46271935831/1250000000) hw hr15 (by norm_num)
  have g2 := imul_px (-26824093/625000000) (-292019487/10000000000) hwi hi15 (by norm_num)
  have hZ := iadd (-3793420719/100000000) (-74093501227/2000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (675629893/1250000000) (595514339/1000000000) hwi hr15 (by norm_num)
  have g4 := imul_nx (19999569463/10000000000) (13654071891/5000000000) hw hi15 (by norm_num)
  have hZI := isub (-10951552319/5000000000) (-14044426073/10000000000) g3 g4 (by norm_num)
  have hPR2 : (15056500189/10000000000) ≤ PRe2 15 σ t ∧ PRe2 15 σ t ≤ (26420437179/10000000000) := PRe2_encl 15 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (2827233103/2500000000) ≤ PIm2 15 σ t ∧ PIm2 15 σ t ≤ (22868968957/10000000000) := PIm2_encl 15 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (15056500189/10000000000)^2 ≤ PRe2 15 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (2827233103/2500000000)^2 ≤ PIm2 15 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 15 σ t (77/128) (39/64) (56939/4096) (1645121/8388608) (15056500189/10000000000) (2827233103/2500000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp15.2 hdR hdI (by norm_num)

end RB2_H_c74
end EM

#print axioms EM.RB2_H_c74.tile0
#print axioms EM.RB2_H_c74.tile1
#print axioms EM.RB2_H_c74.tile2
#print axioms EM.RB2_H_c74.tile3
#print axioms EM.RB2_H_c74.tile4
#print axioms EM.RB2_H_c74.tile5
#print axioms EM.RB2_H_c74.tile6
#print axioms EM.RB2_H_c74.tile7
#print axioms EM.RB2_H_c74.tile8
#print axioms EM.RB2_H_c74.tile9
