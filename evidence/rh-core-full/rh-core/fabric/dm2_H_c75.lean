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
namespace RB2_H_c75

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

theorem pt0 : ((-4887111839/5000000000) ≤ Real.cos (3435/1024) ∧ Real.cos (3435/1024) ≤ (-9774223677/10000000000)) ∧ ((-1056474267/5000000000) ≤ Real.sin (3435/1024) ∧ Real.sin (3435/1024) ≤ (-2112948533/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp1 : (10997137/16777216) ≤ (((2:ℕ)):ℝ)^(-((39/64):ℝ)) :=
  rpow_lo 2 (by norm_num) (39/64) 78 128 (10997137/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp2 : (((2:ℕ)):ℝ)^(-((77/128):ℝ)) ≤ (1382107/2097152) :=
  rpow_hi 2 (by norm_num) (77/128) 77 128 (1382107/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt3 : ((-9078753439/10000000000) ≤ Real.cos (1387/512) ∧ Real.cos (1387/512) ≤ (-4539376719/5000000000)) ∧ ((16376571/39062500) ≤ Real.sin (1387/512) ∧ Real.sin (1387/512) ≤ (4192402177/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp4 : (8589621/16777216) ≤ (((3:ℕ)):ℝ)^(-((39/64):ℝ)) :=
  rpow_lo 3 (by norm_num) (39/64) 78 128 (8589621/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp5 : (((3:ℕ)):ℝ)^(-((77/128):ℝ)) ≤ (8663667/16777216) :=
  rpow_hi 3 (by norm_num) (77/128) 77 128 (8663667/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt6 : ((1138143181/1250000000) ≤ Real.cos (873/2048) ∧ Real.cos (873/2048) ≤ (9105145449/10000000000)) ∧ ((4134770413/10000000000) ≤ Real.sin (873/2048) ∧ Real.sin (873/2048) ≤ (2067385207/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp7 : (7208409/16777216) ≤ (((4:ℕ)):ℝ)^(-((39/64):ℝ)) :=
  rpow_lo 4 (by norm_num) (39/64) 78 128 (7208409/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp8 : (((4:ℕ)):ℝ)^(-((77/128):ℝ)) ≤ (7286909/16777216) :=
  rpow_hi 4 (by norm_num) (77/128) 77 128 (7286909/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt9 : ((-4629819707/5000000000) ≤ Real.cos (7227/2048) ∧ Real.cos (7227/2048) ≤ (-9259639413/10000000000)) ∧ ((-3776119429/10000000000) ≤ Real.sin (7227/2048) ∧ Real.sin (7227/2048) ≤ (-944029857/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp10 : (786493/2097152) ≤ (((5:ℕ)):ℝ)^(-((39/64):ℝ)) :=
  rpow_lo 5 (by norm_num) (39/64) 78 128 (786493/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp11 : (((5:ℕ)):ℝ)^(-((77/128):ℝ)) ≤ (3185781/8388608) :=
  rpow_hi 5 (by norm_num) (77/128) 77 128 (3185781/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt12 : ((9760672707/10000000000) ≤ Real.cos (12419/2048) ∧ Real.cos (12419/2048) ≤ (2440168177/2500000000)) ∧ ((-543672023/2500000000) ≤ Real.sin (12419/2048) ∧ Real.sin (12419/2048) ≤ (-2174688091/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp13 : (5630329/16777216) ≤ (((6:ℕ)):ℝ)^(-((39/64):ℝ)) :=
  rpow_lo 6 (by norm_num) (39/64) 78 128 (5630329/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp14 : (((6:ℕ)):ℝ)^(-((77/128):ℝ)) ≤ (2854851/8388608) :=
  rpow_hi 6 (by norm_num) (77/128) 77 128 (2854851/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt15 : ((-3457442157/10000000000) ≤ Real.cos (985/512) ∧ Real.cos (985/512) ≤ (-864360539/2500000000)) ∧ ((4691644001/5000000000) ≤ Real.sin (985/512) ∧ Real.sin (985/512) ≤ (9383288003/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp16 : (2562761/8388608) ≤ (((7:ℕ)):ℝ)^(-((39/64):ℝ)) :=
  rpow_lo 7 (by norm_num) (39/64) 78 128 (2562761/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp17 : (((7:ℕ)):ℝ)^(-((77/128):ℝ)) ≤ (2602021/8388608) :=
  rpow_hi 7 (by norm_num) (77/128) 77 128 (2602021/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt18 : ((-1605183423/2000000000) ≤ Real.cos (7743/2048) ∧ Real.cos (7743/2048) ≤ (-4012958557/5000000000)) ∧ ((-298264373/500000000) ≤ Real.sin (7743/2048) ∧ Real.sin (7743/2048) ≤ (-5965287459/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp19 : (1181243/4194304) ≤ (((8:ℕ)):ℝ)^(-((39/64):ℝ)) :=
  rpow_lo 8 (by norm_num) (39/64) 78 128 (1181243/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp20 : (((8:ℕ)):ℝ)^(-((77/128):ℝ)) ≤ (1200591/4194304) :=
  rpow_hi 8 (by norm_num) (77/128) 77 128 (1200591/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt21 : ((1622117249/2500000000) ≤ Real.cos (11097/2048) ∧ Real.cos (11097/2048) ≤ (6488468997/10000000000)) ∧ ((-1521837969/2000000000) ≤ Real.sin (11097/2048) ∧ Real.sin (11097/2048) ≤ (-1902297461/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp22 : (2198863/8388608) ≤ (((9:ℕ)):ℝ)^(-((39/64):ℝ)) :=
  rpow_lo 9 (by norm_num) (39/64) 78 128 (2198863/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp23 : (((9:ℕ)):ℝ)^(-((77/128):ℝ)) ≤ (4473873/16777216) :=
  rpow_hi 9 (by norm_num) (77/128) 77 128 (4473873/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt24 : ((8252804701/10000000000) ≤ Real.cos (1229/2048) ∧ Real.cos (1229/2048) ≤ (4126402351/5000000000)) ∧ ((2823615349/5000000000) ≤ Real.sin (1229/2048) ∧ Real.sin (1229/2048) ≤ (5647230699/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp25 : (4124247/16777216) ≤ (((10:ℕ)):ℝ)^(-((39/64):ℝ)) :=
  rpow_lo 10 (by norm_num) (39/64) 78 128 (4124247/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp26 : (((10:ℕ)):ℝ)^(-((77/128):ℝ)) ≤ (2099557/8388608) :=
  rpow_hi 10 (by norm_num) (77/128) 77 128 (2099557/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt27 : ((-1735591747/5000000000) ≤ Real.cos (3943/2048) ∧ Real.cos (3943/2048) ≤ (-3471183493/10000000000)) ∧ ((2344553331/2500000000) ≤ Real.sin (3943/2048) ∧ Real.sin (3943/2048) ≤ (375128533/400000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp28 : (3891535/16777216) ≤ (((11:ℕ)):ℝ)^(-((39/64):ℝ)) :=
  rpow_lo 11 (by norm_num) (39/64) 78 128 (3891535/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp29 : (((11:ℕ)):ℝ)^(-((77/128):ℝ)) ≤ (1982565/8388608) :=
  rpow_hi 11 (by norm_num) (77/128) 77 128 (1982565/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt30 : ((-9999799103/10000000000) ≤ Real.cos (6421/2048) ∧ Real.cos (6421/2048) ≤ (-4999899551/5000000000)) ∧ ((7923381/1250000000) ≤ Real.sin (6421/2048) ∧ Real.sin (6421/2048) ≤ (63387049/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp31 : (3690571/16777216) ≤ (((12:ℕ)):ℝ)^(-((39/64):ℝ)) :=
  rpow_lo 12 (by norm_num) (39/64) 78 128 (3690571/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp32 : (((12:ℕ)):ℝ)^(-((77/128):ℝ)) ≤ (1881461/8388608) :=
  rpow_hi 12 (by norm_num) (77/128) 77 128 (1881461/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt33 : ((-4478346641/10000000000) ≤ Real.cos (2175/512) ∧ Real.cos (2175/512) ≤ (-55979333/125000000)) ∧ ((-8941163871/10000000000) ≤ Real.sin (2175/512) ∧ Real.sin (2175/512) ≤ (-894116387/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp34 : (3514879/16777216) ≤ (((13:ℕ)):ℝ)^(-((39/64):ℝ)) :=
  rpow_lo 13 (by norm_num) (39/64) 78 128 (3514879/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp35 : (((13:ℕ)):ℝ)^(-((77/128):ℝ)) ≤ (896507/4194304) :=
  rpow_hi 13 (by norm_num) (77/128) 77 128 (896507/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt36 : ((5366142653/10000000000) ≤ Real.cos (10811/2048) ∧ Real.cos (10811/2048) ≤ (2683071327/5000000000)) ∧ ((-4219138331/5000000000) ≤ Real.sin (10811/2048) ∧ Real.sin (10811/2048) ≤ (-8438276661/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp37 : (3359679/16777216) ≤ (((14:ℕ)):ℝ)^(-((39/64):ℝ)) :=
  rpow_lo 14 (by norm_num) (39/64) 78 128 (3359679/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp38 : (((14:ℕ)):ℝ)^(-((77/128):ℝ)) ≤ (428709/2097152) :=
  rpow_hi 14 (by norm_num) (77/128) 77 128 (428709/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt39 : ((4994849723/5000000000) ≤ Real.cos (12775/2048) ∧ Real.cos (12775/2048) ≤ (9989699447/10000000000)) ∧ ((-453767519/10000000000) ≤ Real.sin (12775/2048) ∧ Real.sin (12775/2048) ≤ (-226883759/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp40 : (1610679/8388608) ≤ (((15:ℕ)):ℝ)^(-((39/64):ℝ)) :=
  rpow_lo 15 (by norm_num) (39/64) 78 128 (1610679/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp41 : (((15:ℕ)):ℝ)^(-((77/128):ℝ)) ≤ (1645121/8388608) :=
  rpow_hi 15 (by norm_num) (77/128) 77 128 (1645121/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt42 : ((6584410473/10000000000) ≤ Real.cos (1745/2048) ∧ Real.cos (1745/2048) ≤ (3292205237/5000000000)) ∧ ((3763161527/5000000000) ≤ Real.sin (1745/2048) ∧ Real.sin (1745/2048) ≤ (1505264611/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp43 : (1548563/8388608) ≤ (((16:ℕ)):ℝ)^(-((39/64):ℝ)) :=
  rpow_lo 16 (by norm_num) (39/64) 78 128 (1548563/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp44 : (((16:ℕ)):ℝ)^(-((77/128):ℝ)) ≤ (1582475/8388608) :=
  rpow_hi 16 (by norm_num) (77/128) 77 128 (1582475/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt45 : ((-976379007/1000000000) ≤ Real.cos (215/64) ∧ Real.cos (215/64) ≤ (-9763790069/10000000000)) ∧ ((-1080324429/5000000000) ≤ Real.sin (215/64) ∧ Real.sin (215/64) ≤ (-2160648857/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp46 : (11056851/16777216) ≤ (((2:ℕ)):ℝ)^(-((77/128):ℝ)) :=
  rpow_lo 2 (by norm_num) (77/128) 77 128 (11056851/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp47 : (((2:ℕ)):ℝ)^(-((19/32):ℝ)) ≤ (11116893/16777216) :=
  rpow_hi 2 (by norm_num) (19/32) 76 128 (11116893/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt48 : ((-364368629/400000000) ≤ Real.cos (5563/2048) ∧ Real.cos (5563/2048) ≤ (-2277303931/2500000000)) ∧ ((2062897773/5000000000) ≤ Real.sin (5563/2048) ∧ Real.sin (5563/2048) ≤ (4125795547/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp49 : (4331831/8388608) ≤ (((3:ℕ)):ℝ)^(-((77/128):ℝ)) :=
  rpow_lo 3 (by norm_num) (77/128) 77 128 (4331831/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp50 : (((3:ℕ)):ℝ)^(-((19/32):ℝ)) ≤ (8738347/16777216) :=
  rpow_hi 3 (by norm_num) (19/32) 76 128 (8738347/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt51 : ((9068453487/10000000000) ≤ Real.cos (891/2048) ∧ Real.cos (891/2048) ≤ (566778343/625000000)) ∧ ((33717083/80000000) ≤ Real.sin (891/2048) ∧ Real.sin (891/2048) ≤ (263414711/625000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp52 : (910863/2097152) ≤ (((4:ℕ)):ℝ)^(-((77/128):ℝ)) :=
  rpow_lo 4 (by norm_num) (77/128) 77 128 (910863/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp53 : (((4:ℕ)):ℝ)^(-((19/32):ℝ)) ≤ (3683129/8388608) :=
  rpow_hi 4 (by norm_num) (19/32) 76 128 (3683129/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt54 : ((-115231777/125000000) ≤ Real.cos (7249/2048) ∧ Real.cos (7249/2048) ≤ (-9218542159/10000000000)) ∧ ((-3875368429/10000000000) ≤ Real.sin (7249/2048) ∧ Real.sin (7249/2048) ≤ (-968842107/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp55 : (6371557/16777216) ≤ (((5:ℕ)):ℝ)^(-((77/128):ℝ)) :=
  rpow_lo 5 (by norm_num) (77/128) 77 128 (6371557/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp56 : (((5:ℕ)):ℝ)^(-((19/32):ℝ)) ≤ (3226091/8388608) :=
  rpow_hi 5 (by norm_num) (19/32) 76 128 (3226091/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt57 : ((1957097309/2000000000) ≤ Real.cos (12443/2048) ∧ Real.cos (12443/2048) ≤ (4892743273/5000000000)) ∧ ((-257519813/1250000000) ≤ Real.sin (12443/2048) ∧ Real.sin (12443/2048) ≤ (-2060158503/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp58 : (5709697/16777216) ≤ (((6:ℕ)):ℝ)^(-((77/128):ℝ)) :=
  rpow_lo 6 (by norm_num) (77/128) 77 128 (5709697/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp59 : (((6:ℕ)):ℝ)^(-((19/32):ℝ)) ≤ (2895095/8388608) :=
  rpow_hi 6 (by norm_num) (19/32) 76 128 (2895095/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt60 : ((-3580843571/10000000000) ≤ Real.cos (3967/2048) ∧ Real.cos (3967/2048) ≤ (-358084357/1000000000)) ∧ ((466844619/500000000) ≤ Real.sin (3967/2048) ∧ Real.sin (3967/2048) ≤ (9336892381/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp61 : (5204037/16777216) ≤ (((7:ℕ)):ℝ)^(-((77/128):ℝ)) :=
  rpow_lo 7 (by norm_num) (77/128) 77 128 (5204037/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp62 : (((7:ℕ)):ℝ)^(-((19/32):ℝ)) ≤ (5283761/16777216) :=
  rpow_hi 7 (by norm_num) (19/32) 76 128 (5283761/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt63 : ((-79436129/100000000) ≤ Real.cos (7771/2048) ∧ Real.cos (7771/2048) ≤ (-7943612899/10000000000)) ∧ ((-607445587/1000000000) ≤ Real.sin (7771/2048) ∧ Real.sin (7771/2048) ≤ (-6074455869/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp64 : (4802359/16777216) ≤ (((8:ℕ)):ℝ)^(-((77/128):ℝ)) :=
  rpow_lo 8 (by norm_num) (77/128) 77 128 (4802359/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp65 : (((8:ℕ)):ℝ)^(-((19/32):ℝ)) ≤ (2440509/8388608) :=
  rpow_hi 8 (by norm_num) (19/32) 76 128 (2440509/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt66 : ((6599231627/10000000000) ≤ Real.cos (11127/2048) ∧ Real.cos (11127/2048) ≤ (1649807907/2500000000)) ∧ ((-1878332737/2500000000) ≤ Real.sin (11127/2048) ∧ Real.sin (11127/2048) ≤ (-7513330947/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp67 : (1118467/4194304) ≤ (((9:ℕ)):ℝ)^(-((77/128):ℝ)) :=
  rpow_lo 9 (by norm_num) (77/128) 77 128 (1118467/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp68 : (((9:ℕ)):ℝ)^(-((19/32):ℝ)) ≤ (4551333/16777216) :=
  rpow_hi 9 (by norm_num) (19/32) 76 128 (4551333/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt69 : ((4083190999/5000000000) ≤ Real.cos (315/512) ∧ Real.cos (315/512) ≤ (8166381999/10000000000)) ∧ ((5771499377/10000000000) ≤ Real.sin (315/512) ∧ Real.sin (315/512) ≤ (2885749689/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp70 : (4199109/16777216) ≤ (((10:ℕ)):ℝ)^(-((77/128):ℝ)) :=
  rpow_lo 10 (by norm_num) (77/128) 77 128 (4199109/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp71 : (((10:ℕ)):ℝ)^(-((19/32):ℝ)) ≤ (4275335/16777216) :=
  rpow_hi 10 (by norm_num) (19/32) 76 128 (4275335/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt72 : ((-14147813/39062500) ≤ Real.cos (497/256) ∧ Real.cos (497/256) ≤ (-3621840127/10000000000)) ∧ ((1864213229/2000000000) ≤ Real.sin (497/256) ∧ Real.sin (497/256) ≤ (4660533073/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp73 : (3965125/16777216) ≤ (((11:ℕ)):ℝ)^(-((77/128):ℝ)) :=
  rpow_lo 11 (by norm_num) (77/128) 77 128 (3965125/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp74 : (((11:ℕ)):ℝ)^(-((19/32):ℝ)) ≤ (4040111/16777216) :=
  rpow_hi 11 (by norm_num) (19/32) 76 128 (4040111/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt75 : ((-4999736689/5000000000) ≤ Real.cos (6455/2048) ∧ Real.cos (6455/2048) ≤ (-9999473377/10000000000)) ∧ ((-102626351/10000000000) ≤ Real.sin (6455/2048) ∧ Real.sin (6455/2048) ≤ (-2052527/200000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp76 : (3762917/16777216) ≤ (((12:ℕ)):ℝ)^(-((77/128):ℝ)) :=
  rpow_lo 12 (by norm_num) (77/128) 77 128 (3762917/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp77 : (((12:ℕ)):ℝ)^(-((19/32):ℝ)) ≤ (3836687/16777216) :=
  rpow_hi 12 (by norm_num) (19/32) 76 128 (3836687/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt78 : ((-2162448511/5000000000) ≤ Real.cos (8735/2048) ∧ Real.cos (8735/2048) ≤ (-4324897021/10000000000)) ∧ ((-2254097183/2500000000) ≤ Real.sin (8735/2048) ∧ Real.sin (8735/2048) ≤ (-9016388731/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp79 : (3586023/16777216) ≤ (((13:ℕ)):ℝ)^(-((77/128):ℝ)) :=
  rpow_lo 13 (by norm_num) (77/128) 77 128 (3586023/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp80 : (((13:ℕ)):ℝ)^(-((19/32):ℝ)) ≤ (914653/4194304) :=
  rpow_hi 13 (by norm_num) (19/32) 76 128 (914653/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt81 : ((5509560857/10000000000) ≤ Real.cos (5423/1024) ∧ Real.cos (5423/1024) ≤ (2754780429/5000000000)) ∧ ((-2086335591/2500000000) ≤ Real.sin (5423/1024) ∧ Real.sin (5423/1024) ≤ (-8345342363/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp82 : (3429667/16777216) ≤ (((14:ℕ)):ℝ)^(-((77/128):ℝ)) :=
  rpow_lo 14 (by norm_num) (77/128) 77 128 (3429667/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp83 : (((14:ℕ)):ℝ)^(-((19/32):ℝ)) ≤ (3501117/16777216) :=
  rpow_hi 14 (by norm_num) (19/32) 76 128 (3501117/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt84 : ((9996266699/10000000000) ≤ Real.cos (3203/512) ∧ Real.cos (3203/512) ≤ (99962667/100000000)) ∧ ((-68306329/2500000000) ≤ Real.sin (3203/512) ∧ Real.sin (3203/512) ≤ (-54645063/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp85 : (3290237/16777216) ≤ (((15:ℕ)):ℝ)^(-((77/128):ℝ)) :=
  rpow_lo 15 (by norm_num) (77/128) 77 128 (3290237/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp86 : (((15:ℕ)):ℝ)^(-((19/32):ℝ)) ≤ (1680297/8388608) :=
  rpow_hi 15 (by norm_num) (19/32) 76 128 (1680297/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt87 : ((6443636517/10000000000) ≤ Real.cos (1783/2048) ∧ Real.cos (1783/2048) ≤ (3221818259/5000000000)) ∧ ((59743689/78125000) ≤ Real.sin (1783/2048) ∧ Real.sin (1783/2048) ≤ (7647192193/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp88 : (3164945/16777216) ≤ (((16:ℕ)):ℝ)^(-((77/128):ℝ)) :=
  rpow_lo 16 (by norm_num) (77/128) 77 128 (3164945/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp89 : (((16:ℕ)):ℝ)^(-((19/32):ℝ)) ≤ (3234253/16777216) :=
  rpow_hi 16 (by norm_num) (19/32) 76 128 (3234253/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt90 : ((-1425832673/10000000000) ≤ Real.cos (1755/1024) ∧ Real.cos (1755/1024) ≤ (-44557271/312500000)) ∧ ((1237228513/1250000000) ≤ Real.sin (1755/1024) ∧ Real.sin (1755/1024) ≤ (1979565621/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp91 : (190725/1048576) ≤ (((17:ℕ)):ℝ)^(-((77/128):ℝ)) :=
  rpow_lo 17 (by norm_num) (77/128) 77 128 (190725/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp92 : (((17:ℕ)):ℝ)^(-((19/32):ℝ)) ≤ (97497/524288) :=
  rpow_hi 17 (by norm_num) (19/32) 76 128 (97497/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt93 : ((-9754200783/10000000000) ≤ Real.cos (6889/2048) ∧ Real.cos (6889/2048) ≤ (-4877100391/5000000000)) ∧ ((-2203535137/10000000000) ≤ Real.sin (6889/2048) ∧ Real.sin (6889/2048) ≤ (-68860473/312500000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt94 : ((-9139189357/10000000000) ≤ Real.cos (2789/1024) ∧ Real.cos (2789/1024) ≤ (-2284797339/2500000000)) ∧ ((507370949/1250000000) ≤ Real.sin (2789/1024) ∧ Real.sin (2789/1024) ≤ (4058967593/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt95 : ((2257240793/2500000000) ≤ Real.cos (455/1024) ∧ Real.cos (455/1024) ≤ (9028963173/10000000000)) ∧ ((859716791/2000000000) ≤ Real.sin (455/1024) ∧ Real.sin (455/1024) ≤ (1074645989/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt96 : ((-1835664113/2000000000) ≤ Real.cos (3635/1024) ∧ Real.cos (3635/1024) ≤ (-2294580141/2500000000)) ∧ ((-992422277/2500000000) ≤ Real.sin (3635/1024) ∧ Real.sin (3635/1024) ≤ (-3969689107/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt97 : ((9808956567/10000000000) ≤ Real.cos (12467/2048) ∧ Real.cos (12467/2048) ≤ (1226119571/1250000000)) ∧ ((-972673/5000000) ≤ Real.sin (12467/2048) ∧ Real.sin (12467/2048) ≤ (-1945345999/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt98 : ((-1849543297/5000000000) ≤ Real.cos (3993/2048) ∧ Real.cos (3993/2048) ≤ (-3699086593/10000000000)) ∧ ((1858136253/2000000000) ≤ Real.sin (3993/2048) ∧ Real.sin (3993/2048) ≤ (4645340633/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt99 : ((-7859823887/10000000000) ≤ Real.cos (7799/2048) ∧ Real.cos (7799/2048) ≤ (-3929911943/5000000000)) ∧ ((-6182488859/10000000000) ≤ Real.sin (7799/2048) ∧ Real.sin (7799/2048) ≤ (-3091244429/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt100 : ((6704956417/10000000000) ≤ Real.cos (2789/512) ∧ Real.cos (2789/512) ≤ (3352478209/5000000000)) ∧ ((-7419134683/10000000000) ≤ Real.sin (2789/512) ∧ Real.sin (2789/512) ≤ (-3709567341/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt101 : ((8078088247/10000000000) ≤ Real.cos (1291/2048) ∧ Real.cos (1291/2048) ≤ (1009761031/1250000000)) ∧ ((5894445713/10000000000) ≤ Real.sin (1291/2048) ∧ Real.sin (1291/2048) ≤ (2947222857/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt102 : ((-3013627/8000000) ≤ Real.cos (501/256) ∧ Real.cos (501/256) ≤ (-3767033749/10000000000)) ∧ ((9263339393/10000000000) ≤ Real.sin (501/256) ∧ Real.sin (501/256) ≤ (4631669697/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt103 : ((-999652171/1000000000) ≤ Real.cos (811/256) ∧ Real.cos (811/256) ≤ (-9996521709/10000000000)) ∧ ((-263730383/10000000000) ≤ Real.sin (811/256) ∧ Real.sin (811/256) ≤ (-131865191/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt104 : ((-4170184293/10000000000) ≤ Real.cos (4385/1024) ∧ Real.cos (4385/1024) ≤ (-1042546073/2500000000)) ∧ ((-1817796061/2000000000) ≤ Real.sin (4385/1024) ∧ Real.sin (4385/1024) ≤ (-568061269/625000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt105 : ((1131079519/2000000000) ≤ Real.cos (5441/1024) ∧ Real.cos (5441/1024) ≤ (1413849399/2500000000)) ∧ ((-8247210319/10000000000) ≤ Real.sin (5441/1024) ∧ Real.sin (5441/1024) ≤ (-4123605159/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt106 : ((1999904981/2000000000) ≤ Real.cos (803/128) ∧ Real.cos (803/128) ≤ (4999762453/5000000000)) ∧ ((-97476529/10000000000) ≤ Real.sin (803/128) ∧ Real.sin (803/128) ≤ (-6092283/625000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt107 : ((1260887039/2000000000) ≤ Real.cos (455/512) ∧ Real.cos (455/512) ≤ (1576108799/2500000000)) ∧ ((1552470249/2000000000) ≤ Real.sin (455/512) ∧ Real.sin (455/512) ≤ (3881175623/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt108 : ((-160922781/1000000000) ≤ Real.cos (887/512) ∧ Real.cos (887/512) ≤ (-1609227809/10000000000)) ∧ ((9869669997/10000000000) ≤ Real.sin (887/512) ∧ Real.sin (887/512) ≤ (4934834999/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt109 : ((-817487889/1000000000) ≤ Real.cos (5177/2048) ∧ Real.cos (5177/2048) ≤ (-8174878889/10000000000)) ∧ ((2879728943/5000000000) ≤ Real.sin (5177/2048) ∧ Real.sin (5177/2048) ≤ (5759457887/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp110 : (368557/2097152) ≤ (((18:ℕ)):ℝ)^(-((77/128):ℝ)) :=
  rpow_lo 18 (by norm_num) (77/128) 77 128 (368557/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp111 : (((18:ℕ)):ℝ)^(-((19/32):ℝ)) ≤ (1507899/8388608) :=
  rpow_hi 18 (by norm_num) (19/32) 76 128 (1507899/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp112 : (746199/4194304) ≤ (((17:ℕ)):ℝ)^(-((39/64):ℝ)) :=
  rpow_lo 17 (by norm_num) (39/64) 78 128 (746199/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp113 : (((17:ℕ)):ℝ)^(-((77/128):ℝ)) ≤ (3051605/16777216) :=
  rpow_hi 17 (by norm_num) (77/128) 77 128 (3051605/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt114 : ((-1955666377/2000000000) ≤ Real.cos (3433/1024) ∧ Real.cos (3433/1024) ≤ (-2444582971/2500000000)) ∧ ((-523463559/2500000000) ≤ Real.sin (3433/1024) ∧ Real.sin (3433/1024) ≤ (-418770847/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp115 : (5468873/8388608) ≤ (((2:ℕ)):ℝ)^(-((79/128):ℝ)) :=
  rpow_lo 2 (by norm_num) (79/128) 79 128 (5468873/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp116 : (((2:ℕ)):ℝ)^(-((39/64):ℝ)) ≤ (5498571/8388608) :=
  rpow_hi 2 (by norm_num) (39/64) 78 128 (5498571/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt117 : ((-1133046367/1250000000) ≤ Real.cos (5541/2048) ∧ Real.cos (5541/2048) ≤ (-1812874187/2000000000)) ∧ ((2111704261/5000000000) ≤ Real.sin (5541/2048) ∧ Real.sin (5541/2048) ≤ (4223408523/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp118 : (8516213/16777216) ≤ (((3:ℕ)):ℝ)^(-((79/128):ℝ)) :=
  rpow_lo 3 (by norm_num) (79/128) 79 128 (8516213/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp119 : (((3:ℕ)):ℝ)^(-((39/64):ℝ)) ≤ (4294813/8388608) :=
  rpow_hi 3 (by norm_num) (39/64) 78 128 (4294813/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt120 : ((4562613067/5000000000) ≤ Real.cos (863/2048) ∧ Real.cos (863/2048) ≤ (1825045227/2000000000)) ∧ ((4090262581/10000000000) ≤ Real.sin (863/2048) ∧ Real.sin (863/2048) ≤ (2045131291/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp121 : (891345/2097152) ≤ (((4:ℕ)):ℝ)^(-((79/128):ℝ)) :=
  rpow_lo 4 (by norm_num) (79/128) 79 128 (891345/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp122 : (((4:ℕ)):ℝ)^(-((39/64):ℝ)) ≤ (3604207/8388608) :=
  rpow_hi 4 (by norm_num) (39/64) 78 128 (3604207/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt123 : ((-2319946911/2500000000) ≤ Real.cos (451/128) ∧ Real.cos (451/128) ≤ (-9279787643/10000000000)) ∧ ((-3726330809/10000000000) ≤ Real.sin (451/128) ∧ Real.sin (451/128) ≤ (-465791351/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp124 : (3106663/8388608) ≤ (((5:ℕ)):ℝ)^(-((79/128):ℝ)) :=
  rpow_lo 5 (by norm_num) (79/128) 79 128 (3106663/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp125 : (((5:ℕ)):ℝ)^(-((39/64):ℝ)) ≤ (6291949/16777216) :=
  rpow_hi 5 (by norm_num) (39/64) 78 128 (6291949/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt126 : ((1949552583/2000000000) ≤ Real.cos (12407/2048) ∧ Real.cos (12407/2048) ≤ (2436940729/2500000000)) ∧ ((-3570947/16000000) ≤ Real.sin (12407/2048) ∧ Real.sin (12407/2048) ≤ (-1115920937/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp127 : (86751/262144) ≤ (((6:ℕ)):ℝ)^(-((79/128):ℝ)) :=
  rpow_lo 6 (by norm_num) (79/128) 79 128 (86751/262144) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp128 : (((6:ℕ)):ℝ)^(-((39/64):ℝ)) ≤ (2815167/8388608) :=
  rpow_hi 6 (by norm_num) (39/64) 78 128 (2815167/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt129 : ((-424726377/1250000000) ≤ Real.cos (3927/2048) ∧ Real.cos (3927/2048) ≤ (-679562203/2000000000)) ∧ ((940504547/1000000000) ≤ Real.sin (3927/2048) ∧ Real.sin (3927/2048) ≤ (9405045471/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp130 : (2524095/8388608) ≤ (((7:ℕ)):ℝ)^(-((79/128):ℝ)) :=
  rpow_lo 7 (by norm_num) (79/128) 79 128 (2524095/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp131 : (((7:ℕ)):ℝ)^(-((39/64):ℝ)) ≤ (5125527/16777216) :=
  rpow_hi 7 (by norm_num) (39/64) 78 128 (5125527/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt132 : ((-2016626901/2500000000) ≤ Real.cos (7729/2048) ∧ Real.cos (7729/2048) ≤ (-8066507603/10000000000)) ∧ ((-5910283841/10000000000) ≤ Real.sin (7729/2048) ∧ Real.sin (7729/2048) ≤ (-18469637/31250000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp133 : (36319/131072) ≤ (((8:ℕ)):ℝ)^(-((79/128):ℝ)) :=
  rpow_lo 8 (by norm_num) (79/128) 79 128 (36319/131072) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp134 : (((8:ℕ)):ℝ)^(-((39/64):ℝ)) ≤ (4724977/16777216) :=
  rpow_hi 8 (by norm_num) (39/64) 78 128 (4724977/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt135 : ((643256409/1000000000) ≤ Real.cos (5541/1024) ∧ Real.cos (5541/1024) ≤ (6432564091/10000000000)) ∧ ((-1914127073/2500000000) ≤ Real.sin (5541/1024) ∧ Real.sin (5541/1024) ≤ (-7656508291/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp136 : (4322879/16777216) ≤ (((9:ℕ)):ℝ)^(-((79/128):ℝ)) :=
  rpow_lo 9 (by norm_num) (79/128) 79 128 (4322879/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp137 : (((9:ℕ)):ℝ)^(-((39/64):ℝ)) ≤ (4397731/16777216) :=
  rpow_hi 9 (by norm_num) (39/64) 78 128 (4397731/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt138 : ((8293944527/10000000000) ≤ Real.cos (607/1024) ∧ Real.cos (607/1024) ≤ (518371533/625000000)) ∧ ((2793317211/5000000000) ≤ Real.sin (607/1024) ∧ Real.sin (607/1024) ≤ (5586634423/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp139 : (4050719/16777216) ≤ (((10:ℕ)):ℝ)^(-((79/128):ℝ)) :=
  rpow_lo 10 (by norm_num) (79/128) 79 128 (4050719/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp140 : (((10:ℕ)):ℝ)^(-((39/64):ℝ)) ≤ (1031063/4194304) :=
  rpow_hi 10 (by norm_num) (39/64) 78 128 (1031063/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp141 : (3819311/16777216) ≤ (((11:ℕ)):ℝ)^(-((79/128):ℝ)) :=
  rpow_lo 11 (by norm_num) (79/128) 79 128 (3819311/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp142 : (((11:ℕ)):ℝ)^(-((39/64):ℝ)) ≤ (972885/4194304) :=
  rpow_hi 11 (by norm_num) (39/64) 78 128 (972885/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt143 : ((-9998928441/10000000000) ≤ Real.cos (1601/512) ∧ Real.cos (1601/512) ≤ (-249973211/250000000)) ∧ ((18298757/1250000000) ≤ Real.sin (1601/512) ∧ Real.sin (1601/512) ≤ (146390057/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp144 : (3619615/16777216) ≤ (((12:ℕ)):ℝ)^(-((79/128):ℝ)) :=
  rpow_lo 12 (by norm_num) (79/128) 79 128 (3619615/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp145 : (((12:ℕ)):ℝ)^(-((39/64):ℝ)) ≤ (230661/1048576) :=
  rpow_hi 12 (by norm_num) (39/64) 78 128 (230661/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt146 : ((-4552410149/10000000000) ≤ Real.cos (8683/2048) ∧ Real.cos (8683/2048) ≤ (-1138102537/2500000000)) ∧ ((-1112960311/1250000000) ≤ Real.sin (8683/2048) ∧ Real.sin (8683/2048) ≤ (-8903682487/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp147 : (1722573/8388608) ≤ (((13:ℕ)):ℝ)^(-((79/128):ℝ)) :=
  rpow_lo 13 (by norm_num) (79/128) 79 128 (1722573/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp148 : (((13:ℕ)):ℝ)^(-((39/64):ℝ)) ≤ (878721/4194304) :=
  rpow_hi 13 (by norm_num) (39/64) 78 128 (878721/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt149 : ((5291771807/10000000000) ≤ Real.cos (10793/2048) ∧ Real.cos (10793/2048) ≤ (165367869/312500000)) ∧ ((-4242556751/5000000000) ≤ Real.sin (10793/2048) ∧ Real.sin (10793/2048) ≤ (-8485113501/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp150 : (205695/1048576) ≤ (((14:ℕ)):ℝ)^(-((79/128):ℝ)) :=
  rpow_lo 14 (by norm_num) (79/128) 79 128 (205695/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp151 : (((14:ℕ)):ℝ)^(-((39/64):ℝ)) ≤ (839921/4194304) :=
  rpow_hi 14 (by norm_num) (39/64) 78 128 (839921/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt152 : ((9985325469/10000000000) ≤ Real.cos (12757/2048) ∧ Real.cos (12757/2048) ≤ (998532547/1000000000)) ∧ ((-108309791/2000000000) ≤ Real.sin (12757/2048) ∧ Real.sin (12757/2048) ≤ (-270774477/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp153 : (385/2048) ≤ (((15:ℕ)):ℝ)^(-((79/128):ℝ)) :=
  rpow_lo 15 (by norm_num) (79/128) 79 128 (385/2048) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp154 : (((15:ℕ)):ℝ)^(-((39/64):ℝ)) ≤ (3221363/16777216) :=
  rpow_hi 15 (by norm_num) (39/64) 78 128 (3221363/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt155 : ((3326975201/5000000000) ≤ Real.cos (863/1024) ∧ Real.cos (863/1024) ≤ (6653950403/10000000000)) ∧ ((7464914201/10000000000) ≤ Real.sin (863/1024) ∧ Real.sin (863/1024) ≤ (3732457101/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp156 : (3030761/16777216) ≤ (((16:ℕ)):ℝ)^(-((79/128):ℝ)) :=
  rpow_lo 16 (by norm_num) (79/128) 79 128 (3030761/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp157 : (((16:ℕ)):ℝ)^(-((39/64):ℝ)) ≤ (3097131/16777216) :=
  rpow_hi 16 (by norm_num) (39/64) 78 128 (3097131/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt158 : ((-143123601/1250000000) ≤ Real.cos (863/512) ∧ Real.cos (863/512) ≤ (-1144988807/10000000000)) ∧ ((9934233771/10000000000) ≤ Real.sin (863/512) ∧ Real.sin (863/512) ≤ (2483558443/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp159 : (2919455/16777216) ≤ (((17:ℕ)):ℝ)^(-((79/128):ℝ)) :=
  rpow_lo 17 (by norm_num) (79/128) 79 128 (2919455/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp160 : (((17:ℕ)):ℝ)^(-((39/64):ℝ)) ≤ (2984801/16777216) :=
  rpow_hi 17 (by norm_num) (39/64) 78 128 (2984801/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt161 : ((-1578605297/2000000000) ≤ Real.cos (635/256) ∧ Real.cos (635/256) ≤ (-1973256621/2500000000)) ∧ ((1535010849/2500000000) ≤ Real.sin (635/256) ∧ Real.sin (635/256) ≤ (6140043397/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp162 : (704565/4194304) ≤ (((18:ℕ)):ℝ)^(-((79/128):ℝ)) :=
  rpow_lo 18 (by norm_num) (79/128) 79 128 (704565/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp163 : (((18:ℕ)):ℝ)^(-((39/64):ℝ)) ≤ (720657/4194304) :=
  rpow_hi 18 (by norm_num) (39/64) 78 128 (720657/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt164 : ((-62245127/62500000) ≤ Real.cos (6619/2048) ∧ Real.cos (6619/2048) ≤ (-9959220319/10000000000)) ∧ ((-902181043/10000000000) ≤ Real.sin (6619/2048) ∧ Real.sin (6619/2048) ≤ (-451090521/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp165 : (2725767/16777216) ≤ (((19:ℕ)):ℝ)^(-((79/128):ℝ)) :=
  rpow_lo 19 (by norm_num) (79/128) 79 128 (2725767/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp166 : (((19:ℕ)):ℝ)^(-((39/64):ℝ)) ≤ (2789201/16777216) :=
  rpow_hi 19 (by norm_num) (39/64) 78 128 (2789201/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp167 : (2719669/4194304) ≤ (((2:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 2 (by norm_num) (5/8) 80 128 (2719669/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp168 : (((2:ℕ)):ℝ)^(-((79/128):ℝ)) ≤ (10937751/16777216) :=
  rpow_hi 2 (by norm_num) (79/128) 79 128 (10937751/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp169 : (8443431/16777216) ≤ (((3:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 3 (by norm_num) (5/8) 80 128 (8443431/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp170 : (((3:ℕ)):ℝ)^(-((79/128):ℝ)) ≤ (4258109/8388608) :=
  rpow_hi 3 (by norm_num) (79/128) 79 128 (4258109/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp171 : (1763487/4194304) ≤ (((4:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 4 (by norm_num) (5/8) 80 128 (1763487/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp172 : (((4:ℕ)):ℝ)^(-((79/128):ℝ)) ≤ (7130765/16777216) :=
  rpow_hi 4 (by norm_num) (79/128) 79 128 (7130765/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp173 : (6135691/16777216) ≤ (((5:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 5 (by norm_num) (5/8) 80 128 (6135691/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp174 : (((5:ℕ)):ℝ)^(-((79/128):ℝ)) ≤ (6213331/16777216) :=
  rpow_hi 5 (by norm_num) (79/128) 79 128 (6213331/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp175 : (5474887/16777216) ≤ (((6:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 6 (by norm_num) (5/8) 80 128 (5474887/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp176 : (((6:ℕ)):ℝ)^(-((79/128):ℝ)) ≤ (5552069/16777216) :=
  rpow_hi 6 (by norm_num) (79/128) 79 128 (5552069/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp177 : (2486013/8388608) ≤ (((7:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 7 (by norm_num) (5/8) 80 128 (2486013/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp178 : (((7:ℕ)):ℝ)^(-((79/128):ℝ)) ≤ (5048195/16777216) :=
  rpow_hi 7 (by norm_num) (79/128) 79 128 (5048195/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp179 : (2286959/8388608) ≤ (((8:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 8 (by norm_num) (5/8) 80 128 (2286959/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp180 : (((8:ℕ)):ℝ)^(-((79/128):ℝ)) ≤ (4648837/16777216) :=
  rpow_hi 8 (by norm_num) (79/128) 79 128 (4648837/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp181 : (4249307/16777216) ≤ (((9:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 9 (by norm_num) (5/8) 80 128 (4249307/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp182 : (((9:ℕ)):ℝ)^(-((79/128):ℝ)) ≤ (1080721/4194304) :=
  rpow_hi 9 (by norm_num) (79/128) 79 128 (1080721/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp183 : (1989251/8388608) ≤ (((10:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 10 (by norm_num) (5/8) 80 128 (1989251/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp184 : (((10:ℕ)):ℝ)^(-((79/128):ℝ)) ≤ (1012681/4194304) :=
  rpow_hi 10 (by norm_num) (79/128) 79 128 (1012681/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp185 : (937107/4194304) ≤ (((11:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 11 (by norm_num) (5/8) 80 128 (937107/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp186 : (((11:ℕ)):ℝ)^(-((79/128):ℝ)) ≤ (954829/4194304) :=
  rpow_hi 11 (by norm_num) (79/128) 79 128 (954829/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp187 : (443753/2097152) ≤ (((12:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 12 (by norm_num) (5/8) 80 128 (443753/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp188 : (((12:ℕ)):ℝ)^(-((79/128):ℝ)) ≤ (904905/4194304) :=
  rpow_hi 12 (by norm_num) (79/128) 79 128 (904905/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp189 : (3376797/16777216) ≤ (((13:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 13 (by norm_num) (5/8) 80 128 (3376797/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp190 : (((13:ℕ)):ℝ)^(-((79/128):ℝ)) ≤ (3445151/16777216) :=
  rpow_hi 13 (by norm_num) (79/128) 79 128 (3445151/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp191 : (3223959/16777216) ≤ (((14:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 14 (by norm_num) (5/8) 80 128 (3223959/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp192 : (((14:ℕ)):ℝ)^(-((79/128):ℝ)) ≤ (3291125/16777216) :=
  rpow_hi 14 (by norm_num) (79/128) 79 128 (3291125/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp193 : (3087895/16777216) ≤ (((15:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 15 (by norm_num) (5/8) 80 128 (3087895/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp194 : (((15:ℕ)):ℝ)^(-((79/128):ℝ)) ≤ (3153925/16777216) :=
  rpow_hi 15 (by norm_num) (79/128) 79 128 (3153925/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp195 : (1482909/8388608) ≤ (((16:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 16 (by norm_num) (5/8) 80 128 (1482909/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp196 : (((16:ℕ)):ℝ)^(-((79/128):ℝ)) ≤ (1515383/8388608) :=
  rpow_hi 16 (by norm_num) (79/128) 79 128 (1515383/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp197 : (2855545/16777216) ≤ (((17:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 17 (by norm_num) (5/8) 80 128 (2855545/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp198 : (((17:ℕ)):ℝ)^(-((79/128):ℝ)) ≤ (729865/4194304) :=
  rpow_hi 17 (by norm_num) (79/128) 79 128 (729865/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp199 : (1377667/8388608) ≤ (((18:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 18 (by norm_num) (5/8) 80 128 (1377667/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp200 : (((18:ℕ)):ℝ)^(-((79/128):ℝ)) ≤ (2818265/16777216) :=
  rpow_hi 18 (by norm_num) (79/128) 79 128 (2818265/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt201 : ((-1219943929/1250000000) ≤ Real.cos (1721/512) ∧ Real.cos (1721/512) ≤ (-9759551431/10000000000)) ∧ ((-2179714627/10000000000) ≤ Real.sin (1721/512) ∧ Real.sin (1721/512) ≤ (-1089857313/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt202 : ((-365010503/400000000) ≤ Real.cos (5571/2048) ∧ Real.cos (5571/2048) ≤ (-4562631287/5000000000)) ∧ ((818036257/2000000000) ≤ Real.sin (5571/2048) ∧ Real.sin (5571/2048) ≤ (2045090643/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt203 : ((904776619/1000000000) ≤ Real.cos (901/2048) ∧ Real.cos (901/2048) ≤ (9047766191/10000000000)) ∧ ((851772903/2000000000) ≤ Real.sin (901/2048) ∧ Real.sin (901/2048) ≤ (1064716129/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt204 : ((-2299877411/2500000000) ≤ Real.cos (7259/2048) ∧ Real.cos (7259/2048) ≤ (-9199509643/10000000000)) ∧ ((-784066893/2000000000) ≤ Real.sin (7259/2048) ∧ Real.sin (7259/2048) ≤ (-30627613/78125000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt205 : ((9797389739/10000000000) ≤ Real.cos (12455/2048) ∧ Real.cos (12455/2048) ≤ (489869487/500000000)) ∧ ((-250348329/1250000000) ≤ Real.sin (12455/2048) ∧ Real.sin (12455/2048) ≤ (-2002786631/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt206 : ((-227502401/625000000) ≤ Real.cos (995/512) ∧ Real.cos (995/512) ≤ (-728007683/2000000000)) ∧ ((1862794893/2000000000) ≤ Real.sin (995/512) ∧ Real.sin (995/512) ≤ (4656987233/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt207 : ((-7901903021/10000000000) ≤ Real.cos (7785/2048) ∧ Real.cos (7785/2048) ≤ (-395095151/500000000)) ∧ ((-6128615559/10000000000) ≤ Real.sin (7785/2048) ∧ Real.sin (7785/2048) ≤ (-3064307779/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt208 : ((6650437697/10000000000) ≤ Real.cos (11141/2048) ∧ Real.cos (11141/2048) ≤ (3325218849/5000000000)) ∧ ((-933505477/1250000000) ≤ Real.sin (11141/2048) ∧ Real.sin (11141/2048) ≤ (-1493608763/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt209 : ((8121043401/10000000000) ≤ Real.cos (319/512) ∧ Real.cos (319/512) ≤ (4060521701/5000000000)) ∧ ((729390307/1250000000) ≤ Real.sin (319/512) ∧ Real.sin (319/512) ≤ (5835122457/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt210 : ((-3694549687/10000000000) ≤ Real.cos (499/256) ∧ Real.cos (499/256) ≤ (-1847274843/5000000000)) ∧ ((580780397/625000000) ≤ Real.sin (499/256) ∧ Real.sin (499/256) ≤ (9292486353/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt211 : ((-499918323/500000000) ≤ Real.cos (6471/2048) ∧ Real.cos (6471/2048) ≤ (-9998366459/10000000000)) ∧ ((-18074331/1000000000) ≤ Real.sin (6471/2048) ∧ Real.sin (6471/2048) ≤ (-180743309/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt212 : ((-4249905813/10000000000) ≤ Real.cos (547/128) ∧ Real.cos (547/128) ≤ (-1062476453/2500000000)) ∧ ((-9051977717/10000000000) ≤ Real.sin (547/128) ∧ Real.sin (547/128) ≤ (-2262994429/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt213 : ((111653897/200000000) ≤ Real.cos (679/128) ∧ Real.cos (679/128) ≤ (5582694851/10000000000)) ∧ ((-1659319357/2000000000) ≤ Real.sin (679/128) ∧ Real.sin (679/128) ≤ (-518537299/625000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt214 : ((9998281971/10000000000) ≤ Real.cos (6415/1024) ∧ Real.cos (6415/1024) ≤ (2499570493/2500000000)) ∧ ((-92679041/5000000000) ≤ Real.sin (6415/1024) ∧ Real.sin (6415/1024) ≤ (-185358081/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt215 : ((797022107/1250000000) ≤ Real.cos (1801/2048) ∧ Real.cos (1801/2048) ≤ (6376176857/10000000000)) ∧ ((61628237/80000000) ≤ Real.sin (1801/2048) ∧ Real.sin (1801/2048) ≤ (3851764813/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt216 : ((-30351911/200000000) ≤ Real.cos (3529/2048) ∧ Real.cos (3529/2048) ≤ (-1517595549/10000000000)) ∧ ((1235521801/1250000000) ≤ Real.sin (3529/2048) ∧ Real.sin (3529/2048) ≤ (9884174409/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt217 : ((-4060547693/5000000000) ≤ Real.cos (2579/1024) ∧ Real.cos (2579/1024) ≤ (-1624219077/2000000000)) ∧ ((2917525053/5000000000) ≤ Real.sin (2579/1024) ∧ Real.sin (2579/1024) ≤ (5835050107/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt218 : ((-9917019427/10000000000) ≤ Real.cos (3349/1024) ∧ Real.cos (3349/1024) ≤ (-4958509713/5000000000)) ∧ ((-257116759/2000000000) ≤ Real.sin (3349/1024) ∧ Real.sin (3349/1024) ≤ (-642791897/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp219 : (2663781/16777216) ≤ (((19:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 19 (by norm_num) (5/8) 80 128 (2663781/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp220 : (((19:ℕ)):ℝ)^(-((79/128):ℝ)) ≤ (681443/4194304) :=
  rpow_hi 19 (by norm_num) (79/128) 79 128 (681443/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt221 : ((-6653883899/10000000000) ≤ Real.cos (255/64) ∧ Real.cos (255/64) ≤ (-3326941949/5000000000)) ∧ ((-7464973481/10000000000) ≤ Real.sin (255/64) ∧ Real.sin (255/64) ≤ (-186624337/250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp222 : (2579739/16777216) ≤ (((20:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 20 (by norm_num) (5/8) 80 128 (2579739/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp223 : (((20:ℕ)):ℝ)^(-((79/128):ℝ)) ≤ (2640833/16777216) :=
  rpow_hi 20 (by norm_num) (79/128) 79 128 (2640833/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt224 : ((-492830711/10000000000) ≤ Real.cos (4775/1024) ∧ Real.cos (4775/1024) ≤ (-49283071/1000000000)) ∧ ((-156060133/156250000) ≤ Real.sin (4775/1024) ∧ Real.sin (4775/1024) ≤ (-9987848511/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp225 : (625565/4194304) ≤ (((21:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 21 (by norm_num) (5/8) 80 128 (625565/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp226 : (((21:ℕ)):ℝ)^(-((79/128):ℝ)) ≤ (2562495/16777216) :=
  rpow_hi 21 (by norm_num) (79/128) 79 128 (2562495/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile0 (σ t : ℝ) (h1 : (77/128) ≤ σ) (h2 : σ ≤ (39/64)) (h3 : (56939/4096) ≤ t) (h4 : t ≤ (28483/2048)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (56939/4096) ≤ t ∧ t ≤ (28483/2048) := ⟨h3, h4⟩
  have hM : (-51/128) ≤ σ - 1 ∧ σ - 1 ≤ (-25/64) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (10997137/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (1382107/2097152) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2r : (19733553656924849073/2048000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (9871455571957117411/1024000000000000000) := imul_nn (19733553656924849073/2048000000000000000) (9871455571957117411/1024000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (3514905/1048576) (3519975/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (3435/1024) (2535/1048576) (by norm_num) hx2
  have hc2r : (-2444832967/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9769086923/10000000000) := cos_encl2 _ (3435/1024) (isub (-2444832967/2500000000) (-9769086923/10000000000) (imul_py (-4887111839/5000000000) (-9774195113/10000000000) pt0.1 hd2.1 (by norm_num)) (imul_nx (-510819/1000000000) (510819/1000000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-42731567/200000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1044656271/5000000000) := sin_encl2 _ (3435/1024) (iadd (-42731567/200000000) (-1044656271/5000000000) (imul_py (-1056474267/5000000000) (-1056471179/5000000000) pt0.2 hd2.1 (by norm_num)) (imul_nx (-2953727/1250000000) (2953727/1250000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-2444832967/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-9769086923/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-42731567/200000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-1044656271/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-6444970623/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-6403445437/10000000000) := imul_px (-6444970623/10000000000) (-6403445437/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (-1408090541/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-1369503513/10000000000) := imul_px (-1408090541/10000000000) (-1369503513/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (3555029377/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (3596554563/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-1408090541/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-1369503513/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (8589621/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (8663667/16777216) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3r : (31276942552210224071/2048000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (31291773818159098517/2048000000000000000) := imul_nn (31276942552210224071/2048000000000000000) (31291773818159098517/2048000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (2836555/1048576) (2844597/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (1387/512) (4021/1048576) (by norm_num) hx3
  have hc3r : (-9094830147/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9062609977/10000000000) := cos_encl2 _ (1387/512) (isub (-9094830147/10000000000) (-9062609977/10000000000) (imul_py (-9078753439/10000000000) (-1815737337/2000000000) pt3.1 hd3.1 (by norm_num)) (imul_px (-4019177/2500000000) (4019177/2500000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (4157556833/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (845443339/2000000000) := sin_encl2 _ (1387/512) (iadd (4157556833/10000000000) (845443339/2000000000) (imul_nn (4192371351/10000000000) (4192402177/10000000000) pt3.2 hd3.1 (by norm_num)) (imul_nx (-17407259/5000000000) (17407259/5000000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-9094830147/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-9062609977/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (4157556833/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (845443339/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-4696522941/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-2319943457/5000000000) := imul_px (-4696522941/10000000000) (-2319943457/5000000000) hp3 hc3 (by norm_num)
  have hi3 : (2128591387/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (436582539/2000000000) := imul_nn (2128591387/10000000000) (436582539/2000000000) hp3 hs3 (by norm_num)
  have hS3 : (-285373391/2500000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-1043332351/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (360250423/5000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (406704591/5000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (7208409/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (7286909/16777216) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4r : (39467107313876174781/2048000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1974291114390158837/102400000000000000) := imul_nn (39467107313876174781/2048000000000000000) (1974291114390158837/102400000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (110491/262144) (112997/262144) hx4r (by norm_num)
  have hd4 := dtrig _ (873/2048) (1253/262144) (by norm_num) hx4
  have hc4r : (2271319499/2500000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (912490889/1000000000) := cos_encl2 _ (873/2048) (isub (2271319499/2500000000) (912490889/1000000000) (imul_nn (9105041437/10000000000) (9105145449/10000000000) pt6.1 hd4.1 (by norm_num)) (imul_px (-19763441/10000000000) (19763441/10000000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (4091202263/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4178291331/10000000000) := sin_encl2 _ (873/2048) (iadd (4091202263/10000000000) (4178291331/10000000000) (imul_nn (206736159/500000000) (2067385207/5000000000) pt6.2 hd4.1 (by norm_num)) (imul_px (-43520917/10000000000) (43520917/10000000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (2271319499/2500000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (912490889/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (4091202263/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (4178291331/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (487941501/1250000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (3963254733/10000000000) := imul_nn (487941501/1250000000) (3963254733/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (439451027/2500000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (181477241/1000000000) := imul_nn (439451027/2500000000) (181477241/1000000000) hp4 hs4 (by norm_num)
  have hS4 : (690509611/2500000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (1459961191/5000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (1239152477/5000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (328522699/1250000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (786493/2097152) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3185781/8388608) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5r : (91639785296032095813/4096000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (4584162005988582017/204800000000000000) := imul_nn (91639785296032095813/4096000000000000000) (4584162005988582017/204800000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (1847295/524288) (1852929/524288) hx5r (by norm_num)
  have hd5 := dtrig _ (7227/2048) (2817/524288) (by norm_num) hx5
  have hc5r : (-2319982127/2500000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-461960833/500000000) := cos_encl2 _ (7227/2048) (isub (-2319982127/2500000000) (-461960833/500000000) (imul_py (-4629819707/5000000000) (-4629752877/5000000000) pt9.1 hd5.1 (by norm_num)) (imul_nx (-10144547/5000000000) (10144547/5000000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-1912935741/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-931578217/2500000000) := sin_encl2 _ (7227/2048) (iadd (-1912935741/5000000000) (-931578217/2500000000) (imul_py (-3776119429/10000000000) (-3776064921/10000000000) pt9.2 hd5.1 (by norm_num)) (imul_nx (-49752053/10000000000) (49752053/10000000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-2319982127/2500000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-461960833/500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-1912935741/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-931578217/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-352428197/1000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-3464974989/10000000000) := imul_px (-352428197/1000000000) (-3464974989/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (-290593831/2000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-1397475713/10000000000) := imul_px (-290593831/2000000000) (-1397475713/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (-381121763/5000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-545052607/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (1025335799/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (1230705879/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (5630329/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (2854851/8388608) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6r : (102020992418323042619/4096000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (10206936992409608087/409600000000000000) := imul_nn (102020992418323042619/4096000000000000000) (10206936992409608087/409600000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (6352179/1048576) (6364877/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (12419/2048) (6349/1048576) (by norm_num) hx6
  have hc6r : (4873663157/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (488692009/500000000) := cos_encl2 _ (12419/2048) (isub (4873663157/5000000000) (488692009/500000000) (imul_nn (4880246893/5000000000) (2440168177/2500000000) pt12.1 hd6.1 (by norm_num)) (imul_nx (-822967/625000000) (822967/625000000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-2233787777/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1057774271/5000000000) := sin_encl2 _ (12419/2048) (iadd (-2233787777/10000000000) (-1057774271/5000000000) (imul_py (-543672023/2500000000) (-2174648227/10000000000) pt12.2 hd6.1 (by norm_num)) (imul_px (-11819937/2000000000) (11819937/2000000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (4873663157/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (488692009/500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-2233787777/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-1057774271/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (3271141887/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (3326279809/10000000000) := imul_nn (3271141887/10000000000) (3326279809/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (-95026661/1250000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-709964889/10000000000) := imul_px (-95026661/1250000000) (-709964889/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (2508898361/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (1390613601/5000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (265122511/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (52074099/1000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (2562761/8388608) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (2602021/8388608) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7r : (110798177977007285881/4096000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (13856339693891964633/512000000000000000) := imul_nn (110798177977007285881/4096000000000000000) (13856339693891964633/512000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (251295/131072) (253025/131072) hx7r (by norm_num)
  have hd7 := dtrig _ (985/512) (865/131072) (by norm_num) hx7
  have hc7r : (-140774659/400000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-848860637/2500000000) := cos_encl2 _ (985/512) (isub (-140774659/400000000) (-848860637/2500000000) (imul_py (-3457442157/10000000000) (-1728683433/5000000000) pt15.1 hd7.1 (by norm_num)) (imul_px (-30962159/5000000000) (30962159/5000000000) pt15.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (4680133267/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (4703052569/5000000000) := sin_encl2 _ (985/512) (iadd (4680133267/5000000000) (4703052569/5000000000) (imul_nn (9383083669/10000000000) (9383288003/10000000000) pt15.2 hd7.1 (by norm_num)) (imul_nx (-4563427/2000000000) (4563427/2000000000) pt15.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-140774659/400000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-848860637/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (4680133267/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (4703052569/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-545827477/5000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-1037324397/10000000000) := imul_px (-545827477/5000000000) (-1037324397/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (142980373/500000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (1458816713/5000000000) := imul_nn (142980373/500000000) (1458816713/5000000000) hp7 hs7 (by norm_num)
  have hS7 : (1417243407/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (348780561/2000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (3124729971/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (214898401/625000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (1181243/4194304) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (1200591/4194304) := rpow_mid 8 (by norm_num) rp19 rp20 h1 h2
  have hx8r : (118401321941654944039/4096000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (59228733431692147141/2048000000000000000) := imul_nn (118401321941654944039/4096000000000000000) (59228733431692147141/2048000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (1978573/524288) (1985843/524288) hx8r (by norm_num)
  have hd8 := dtrig _ (7743/2048) (3635/524288) (by norm_num) hx8
  have hc8r : (-201681893/250000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-998045701/1250000000) := cos_encl2 _ (7743/2048) (isub (-201681893/250000000) (-998045701/1250000000) (imul_py (-1605183423/2000000000) (-8025724213/10000000000) pt18.1 hd8.1 (by norm_num)) (imul_nx (-8271721/2000000000) (8271721/2000000000) pt18.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-376308303/625000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-5909498697/10000000000) := sin_encl2 _ (7743/2048) (iadd (-376308303/625000000) (-5909498697/10000000000) (imul_py (-298264373/500000000) (-1193028817/2000000000) pt18.2 hd8.1 (by norm_num)) (imul_nx (-13911347/2500000000) (13911347/2500000000) pt18.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-201681893/250000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-998045701/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-376308303/625000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-5909498697/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-115460141/500000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-1124319551/5000000000) := imul_px (-115460141/500000000) (-1124319551/5000000000) hp8 hc8 (by norm_num)
  have hi8 : (-107715693/625000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-832146879/5000000000) := imul_px (-107715693/625000000) (-832146879/5000000000) hp8 hs8 (by norm_num)
  have hS8 : (-891959413/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-504736297/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (1401278883/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (887040329/5000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (2198863/8388608) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (4473873/16777216) := rpow_mid 9 (by norm_num) rp22 rp23 h1 h2
  have hx9r : (31276942552223433919/1024000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (62583547636292932613/2048000000000000000) := imul_nn (31276942552223433919/1024000000000000000) (62583547636292932613/2048000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (5673997/1048576) (5689331/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (11097/2048) (7667/1048576) (by norm_num) hx9
  have hc9r : (1608164629/2500000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (6544106031/10000000000) := cos_encl2 _ (11097/2048) (isub (1608164629/2500000000) (6544106031/10000000000) (imul_nn (129765911/200000000) (6488468997/10000000000) pt21.1 hd9.1 (by norm_num)) (imul_nx (-27818517/5000000000) (27818517/5000000000) pt21.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-7656632369/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1512308783/2000000000) := sin_encl2 _ (11097/2048) (iadd (-7656632369/10000000000) (-1512308783/2000000000) (imul_py (-1521837969/2000000000) (-7608986439/10000000000) pt21.2 hd9.1 (by norm_num)) (imul_px (-11860631/2500000000) (11860631/2500000000) pt21.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (1608164629/2500000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (6544106031/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-7656632369/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-1512308783/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (210769993/1250000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (349014989/2000000000) := imul_nn (210769993/1250000000) (349014989/2000000000) hp9 hc9 (by norm_num)
  have hi9 : (-510436309/2500000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-123879307/625000000) := imul_px (-510436309/2500000000) (-123879307/625000000) hp9 hs9 (by norm_num)
  have hS9 : (794200531/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (155042331/1250000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-640466353/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-103994127/5000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (4124247/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (2099557/8388608) := rpow_mid 10 (by norm_num) rp25 rp26 h1 h2
  have hx10r : (13110689260993469029/409600000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (32792265601887409527/1024000000000000000) := imul_nn (13110689260993469029/409600000000000000) (32792265601887409527/1024000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (621195/1048576) (637301/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (1229/2048) (8053/1048576) (by norm_num) hx10
  have hc10r : (820919093/1000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (8296175091/10000000000) := cos_encl2 _ (1229/2048) (isub (820919093/1000000000) (8296175091/10000000000) (imul_nn (8252561319/10000000000) (4126402351/5000000000) pt24.1 hd10.1 (by norm_num)) (imul_px (-43370389/10000000000) (43370389/10000000000) pt24.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (2791841559/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (2855305869/5000000000) := sin_encl2 _ (1229/2048) (iadd (2791841559/5000000000) (2855305869/5000000000) (imul_nn (5647064157/10000000000) (5647230699/10000000000) pt24.2 hd10.1 (by norm_num)) (imul_px (-63381039/10000000000) (63381039/10000000000) pt24.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (820919093/1000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (8296175091/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (2791841559/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (2855305869/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (504504607/2500000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (2076422273/10000000000) := imul_nn (504504607/2500000000) (2076422273/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (1372604867/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (714645079/5000000000) := imul_nn (1372604867/10000000000) (714645079/5000000000) hp10 hs10 (by norm_num)
  have hS10 : (2812218959/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (3316760921/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (366069257/5000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (76331369/625000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (3891535/16777216) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (1982565/8388608) := rpow_mid 11 (by norm_num) rp28 rp29 h1 h2
  have hx11r : (68266879468906547263/2048000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (68299251055141408029/2048000000000000000) := imul_nn (68266879468906547263/2048000000000000000) (68299251055141408029/2048000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (2010395/1048576) (2027237/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (3943/2048) (8421/1048576) (by norm_num) hx11
  have hc11r : (-3546498907/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1697878071/5000000000) := cos_encl2 _ (3943/2048) (isub (-3546498907/10000000000) (-1697878071/5000000000) (imul_py (-1735591747/5000000000) (-694214311/2000000000) pt27.1 hd11.1 (by norm_num)) (imul_px (-75315413/10000000000) (75315413/10000000000) pt27.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (9350034201/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (9406090023/10000000000) := sin_encl2 _ (3943/2048) (iadd (9350034201/10000000000) (9406090023/10000000000) (imul_nn (9377910899/10000000000) (375128533/400000000) pt27.2 hd11.1 (by norm_num)) (imul_nx (-13938349/5000000000) (13938349/5000000000) pt27.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-3546498907/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-1697878071/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (9350034201/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (9406090023/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-419090069/5000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-78765773/1000000000) := imul_px (-419090069/5000000000) (-78765773/1000000000) hp11 hc11 (by norm_num)
  have hi11 : (2168773731/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (222303687/1000000000) := imul_nn (2168773731/10000000000) (222303687/1000000000) hp11 hs11 (by norm_num)
  have hS11 : (1974038821/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (2529103191/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (580182449/2000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (1722169387/5000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (3690571/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (1881461/8388608) := rpow_mid 12 (by norm_num) rp31 rp32 h1 h2
  have hx12r : (141488099732225580157/4096000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (70777596105937039319/2048000000000000000) := imul_nn (141488099732225580157/4096000000000000000) (70777596105937039319/2048000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (1639477/524288) (1648075/524288) hx12r (by norm_num)
  have hd12 := dtrig _ (6421/2048) (4299/524288) (by norm_num) hx12
  have hc12r : (-5000159429/5000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9998943179/10000000000) := cos_encl2 _ (6421/2048) (isub (-5000159429/5000000000) (-9998943179/10000000000) (imul_py (-9999799103/10000000000) (-4999731467/5000000000) pt30.1 hd12.1 (by norm_num)) (imul_px (-103951/2000000000) (103951/2000000000) pt30.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-9305177/5000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1817279/125000000) := sin_encl2 _ (6421/2048) (iadd (-9305177/5000000000) (1817279/125000000) (imul_nn (63384917/10000000000) (63387049/10000000000) pt30.2 hd12.1 (by norm_num)) (imul_nx (-81995271/10000000000) (81995271/10000000000) pt30.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-5000159429/5000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-9998943179/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-9305177/5000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (1817279/125000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-70092119/312500000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-109975963/500000000) := imul_px (-70092119/312500000) (-109975963/500000000) hp12 hc12 (by norm_num)
  have hi12 : (-4174073/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (1018983/312500000) := imul_px (-4174073/10000000000) (1018983/312500000) hp12 hs12 (by norm_num)
  have hS12 : (-268908987/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (329583931/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (724184543/2500000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (347694623/1000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (3514879/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (896507/4194304) := rpow_mid 13 (by norm_num) rp34 rp35 h1 h2
  have hx13r : (146045651464449046461/4096000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (7305745254860239369/204800000000000000) := imul_nn (146045651464449046461/4096000000000000000) (7305745254860239369/204800000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (1111341/262144) (1115859/262144) hx13r (by norm_num)
  have hd13 := dtrig _ (2175/512) (2259/262144) (by norm_num) hx13
  have hc13r : (-4555396237/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4401130763/10000000000) := cos_encl2 _ (2175/512) (isub (-4555396237/10000000000) (-4401130763/10000000000) (imul_py (-4478346641/10000000000) (-4478180359/10000000000) pt33.1 hd13.1 (by norm_num)) (imul_nx (-19262399/2500000000) (19262399/2500000000) pt33.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-8979755581/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-556390011/625000000) := sin_encl2 _ (2175/512) (iadd (-8979755581/10000000000) (-556390011/625000000) (imul_py (-8941163871/10000000000) (-4470415943/5000000000) pt33.2 hd13.1 (by norm_num)) (imul_nx (-3859171/1000000000) (3859171/1000000000) pt33.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-4555396237/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-4401130763/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-8979755581/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-556390011/625000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-973688273/10000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-4610253/50000000) := imul_px (-973688273/10000000000) (-4610253/50000000) hp13 hc13 (by norm_num)
  have hi13 : (-383873641/2000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-364267/1953125) := imul_px (-383873641/2000000000) (-364267/1953125) hp13 hs13 (by norm_num)
  have hS13 : (-62129863/500000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-592466669/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (977369967/10000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (161189919/1000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (3359679/16777216) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (428709/2097152) := rpow_mid 14 (by norm_num) rp37 rp38 h1 h2
  have hx14r : (1878316066136372081/51200000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (9396033739932107177/256000000000000000) := imul_nn (1878316066136372081/51200000000000000) (9396033739932107177/256000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (2762961/524288) (2772271/524288) hx14r (by norm_num)
  have hd14 := dtrig _ (10811/2048) (4655/524288) (by norm_num) hx14
  have hc14r : (1322752537/2500000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (170033239/312500000) := cos_encl2 _ (10811/2048) (isub (1322752537/2500000000) (170033239/312500000) (imul_nn (2682965571/5000000000) (2683071327/5000000000) pt36.1 hd14.1 (by norm_num)) (imul_nx (-37460497/5000000000) (37460497/5000000000) pt36.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-2121480269/2500000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4195149823/5000000000) := sin_encl2 _ (10811/2048) (iadd (-2121480269/2500000000) (-4195149823/5000000000) (imul_py (-4219138331/5000000000) (-421897203/500000000) pt36.2 hd14.1 (by norm_num)) (imul_px (-23822207/5000000000) (23822207/5000000000) pt36.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (1322752537/2500000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (170033239/312500000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-2121480269/2500000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-4195149823/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (264884467/2500000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (111228607/1000000000) := imul_nn (264884467/2500000000) (111228607/1000000000) hp14 hc14 (by norm_num)
  have hi14 : (-867364583/5000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-105011141/625000000) := imul_px (-867364583/5000000000) (-105011141/625000000) hp14 hs14 (by norm_num)
  have hS14 : (-2860303/156250000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (519819401/10000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-757359199/10000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (-34139533/5000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (1610679/8388608) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (1645121/8388608) := rpow_mid 15 (by norm_num) rp40 rp41 h1 h2
  have hx15r : (154193670400505269469/4096000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (301302319836014497/8000000000000000) := imul_nn (154193670400505269469/4096000000000000000) (301302319836014497/8000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 5 (3265641/524288) (3275159/524288) hx15r (by norm_num)
  have hd15 := dtrig _ (12775/2048) (4759/524288) (by norm_num) hx15
  have hc15r : (9985169023/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1249227291/1250000000) := cos_encl2 _ (12775/2048) (isub (9985169023/10000000000) (1249227291/1250000000) (imul_nn (312165247/312500000) (9989699447/10000000000) pt39.1 hd15.1 (by norm_num)) (imul_nx (-4118881/10000000000) (4118881/10000000000) pt39.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (-272222371/5000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-363071601/10000000000) := sin_encl2 _ (12775/2048) (iadd (-272222371/5000000000) (-363071601/10000000000) (imul_py (-453767519/10000000000) (-56718603/1250000000) pt39.2 hd15.1 (by norm_num)) (imul_px (-90677223/10000000000) (90677223/10000000000) pt39.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (9985169023/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (1249227291/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (-272222371/5000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (-363071601/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (59913479/312500000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (979962373/5000000000) := imul_nn (59913479/312500000) (979962373/5000000000) hp15 hc15 (by norm_num)
  have hi15 : (-26693269/2500000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (-13942523/2000000000) := imul_px (-26693269/2500000000) (-13942523/2000000000) hp15 hs15 (by norm_num)
  have hS15 : (54192873/312500000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (2479744147/10000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-34565291/400000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-137991681/10000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (1548563/8388608) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (1582475/8388608) := rpow_mid 16 (by norm_num) rp43 rp44 h1 h2
  have hx16r : (78934214627778712319/2048000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (19742911143895293627/512000000000000000) := imul_nn (78934214627778712319/2048000000000000000) (19742911143895293627/512000000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (883773/1048576) (903107/1048576) hx16r (by norm_num)
  have hd16 := dtrig _ (1745/2048) (9667/1048576) (by norm_num) hx16
  have hc16r : (6514744209/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (6653796923/10000000000) := cos_encl2 _ (1745/2048) (isub (6514744209/10000000000) (6653796923/10000000000) (imul_nn (3292065329/5000000000) (3292205237/5000000000) pt42.1 hd16.1 (by norm_num)) (imul_px (-69386449/10000000000) (69386449/10000000000) pt42.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (3732650207/5000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1896756463/2500000000) := sin_encl2 _ (1745/2048) (iadd (3732650207/5000000000) (1896756463/2500000000) (imul_nn (7526003211/10000000000) (1505264611/2000000000) pt42.2 hd16.1 (by norm_num)) (imul_px (-60702797/10000000000) (60702797/10000000000) pt42.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (6514744209/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (6653796923/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (3732650207/5000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (1896756463/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (150330243/1250000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (251042063/2000000000) := imul_nn (150330243/1250000000) (251042063/2000000000) hp16 hc16 (by norm_num)
  have hi16 : (1378117561/10000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (1431259959/10000000000) := imul_nn (1378117561/10000000000) (1431259959/10000000000) hp16 hs16 (by norm_num)
  have hS16 : (73420347/250000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (1867477231/5000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (256992643/5000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (646634139/5000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have e1 := imul_py (-1488145919/10000000000) (-1147192921/10000000000) hM hS16 (by norm_num)
  have e2 := imul_nn (223280397/312500000) (17986406427/10000000000) hT hI16 (by norm_num)
  have e3 := icmul (150330243/78125000) (251042063/125000000) (((16:ℕ)):ℝ) (by positivity) hr16 (by norm_num)
  have hPR : (24899097889/10000000000) ≤ PRe 16 σ t ∧ PRe 16 σ t ≤ (18461289273/5000000000) := iadd (24899097889/10000000000) (18461289273/5000000000) (iadd (1131365357/2000000000) (8419606753/5000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (40825011111/10000000000) (12986170403/2500000000) hT hS16 (by norm_num)
  have f2 := imul_py (-25764329/500000000) (-100387751/5000000000) hM hI16 (by norm_num)
  have f3 := icmul (1378117561/625000000) (1431259959/625000000) (((16:ℕ)):ℝ) (by positivity) hi16 (by norm_num)
  have hPI : (18125627269/10000000000) ≤ PIm 16 σ t ∧ PIm 16 σ t ≤ (1900630451/625000000) := isub (18125627269/10000000000) (1900630451/625000000) (isub (41025786613/10000000000) (819687003/156250000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (77/128) ≤ σ ∧ σ ≤ (39/64) := ⟨h1, h2⟩
  have h2s : (13/64) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (7/32) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-25006143/500000000) (-469782009/10000000000) hM hr16 (by norm_num)
  have u2 := imul_nn (4789345447/2500000000) (9952777689/5000000000) hT hi16 (by norm_num)
  have hY := iadd (1166078683/625000000) (19435773369/10000000000) u1 u2 (by norm_num)
  have v1 := imul_nn (4179518411/2500000000) (1745710713/1000000000) hT hr16 (by norm_num)
  have v2 := imul_py (-14256691/250000000) (-134581793/2500000000) hM hi16 (by norm_num)
  have hYI := isub (1078525051/625000000) (1802737477/1000000000) v1 v2 (by norm_num)
  have hm := imul_py (-606994629/2500000000) (-469970703/2000000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-1936673300267/10000000000) (-967381036579/5000000000) hm hsq (by norm_num)
  have hwi := imul_nn (7059164047/2500000000) (30423126221/10000000000) hT h2s (by norm_num)
  have g1 := imul_py (-243093230329/10000000000) (-58170650521/2500000000) hw hr16 (by norm_num)
  have g2 := imul_nn (155653727/400000000) (4354340239/10000000000) hwi hi16 (by norm_num)
  have hZ := iadd (-119600943577/5000000000) (-45665652369/2000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (848964677/2500000000) (763748437/2000000000) hwi hr16 (by norm_num)
  have g4 := imul_py (-138594147417/5000000000) (-266632958937/10000000000) hw hi16 (by norm_num)
  have hZI := isub (54005763529/2000000000) (281007037019/10000000000) g3 g4 (by norm_num)
  have hPR2 : (13935368041/10000000000) ≤ PRe2 16 σ t ∧ PRe2 16 σ t ≤ (5280947877/2000000000) := PRe2_encl 16 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (420733599/400000000) ≤ PIm2 16 σ t ∧ PIm2 16 σ t ≤ (11622732563/5000000000) := PIm2_encl 16 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (13935368041/10000000000)^2 ≤ PRe2 16 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (420733599/400000000)^2 ≤ PIm2 16 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 16 σ t (77/128) (39/64) (28483/2048) (1582475/8388608) (13935368041/10000000000) (420733599/400000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp16.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile1 (σ t : ℝ) (h1 : (19/32) ≤ σ) (h2 : σ ≤ (77/128)) (h3 : (28483/2048) ≤ t) (h4 : t ≤ (56993/4096)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (28483/2048) ≤ t ∧ t ≤ (56993/4096) := ⟨h3, h4⟩
  have hM : (-13/32) ≤ σ - 1 ∧ σ - 1 ≤ (-51/128) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11056851/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11116893/16777216) := rpow_mid 2 (by norm_num) rp46 rp47 h1 h2
  have hx2r : (9871455571931197881/1024000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (19752268630851806081/2048000000000000000) := imul_nn (9871455571931197881/1024000000000000000) (19752268630851806081/2048000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (879993/262144) (881287/262144) hx2r (by norm_num)
  have hd2 := dtrig _ (215/64) (647/262144) (by norm_num) hx2
  have hc2r : (-2442280697/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2439606903/2500000000) := cos_encl2 _ (215/64) (isub (-2442280697/2500000000) (-2439606903/2500000000) (imul_py (-976379007/1000000000) (-976376033/1000000000) pt45.1 hd2.1 (by norm_num)) (imul_nx (-2666359/5000000000) (2666359/5000000000) pt45.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-1092373479/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-133534011/625000000) := sin_encl2 _ (215/64) (iadd (-1092373479/5000000000) (-133534011/625000000) (imul_py (-1080324429/5000000000) (-540160569/2500000000) pt45.2 hd2.1 (by norm_num)) (imul_nx (-240981/100000000) (240981/100000000) pt45.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-2442280697/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-2439606903/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-1092373479/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-133534011/625000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-6473201081/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-6431190973/10000000000) := imul_px (-6473201081/10000000000) (-6431190973/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (-723826831/5000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-1408067381/10000000000) := imul_px (-723826831/5000000000) (-1408067381/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (3526798919/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (3568809027/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-723826831/5000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-1408067381/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (4331831/8388608) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (8738347/16777216) := rpow_mid 3 (by norm_num) rp49 rp50 h1 h2
  have hx3r : (15645886909053615487/1024000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (62613210168112260007/4096000000000000000) := imul_nn (15645886909053615487/1024000000000000000) (62613210168112260007/4096000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (1422161/524288) (1426095/524288) hx3r (by norm_num)
  have hd3 := dtrig _ (5563/2048) (1967/524288) (by norm_num) hx3
  have hc3r : (-9124694699/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-28417727/31250000) := cos_encl2 _ (5563/2048) (isub (-9124694699/10000000000) (-28417727/31250000) (imul_py (-364368629/400000000) (-4554575807/5000000000) pt48.1 hd3.1 (by norm_num)) (imul_px (-7739487/5000000000) (7739487/5000000000) pt48.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (818318193/2000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (4159971091/10000000000) := sin_encl2 _ (5563/2048) (iadd (818318193/2000000000) (4159971091/10000000000) (imul_nn (4125766509/10000000000) (4125795547/10000000000) pt48.2 hd3.1 (by norm_num)) (imul_nx (-4271943/1250000000) (4271943/1250000000) pt48.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-9124694699/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-28417727/31250000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (818318193/2000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (4159971091/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-1188140341/2500000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-4695922499/10000000000) := imul_px (-1188140341/2500000000) (-4695922499/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (1056437527/5000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (216670459/1000000000) := imul_nn (1056437527/5000000000) (216670459/1000000000) hp3 hs3 (by norm_num)
  have hS3 : (-245152489/2000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-4402787/39062500) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (41576337/625000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (758637209/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (910863/2097152) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (3683129/8388608) := rpow_mid 4 (by norm_num) rp52 rp53 h1 h2
  have hx4r : (19742911143875640357/1024000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (3950453726167830727/204800000000000000) := imul_nn (19742911143875640357/1024000000000000000) (3950453726167830727/204800000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (28203/65536) (28821/65536) hx4r (by norm_num)
  have hd4 := dtrig _ (891/2048) (309/65536) (by norm_num) hx4
  have hc4r : (361939233/400000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (181766507/200000000) := cos_encl2 _ (891/2048) (isub (361939233/400000000) (181766507/200000000) (imul_nn (9068352687/10000000000) (566778343/625000000) pt51.1 hd4.1 (by norm_num)) (imul_px (-9935931/5000000000) (9935931/5000000000) pt51.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (2085915539/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (170295713/400000000) := sin_encl2 _ (891/2048) (iadd (2085915539/5000000000) (170295713/400000000) (imul_nn (4214588527/10000000000) (263414711/625000000) pt51.2 hd4.1 (by norm_num)) (imul_px (-42757449/10000000000) (42757449/10000000000) pt51.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (361939233/400000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (181766507/200000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (2085915539/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (170295713/400000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (3930056757/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (3990349133/10000000000) := imul_nn (3930056757/10000000000) (3990349133/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (1811965261/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (1869264481/10000000000) := imul_nn (1811965261/10000000000) (1869264481/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (338036789/1250000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (2863235661/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (2477186653/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (262790169/1000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (6371557/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3226091/8388608) := rpow_mid 5 (by norm_num) rp55 rp56 h1 h2
  have hx5r : (45841620059833895661/2048000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (9172669494340738507/409600000000000000) := imul_nn (45841620059833895661/2048000000000000000) (9172669494340738507/409600000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3705715/1048576) (3717261/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (7249/2048) (5773/1048576) (by norm_num) hx5
  have hc5r : (-9239878241/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1839413273/2000000000) := cos_encl2 _ (7249/2048) (isub (-9239878241/10000000000) (-1839413273/2000000000) (imul_py (-115231777/125000000) (-4609201223/5000000000) pt54.1 hd5.1 (by norm_num)) (imul_nx (-21336081/10000000000) (21336081/10000000000) pt54.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-3926121683/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-95613911/250000000) := sin_encl2 _ (7249/2048) (iadd (-3926121683/10000000000) (-95613911/250000000) (imul_py (-3875368429/10000000000) (-1937654847/5000000000) pt54.2 hd5.1 (by norm_num)) (imul_nx (-25376627/5000000000) (25376627/5000000000) pt54.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-9239878241/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-1839413273/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-3926121683/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-95613911/250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-888368131/2500000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-3492810283/10000000000) := imul_px (-888368131/2500000000) (-3492810283/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (-1509907941/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-290493719/2000000000) := imul_px (-1509907941/10000000000) (-290493719/2000000000) hp5 hs5 (by norm_num)
  have hS5 : (-212294553/2500000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-314787311/5000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (120909839/1250000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (235086619/2000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (5709697/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (2895095/8388608) := rpow_mid 6 (by norm_num) rp58 rp59 h1 h2
  have hx6r : (51034684961996087443/2048000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (20423549485953052477/819200000000000000) := imul_nn (51034684961996087443/2048000000000000000) (20423549485953052477/819200000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (1591141/262144) (1594267/262144) hx6r (by norm_num)
  have hd6 := dtrig _ (12443/2048) (1563/262144) (by norm_num) hx6
  have hc6r : (1221628647/1250000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4898884989/5000000000) := cos_encl2 _ (12443/2048) (isub (1221628647/1250000000) (4898884989/5000000000) (imul_nn (305791019/312500000) (4892743273/5000000000) pt57.1 hd6.1 (by norm_num)) (imul_nx (-1535429/1250000000) (1535429/1250000000) pt57.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-1059251607/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2001777173/10000000000) := sin_encl2 _ (12443/2048) (iadd (-1059251607/5000000000) (-2001777173/10000000000) (imul_py (-257519813/1250000000) (-2060121883/10000000000) pt57.2 hd6.1 (by norm_num)) (imul_px (-5834471/1000000000) (5834471/1000000000) pt57.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (1221628647/1250000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (4898884989/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-1059251607/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-2001777173/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (3326000891/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (845357027/2500000000) := imul_nn (3326000891/10000000000) (845357027/2500000000) hp6 hc6 (by norm_num)
  have hi6 : (-731142529/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-340626869/5000000000) := imul_px (-731142529/10000000000) (-340626869/5000000000) hp6 hs6 (by norm_num)
  have hS6 : (2476822679/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (1375926743/5000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (236136183/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (494179357/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (5204037/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (5283761/16777216) := rpow_mid 7 (by norm_num) rp61 rp62 h1 h2
  have hx7r : (55425358775515877057/2048000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (27725814281290058643/1024000000000000000) := imul_nn (55425358775515877057/2048000000000000000) (27725814281290058643/1024000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (2024191/1048576) (2038017/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (3967/2048) (6913/1048576) (by norm_num) hx7
  have hc7r : (-1821199687/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3519209947/10000000000) := cos_encl2 _ (3967/2048) (isub (-1821199687/5000000000) (-3519209947/10000000000) (imul_py (-3580843571/10000000000) (-14323063/40000000) pt60.1 hd7.1 (by norm_num)) (imul_px (-61555803/10000000000) (61555803/10000000000) pt60.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (9313081859/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (936049999/1000000000) := sin_encl2 _ (3967/2048) (iadd (9313081859/10000000000) (936049999/1000000000) (imul_nn (2334172367/2500000000) (9336892381/10000000000) pt60.2 hd7.1 (by norm_num)) (imul_nx (-23607609/10000000000) (23607609/10000000000) pt60.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-1821199687/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-3519209947/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (9313081859/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (936049999/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-114712523/1000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-1091605351/10000000000) := imul_px (-114712523/1000000000) (-1091605351/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (2888776217/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (1473982477/5000000000) := imul_nn (2888776217/10000000000) (1473982477/5000000000) hp7 hs7 (by norm_num)
  have hS7 : (1329697449/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (332049627/2000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (7812281/25000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (3442144311/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (4802359/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (2440509/8388608) := rpow_mid 8 (by norm_num) rp64 rp65 h1 h2
  have hx8r : (59228733431640137183/2048000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (118513611785009673911/4096000000000000000) := imul_nn (59228733431640137183/2048000000000000000) (118513611785009673911/4096000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (3971519/1048576) (3985985/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (7771/2048) (7233/1048576) (by norm_num) hx8
  have hc8r : (-159710281/200000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1975380691/2500000000) := cos_encl2 _ (7771/2048) (isub (-159710281/200000000) (-1975380691/2500000000) (imul_py (-79436129/100000000) (-3971711957/5000000000) pt63.1 hd8.1 (by norm_num)) (imul_nx (-838023/200000000) (838023/200000000) pt63.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-6129250327/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-188109903/312500000) := sin_encl2 _ (7771/2048) (iadd (-6129250327/10000000000) (-188109903/312500000) (imul_py (-607445587/1000000000) (-6074311353/10000000000) pt63.2 hd8.1 (by norm_num)) (imul_nx (-54794457/10000000000) (54794457/10000000000) pt63.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-159710281/200000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-1975380691/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-6129250327/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-188109903/312500000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-145202271/625000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-282719351/1250000000) := imul_px (-145202271/625000000) (-282719351/1250000000) hp8 hc8 (by norm_num)
  have hi8 : (-445797759/2500000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-861521993/5000000000) := imul_px (-445797759/2500000000) (-861521993/5000000000) hp8 hs8 (by norm_num)
  have hS8 : (-993538887/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-601506673/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (335430341/2500000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (68764013/400000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (1118467/4194304) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (4551333/16777216) := rpow_mid 9 (by norm_num) rp67 rp68 h1 h2
  have hx9r : (15645886909060223543/512000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (125226420336173967223/4096000000000000000) := imul_nn (15645886909060223543/512000000000000000) (125226420336173967223/4096000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (177787/32768) (178277/32768) hx9r (by norm_num)
  have hd9 := dtrig _ (11127/2048) (245/32768) (by norm_num) hx9
  have hc9r : (3271435723/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (6655407351/10000000000) := cos_encl2 _ (11127/2048) (isub (3271435723/5000000000) (6655407351/10000000000) (imul_nn (6599047169/10000000000) (1649807907/2500000000) pt66.1 hd9.1 (by norm_num)) (imul_nx (-56175723/10000000000) (56175723/10000000000) pt66.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-7562672127/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-93297247/125000000) := sin_encl2 _ (11127/2048) (iadd (-7562672127/10000000000) (-93297247/125000000) (imul_py (-1878332737/2500000000) (-7513120939/10000000000) pt66.2 hd9.1 (by norm_num)) (imul_px (-49341179/10000000000) (49341179/10000000000) pt66.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (3271435723/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (6655407351/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-7562672127/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-93297247/125000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (69789751/400000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (451370703/2500000000) := imul_nn (69789751/400000000) (451370703/2500000000) hp9 hc9 (by norm_num)
  have hi9 : (-512901533/2500000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-1990316237/10000000000) := imul_px (-512901533/2500000000) (-1990316237/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (93900611/1250000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (1203976139/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-22183899/312500000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-33901989/1250000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (4199109/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (4275335/16777216) := rpow_mid 10 (by norm_num) rp70 rp71 h1 h2
  have hx10r : (6558453120372275213/204800000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (65615616102530250717/2048000000000000000) := imul_nn (6558453120372275213/204800000000000000) (65615616102530250717/2048000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (19907/32768) (20413/32768) hx10r (by norm_num)
  have hd10 := dtrig _ (315/512) (253/32768) (by norm_num) hx10
  have hc10r : (8121577143/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (4105471721/5000000000) := cos_encl2 _ (315/512) (isub (8121577143/10000000000) (4105471721/5000000000) (imul_nn (4083069293/5000000000) (8166381999/10000000000) pt69.1 hd10.1 (by norm_num)) (imul_px (-44561443/10000000000) (44561443/10000000000) pt69.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (5708275143/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (5834551583/10000000000) := sin_encl2 _ (315/512) (iadd (5708275143/10000000000) (5834551583/10000000000) (imul_nn (1442831837/2500000000) (2885749689/5000000000) pt69.2 hd10.1 (by norm_num)) (imul_px (-12610441/2000000000) (12610441/2000000000) pt69.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (8121577143/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (4105471721/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (5708275143/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (5834551583/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (508180077/2500000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (261549159/1250000000) := imul_nn (508180077/2500000000) (261549159/1250000000) hp10 hc10 (by norm_num)
  have hi10 : (1428703637/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (1486817753/10000000000) := imul_nn (1428703637/10000000000) (1486817753/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (695981299/2500000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (3296369411/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (718818869/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (1215601841/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (3965125/16777216) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4040111/16777216) := rpow_mid 11 (by norm_num) rp73 rp74 h1 h2
  have hx11r : (34149625527544656311/1024000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (136663245282648396159/4096000000000000000) := imul_nn (34149625527544656311/1024000000000000000) (136663245282648396159/4096000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (1013613/524288) (1022099/524288) hx11r (by norm_num)
  have hd11 := dtrig _ (497/256) (4243/524288) (by norm_num) hx11
  have hc11r : (-3697274401/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-221642953/625000000) := cos_encl2 _ (497/256) (isub (-3697274401/10000000000) (-221642953/625000000) (imul_py (-14147813/39062500) (-3621721521/10000000000) pt72.1 hd11.1 (by norm_num)) (imul_px (-75434273/10000000000) (75434273/10000000000) pt72.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (1858289957/2000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1870075453/2000000000) := sin_encl2 _ (497/256) (iadd (1858289957/2000000000) (1870075453/2000000000) (imul_nn (1165095113/1250000000) (4660533073/5000000000) pt72.2 hd11.1 (by norm_num)) (imul_nx (-29311119/10000000000) (29311119/10000000000) pt72.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-3697274401/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-221642953/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (1858289957/2000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (1870075453/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-22258459/250000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-26191533/312500000) := imul_px (-22258459/250000000) (-26191533/312500000) hp11 hc11 (by norm_num)
  have hi11 : (2195940007/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (1125829281/5000000000) := imul_nn (2195940007/10000000000) (1125829281/5000000000) hp11 hs11 (by norm_num)
  have hS11 : (473396709/2500000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (491648071/2000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (728689719/2500000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (3467260403/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (3762917/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (3836687/16777216) := rpow_mid 12 (by norm_num) rp76 rp77 h1 h2
  have hx12r : (70777596105884915429/2048000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (141622284691418378749/4096000000000000000) := imul_nn (70777596105884915429/2048000000000000000) (141622284691418378749/4096000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (1648069/524288) (1656891/524288) hx12r (by norm_num)
  have hd12 := dtrig _ (6455/2048) (4411/524288) (by norm_num) hx12
  have hc12r : (-5000168403/5000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-624891003/625000000) := cos_encl2 _ (6455/2048) (isub (-5000168403/5000000000) (-624891003/625000000) (imul_py (-4999736689/5000000000) (-2499779869/2500000000) pt75.1 hd12.1 (by norm_num)) (imul_nx (-215857/2500000000) (215857/2500000000) pt75.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-186755069/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-18493999/10000000000) := sin_encl2 _ (6455/2048) (iadd (-186755069/10000000000) (-18493999/10000000000) (imul_py (-102626351/10000000000) (-102622717/10000000000) pt75.2 hd12.1 (by norm_num)) (imul_nx (-42064359/5000000000) (42064359/5000000000) pt75.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-5000168403/5000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-624891003/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-186755069/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-18493999/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-57173017/250000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-560620541/2500000000) := imul_px (-57173017/250000000) (-560620541/2500000000) hp12 hc12 (by norm_num)
  have hi12 : (-8541593/2000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-4147969/10000000000) := imul_px (-8541593/2000000000) (-4147969/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (-98333461/2500000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (215758191/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (2872050911/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (1731556217/5000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (3586023/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (914653/4194304) := rpow_mid 13 (by norm_num) rp79 rp80 h1 h2
  have hx13r : (73057452548550241317/2048000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (14618415872985627299/409600000000000000) := imul_nn (73057452548550241317/2048000000000000000) (14618415872985627299/409600000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (4463425/1048576) (4481215/1048576) hx13r (by norm_num)
  have hd13 := dtrig _ (8735/2048) (8895/1048576) (by norm_num) hx13
  have hc13r : (-1100345611/2500000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1062063997/2500000000) := cos_encl2 _ (8735/2048) (isub (-1100345611/2500000000) (-1062063997/2500000000) (imul_py (-2162448511/5000000000) (-432474141/1000000000) pt78.1 hd13.1 (by norm_num)) (imul_nx (-38242711/5000000000) (38242711/5000000000) pt78.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-141454321/156250000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2244844127/2500000000) := sin_encl2 _ (8735/2048) (iadd (-141454321/156250000) (-2244844127/2500000000) (imul_py (-2254097183/2500000000) (-28175201/31250000) pt78.2 hd13.1 (by norm_num)) (imul_nx (-9171953/2500000000) (9171953/2500000000) pt78.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-1100345611/2500000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-1062063997/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-141454321/156250000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-2244844127/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-239952663/2500000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-908037643/10000000000) := imul_px (-239952663/2500000000) (-908037643/10000000000) hp13 hc13 (by norm_num)
  have hi13 : (-987103417/5000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-1919284503/10000000000) := imul_px (-987103417/5000000000) (-1919284503/10000000000) hp13 hs13 (by norm_num)
  have hS13 : (-84571531/625000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-173069863/2500000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (897844077/10000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (1543827931/10000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (3429667/16777216) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (3501117/16777216) := rpow_mid 14 (by norm_num) rp82 rp83 h1 h2
  have hx14r : (939603373992558457/25600000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (18800974298351668867/512000000000000000) := imul_nn (939603373992558457/25600000000000000) (18800974298351668867/512000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (346493/65536) (347651/65536) hx14r (by norm_num)
  have hd14 := dtrig _ (5423/1024) (579/65536) (by norm_num) hx14
  have hc14r : (2717808039/5000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (2791645307/5000000000) := cos_encl2 _ (5423/1024) (isub (2717808039/5000000000) (2791645307/5000000000) (imul_nn (2754672917/5000000000) (2754780429/5000000000) pt81.1 hd14.1 (by norm_num)) (imul_nx (-18432439/2500000000) (18432439/2500000000) pt81.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-8394018447/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1037042573/1250000000) := sin_encl2 _ (5423/1024) (iadd (-8394018447/10000000000) (-1037042573/1250000000) (imul_py (-2086335591/2500000000) (-8345016667/10000000000) pt81.2 hd14.1 (by norm_num)) (imul_px (-48676083/10000000000) (48676083/10000000000) pt81.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (2717808039/5000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (2791645307/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-8394018447/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-1037042573/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (1111170833/10000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (233027383/2000000000) := imul_nn (1111170833/10000000000) (233027383/2000000000) hp14 hc14 (by norm_num)
  have hi14 : (-109480473/625000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-847985909/5000000000) := imul_px (-109480473/625000000) (-847985909/5000000000) hp14 hs14 (by norm_num)
  have hS14 : (-241973663/10000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (472857463/10000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-853843491/10000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (-152143887/10000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (3290237/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (1680297/8388608) := rpow_mid 15 (by norm_num) rp85 rp86 h1 h2
  have hx15r : (77133393877967501893/2048000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (602890254341676587/16000000000000000) := imul_nn (77133393877967501893/2048000000000000000) (602890254341676587/16000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 5 (6550307/1048576) (6569181/1048576) hx15r (by norm_num)
  have hd15 := dtrig _ (3203/512) (9437/1048576) (by norm_num) hx15
  have hc15r : (1998680577/2000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (124984071/125000000) := cos_encl2 _ (3203/512) (isub (1998680577/2000000000) (124984071/125000000) (imul_nn (1999172373/2000000000) (99962667/100000000) pt84.1 hd15.1 (by norm_num)) (imul_nx (-122949/500000000) (122949/500000000) pt84.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (-363189963/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-91624801/5000000000) := sin_encl2 _ (3203/512) (iadd (-363189963/10000000000) (-91624801/5000000000) (imul_py (-68306329/2500000000) (-273214249/10000000000) pt84.2 hd15.1 (by norm_num)) (imul_px (-89964647/10000000000) (89964647/10000000000) pt84.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (1998680577/2000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (124984071/125000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (-363189963/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (-91624801/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (1959840293/10000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (2002814861/10000000000) := imul_nn (1959840293/10000000000) (2002814861/10000000000) hp15 hc15 (by norm_num)
  have hi15 : (-72749497/10000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (-35937703/10000000000) := imul_px (-72749497/10000000000) (-35937703/10000000000) hp15 hs15 (by norm_num)
  have hS15 : (171786663/1000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (618918081/2500000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-231648247/2500000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-18808159/1000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (3164945/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (3234253/16777216) := rpow_mid 16 (by norm_num) rp88 rp89 h1 h2
  have hx16r : (39485822287764468343/1024000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (39504537261665711817/1024000000000000000) := imul_nn (39485822287764468343/1024000000000000000) (39504537261665711817/1024000000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (903093/1048576) (922699/1048576) hx16r (by norm_num)
  have hd16 := dtrig _ (1783/2048) (9803/1048576) (by norm_num) hx16
  have hc16r : (1592965581/2500000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (6515129119/10000000000) := cos_encl2 _ (1783/2048) (isub (1592965581/2500000000) (6515129119/10000000000) (imul_nn (257734197/400000000) (3221818259/5000000000) pt87.1 hd16.1 (by norm_num)) (imul_px (-71492601/10000000000) (71492601/10000000000) pt87.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (948327161/1250000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (7707432909/10000000000) := sin_encl2 _ (1783/2048) (iadd (948327161/1250000000) (7707432909/10000000000) (imul_nn (1911714501/2500000000) (7647192193/10000000000) pt87.2 hd16.1 (by norm_num)) (imul_px (-15060179/2500000000) (15060179/2500000000) pt87.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (1592965581/2500000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (6515129119/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (948327161/1250000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (7707432909/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (1202022659/10000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (1255963797/10000000000) := imul_nn (1202022659/10000000000) (1255963797/10000000000) hp16 hc16 (by norm_num)
  have hi16 : (1431180623/10000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (29716239/200000000) := imul_nn (1431180623/10000000000) (29716239/200000000) hp16 hs16 (by norm_num)
  have hS16 : (2919889289/10000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (3731636121/10000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (100917527/2000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (32443259/250000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (190725/1048576) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (97497/524288) := rpow_mid 17 (by norm_num) rp91 rp92 h1 h2
  have hx17r : (20174603919681606577/512000000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (161473328117846927223/4096000000000000000) := imul_nn (20174603919681606577/512000000000000000) (161473328117846927223/4096000000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (27925/16384) (28235/16384) hx17r (by norm_num)
  have hd17 := dtrig _ (1755/1024) (155/16384) (by norm_num) hx17
  have hc17r : (-759735287/5000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-333032741/2500000000) := cos_encl2 _ (1755/1024) (isub (-759735287/5000000000) (-333032741/2500000000) (imul_py (-1425832673/10000000000) (-285153773/2000000000) pt90.1 hd17.1 (by norm_num)) (imul_px (-93637901/10000000000) (93637901/10000000000) pt90.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (9883896157/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (9911317123/10000000000) := sin_encl2 _ (1755/1024) (iadd (9883896157/10000000000) (9911317123/10000000000) (imul_nn (395895407/400000000) (1979565621/2000000000) pt90.2 hd17.1 (by norm_num)) (imul_nx (-6744509/5000000000) (6744509/5000000000) pt90.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (-759735287/5000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-333032741/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (9883896157/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (9911317123/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (-141280959/5000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-6057517/250000000) := imul_px (-141280959/5000000000) (-6057517/250000000) hp17 hc17 (by norm_num)
  have hi17 : (898888633/5000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (1843116161/10000000000) := imul_nn (898888633/5000000000) (1843116161/10000000000) hp17 hs17 (by norm_num)
  have hS17 : (2637327371/10000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (3489335441/10000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (2302364901/10000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (3140846521/10000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have e1 := imul_py (-1417542523/10000000000) (-262702531/2500000000) hM hS17 (by norm_num)
  have e2 := imul_nn (32020634509/10000000000) (8740540321/2000000000) hT hI17 (by norm_num)
  have e3 := icmul (-2401776303/5000000000) (-102977789/250000000) (((17:ℕ)):ℝ) (by positivity) hr17 (by norm_num)
  have hPR : (1289976969/500000000) ≤ PRe 17 σ t ∧ PRe 17 σ t ≤ (38532779921/10000000000) := iadd (1289976969/500000000) (38532779921/10000000000) (iadd (15301545993/5000000000) (42651891481/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (1467167881/400000000) (48551683299/10000000000) hT hS17 (by norm_num)
  have f2 := imul_py (-12759689/100000000) (-183469703/2000000000) hM hI17 (by norm_num)
  have f3 := icmul (15281106761/5000000000) (31332974737/10000000000) (((17:ℕ)):ℝ) (by positivity) hi17 (by norm_num)
  have hPI : (6263570803/10000000000) ≤ PIm 17 σ t ∧ PIm 17 σ t ≤ (19265438677/10000000000) := isub (6263570803/10000000000) (19265438677/10000000000) (isub (1879827277/500000000) (49827652199/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (19/32) ≤ σ ∧ σ ≤ (77/128) := ⟨h1, h2⟩
  have h2s : (3/16) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (13/64) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (96541677/10000000000) (5739539/500000000) hM hr17 (by norm_num)
  have u2 := imul_nn (195335731/78125000) (25645683439/10000000000) hT hi17 (by norm_num)
  have hY := iadd (5019903049/2000000000) (25760474219/10000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-3931653173/10000000000) (-3369848763/10000000000) hT hr17 (by norm_num)
  have v2 := imul_py (-748765941/10000000000) (-716301879/10000000000) hM hi17 (by norm_num)
  have hYI := isub (-1607675647/5000000000) (-1310541411/5000000000) v1 v2 (by norm_num)
  have hm := imul_py (-2443847657/10000000000) (-73928833/312500000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-1938523140551/10000000000) (-968305522203/5000000000) hm hsq (by norm_num)
  have hwi := imul_nn (6519241333/2500000000) (7065858841/2500000000) hT h2s (by norm_num)
  have g1 := imul_nx (9384843459/2000000000) (54775281669/10000000000) hw hr17 (by norm_num)
  have g2 := imul_nn (586007193/1250000000) (5209279449/10000000000) hwi hi17 (by norm_num)
  have hZ := iadd (51612274839/10000000000) (29992280559/5000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-798617051/10000000000) (-631846643/10000000000) hwi hr17 (by norm_num)
  have g4 := imul_py (-357292332883/10000000000) (-348159530871/10000000000) hw hi17 (by norm_num)
  have hZI := isub (17368045691/500000000) (2229128039/62500000) g3 g4 (by norm_num)
  have hPR2 : (13172303617/10000000000) ≤ PRe2 17 σ t ∧ PRe2 17 σ t ≤ (13138532133/5000000000) := PRe2_encl 17 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (9276861791/10000000000) ≤ PIm2 17 σ t ∧ PIm2 17 σ t ≤ (22621450041/10000000000) := PIm2_encl 17 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (13172303617/10000000000)^2 ≤ PRe2 17 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (9276861791/10000000000)^2 ≤ PIm2 17 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 17 σ t (19/32) (77/128) (56993/4096) (97497/524288) (13172303617/10000000000) (9276861791/10000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp17.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile2 (σ t : ℝ) (h1 : (19/32) ≤ σ) (h2 : σ ≤ (77/128)) (h3 : (56993/4096) ≤ t) (h4 : t ≤ (14255/1024)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (56993/4096) ≤ t ∧ t ≤ (14255/1024) := ⟨h3, h4⟩
  have hM : (-13/32) ≤ σ - 1 ∧ σ - 1 ≤ (-51/128) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11056851/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11116893/16777216) := rpow_mid 2 (by norm_num) rp46 rp47 h1 h2
  have hx2r : (19752268630799942451/2048000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (988081305889468867/102400000000000000) := imul_nn (19752268630799942451/2048000000000000000) (988081305889468867/102400000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (3524763/1048576) (3529573/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (6889/2048) (2405/1048576) (by norm_num) hx2
  have hc2r : (-4879627391/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4874560563/5000000000) := cos_encl2 _ (6889/2048) (isub (-4879627391/5000000000) (-4874560563/5000000000) (imul_py (-9754200783/10000000000) (-78033401/80000000) pt93.1 hd2.1 (by norm_num)) (imul_nx (-5053999/10000000000) (5053999/10000000000) pt93.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-2225907243/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1090578617/5000000000) := sin_encl2 _ (6889/2048) (iadd (-2225907243/10000000000) (-1090578617/5000000000) (imul_py (-2203535137/10000000000) (-110176467/500000000) pt93.2 hd2.1 (by norm_num)) (imul_nx (-11186053/5000000000) (11186053/5000000000) pt93.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-4879627391/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-4874560563/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-2225907243/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-1090578617/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-3233331179/5000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-642505763/1000000000) := imul_px (-3233331179/5000000000) (-642505763/1000000000) hp2 hc2 (by norm_num)
  have hi2 : (-737463613/5000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-1437469157/10000000000) := imul_px (-737463613/5000000000) (-1437469157/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (1766668821/5000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (357494237/1000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-737463613/5000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-1437469157/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (4331831/8388608) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (8738347/16777216) := rpow_mid 3 (by norm_num) rp49 rp50 h1 h2
  have hx3r : (31306605084004237877/2048000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (3132143634995316149/204800000000000000) := imul_nn (31306605084004237877/2048000000000000000) (3132143634995316149/204800000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (356511/131072) (357473/131072) hx3r (by norm_num)
  have hd3 := dtrig _ (2789/1024) (481/131072) (by norm_num) hx3
  have hc3r : (-2288521177/2500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4562116233/5000000000) := cos_encl2 _ (2789/1024) (isub (-2288521177/2500000000) (-4562116233/5000000000) (imul_py (-9139189357/10000000000) (-9139127817/10000000000) pt94.1 hd3.1 (by norm_num)) (imul_px (-14895351/10000000000) (14895351/10000000000) pt94.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (2012700911/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (4092506031/10000000000) := sin_encl2 _ (2789/1024) (iadd (2012700911/5000000000) (4092506031/10000000000) (imul_nn (202947013/500000000) (4058967593/10000000000) pt94.2 hd3.1 (by norm_num)) (imul_nx (-16769219/5000000000) (16769219/5000000000) pt94.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-2288521177/2500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-4562116233/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (2012700911/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (4092506031/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-953573807/2000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-188468137/400000000) := imul_px (-953573807/2000000000) (-188468137/400000000) hp3 hc3 (by norm_num)
  have hi3 : (129918459/625000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (2131565679/10000000000) := imul_nn (129918459/625000000) (2131565679/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (-1234531393/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-227352211/2000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (301884059/5000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (347048261/5000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (910863/2097152) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (3683129/8388608) := rpow_mid 4 (by norm_num) rp52 rp53 h1 h2
  have hx4r : (39504537261626386647/2048000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (197616261177767189/10240000000000000) := imul_nn (39504537261626386647/2048000000000000000) (197616261177767189/10240000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (230561/524288) (235359/524288) hx4r (by norm_num)
  have hd4 := dtrig _ (455/1024) (2399/524288) (by norm_num) hx4
  have hc4r : (9009199493/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (904863233/1000000000) := cos_encl2 _ (455/1024) (isub (9009199493/10000000000) (904863233/1000000000) (imul_nn (180577373/200000000) (9028963173/10000000000) pt95.1 hd4.1 (by norm_num)) (imul_px (-19669157/10000000000) (19669157/10000000000) pt95.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (2128612431/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (67810907/156250000) := sin_encl2 _ (455/1024) (iadd (2128612431/5000000000) (67810907/156250000) (imul_nn (2149269477/5000000000) (1074645989/2500000000) pt95.2 hd4.1 (by norm_num)) (imul_px (-10328523/2500000000) (10328523/2500000000) pt95.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (9009199493/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (904863233/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (2128612431/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (67810907/156250000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (1956497783/5000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (3972921389/10000000000) := imul_nn (1956497783/5000000000) (3972921389/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (1849054627/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (119093093/625000000) := imul_nn (1849054627/10000000000) (119093093/625000000) hp4 hs4 (by norm_num)
  have hS4 : (2678464173/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (1418080167/5000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (490564549/2000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (259958601/1000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (6371557/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3226091/8388608) := rpow_mid 5 (by norm_num) rp55 rp56 h1 h2
  have hx5r : (91726694943303486831/4096000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (458850748835215649/20480000000000000) := imul_nn (91726694943303486831/4096000000000000000) (458850748835215649/20480000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3716509/1048576) (3727971/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (3635/1024) (5731/1048576) (by norm_num) hx5
  have hc5r : (-9200016931/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9156487111/10000000000) := cos_encl2 _ (3635/1024) (isub (-9200016931/10000000000) (-9156487111/10000000000) (imul_py (-1835664113/2000000000) (-9178183477/10000000000) pt96.1 hd5.1 (by norm_num)) (imul_nx (-10848183/5000000000) (10848183/5000000000) pt96.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-502481661/1250000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-979866409/2500000000) := sin_encl2 _ (3635/1024) (iadd (-502481661/1250000000) (-979866409/2500000000) (imul_py (-992422277/2500000000) (-496203727/1250000000) pt96.2 hd5.1 (by norm_num)) (imul_nx (-2508209/500000000) (2508209/500000000) pt96.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-9200016931/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-9156487111/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-502481661/1250000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-979866409/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-176907133/500000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-1738699661/5000000000) := imul_px (-176907133/500000000) (-1738699661/5000000000) hp5 hc5 (by norm_num)
  have hi5 : (-1545955243/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-1488512677/10000000000) := imul_px (-1545955243/10000000000) (-1488512677/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (-859678487/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-160309747/2500000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (453433751/5000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (1111073333/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (5709697/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (2895095/8388608) := rpow_mid 6 (by norm_num) rp58 rp59 h1 h2
  have hx6r : (102117747429661307153/4096000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (1021661249354344439/40960000000000000) := imul_nn (102117747429661307153/4096000000000000000) (1021661249354344439/40960000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (6376867/1048576) (6389341/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (12467/2048) (6237/1048576) (by norm_num) hx6
  have hc6r : (9797212001/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9590359/9765625) := cos_encl2 _ (12467/2048) (isub (9797212001/10000000000) (9590359/9765625) (imul_nn (9808783049/10000000000) (1226119571/1250000000) pt97.1 hd6.1 (by norm_num)) (imul_nx (-1446381/1250000000) (1446381/1250000000) pt97.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-2003690329/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1886967257/10000000000) := sin_encl2 _ (12467/2048) (iadd (-2003690329/10000000000) (-1886967257/10000000000) (imul_py (-972673/5000000) (-972655793/5000000000) pt97.2 hd6.1 (by norm_num)) (imul_px (-58344329/10000000000) (58344329/10000000000) pt97.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (9797212001/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (9590359/9765625) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-2003690329/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-1886967257/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (1667115449/5000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (135571291/400000000) := imul_nn (1667115449/5000000000) (135571291/400000000) hp6 hc6 (by norm_num)
  have hi6 : (-691518051/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-128436223/2000000000) := imul_px (-691518051/10000000000) (-128436223/2000000000) hp6 hs6 (by norm_num)
  have hS6 : (2474552411/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (2748043287/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (215349451/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (234446109/5000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (5204037/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (5283761/16777216) := rpow_mid 7 (by norm_num) rp61 rp62 h1 h2
  have hx7r : (110903257125056222347/4096000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (1386947458739809401/51200000000000000) := imul_nn (110903257125056222347/4096000000000000000) (1386947458739809401/51200000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (2037641/1048576) (2051191/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (3993/2048) (6775/1048576) (by norm_num) hx7
  have hc7r : (-3759115019/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-909745239/2500000000) := cos_encl2 _ (3993/2048) (isub (-3759115019/10000000000) (-909745239/2500000000) (imul_py (-1849543297/5000000000) (-3699009381/10000000000) pt98.1 hd7.1 (by norm_num)) (imul_px (-2401137/400000000) (2401137/400000000) pt98.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (72395211/78125000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (2328645399/2500000000) := sin_encl2 _ (3993/2048) (iadd (72395211/78125000) (2328645399/2500000000) (imul_nn (4645243669/5000000000) (4645340633/5000000000) pt98.2 hd7.1 (by norm_num)) (imul_nx (-2390033/1000000000) (2390033/1000000000) pt98.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-3759115019/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-909745239/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (72395211/78125000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (2328645399/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-118388327/1000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-225751299/2000000000) := imul_px (-118388327/1000000000) (-225751299/2000000000) hp7 hc7 (by norm_num)
  have hi7 : (1437177111/5000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (2933503567/10000000000) := imul_nn (1437177111/5000000000) (2933503567/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (1290669141/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (202410849/1250000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (3089703673/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (680479157/2000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (4802359/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (2440509/8388608) := rpow_mid 8 (by norm_num) rp64 rp65 h1 h2
  have hx8r : (118513611784905604693/4096000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (5928487835331752677/204800000000000000) := imul_nn (118513611784905604693/4096000000000000000) (5928487835331752677/204800000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (996473/262144) (1000071/262144) hx8r (by norm_num)
  have hd8 := dtrig _ (7799/2048) (1799/262144) (by norm_num) hx8
  have hc8r : (-1580450417/2000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1563442121/2000000000) := cos_encl2 _ (7799/2048) (isub (-1580450417/2000000000) (-1563442121/2000000000) (imul_py (-7859823887/10000000000) (-7859638803/10000000000) pt99.1 hd8.1 (by norm_num)) (imul_nx (-21214099/5000000000) (21214099/5000000000) pt99.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-1559107001/2500000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-191512629/312500000) := sin_encl2 _ (7799/2048) (iadd (-1559107001/2500000000) (-191512629/312500000) (imul_py (-6182488859/10000000000) (-6182343273/10000000000) pt99.2 hd8.1 (by norm_num)) (imul_nx (-10787829/2000000000) (10787829/2000000000) pt99.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-1580450417/2000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-1563442121/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-1559107001/2500000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-191512629/312500000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-114950641/500000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-2237621051/10000000000) := imul_px (-114950641/500000000) (-2237621051/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (-907186191/5000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-1754212183/10000000000) := imul_px (-907186191/5000000000) (-1754212183/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (-1008343679/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-618334259/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (1275331291/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (824091801/5000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (1118467/4194304) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (4551333/16777216) := rpow_mid 9 (by norm_num) rp67 rp68 h1 h2
  have hx9r : (31306605084017460253/1024000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (6264287269988103461/204800000000000000) := imul_nn (31306605084017460253/1024000000000000000) (6264287269988103461/204800000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (356511/65536) (357473/65536) hx9r (by norm_num)
  have hd9 := dtrig _ (2789/512) (481/65536) (by norm_num) hx9
  have hc9r : (1662580813/2500000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (6759408991/10000000000) := cos_encl2 _ (2789/512) (isub (1662580813/2500000000) (6759408991/10000000000) (imul_nn (268191033/400000000) (3352478209/5000000000) pt100.1 hd9.1 (by norm_num)) (imul_nx (-54452573/10000000000) (54452573/10000000000) pt100.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-7468345561/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7369723977/10000000000) := sin_encl2 _ (2789/512) (iadd (-7468345561/10000000000) (-7369723977/10000000000) (imul_py (-7419134683/10000000000) (-1483786971/2000000000) pt100.2 hd9.1 (by norm_num)) (imul_px (-24605439/5000000000) (24605439/5000000000) pt100.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (1662580813/2500000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (6759408991/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-7468345561/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-7369723977/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (177339723/1000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (1833696437/10000000000) := imul_nn (177339723/1000000000) (1833696437/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (-1013008583/5000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-196523501/1000000000) := imul_px (-1013008583/5000000000) (-196523501/1000000000) hp9 hs9 (by norm_num)
  have hS9 : (765053551/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (607681089/5000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-6005487/80000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-19815713/625000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (4199109/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (4275335/16777216) := rpow_mid 10 (by norm_num) rp70 rp71 h1 h2
  have hx10r : (13123123220495631823/409600000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (3282335050064284119/102400000000000000) := imul_nn (13123123220495631823/409600000000000000) (3282335050064284119/102400000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (163213/262144) (167283/262144) hx10r (by norm_num)
  have hd10 := dtrig _ (1291/2048) (2035/262144) (by norm_num) hx10
  have hc10r : (8032086797/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (4061923147/5000000000) := cos_encl2 _ (1291/2048) (isub (8032086797/10000000000) (4061923147/5000000000) (imul_nn (8077844843/10000000000) (1009761031/1250000000) pt101.1 hd10.1 (by norm_num)) (imul_px (-22879023/5000000000) (22879023/5000000000) pt101.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (5831558641/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (2978577589/5000000000) := sin_encl2 _ (1291/2048) (iadd (5831558641/10000000000) (2978577589/5000000000) (imul_nn (1178853621/2000000000) (2947222857/5000000000) pt101.2 hd10.1 (by norm_num)) (imul_px (-7838683/1250000000) (7838683/1250000000) pt101.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (8032086797/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (4061923147/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (5831558641/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (2978577589/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (2010322091/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (1035099161/5000000000) := imul_nn (2010322091/10000000000) (1035099161/5000000000) hp10 hc10 (by norm_num)
  have hi10 : (72977991/500000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (759030403/5000000000) := imul_nn (72977991/500000000) (759030403/5000000000) hp10 hs10 (by norm_num)
  have hS10 : (1387687821/5000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (6571121/20000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (141774789/2000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (600504699/5000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (3965125/16777216) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4040111/16777216) := rpow_mid 11 (by norm_num) rp73 rp74 h1 h2
  have hx11r : (68331622641272077981/2048000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (6836399422750698813/204800000000000000) := imul_nn (68331622641272077981/2048000000000000000) (6836399422750698813/204800000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (255475/131072) (257549/131072) hx11r (by norm_num)
  have hd11 := dtrig _ (501/256) (1037/131072) (by norm_num) hx11
  have hc11r : (-3840322347/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3693627253/10000000000) := cos_encl2 _ (501/256) (isub (-3840322347/10000000000) (-3693627253/10000000000) (imul_py (-3013627/8000000) (-75338317/200000000) pt102.1 hd11.1 (by norm_num)) (imul_px (-73288597/10000000000) (73288597/10000000000) pt102.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (92332459/100000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1161642871/1250000000) := sin_encl2 _ (501/256) (iadd (92332459/100000000) (1161642871/1250000000) (imul_nn (4631524737/5000000000) (4631669697/5000000000) pt102.2 hd11.1 (by norm_num)) (imul_nx (-14901787/5000000000) (14901787/5000000000) pt102.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-3840322347/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-3693627253/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (92332459/100000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (1161642871/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-57799103/625000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-436475687/5000000000) := imul_px (-57799103/625000000) (-436475687/5000000000) hp11 hc11 (by norm_num)
  have hi11 : (2182184109/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (1118938003/5000000000) := imul_nn (2182184109/10000000000) (1118938003/5000000000) hp11 hs11 (by norm_num)
  have hS11 : (925294997/5000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (1206304563/5000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (1445529027/5000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (859721351/2500000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (3762917/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (3836687/16777216) := rpow_mid 12 (by norm_num) rp76 rp77 h1 h2
  have hx12r : (141622284691314081559/4096000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (7084468858548133943/204800000000000000) := imul_nn (141622284691314081559/4096000000000000000) (7084468858548133943/204800000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (3313211/1048576) (3330501/1048576) hx12r (by norm_num)
  have hd12 := dtrig _ (811/256) (8645/1048576) (by norm_num) hx12
  have hc12r : (-9998696039/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4997003819/5000000000) := cos_encl2 _ (811/256) (isub (-9998696039/10000000000) (-4997003819/5000000000) (imul_py (-999652171/1000000000) (-9996181967/10000000000) pt103.1 hd12.1 (by norm_num)) (imul_nx (-2174329/10000000000) (2174329/10000000000) pt103.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-346146851/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3626099/200000000) := sin_encl2 _ (811/256) (iadd (-346146851/10000000000) (-3626099/200000000) (imul_py (-263730383/10000000000) (-131860709/5000000000) pt103.2 hd12.1 (by norm_num)) (imul_nx (-20604117/2500000000) (20604117/2500000000) pt103.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-9998696039/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-4997003819/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-346146851/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-3626099/200000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-1143272731/5000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-22415293/100000000) := imul_px (-1143272731/5000000000) (-22415293/100000000) hp12 hc12 (by norm_num)
  have hi12 : (-39579187/5000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-40664403/10000000000) := imul_px (-39579187/5000000000) (-40664403/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (-108988867/2500000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (85539913/5000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (17574373/62500000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (3398221001/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (3586023/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (914653/4194304) := rpow_mid 13 (by norm_num) rp79 rp80 h1 h2
  have hx13r : (146184158729751918807/4096000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (731267061812538793/20480000000000000) := imul_nn (146184158729751918807/4096000000000000000) (731267061812538793/20480000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (2240577/524288) (2249663/524288) hx13r (by norm_num)
  have hd13 := dtrig _ (4385/1024) (4543/524288) (by norm_num) hx13
  have hc13r : (-4248941079/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4091270949/10000000000) := cos_encl2 _ (4385/1024) (isub (-4248941079/10000000000) (-4091270949/10000000000) (imul_py (-4170184293/10000000000) (-834005547/2000000000) pt104.1 hd13.1 (by norm_num)) (imul_nx (-39378393/5000000000) (39378393/5000000000) pt104.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-4562557653/5000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1810500817/2000000000) := sin_encl2 _ (4385/1024) (iadd (-4562557653/5000000000) (-1810500817/2000000000) (imul_py (-1817796061/2000000000) (-4544319543/5000000000) pt104.2 hd13.1 (by norm_num)) (imul_nx (-36135001/10000000000) (36135001/10000000000) pt104.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-4248941079/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-4091270949/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-4562557653/5000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-1810500817/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-926567723/10000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-874483091/10000000000) := imul_px (-926567723/10000000000) (-874483091/10000000000) hp13 hc13 (by norm_num)
  have hi13 : (-1989916347/10000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-1934915057/10000000000) := imul_px (-1989916347/10000000000) (-1934915057/10000000000) hp13 hs13 (by norm_num)
  have hS13 : (-1362523191/10000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-140680653/2000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (821983333/10000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (182913243/1250000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (3429667/16777216) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (3501117/16777216) := rpow_mid 14 (by norm_num) rp82 rp83 h1 h2
  have hx14r : (1880097429833861747/51200000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (940494055841956169/25600000000000000) := imul_nn (1880097429833861747/51200000000000000) (940494055841956169/25600000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (5562405/1048576) (5580763/1048576) hx14r (by norm_num)
  have hd14 := dtrig _ (5441/1024) (9179/1048576) (by norm_num) hx14
  have hc14r : (223319467/400000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (5727591833/10000000000) := cos_encl2 _ (5441/1024) (isub (223319467/400000000) (5727591833/10000000000) (imul_nn (353448807/625000000) (1413849399/2500000000) pt105.1 hd14.1 (by norm_num)) (imul_nx (-72194237/10000000000) (72194237/10000000000) pt105.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-4148358203/5000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2049347061/2500000000) := sin_encl2 _ (5441/1024) (iadd (-4148358203/5000000000) (-2049347061/2500000000) (imul_py (-8247210319/10000000000) (-8246894331/10000000000) pt105.2 hd14.1 (by norm_num)) (imul_px (-49506087/10000000000) (49506087/10000000000) pt105.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (223319467/400000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (5727591833/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-4148358203/5000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-2049347061/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (285324233/2500000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (1195250103/10000000000) := imul_nn (285324233/2500000000) (1195250103/10000000000) hp14 hc14 (by norm_num)
  have hi14 : (-865691151/5000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-209467947/1250000000) := imul_px (-865691151/5000000000) (-209467947/1250000000) hp14 hs14 (by norm_num)
  have hS14 : (-221226259/10000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (245923419/5000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-909398969/10000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (-1659669/78125000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (3290237/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (1680297/8388608) := rpow_mid 15 (by norm_num) rp85 rp86 h1 h2
  have hx15r : (154339905111364738103/4096000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (30158793450566209/800000000000000) := imul_nn (154339905111364738103/4096000000000000000) (30158793450566209/800000000000000) hT hL15 (by norm_num)
  have hx15 := ared 5 (6568597/1048576) (6587755/1048576) hx15r (by norm_num)
  have hd15 := dtrig _ (803/128) (9579/1048576) (by norm_num) hx15
  have hc15r : (2499554297/2500000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (10000415379/10000000000) := cos_encl2 _ (803/128) (isub (2499554297/2500000000) (10000415379/10000000000) (imul_nn (9999107661/10000000000) (4999762453/5000000000) pt106.1 hd15.1 (by norm_num)) (imul_nx (-890473/10000000000) (890473/10000000000) pt106.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (-47206163/2500000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6124337/10000000000) := sin_encl2 _ (803/128) (iadd (-47206163/2500000000) (-6124337/10000000000) (imul_py (-97476529/10000000000) (-4873623/500000000) pt106.2 hd15.1 (by norm_num)) (imul_px (-91348123/10000000000) (91348123/10000000000) pt106.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (2499554297/2500000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (10000415379/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (-47206163/2500000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (-6124337/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (980392221/5000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (50078833/250000000) := imul_nn (980392221/5000000000) (50078833/250000000) hp15 hc15 (by norm_num)
  have hi15 : (-18911451/5000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (-150133/1250000000) := imul_px (-18911451/5000000000) (-150133/1250000000) hp15 hs15 (by norm_num)
  have hS15 : (1739558183/10000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (1247500079/5000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-947221871/10000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-26704837/1250000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (3164945/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (3234253/16777216) := rpow_mid 16 (by norm_num) rp88 rp89 h1 h2
  have hx16r : (79009074523279161053/2048000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (1976162611777041819/51200000000000000) := imul_nn (79009074523279161053/2048000000000000000) (1976162611777041819/51200000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (922245/1048576) (941435/1048576) hx16r (by norm_num)
  have hd16 := dtrig _ (455/512) (9595/1048576) (by norm_num) hx16
  have hc16r : (6233141819/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (6375464631/10000000000) := cos_encl2 _ (455/512) (isub (6233141819/10000000000) (6375464631/10000000000) (imul_nn (3152085627/5000000000) (1576108799/2500000000) pt107.1 hd16.1 (by norm_num)) (imul_px (-14205887/2000000000) (14205887/2000000000) pt107.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (616347/800000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (7820040013/10000000000) := sin_encl2 _ (455/512) (iadd (616347/800000) (7820040013/10000000000) (imul_nn (7762026267/10000000000) (3881175623/5000000000) pt107.2 hd16.1 (by norm_num)) (imul_px (-57688767/10000000000) (57688767/10000000000) pt107.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (6233141819/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (6375464631/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (616347/800000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (7820040013/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (1175853671/10000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (245807953/2000000000) := imul_nn (1175853671/10000000000) (245807953/2000000000) hp16 hc16 (by norm_num)
  have hi16 : (726694001/5000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (1507519953/10000000000) := imul_nn (726694001/5000000000) (1507519953/10000000000) hp16 hs16 (by norm_num)
  have hS16 : (1457705927/5000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (3724039923/10000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (506166131/10000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (1293881257/10000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (190725/1048576) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (97497/524288) := rpow_mid 17 (by norm_num) rp91 rp92 h1 h2
  have hx17r : (40368332029435586267/1024000000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (8077491243906823461/204800000000000000) := imul_nn (40368332029435586267/1024000000000000000) (8077491243906823461/204800000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (451693/262144) (456595/262144) hx17r (by norm_num)
  have hd17 := dtrig _ (887/512) (2451/262144) (by norm_num) hx17
  have hc17r : (-850753739/5000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-758438901/5000000000) := cos_encl2 _ (887/512) (isub (-850753739/5000000000) (-758438901/5000000000) (imul_py (-160922781/1000000000) (-160915747/1000000000) pt108.1 hd17.1 (by norm_num)) (imul_px (-23069917/2500000000) (23069917/2500000000) pt108.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (9854192601/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (4942357997/5000000000) := sin_encl2 _ (887/512) (iadd (9854192601/10000000000) (4942357997/5000000000) (imul_nn (9869238597/10000000000) (4934834999/5000000000) pt108.2 hd17.1 (by norm_num)) (imul_nx (-3761499/2500000000) (3761499/2500000000) pt108.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (-850753739/5000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-758438901/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (9854192601/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (4942357997/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (-316413641/10000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-68976049/2500000000) := imul_px (-316413641/10000000000) (-68976049/2500000000) hp17 hc17 (by norm_num)
  have hi17 : (3584749/20000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (367633879/2000000000) := imul_nn (3584749/20000000) (367633879/2000000000) hp17 hs17 (by norm_num)
  have hS17 : (2598998213/10000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (3448135727/10000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (2298540631/10000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (783012663/2500000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (368557/2097152) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (1507899/8388608) := rpow_mid 18 (by norm_num) rp110 rp111 h1 h2
  have hx18r : (20591369699715312679/512000000000000000) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (412022494088225903/10240000000000000) := imul_nn (20591369699715312679/512000000000000000) (412022494088225903/10240000000000000) hT hL18 (by norm_num)
  have hx18 := ared 6 (330065/131072) (332591/131072) hx18r (by norm_num)
  have hd18 := dtrig _ (5177/2048) (1263/131072) (by norm_num) hx18
  have hc18r : (-2057594149/2500000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8119001659/10000000000) := cos_encl2 _ (5177/2048) (isub (-2057594149/2500000000) (-8119001659/10000000000) (imul_py (-817487889/1000000000) (-1634899873/2000000000) pt109.1 hd18.1 (by norm_num)) (imul_px (-27748853/5000000000) (27748853/5000000000) pt109.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18r : (5680417977/10000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (583823041/1000000000) := sin_encl2 _ (5177/2048) (iadd (5680417977/10000000000) (583823041/1000000000) (imul_nn (11518381/20000000) (5759457887/10000000000) pt109.2 hd18.1 (by norm_num)) (imul_nx (-78772523/10000000000) (78772523/10000000000) pt109.1 hd18.2 (by norm_num)) (by norm_num))
  have hc18 : (-2057594149/2500000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-8119001659/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc18r; exact hc18r
  have hs18 : (5680417977/10000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (583823041/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs18r; exact hs18r
  have hr18 : (-59178241/400000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-142684693/1000000000) := imul_px (-59178241/400000000) (-142684693/1000000000) hp18 hc18 (by norm_num)
  have hi18 : (199657231/2000000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (1049454427/10000000000) := imul_nn (199657231/2000000000) (1049454427/10000000000) hp18 hs18 (by norm_num)
  have hS18 : (279885547/2500000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (2021288797/10000000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (1648413393/5000000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (4181505079/10000000000) := SI_step 17 hI17 hi18 (by norm_num)
  have e1 := imul_py (-410574287/5000000000) (-44606759/1000000000) hM hS18 (by norm_num)
  have e2 := imul_nn (45873058841/10000000000) (58210307521/10000000000) hT hI18 (by norm_num)
  have e3 := icmul (-532604169/200000000) (-1284162237/500000000) (((18:ℕ)):ℝ) (by positivity) hr18 (by norm_num)
  have hPR : (18421701817/10000000000) ≤ PRe 18 σ t ∧ PRe 18 σ t ≤ (32080995191/10000000000) := iadd (18421701817/10000000000) (32080995191/10000000000) (iadd (45051910267/10000000000) (57764239931/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (155776533/100000000) (3517269507/1250000000) hT hS18 (by norm_num)
  have f2 := imul_py (-1698736439/10000000000) (-656789711/5000000000) hM hI18 (by norm_num)
  have f3 := icmul (1796915079/1000000000) (9445089843/5000000000) (((18:ℕ)):ℝ) (by positivity) hi18 (by norm_num)
  have hPI : (-499736741/2500000000) ≤ PIm 18 σ t ∧ PIm 18 σ t ≤ (2373548341/2000000000) := isub (-499736741/2500000000) (2373548341/2000000000) (isub (8445616361/5000000000) (5967378499/2000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (19/32) ≤ σ ∧ σ ≤ (77/128) := ⟨h1, h2⟩
  have h2s : (3/16) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (13/64) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (568509323/10000000000) (601029011/10000000000) hM hr18 (by norm_num)
  have u2 := imul_nn (555618387/400000000) (7304674247/5000000000) hT hi18 (by norm_num)
  have hY := iadd (7229484499/5000000000) (3042075501/2000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-20595357067/10000000000) (-19853585713/10000000000) hT hr18 (by norm_num)
  have v2 := imul_py (-426340861/10000000000) (-397754639/10000000000) hM hi18 (by norm_num)
  have hYI := isub (-5049400607/2500000000) (-4856811213/2500000000) v1 v2 (by norm_num)
  have hm := imul_py (-2443847657/10000000000) (-73928833/312500000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-1940357980729/10000000000) (-1938445015549/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (26089324951/10000000000) (3534603119/1250000000) hT h2s (by norm_num)
  have g1 := imul_nx (13829321597/500000000) (11482697221/400000000) hw hr18 (by norm_num)
  have g2 := imul_nn (2604461189/10000000000) (2967523913/10000000000) hwi hi18 (by norm_num)
  have hZ := iadd (279190893129/10000000000) (145017477219/5000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-836686381/2000000000) (-3722547321/10000000000) hwi hr18 (by norm_num)
  have g4 := imul_py (-40726345457/2000000000) (-1548098257/80000000) hw hi18 (by norm_num)
  have hZI := isub (9466442511/500000000) (49977294991/2500000000) g3 g4 (by norm_num)
  have hPR2 : (2421812699/2000000000) ≤ PRe2 18 σ t ∧ PRe2 18 σ t ≤ (26194265111/10000000000) := PRe2_encl 18 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (2147799479/2500000000) ≤ PIm2 18 σ t ∧ PIm2 18 σ t ≤ (11446024191/5000000000) := PIm2_encl 18 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (2421812699/2000000000)^2 ≤ PRe2 18 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (2147799479/2500000000)^2 ≤ PIm2 18 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 18 σ t (19/32) (77/128) (14255/1024) (1507899/8388608) (2421812699/2000000000) (2147799479/2500000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp18.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile3 (σ t : ℝ) (h1 : (77/128) ≤ σ) (h2 : σ ≤ (39/64)) (h3 : (28483/2048) ≤ t) (h4 : t ≤ (56993/4096)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (28483/2048) ≤ t ∧ t ≤ (56993/4096) := ⟨h3, h4⟩
  have hM : (-51/128) ≤ σ - 1 ∧ σ - 1 ≤ (-25/64) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (10997137/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (1382107/2097152) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2r : (9871455571931197881/1024000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (19752268630851806081/2048000000000000000) := imul_nn (9871455571931197881/1024000000000000000) (19752268630851806081/2048000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (879993/262144) (881287/262144) hx2r (by norm_num)
  have hd2 := dtrig _ (215/64) (647/262144) (by norm_num) hx2
  have hc2r : (-2442280697/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2439606903/2500000000) := cos_encl2 _ (215/64) (isub (-2442280697/2500000000) (-2439606903/2500000000) (imul_py (-976379007/1000000000) (-976376033/1000000000) pt45.1 hd2.1 (by norm_num)) (imul_nx (-2666359/5000000000) (2666359/5000000000) pt45.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-1092373479/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-133534011/625000000) := sin_encl2 _ (215/64) (iadd (-1092373479/5000000000) (-133534011/625000000) (imul_py (-1080324429/5000000000) (-540160569/2500000000) pt45.2 hd2.1 (by norm_num)) (imul_nx (-240981/100000000) (240981/100000000) pt45.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-2442280697/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-2439606903/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-1092373479/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-133534011/625000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-6438242431/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-1599114617/2500000000) := imul_px (-6438242431/10000000000) (-1599114617/2500000000) hp2 hc2 (by norm_num)
  have hi2 : (-1439835579/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-700231463/5000000000) := imul_px (-1439835579/10000000000) (-700231463/5000000000) hp2 hs2 (by norm_num)
  have hS2 : (3561757569/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (900885383/2500000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-1439835579/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-700231463/5000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (8589621/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (8663667/16777216) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3r : (15645886909053615487/1024000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (62613210168112260007/4096000000000000000) := imul_nn (15645886909053615487/1024000000000000000) (62613210168112260007/4096000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (1422161/524288) (1426095/524288) hx3r (by norm_num)
  have hd3 := dtrig _ (5563/2048) (1967/524288) (by norm_num) hx3
  have hc3r : (-9124694699/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-28417727/31250000) := cos_encl2 _ (5563/2048) (isub (-9124694699/10000000000) (-28417727/31250000) (imul_py (-364368629/400000000) (-4554575807/5000000000) pt48.1 hd3.1 (by norm_num)) (imul_px (-7739487/5000000000) (7739487/5000000000) pt48.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (818318193/2000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (4159971091/10000000000) := sin_encl2 _ (5563/2048) (iadd (818318193/2000000000) (4159971091/10000000000) (imul_nn (4125766509/10000000000) (4125795547/10000000000) pt48.2 hd3.1 (by norm_num)) (imul_nx (-4271943/1250000000) (4271943/1250000000) pt48.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-9124694699/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-28417727/31250000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (818318193/2000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (4159971091/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-117798621/250000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-290986901/625000000) := imul_px (-117798621/250000000) (-290986901/625000000) hp3 hc3 (by norm_num)
  have hi3 : (418963619/2000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (429637483/2000000000) := imul_nn (418963619/2000000000) (429637483/2000000000) hp3 hs3 (by norm_num)
  have hS3 : (-1150187271/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-263062221/2500000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (163745629/2500000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (747724489/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (7208409/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (7286909/16777216) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4r : (19742911143875640357/1024000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (3950453726167830727/204800000000000000) := imul_nn (19742911143875640357/1024000000000000000) (3950453726167830727/204800000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (28203/65536) (28821/65536) hx4r (by norm_num)
  have hd4 := dtrig _ (891/2048) (309/65536) (by norm_num) hx4
  have hc4r : (361939233/400000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (181766507/200000000) := cos_encl2 _ (891/2048) (isub (361939233/400000000) (181766507/200000000) (imul_nn (9068352687/10000000000) (566778343/625000000) pt51.1 hd4.1 (by norm_num)) (imul_px (-9935931/5000000000) (9935931/5000000000) pt51.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (2085915539/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (170295713/400000000) := sin_encl2 _ (891/2048) (iadd (2085915539/5000000000) (170295713/400000000) (imul_nn (4214588527/10000000000) (263414711/625000000) pt51.2 hd4.1 (by norm_num)) (imul_px (-42757449/10000000000) (42757449/10000000000) pt51.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (361939233/400000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (181766507/200000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (2085915539/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (170295713/400000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (971930483/2500000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (493420659/1250000000) := imul_nn (971930483/2500000000) (493420659/1250000000) hp4 hc4 (by norm_num)
  have hi4 : (896223327/5000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (115570553/625000000) := imul_nn (896223327/5000000000) (115570553/625000000) hp4 hs4 (by norm_num)
  have hS4 : (2737534661/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (723779097/2500000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (244742917/1000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (2596853337/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (786493/2097152) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3185781/8388608) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5r : (45841620059833895661/2048000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (9172669494340738507/409600000000000000) := imul_nn (45841620059833895661/2048000000000000000) (9172669494340738507/409600000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3705715/1048576) (3717261/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (7249/2048) (5773/1048576) (by norm_num) hx5
  have hc5r : (-9239878241/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1839413273/2000000000) := cos_encl2 _ (7249/2048) (isub (-9239878241/10000000000) (-1839413273/2000000000) (imul_py (-115231777/125000000) (-4609201223/5000000000) pt54.1 hd5.1 (by norm_num)) (imul_nx (-21336081/10000000000) (21336081/10000000000) pt54.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-3926121683/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-95613911/250000000) := sin_encl2 _ (7249/2048) (iadd (-3926121683/10000000000) (-95613911/250000000) (imul_py (-3875368429/10000000000) (-1937654847/5000000000) pt54.2 hd5.1 (by norm_num)) (imul_nx (-25376627/5000000000) (25376627/5000000000) pt54.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-9239878241/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-1839413273/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-3926121683/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-95613911/250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-877267973/2500000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-1724583701/5000000000) := imul_px (-877267973/2500000000) (-1724583701/5000000000) hp5 hc5 (by norm_num)
  have hi5 : (-372760411/2500000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-143431991/1000000000) := imul_px (-372760411/2500000000) (-143431991/1000000000) hp5 hs5 (by norm_num)
  have hS5 : (-771537231/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-277025507/5000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (478193763/5000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (1162533427/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (5630329/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (2854851/8388608) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6r : (51034684961996087443/2048000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (20423549485953052477/819200000000000000) := imul_nn (51034684961996087443/2048000000000000000) (20423549485953052477/819200000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (1591141/262144) (1594267/262144) hx6r (by norm_num)
  have hd6 := dtrig _ (12443/2048) (1563/262144) (by norm_num) hx6
  have hc6r : (1221628647/1250000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4898884989/5000000000) := cos_encl2 _ (12443/2048) (isub (1221628647/1250000000) (4898884989/5000000000) (imul_nn (305791019/312500000) (4892743273/5000000000) pt57.1 hd6.1 (by norm_num)) (imul_nx (-1535429/1250000000) (1535429/1250000000) pt57.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-1059251607/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2001777173/10000000000) := sin_encl2 _ (12443/2048) (iadd (-1059251607/5000000000) (-2001777173/10000000000) (imul_py (-257519813/1250000000) (-2060121883/10000000000) pt57.2 hd6.1 (by norm_num)) (imul_px (-5834471/1000000000) (5834471/1000000000) pt57.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (1221628647/1250000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (4898884989/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-1059251607/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-2001777173/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (3279767607/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (104200741/312500000) := imul_nn (3279767607/10000000000) (104200741/312500000) hp6 hc6 (by norm_num)
  have hi6 : (-720979097/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-83972991/1250000000) := imul_px (-720979097/10000000000) (-83972991/1250000000) hp6 hs6 (by norm_num)
  have hS6 : (313528797/1250000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (1390186349/5000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (235408429/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (490749499/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (2562761/8388608) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (2602021/8388608) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7r : (55425358775515877057/2048000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (27725814281290058643/1024000000000000000) := imul_nn (55425358775515877057/2048000000000000000) (27725814281290058643/1024000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (2024191/1048576) (2038017/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (3967/2048) (6913/1048576) (by norm_num) hx7
  have hc7r : (-1821199687/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3519209947/10000000000) := cos_encl2 _ (3967/2048) (isub (-1821199687/5000000000) (-3519209947/10000000000) (imul_py (-3580843571/10000000000) (-14323063/40000000) pt60.1 hd7.1 (by norm_num)) (imul_px (-61555803/10000000000) (61555803/10000000000) pt60.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (9313081859/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (936049999/1000000000) := sin_encl2 _ (3967/2048) (iadd (9313081859/10000000000) (936049999/1000000000) (imul_nn (2334172367/2500000000) (9336892381/10000000000) pt60.2 hd7.1 (by norm_num)) (imul_nx (-23607609/10000000000) (23607609/10000000000) pt60.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-1821199687/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-3519209947/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (9313081859/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (936049999/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-1129817923/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-537567973/5000000000) := imul_px (-1129817923/10000000000) (-537567973/5000000000) hp7 hc7 (by norm_num)
  have hi7 : (284519231/1000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (290348739/1000000000) := imul_nn (284519231/1000000000) (290348739/1000000000) hp7 hs7 (by norm_num)
  have hS7 : (1378412453/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (106577297/625000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (3080600739/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (3394236889/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (1181243/4194304) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (1200591/4194304) := rpow_mid 8 (by norm_num) rp19 rp20 h1 h2
  have hx8r : (59228733431640137183/2048000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (118513611785009673911/4096000000000000000) := imul_nn (59228733431640137183/2048000000000000000) (118513611785009673911/4096000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (3971519/1048576) (3985985/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (7771/2048) (7233/1048576) (by norm_num) hx8
  have hc8r : (-159710281/200000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1975380691/2500000000) := cos_encl2 _ (7771/2048) (isub (-159710281/200000000) (-1975380691/2500000000) (imul_py (-79436129/100000000) (-3971711957/5000000000) pt63.1 hd8.1 (by norm_num)) (imul_nx (-838023/200000000) (838023/200000000) pt63.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-6129250327/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-188109903/312500000) := sin_encl2 _ (7771/2048) (iadd (-6129250327/10000000000) (-188109903/312500000) (imul_py (-607445587/1000000000) (-6074311353/10000000000) pt63.2 hd8.1 (by norm_num)) (imul_nx (-54794457/10000000000) (54794457/10000000000) pt63.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-159710281/200000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-1975380691/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-6129250327/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-188109903/312500000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-1142899549/5000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-2225308049/10000000000) := imul_px (-1142899549/5000000000) (-2225308049/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (-175445623/1000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-847639107/5000000000) := imul_px (-175445623/1000000000) (-847639107/5000000000) hp8 hs8 (by norm_num)
  have hS8 : (-181477329/2000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-520071297/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (1326144509/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (67958347/400000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (2198863/8388608) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (4473873/16777216) := rpow_mid 9 (by norm_num) rp22 rp23 h1 h2
  have hx9r : (15645886909060223543/512000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (125226420336173967223/4096000000000000000) := imul_nn (15645886909060223543/512000000000000000) (125226420336173967223/4096000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (177787/32768) (178277/32768) hx9r (by norm_num)
  have hd9 := dtrig _ (11127/2048) (245/32768) (by norm_num) hx9
  have hc9r : (3271435723/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (6655407351/10000000000) := cos_encl2 _ (11127/2048) (isub (3271435723/5000000000) (6655407351/10000000000) (imul_nn (6599047169/10000000000) (1649807907/2500000000) pt66.1 hd9.1 (by norm_num)) (imul_nx (-56175723/10000000000) (56175723/10000000000) pt66.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-7562672127/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-93297247/125000000) := sin_encl2 _ (11127/2048) (iadd (-7562672127/10000000000) (-93297247/125000000) (imul_py (-1878332737/2500000000) (-7513120939/10000000000) pt66.2 hd9.1 (by norm_num)) (imul_px (-49341179/10000000000) (49341179/10000000000) pt66.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (3271435723/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (6655407351/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-7562672127/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-93297247/125000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (1715049497/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (1774754957/10000000000) := imul_nn (1715049497/10000000000) (1774754957/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (-1008344729/5000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-1956442493/10000000000) := imul_px (-1008344729/5000000000) (-1956442493/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (201915713/2500000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (62734183/500000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-690544949/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-128741909/5000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (4124247/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (2099557/8388608) := rpow_mid 10 (by norm_num) rp25 rp26 h1 h2
  have hx10r : (6558453120372275213/204800000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (65615616102530250717/2048000000000000000) := imul_nn (6558453120372275213/204800000000000000) (65615616102530250717/2048000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (19907/32768) (20413/32768) hx10r (by norm_num)
  have hd10 := dtrig _ (315/512) (253/32768) (by norm_num) hx10
  have hc10r : (8121577143/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (4105471721/5000000000) := cos_encl2 _ (315/512) (isub (8121577143/10000000000) (4105471721/5000000000) (imul_nn (4083069293/5000000000) (8166381999/10000000000) pt69.1 hd10.1 (by norm_num)) (imul_px (-44561443/10000000000) (44561443/10000000000) pt69.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (5708275143/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (5834551583/10000000000) := sin_encl2 _ (315/512) (iadd (5708275143/10000000000) (5834551583/10000000000) (imul_nn (1442831837/2500000000) (2885749689/5000000000) pt69.2 hd10.1 (by norm_num)) (imul_px (-12610441/2000000000) (12610441/2000000000) pt69.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (8121577143/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (4105471721/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (5708275143/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (5834551583/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (31195013/156250000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (82203597/400000000) := imul_nn (31195013/156250000) (82203597/400000000) hp10 hc10 (by norm_num)
  have hi10 : (350808153/2500000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (1460310653/10000000000) := imul_nn (350808153/2500000000) (1460310653/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (701035921/2500000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (661954717/2000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (712687663/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (240565367/2000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (3891535/16777216) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (1982565/8388608) := rpow_mid 11 (by norm_num) rp28 rp29 h1 h2
  have hx11r : (34149625527544656311/1024000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (136663245282648396159/4096000000000000000) := imul_nn (34149625527544656311/1024000000000000000) (136663245282648396159/4096000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (1013613/524288) (1022099/524288) hx11r (by norm_num)
  have hd11 := dtrig _ (497/256) (4243/524288) (by norm_num) hx11
  have hc11r : (-3697274401/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-221642953/625000000) := cos_encl2 _ (497/256) (isub (-3697274401/10000000000) (-221642953/625000000) (imul_py (-14147813/39062500) (-3621721521/10000000000) pt72.1 hd11.1 (by norm_num)) (imul_px (-75434273/10000000000) (75434273/10000000000) pt72.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (1858289957/2000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1870075453/2000000000) := sin_encl2 _ (497/256) (iadd (1858289957/2000000000) (1870075453/2000000000) (imul_nn (1165095113/1250000000) (4660533073/5000000000) pt72.2 hd11.1 (by norm_num)) (imul_nx (-29311119/10000000000) (29311119/10000000000) pt72.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-3697274401/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-221642953/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (1858289957/2000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (1870075453/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-873814443/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-205643489/2500000000) := imul_px (-873814443/10000000000) (-205643489/2500000000) hp11 hc11 (by norm_num)
  have hi11 : (2155184867/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (2209869707/10000000000) := imul_nn (2155184867/10000000000) (2209869707/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (1930329241/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (2487199629/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (286787253/1000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (1706348271/5000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (3690571/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (1881461/8388608) := rpow_mid 12 (by norm_num) rp31 rp32 h1 h2
  have hx12r : (70777596105884915429/2048000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (141622284691418378749/4096000000000000000) := imul_nn (70777596105884915429/2048000000000000000) (141622284691418378749/4096000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (1648069/524288) (1656891/524288) hx12r (by norm_num)
  have hd12 := dtrig _ (6455/2048) (4411/524288) (by norm_num) hx12
  have hc12r : (-5000168403/5000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-624891003/625000000) := cos_encl2 _ (6455/2048) (isub (-5000168403/5000000000) (-624891003/625000000) (imul_py (-4999736689/5000000000) (-2499779869/2500000000) pt75.1 hd12.1 (by norm_num)) (imul_nx (-215857/2500000000) (215857/2500000000) pt75.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-186755069/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-18493999/10000000000) := sin_encl2 _ (6455/2048) (iadd (-186755069/10000000000) (-18493999/10000000000) (imul_py (-102626351/10000000000) (-102622717/10000000000) pt75.2 hd12.1 (by norm_num)) (imul_nx (-42064359/5000000000) (42064359/5000000000) pt75.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-5000168403/5000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-624891003/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-186755069/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-18493999/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-2242951833/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-549842027/2500000000) := imul_px (-2242951833/10000000000) (-549842027/2500000000) hp12 hc12 (by norm_num)
  have hi12 : (-10471713/2500000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-203411/500000000) := imul_px (-10471713/2500000000) (-203411/500000000) hp12 hs12 (by norm_num)
  have hS12 : (-610591/19531250) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (287831521/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (1412992839/5000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (1704314161/5000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (3514879/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (896507/4194304) := rpow_mid 13 (by norm_num) rp34 rp35 h1 h2
  have hx13r : (73057452548550241317/2048000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (14618415872985627299/409600000000000000) := imul_nn (73057452548550241317/2048000000000000000) (14618415872985627299/409600000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (4463425/1048576) (4481215/1048576) hx13r (by norm_num)
  have hd13 := dtrig _ (8735/2048) (8895/1048576) (by norm_num) hx13
  have hc13r : (-1100345611/2500000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1062063997/2500000000) := cos_encl2 _ (8735/2048) (isub (-1100345611/2500000000) (-1062063997/2500000000) (imul_py (-2162448511/5000000000) (-432474141/1000000000) pt78.1 hd13.1 (by norm_num)) (imul_nx (-38242711/5000000000) (38242711/5000000000) pt78.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-141454321/156250000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2244844127/2500000000) := sin_encl2 _ (8735/2048) (iadd (-141454321/156250000) (-2244844127/2500000000) (imul_py (-2254097183/2500000000) (-28175201/31250000) pt78.2 hd13.1 (by norm_num)) (imul_nx (-9171953/2500000000) (9171953/2500000000) pt78.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-1100345611/2500000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-1062063997/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-141454321/156250000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-2244844127/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-23519219/250000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-890022859/10000000000) := imul_px (-23519219/250000000) (-890022859/10000000000) hp13 hc13 (by norm_num)
  have hi13 : (-387008023/2000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-940603671/5000000000) := imul_px (-387008023/2000000000) (-940603671/5000000000) hp13 hs13 (by norm_num)
  have hS13 : (-156673919/1250000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-301095669/5000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (890945563/10000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (76371049/500000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (3359679/16777216) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (428709/2097152) := rpow_mid 14 (by norm_num) rp37 rp38 h1 h2
  have hx14r : (939603373992558457/25600000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (18800974298351668867/512000000000000000) := imul_nn (939603373992558457/25600000000000000) (18800974298351668867/512000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (346493/65536) (347651/65536) hx14r (by norm_num)
  have hd14 := dtrig _ (5423/1024) (579/65536) (by norm_num) hx14
  have hc14r : (2717808039/5000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (2791645307/5000000000) := cos_encl2 _ (5423/1024) (isub (2717808039/5000000000) (2791645307/5000000000) (imul_nn (2754672917/5000000000) (2754780429/5000000000) pt81.1 hd14.1 (by norm_num)) (imul_nx (-18432439/2500000000) (18432439/2500000000) pt81.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-8394018447/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1037042573/1250000000) := sin_encl2 _ (5423/1024) (iadd (-8394018447/10000000000) (-1037042573/1250000000) (imul_py (-2086335591/2500000000) (-8345016667/10000000000) pt81.2 hd14.1 (by norm_num)) (imul_px (-48676083/10000000000) (48676083/10000000000) pt81.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (2717808039/5000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (2791645307/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-8394018447/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-1037042573/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (1088495563/10000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (114136073/1000000000) := imul_nn (1088495563/10000000000) (114136073/1000000000) hp14 hc14 (by norm_num)
  have hi14 : (-428985507/2500000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-1661362721/10000000000) := imul_px (-428985507/2500000000) (-1661362721/10000000000) hp14 hs14 (by norm_num)
  have hS14 : (-164895789/10000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (33698087/625000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-164999293/2000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (-133941741/10000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (1610679/8388608) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (1645121/8388608) := rpow_mid 15 (by norm_num) rp40 rp41 h1 h2
  have hx15r : (77133393877967501893/2048000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (602890254341676587/16000000000000000) := imul_nn (77133393877967501893/2048000000000000000) (602890254341676587/16000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 5 (6550307/1048576) (6569181/1048576) hx15r (by norm_num)
  have hd15 := dtrig _ (3203/512) (9437/1048576) (by norm_num) hx15
  have hc15r : (1998680577/2000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (124984071/125000000) := cos_encl2 _ (3203/512) (isub (1998680577/2000000000) (124984071/125000000) (imul_nn (1999172373/2000000000) (99962667/100000000) pt84.1 hd15.1 (by norm_num)) (imul_nx (-122949/500000000) (122949/500000000) pt84.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (-363189963/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-91624801/5000000000) := sin_encl2 _ (3203/512) (iadd (-363189963/10000000000) (-91624801/5000000000) (imul_py (-68306329/2500000000) (-273214249/10000000000) pt84.2 hd15.1 (by norm_num)) (imul_px (-89964647/10000000000) (89964647/10000000000) pt84.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (1998680577/2000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (124984071/125000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (-363189963/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (-91624801/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (959406147/5000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (392177429/2000000000) := imul_nn (959406147/5000000000) (392177429/2000000000) hp15 hc15 (by norm_num)
  have hi15 : (-7122653/1000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (-35185371/10000000000) := imul_px (-7122653/1000000000) (-35185371/10000000000) hp15 hs15 (by norm_num)
  have hS15 : (350783301/2000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (2500056537/10000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-179244599/2000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-21140889/1250000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (1548563/8388608) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (1582475/8388608) := rpow_mid 16 (by norm_num) rp43 rp44 h1 h2
  have hx16r : (39485822287764468343/1024000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (39504537261665711817/1024000000000000000) := imul_nn (39485822287764468343/1024000000000000000) (39504537261665711817/1024000000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (903093/1048576) (922699/1048576) hx16r (by norm_num)
  have hd16 := dtrig _ (1783/2048) (9803/1048576) (by norm_num) hx16
  have hc16r : (1592965581/2500000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (6515129119/10000000000) := cos_encl2 _ (1783/2048) (isub (1592965581/2500000000) (6515129119/10000000000) (imul_nn (257734197/400000000) (3221818259/5000000000) pt87.1 hd16.1 (by norm_num)) (imul_px (-71492601/10000000000) (71492601/10000000000) pt87.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (948327161/1250000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (7707432909/10000000000) := sin_encl2 _ (1783/2048) (iadd (948327161/1250000000) (7707432909/10000000000) (imul_nn (1911714501/2500000000) (7647192193/10000000000) pt87.2 hd16.1 (by norm_num)) (imul_px (-15060179/2500000000) (15060179/2500000000) pt87.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (1592965581/2500000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (6515129119/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (948327161/1250000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (7707432909/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (588132753/5000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (1229051227/10000000000) := imul_nn (588132753/5000000000) (1229051227/10000000000) hp16 hc16 (by norm_num)
  have hi16 : (175064129/1250000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (290794847/2000000000) := imul_nn (175064129/1250000000) (290794847/2000000000) hp16 hs16 (by norm_num)
  have hS16 : (2930182011/10000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (932276941/2500000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (504290037/10000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (1284847123/10000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have e1 := imul_py (-11886531/80000000) (-286150587/2500000000) hM hS16 (by norm_num)
  have e2 := imul_nn (7013522033/10000000000) (2234719607/1250000000) hT hI16 (by norm_num)
  have e3 := icmul (588132753/312500000) (1229051227/625000000) (((16:ℕ)):ℝ) (by positivity) hr16 (by norm_num)
  have hPR : (12173976877/5000000000) ≤ PRe 16 σ t ∧ PRe 16 σ t ≤ (1819898707/500000000) := iadd (12173976877/5000000000) (1819898707/500000000) (iadd (2763852829/5000000000) (4183288627/2500000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (40752135849/10000000000) (2075517957/400000000) hT hS16 (by norm_num)
  have f2 := imul_py (-127982819/2500000000) (-39397659/2000000000) hM hI16 (by norm_num)
  have f3 := icmul (175064129/78125000) (290794847/125000000) (((16:ℕ)):ℝ) (by positivity) hi16 (by norm_num)
  have hPI : (138168253/78125000) ≤ PIm 16 σ t ∧ PIm 16 σ t ≤ (29991671689/10000000000) := isub (138168253/78125000) (29991671689/10000000000) (isub (2559320259/625000000) (52399880201/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (77/128) ≤ σ ∧ σ ≤ (39/64) := ⟨h1, h2⟩
  have h2s : (13/64) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (7/32) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-489700099/10000000000) (-459478713/10000000000) hM hr16 (by norm_num)
  have u2 := imul_nn (4869483971/2500000000) (10115521677/5000000000) hT hi16 (by norm_num)
  have hY := iadd (3797647157/2000000000) (19771564641/10000000000) u1 u2 (by norm_num)
  have v1 := imul_nn (16359165237/10000000000) (342027913/200000000) hT hr16 (by norm_num)
  have v2 := imul_py (-28965893/500000000) (-547075403/10000000000) hM hi16 (by norm_num)
  have hYI := isub (26416001/15625000) (1768071351/1000000000) v1 v2 (by norm_num)
  have hm := imul_py (-606994629/2500000000) (-469970703/2000000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-193850727141/1000000000) (-387319035053/2000000000) hm hsq (by norm_num)
  have hwi := imul_nn (1765627861/625000000) (30437545777/10000000000) hT h2s (by norm_num)
  have g1 := imul_py (-3722694907/156250000) (-1822360083/80000000) hw hr16 (by norm_num)
  have g2 := imul_nn (1978227863/5000000000) (2212770367/5000000000) hwi hi16 (by norm_num)
  have hZ := iadd (-117148009161/5000000000) (-223369469641/10000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (1661477719/5000000000) (3740930299/10000000000) hwi hr16 (by norm_num)
  have g4 := imul_py (-2818539627/100000000) (-135611339033/5000000000) hw hi16 (by norm_num)
  have hZI := isub (8579551047/312500000) (285594892999/10000000000) g3 g4 (by norm_num)
  have hPR2 : (1324187967/1000000000) ≤ PRe2 16 σ t ∧ PRe2 16 σ t ≤ (12870236797/5000000000) := PRe2_encl 16 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (10275104803/10000000000) ≤ PIm2 16 σ t ∧ PIm2 16 σ t ≤ (23026024771/10000000000) := PIm2_encl 16 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (1324187967/1000000000)^2 ≤ PRe2 16 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (10275104803/10000000000)^2 ≤ PIm2 16 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 16 σ t (77/128) (39/64) (56993/4096) (1582475/8388608) (1324187967/1000000000) (10275104803/10000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp16.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile4 (σ t : ℝ) (h1 : (77/128) ≤ σ) (h2 : σ ≤ (39/64)) (h3 : (56993/4096) ≤ t) (h4 : t ≤ (14255/1024)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (56993/4096) ≤ t ∧ t ≤ (14255/1024) := ⟨h3, h4⟩
  have hM : (-51/128) ≤ σ - 1 ∧ σ - 1 ≤ (-25/64) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (10997137/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (1382107/2097152) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2r : (19752268630799942451/2048000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (988081305889468867/102400000000000000) := imul_nn (19752268630799942451/2048000000000000000) (988081305889468867/102400000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (3524763/1048576) (3529573/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (6889/2048) (2405/1048576) (by norm_num) hx2
  have hc2r : (-4879627391/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4874560563/5000000000) := cos_encl2 _ (6889/2048) (isub (-4879627391/5000000000) (-4874560563/5000000000) (imul_py (-9754200783/10000000000) (-78033401/80000000) pt93.1 hd2.1 (by norm_num)) (imul_nx (-5053999/10000000000) (5053999/10000000000) pt93.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-2225907243/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1090578617/5000000000) := sin_encl2 _ (6889/2048) (iadd (-2225907243/10000000000) (-1090578617/5000000000) (imul_py (-2203535137/10000000000) (-110176467/500000000) pt93.2 hd2.1 (by norm_num)) (imul_nx (-11186053/5000000000) (11186053/5000000000) pt93.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-4879627391/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-4874560563/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-2225907243/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-1090578617/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-321586951/500000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-798794781/1250000000) := imul_px (-321586951/500000000) (-798794781/1250000000) hp2 hc2 (by norm_num)
  have hi2 : (-1466961853/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-1429705913/10000000000) := imul_px (-1466961853/10000000000) (-1429705913/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (178413049/500000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (451205219/1250000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-1466961853/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-1429705913/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (8589621/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (8663667/16777216) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3r : (31306605084004237877/2048000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (3132143634995316149/204800000000000000) := imul_nn (31306605084004237877/2048000000000000000) (3132143634995316149/204800000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (356511/131072) (357473/131072) hx3r (by norm_num)
  have hd3 := dtrig _ (2789/1024) (481/131072) (by norm_num) hx3
  have hc3r : (-2288521177/2500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4562116233/5000000000) := cos_encl2 _ (2789/1024) (isub (-2288521177/2500000000) (-4562116233/5000000000) (imul_py (-9139189357/10000000000) (-9139127817/10000000000) pt94.1 hd3.1 (by norm_num)) (imul_px (-14895351/10000000000) (14895351/10000000000) pt94.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (2012700911/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (4092506031/10000000000) := sin_encl2 _ (2789/1024) (iadd (2012700911/5000000000) (4092506031/10000000000) (imul_nn (202947013/500000000) (4058967593/10000000000) pt94.2 hd3.1 (by norm_num)) (imul_nx (-16769219/5000000000) (16769219/5000000000) pt94.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-2288521177/2500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-4562116233/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (2012700911/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (4092506031/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-4727121687/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-1167859119/2500000000) := imul_px (-4727121687/10000000000) (-1167859119/2500000000) hp3 hc3 (by norm_num)
  have hi3 : (2060930491/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (2113348809/10000000000) := imul_nn (2060930491/10000000000) (2113348809/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (-1158860707/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-265448681/2500000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (296984319/5000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (42727681/625000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (7208409/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (7286909/16777216) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4r : (39504537261626386647/2048000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (197616261177767189/10240000000000000) := imul_nn (39504537261626386647/2048000000000000000) (197616261177767189/10240000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (230561/524288) (235359/524288) hx4r (by norm_num)
  have hd4 := dtrig _ (455/1024) (2399/524288) (by norm_num) hx4
  have hc4r : (9009199493/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (904863233/1000000000) := cos_encl2 _ (455/1024) (isub (9009199493/10000000000) (904863233/1000000000) (imul_nn (180577373/200000000) (9028963173/10000000000) pt95.1 hd4.1 (by norm_num)) (imul_px (-19669157/10000000000) (19669157/10000000000) pt95.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (2128612431/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (67810907/156250000) := sin_encl2 _ (455/1024) (iadd (2128612431/5000000000) (67810907/156250000) (imul_nn (2149269477/5000000000) (1074645989/2500000000) pt95.2 hd4.1 (by norm_num)) (imul_px (-10328523/2500000000) (10328523/2500000000) pt95.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (9009199493/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (904863233/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (2128612431/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (67810907/156250000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (154833781/400000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (3930125259/10000000000) := imul_nn (154833781/400000000) (3930125259/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (1829136491/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (1884963641/10000000000) := imul_nn (1829136491/10000000000) (1884963641/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (1355991909/5000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (573666107/2000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (2423105129/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (2568606537/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (786493/2097152) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3185781/8388608) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5r : (91726694943303486831/4096000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (458850748835215649/20480000000000000) := imul_nn (91726694943303486831/4096000000000000000) (458850748835215649/20480000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3716509/1048576) (3727971/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (3635/1024) (5731/1048576) (by norm_num) hx5
  have hc5r : (-9200016931/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9156487111/10000000000) := cos_encl2 _ (3635/1024) (isub (-9200016931/10000000000) (-9156487111/10000000000) (imul_py (-1835664113/2000000000) (-9178183477/10000000000) pt96.1 hd5.1 (by norm_num)) (imul_nx (-10848183/5000000000) (10848183/5000000000) pt96.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-502481661/1250000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-979866409/2500000000) := sin_encl2 _ (3635/1024) (iadd (-502481661/1250000000) (-979866409/2500000000) (imul_py (-992422277/2500000000) (-496203727/1250000000) pt96.2 hd5.1 (by norm_num)) (imul_nx (-2508209/500000000) (2508209/500000000) pt96.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-9200016931/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-9156487111/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-502481661/1250000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-979866409/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-139757343/400000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-3433949001/10000000000) := imul_px (-139757343/400000000) (-3433949001/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (-305327707/2000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-1469913619/10000000000) := imul_px (-305327707/2000000000) (-1469913619/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (-781949757/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-282809233/5000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (448233297/5000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (549346459/5000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (5630329/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (2854851/8388608) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6r : (102117747429661307153/4096000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (1021661249354344439/40960000000000000) := imul_nn (102117747429661307153/4096000000000000000) (1021661249354344439/40960000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (6376867/1048576) (6389341/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (12467/2048) (6237/1048576) (by norm_num) hx6
  have hc6r : (9797212001/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9590359/9765625) := cos_encl2 _ (12467/2048) (isub (9797212001/10000000000) (9590359/9765625) (imul_nn (9808783049/10000000000) (1226119571/1250000000) pt97.1 hd6.1 (by norm_num)) (imul_nx (-1446381/1250000000) (1446381/1250000000) pt97.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-2003690329/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1886967257/10000000000) := sin_encl2 _ (12467/2048) (iadd (-2003690329/10000000000) (-1886967257/10000000000) (imul_py (-972673/5000000) (-972655793/5000000000) pt97.2 hd6.1 (by norm_num)) (imul_px (-58344329/10000000000) (58344329/10000000000) pt97.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (9797212001/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (9590359/9765625) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-2003690329/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-1886967257/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (3287883213/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (3342168699/10000000000) := imul_nn (3287883213/10000000000) (3342168699/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (-68190543/1000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-158313609/2500000000) := imul_px (-68190543/1000000000) (-158313609/2500000000) hp6 hs6 (by norm_num)
  have hS6 : (156620841/625000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (2776550233/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (53640291/2500000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (232719241/5000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (2562761/8388608) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (2602021/8388608) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7r : (110903257125056222347/4096000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (1386947458739809401/51200000000000000) := imul_nn (110903257125056222347/4096000000000000000) (1386947458739809401/51200000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (2037641/1048576) (2051191/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (3993/2048) (6775/1048576) (by norm_num) hx7
  have hc7r : (-3759115019/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-909745239/2500000000) := cos_encl2 _ (3993/2048) (isub (-3759115019/10000000000) (-909745239/2500000000) (imul_py (-1849543297/5000000000) (-3699009381/10000000000) pt98.1 hd7.1 (by norm_num)) (imul_px (-2401137/400000000) (2401137/400000000) pt98.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (72395211/78125000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (2328645399/2500000000) := sin_encl2 _ (3993/2048) (iadd (72395211/78125000) (2328645399/2500000000) (imul_nn (4645243669/5000000000) (4645340633/5000000000) pt98.2 hd7.1 (by norm_num)) (imul_nx (-2390033/1000000000) (2390033/1000000000) pt98.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-3759115019/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-909745239/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (72395211/78125000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (2328645399/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-583010687/5000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-555863289/5000000000) := imul_px (-583010687/5000000000) (-555863289/5000000000) hp7 hc7 (by norm_num)
  have hi7 : (22117093/78125000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (288924419/1000000000) := imul_nn (22117093/78125000) (288924419/1000000000) hp7 hs7 (by norm_num)
  have hS7 : (669956041/5000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (332964731/2000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (761387267/2500000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (209667667/625000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (1181243/4194304) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (1200591/4194304) := rpow_mid 8 (by norm_num) rp19 rp20 h1 h2
  have hx8r : (118513611784905604693/4096000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (5928487835331752677/204800000000000000) := imul_nn (118513611784905604693/4096000000000000000) (5928487835331752677/204800000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (996473/262144) (1000071/262144) hx8r (by norm_num)
  have hd8 := dtrig _ (7799/2048) (1799/262144) (by norm_num) hx8
  have hc8r : (-1580450417/2000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1563442121/2000000000) := cos_encl2 _ (7799/2048) (isub (-1580450417/2000000000) (-1563442121/2000000000) (imul_py (-7859823887/10000000000) (-7859638803/10000000000) pt99.1 hd8.1 (by norm_num)) (imul_nx (-21214099/5000000000) (21214099/5000000000) pt99.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-1559107001/2500000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-191512629/312500000) := sin_encl2 _ (7799/2048) (iadd (-1559107001/2500000000) (-191512629/312500000) (imul_py (-6182488859/10000000000) (-6182343273/10000000000) pt99.2 hd8.1 (by norm_num)) (imul_nx (-10787829/2000000000) (10787829/2000000000) pt99.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-1580450417/2000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-1563442121/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-1559107001/2500000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-191512629/312500000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-2261965927/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-2201563193/10000000000) := imul_px (-2261965927/10000000000) (-2201563193/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (-1785135111/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-431486039/2500000000) := imul_px (-1785135111/10000000000) (-431486039/2500000000) hp8 hs8 (by norm_num)
  have hS8 : (-184410769/2000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-268369769/5000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (1260413957/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (407184629/2500000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (2198863/8388608) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (4473873/16777216) := rpow_mid 9 (by norm_num) rp22 rp23 h1 h2
  have hx9r : (31306605084017460253/1024000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (6264287269988103461/204800000000000000) := imul_nn (31306605084017460253/1024000000000000000) (6264287269988103461/204800000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (356511/65536) (357473/65536) hx9r (by norm_num)
  have hd9 := dtrig _ (2789/512) (481/65536) (by norm_num) hx9
  have hc9r : (1662580813/2500000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (6759408991/10000000000) := cos_encl2 _ (2789/512) (isub (1662580813/2500000000) (6759408991/10000000000) (imul_nn (268191033/400000000) (3352478209/5000000000) pt100.1 hd9.1 (by norm_num)) (imul_nx (-54452573/10000000000) (54452573/10000000000) pt100.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-7468345561/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7369723977/10000000000) := sin_encl2 _ (2789/512) (iadd (-7468345561/10000000000) (-7369723977/10000000000) (imul_py (-7419134683/10000000000) (-1483786971/2000000000) pt100.2 hd9.1 (by norm_num)) (imul_px (-24605439/5000000000) (24605439/5000000000) pt100.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (1662580813/2500000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (6759408991/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-7468345561/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-7369723977/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (1743215291/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (180248841/1000000000) := imul_nn (1743215291/10000000000) (180248841/1000000000) hp9 hc9 (by norm_num)
  have hi9 : (-497883999/2500000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-1931788131/10000000000) := imul_px (-497883999/2500000000) (-1931788131/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (410580723/5000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (158218609/1250000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-731122039/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-60609923/2000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (4124247/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (2099557/8388608) := rpow_mid 10 (by norm_num) rp25 rp26 h1 h2
  have hx10r : (13123123220495631823/409600000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (3282335050064284119/102400000000000000) := imul_nn (13123123220495631823/409600000000000000) (3282335050064284119/102400000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (163213/262144) (167283/262144) hx10r (by norm_num)
  have hd10 := dtrig _ (1291/2048) (2035/262144) (by norm_num) hx10
  have hc10r : (8032086797/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (4061923147/5000000000) := cos_encl2 _ (1291/2048) (isub (8032086797/10000000000) (4061923147/5000000000) (imul_nn (8077844843/10000000000) (1009761031/1250000000) pt101.1 hd10.1 (by norm_num)) (imul_px (-22879023/5000000000) (22879023/5000000000) pt101.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (5831558641/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (2978577589/5000000000) := sin_encl2 _ (1291/2048) (iadd (5831558641/10000000000) (2978577589/5000000000) (imul_nn (1178853621/2000000000) (2947222857/5000000000) pt101.2 hd10.1 (by norm_num)) (imul_px (-7838683/1250000000) (7838683/1250000000) pt101.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (8032086797/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (4061923147/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (5831558641/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (2978577589/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (493620483/2500000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (2033290667/10000000000) := imul_nn (493620483/2500000000) (2033290667/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (1433538689/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (745498351/5000000000) := imul_nn (1433538689/10000000000) (745498351/5000000000) hp10 hs10 (by norm_num)
  have hS10 : (1397821689/5000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (3299039539/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (14048333/200000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (1187947087/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (3891535/16777216) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (1982565/8388608) := rpow_mid 11 (by norm_num) rp28 rp29 h1 h2
  have hx11r : (68331622641272077981/2048000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (6836399422750698813/204800000000000000) := imul_nn (68331622641272077981/2048000000000000000) (6836399422750698813/204800000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (255475/131072) (257549/131072) hx11r (by norm_num)
  have hd11 := dtrig _ (501/256) (1037/131072) (by norm_num) hx11
  have hc11r : (-3840322347/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3693627253/10000000000) := cos_encl2 _ (501/256) (isub (-3840322347/10000000000) (-3693627253/10000000000) (imul_py (-3013627/8000000) (-75338317/200000000) pt102.1 hd11.1 (by norm_num)) (imul_px (-73288597/10000000000) (73288597/10000000000) pt102.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (92332459/100000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1161642871/1250000000) := sin_encl2 _ (501/256) (iadd (92332459/100000000) (1161642871/1250000000) (imul_nn (4631524737/5000000000) (4631669697/5000000000) pt102.2 hd11.1 (by norm_num)) (imul_nx (-14901787/5000000000) (14901787/5000000000) pt102.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-3840322347/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-3693627253/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (92332459/100000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (1161642871/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-453811209/5000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-171349999/2000000000) := imul_px (-453811209/5000000000) (-171349999/2000000000) hp11 hc11 (by norm_num)
  have hi11 : (535421067/2500000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (68635717/312500000) := imul_nn (535421067/2500000000) (68635717/312500000) hp11 hs11 (by norm_num)
  have hS11 : (11800131/62500000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (305286193/1250000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (1422050459/5000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (3384290031/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (3690571/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (1881461/8388608) := rpow_mid 12 (by norm_num) rp31 rp32 h1 h2
  have hx12r : (141622284691314081559/4096000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (7084468858548133943/204800000000000000) := imul_nn (141622284691314081559/4096000000000000000) (7084468858548133943/204800000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (3313211/1048576) (3330501/1048576) hx12r (by norm_num)
  have hd12 := dtrig _ (811/256) (8645/1048576) (by norm_num) hx12
  have hc12r : (-9998696039/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4997003819/5000000000) := cos_encl2 _ (811/256) (isub (-9998696039/10000000000) (-4997003819/5000000000) (imul_py (-999652171/1000000000) (-9996181967/10000000000) pt103.1 hd12.1 (by norm_num)) (imul_nx (-2174329/10000000000) (2174329/10000000000) pt103.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-346146851/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3626099/200000000) := sin_encl2 _ (811/256) (iadd (-346146851/10000000000) (-3626099/200000000) (imul_py (-263730383/10000000000) (-131860709/5000000000) pt103.2 hd12.1 (by norm_num)) (imul_nx (-20604117/2500000000) (20604117/2500000000) pt103.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-9998696039/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-4997003819/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-346146851/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-3626099/200000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-2242583829/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-2198433563/10000000000) := imul_px (-2242583829/10000000000) (-2198433563/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (-77636457/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-39882587/10000000000) := imul_px (-77636457/10000000000) (-39882587/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (-354562869/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (243855981/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (2766464461/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (836101861/2500000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (3514879/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (896507/4194304) := rpow_mid 13 (by norm_num) rp34 rp35 h1 h2
  have hx13r : (146184158729751918807/4096000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (731267061812538793/20480000000000000) := imul_nn (146184158729751918807/4096000000000000000) (731267061812538793/20480000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (2240577/524288) (2249663/524288) hx13r (by norm_num)
  have hd13 := dtrig _ (4385/1024) (4543/524288) (by norm_num) hx13
  have hc13r : (-4248941079/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4091270949/10000000000) := cos_encl2 _ (4385/1024) (isub (-4248941079/10000000000) (-4091270949/10000000000) (imul_py (-4170184293/10000000000) (-834005547/2000000000) pt104.1 hd13.1 (by norm_num)) (imul_nx (-39378393/5000000000) (39378393/5000000000) pt104.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-4562557653/5000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1810500817/2000000000) := sin_encl2 _ (4385/1024) (iadd (-4562557653/5000000000) (-1810500817/2000000000) (imul_py (-1817796061/2000000000) (-4544319543/5000000000) pt104.2 hd13.1 (by norm_num)) (imul_nx (-36135001/10000000000) (36135001/10000000000) pt104.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-4248941079/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-4091270949/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-4562557653/5000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-1810500817/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-3547599/39062500) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-214283501/2500000000) := imul_px (-3547599/39062500) (-214283501/2500000000) hp13 hc13 (by norm_num)
  have hi13 : (-1950437963/10000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-1896527797/10000000000) := imul_px (-1950437963/10000000000) (-1896527797/10000000000) hp13 hs13 (by norm_num)
  have hS13 : (-1262748213/10000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-613278023/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (408013249/5000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (1447879647/10000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (3359679/16777216) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (428709/2097152) := rpow_mid 14 (by norm_num) rp37 rp38 h1 h2
  have hx14r : (1880097429833861747/51200000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (940494055841956169/25600000000000000) := imul_nn (1880097429833861747/51200000000000000) (940494055841956169/25600000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (5562405/1048576) (5580763/1048576) hx14r (by norm_num)
  have hd14 := dtrig _ (5441/1024) (9179/1048576) (by norm_num) hx14
  have hc14r : (223319467/400000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (5727591833/10000000000) := cos_encl2 _ (5441/1024) (isub (223319467/400000000) (5727591833/10000000000) (imul_nn (353448807/625000000) (1413849399/2500000000) pt105.1 hd14.1 (by norm_num)) (imul_nx (-72194237/10000000000) (72194237/10000000000) pt105.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-4148358203/5000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2049347061/2500000000) := sin_encl2 _ (5441/1024) (iadd (-4148358203/5000000000) (-2049347061/2500000000) (imul_py (-8247210319/10000000000) (-8246894331/10000000000) pt105.2 hd14.1 (by norm_num)) (imul_px (-49506087/10000000000) (49506087/10000000000) pt105.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (223319467/400000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (5727591833/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-4148358203/5000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-2049347061/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (111800689/1000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (1170859417/10000000000) := imul_nn (111800689/1000000000) (1170859417/10000000000) hp14 hc14 (by norm_num)
  have hi14 : (-848025559/5000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-164154727/1000000000) := imul_px (-848025559/5000000000) (-164154727/1000000000) hp14 hs14 (by norm_num)
  have hS14 : (-144741323/10000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (278790697/5000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-44001231/500000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (-193667623/10000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (1610679/8388608) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (1645121/8388608) := rpow_mid 15 (by norm_num) rp40 rp41 h1 h2
  have hx15r : (154339905111364738103/4096000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (30158793450566209/800000000000000) := imul_nn (154339905111364738103/4096000000000000000) (30158793450566209/800000000000000) hT hL15 (by norm_num)
  have hx15 := ared 5 (6568597/1048576) (6587755/1048576) hx15r (by norm_num)
  have hd15 := dtrig _ (803/128) (9579/1048576) (by norm_num) hx15
  have hc15r : (2499554297/2500000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (10000415379/10000000000) := cos_encl2 _ (803/128) (isub (2499554297/2500000000) (10000415379/10000000000) (imul_nn (9999107661/10000000000) (4999762453/5000000000) pt106.1 hd15.1 (by norm_num)) (imul_nx (-890473/10000000000) (890473/10000000000) pt106.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (-47206163/2500000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6124337/10000000000) := sin_encl2 _ (803/128) (iadd (-47206163/2500000000) (-6124337/10000000000) (imul_py (-97476529/10000000000) (-4873623/500000000) pt106.2 hd15.1 (by norm_num)) (imul_px (-91348123/10000000000) (91348123/10000000000) pt106.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (2499554297/2500000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (10000415379/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (-47206163/2500000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (-6124337/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (959868339/5000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (980609259/5000000000) := imul_nn (959868339/5000000000) (980609259/5000000000) hp15 hc15 (by norm_num)
  have hi15 : (-37031103/10000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (-1175921/10000000000) := imul_px (-37031103/10000000000) (-1175921/10000000000) hp15 hs15 (by norm_num)
  have hS15 : (354999071/2000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (314849989/1250000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-917055723/10000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-24355443/1250000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (1548563/8388608) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (1582475/8388608) := rpow_mid 16 (by norm_num) rp43 rp44 h1 h2
  have hx16r : (79009074523279161053/2048000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (1976162611777041819/51200000000000000) := imul_nn (79009074523279161053/2048000000000000000) (1976162611777041819/51200000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (922245/1048576) (941435/1048576) hx16r (by norm_num)
  have hd16 := dtrig _ (455/512) (9595/1048576) (by norm_num) hx16
  have hc16r : (6233141819/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (6375464631/10000000000) := cos_encl2 _ (455/512) (isub (6233141819/10000000000) (6375464631/10000000000) (imul_nn (3152085627/5000000000) (1576108799/2500000000) pt107.1 hd16.1 (by norm_num)) (imul_px (-14205887/2000000000) (14205887/2000000000) pt107.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (616347/800000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (7820040013/10000000000) := sin_encl2 _ (455/512) (iadd (616347/800000) (7820040013/10000000000) (imul_nn (7762026267/10000000000) (3881175623/5000000000) pt107.2 hd16.1 (by norm_num)) (imul_px (-57688767/10000000000) (57688767/10000000000) pt107.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (6233141819/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (6375464631/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (616347/800000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (7820040013/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (1150657271/10000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (1202704119/10000000000) := imul_nn (1150657271/10000000000) (1202704119/10000000000) hp16 hc16 (by norm_num)
  have hi16 : (1422244547/10000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (1475217083/10000000000) := imul_nn (1422244547/10000000000) (1475217083/10000000000) hp16 hs16 (by norm_num)
  have hS16 : (1462826313/5000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (3721504031/10000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (63148603/1250000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (1280373539/10000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (746199/4194304) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (3051605/16777216) := rpow_mid 17 (by norm_num) rp112 rp113 h1 h2
  have hx17r : (40368332029435586267/1024000000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (8077491243906823461/204800000000000000) := imul_nn (40368332029435586267/1024000000000000000) (8077491243906823461/204800000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (451693/262144) (456595/262144) hx17r (by norm_num)
  have hd17 := dtrig _ (887/512) (2451/262144) (by norm_num) hx17
  have hc17r : (-850753739/5000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-758438901/5000000000) := cos_encl2 _ (887/512) (isub (-850753739/5000000000) (-758438901/5000000000) (imul_py (-160922781/1000000000) (-160915747/1000000000) pt108.1 hd17.1 (by norm_num)) (imul_px (-23069917/2500000000) (23069917/2500000000) pt108.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (9854192601/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (4942357997/5000000000) := sin_encl2 _ (887/512) (iadd (9854192601/10000000000) (4942357997/5000000000) (imul_nn (9869238597/10000000000) (4934834999/5000000000) pt108.2 hd17.1 (by norm_num)) (imul_nx (-3761499/2500000000) (3761499/2500000000) pt108.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (-850753739/5000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-758438901/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (9854192601/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (4942357997/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (-30948691/1000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-33733031/1250000000) := imul_px (-30948691/1000000000) (-33733031/1250000000) hp17 hc17 (by norm_num)
  have hi17 : (1753136793/10000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (449482333/2500000000) := imul_nn (1753136793/10000000000) (449482333/2500000000) hp17 hs17 (by norm_num)
  have hS17 : (654041429/2500000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (3451639783/10000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (2258325617/10000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (3078302871/10000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have e1 := imul_py (-1375262727/10000000000) (-255484933/2500000000) hM hS17 (by norm_num)
  have e2 := imul_nn (31423035129/10000000000) (10713185407/2500000000) hT hI17 (by norm_num)
  have e3 := icmul (-526127747/1000000000) (-573461527/1250000000) (((17:ℕ)):ℝ) (by positivity) hr17 (by norm_num)
  have hPR : (6196623733/2500000000) ≤ PRe 17 σ t ∧ PRe 17 σ t ≤ (465538871/125000000) := iadd (6196623733/2500000000) (465538871/125000000) (iadd (15023886201/5000000000) (5228850237/1250000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (7280426399/2000000000) (24024963431/5000000000) hT hS17 (by norm_num)
  have f2 := imul_py (-1226511301/10000000000) (-220539611/2500000000) hM hI17 (by norm_num)
  have f3 := icmul (29803325481/10000000000) (7641199661/2500000000) (((17:ℕ)):ℝ) (by positivity) hi17 (by norm_num)
  have hPI : (1343898359/2000000000) ≤ PIm 17 σ t ∧ PIm 17 σ t ≤ (9736556341/5000000000) := isub (1343898359/2000000000) (9736556341/5000000000) (isub (37284290439/10000000000) (49276438163/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (77/128) ≤ σ ∧ σ ≤ (39/64) := ⟨h1, h2⟩
  have h2s : (13/64) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (7/32) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (105415721/10000000000) (123311191/10000000000) hM hr17 (by norm_num)
  have u2 := imul_nn (609842073/250000000) (25028791629/10000000000) hT hi17 (by norm_num)
  have hY := iadd (24499098641/10000000000) (1257605141/500000000) u1 u2 (by norm_num)
  have v1 := imul_px (-2154167921/5000000000) (-1877486949/5000000000) hT hr17 (by norm_num)
  have v2 := imul_py (-716362469/10000000000) (-684819059/10000000000) hM hi17 (by norm_num)
  have hYI := isub (-3623516783/10000000000) (-3038611429/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-606994629/2500000000) (-469970703/2000000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-485085527897/2500000000) (-242303643301/1250000000) hm hsq (by norm_num)
  have hwi := imul_nn (28263435363/10000000000) (30451965333/10000000000) hT h2s (by norm_num)
  have g1 := imul_nx (52311272389/10000000000) (30025524223/5000000000) hw hr17 (by norm_num)
  have g2 := imul_nn (4954966843/10000000000) (5475048169/10000000000) hwi hi17 (by norm_num)
  have hZ := iadd (223696247/39062500) (13105219323/2000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-471224233/5000000000) (-762729073/10000000000) hwi hr17 (by norm_num)
  have g4 := imul_py (-174429899827/5000000000) (-339833145719/10000000000) hw hi17 (by norm_num)
  have hZI := isub (338890697253/10000000000) (348097070581/10000000000) g3 g4 (by norm_num)
  have hPR2 : (624558019/500000000) ≤ PRe2 17 σ t ∧ PRe2 17 σ t ≤ (6328691679/2500000000) := PRe2_encl 17 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (9900026417/10000000000) ≤ PIm2 17 σ t ∧ PIm2 17 σ t ≤ (1436951829/625000000) := PIm2_encl 17 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (624558019/500000000)^2 ≤ PRe2 17 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (9900026417/10000000000)^2 ≤ PIm2 17 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 17 σ t (77/128) (39/64) (14255/1024) (3051605/16777216) (624558019/500000000) (9900026417/10000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp17.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile5 (σ t : ℝ) (h1 : (39/64) ≤ σ) (h2 : σ ≤ (79/128)) (h3 : (3557/256) ≤ t) (h4 : t ≤ (28483/2048)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (3557/256) ≤ t ∧ t ≤ (28483/2048) := ⟨h3, h4⟩
  have hM : (-25/64) ≤ σ - 1 ∧ σ - 1 ≤ (-49/128) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (5468873/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5498571/8388608) := rpow_mid 2 (by norm_num) rp115 rp116 h1 h2
  have hx2r : (1232762260624206399/128000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (9871455571957117411/1024000000000000000) := imul_nn (1232762260624206399/128000000000000000) (9871455571957117411/1024000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (1755195/524288) (1760197/524288) hx2r (by norm_num)
  have hd2 := dtrig _ (3433/1024) (2501/524288) (by norm_num) hx2
  have hc2r : (-4894160077/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9768232359/10000000000) := cos_encl2 _ (3433/1024) (isub (-4894160077/5000000000) (-9768232359/10000000000) (imul_py (-1955666377/2000000000) (-2444555157/2500000000) pt114.1 hd2.1 (by norm_num)) (imul_nx (-9988269/10000000000) (9988269/10000000000) pt114.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-2140499607/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-25589813/125000000) := sin_encl2 _ (3433/1024) (iadd (-2140499607/10000000000) (-25589813/125000000) (imul_py (-523463559/2500000000) (-2093830411/10000000000) pt114.2 hd2.1 (by norm_num)) (imul_nx (-46645371/10000000000) (46645371/10000000000) pt114.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-4894160077/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-9768232359/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-2140499607/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-25589813/125000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-3208027681/5000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-3184152973/5000000000) := imul_px (-3208027681/5000000000) (-3184152973/5000000000) hp2 hc2 (by norm_num)
  have hi2 : (-87691017/625000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-667321383/5000000000) := imul_px (-87691017/625000000) (-667321383/5000000000) hp2 hs2 (by norm_num)
  have hS2 : (1791972319/5000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (1815847027/5000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-87691017/625000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-667321383/5000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (8516213/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4294813/8388608) := rpow_mid 3 (by norm_num) rp118 rp119 h1 h2
  have hx3r : (1953881955394576073/128000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (31291773818159098517/2048000000000000000) := imul_nn (1953881955394576073/128000000000000000) (31291773818159098517/2048000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (2829387/1048576) (2844597/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (5541/2048) (7605/1048576) (by norm_num) hx3
  have hc3r : (-9095002023/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9033501447/10000000000) := cos_encl2 _ (5541/2048) (isub (-9095002023/10000000000) (-9033501447/10000000000) (imul_py (-1133046367/1250000000) (-4532066267/5000000000) pt117.1 hd3.1 (by norm_num)) (imul_px (-30631087/10000000000) (30631087/10000000000) pt117.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (4157556341/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (34313197/80000000) := sin_encl2 _ (5541/2048) (iadd (4157556341/10000000000) (34313197/80000000) (imul_nn (4223297443/10000000000) (4223408523/10000000000) pt117.2 hd3.1 (by norm_num)) (imul_nx (-32870551/5000000000) (32870551/5000000000) pt117.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-9095002023/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-9033501447/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (4157556341/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (34313197/80000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-4656473747/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-2292729093/5000000000) := imul_px (-4656473747/10000000000) (-2292729093/5000000000) hp3 hc3 (by norm_num)
  have hi3 : (2110399923/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (548991429/2500000000) := imul_nn (2110399923/10000000000) (548991429/2500000000) hp3 hs3 (by norm_num)
  have hS3 : (-1072529109/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-238441033/2500000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (707343651/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (17226459/200000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (891345/2097152) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (3604207/8388608) := rpow_mid 4 (by norm_num) rp121 rp122 h1 h2
  have hx4r : (2465524521250066803/128000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1974291114390158837/102400000000000000) := imul_nn (2465524521250066803/128000000000000000) (1974291114390158837/102400000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (216079/524288) (225777/524288) hx4r (by norm_num)
  have hd4 := dtrig _ (863/2048) (4849/524288) (by norm_num) hx4
  have hc4r : (9087006103/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (2290763971/2500000000) := cos_encl2 _ (863/2048) (isub (9087006103/10000000000) (2290763971/2500000000) (imul_nn (2281208963/2500000000) (1825045227/2000000000) pt120.1 hd4.1 (by norm_num)) (imul_px (-37829749/10000000000) (37829749/10000000000) pt120.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (4005690857/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4174659367/10000000000) := sin_encl2 _ (863/2048) (iadd (4005690857/10000000000) (4174659367/10000000000) (imul_nn (2045043821/5000000000) (2045131291/5000000000) pt120.2 hd4.1 (by norm_num)) (imul_px (-16879357/2000000000) (16879357/2000000000) pt120.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (9087006103/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (2290763971/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (4005690857/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (4174659367/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (3862217643/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (984238093/2500000000) := imul_nn (3862217643/10000000000) (984238093/2500000000) hp4 hc4 (by norm_num)
  have hi4 : (1702524431/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (1793663087/10000000000) := imul_nn (1702524431/10000000000) (1793663087/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (1394844267/5000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (37289853/125000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (1204934041/5000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (2654986037/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (3106663/8388608) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (6291949/16777216) := rpow_mid 5 (by norm_num) rp124 rp125 h1 h2
  have hx5r : (5724770654524775019/256000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (4584162005988582017/204800000000000000) := imul_nn (5724770654524775019/256000000000000000) (4584162005988582017/204800000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (1841731/524288) (1852861/524288) hx5r (by norm_num)
  have hd5 := dtrig _ (451/128) (5565/524288) (by norm_num) hx5
  have hc5r : (-1164917549/1250000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9239712139/10000000000) := cos_encl2 _ (451/128) (isub (-1164917549/1250000000) (-9239712139/10000000000) (imul_py (-2319946911/2500000000) (-9279264887/10000000000) pt123.1 hd5.1 (by norm_num)) (imul_nx (-9888187/2500000000) (9888187/2500000000) pt123.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-1912415071/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-90690539/250000000) := sin_encl2 _ (451/128) (iadd (-1912415071/5000000000) (-90690539/250000000) (imul_py (-3726330809/10000000000) (-3726120893/10000000000) pt123.2 hd5.1 (by norm_num)) (imul_nx (-98499333/10000000000) (98499333/10000000000) pt123.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-1164917549/1250000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-9239712139/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-1912415071/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-90690539/250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-3495026497/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-684372707/2000000000) := imul_px (-3495026497/10000000000) (-684372707/2000000000) hp5 hc5 (by norm_num)
  have hi5 : (-1434423697/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-671732287/5000000000) := imul_px (-1434423697/10000000000) (-671732287/5000000000) hp5 hs5 (by norm_num)
  have hS5 : (-705337963/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-87735059/2000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (195088877/2000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (1311521463/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (86751/262144) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (2815167/8388608) := rpow_mid 6 (by norm_num) rp127 rp128 h1 h2
  have hx6r : (6373288432040869397/256000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (10206936992409608087/409600000000000000) := imul_nn (6373288432040869397/256000000000000000) (10206936992409608087/409600000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (6339795/1048576) (6364973/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (12407/2048) (12589/1048576) (by norm_num) hx6
  have hc6r : (1944053067/2000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9774557977/10000000000) := cos_encl2 _ (12407/2048) (isub (1944053067/2000000000) (9774557977/10000000000) (imul_nn (2436765099/2500000000) (2436940729/2500000000) pt126.1 hd6.1 (by norm_num)) (imul_nx (-26795061/10000000000) (26795061/10000000000) pt126.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-1174435813/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1057325637/5000000000) := sin_encl2 _ (12407/2048) (iadd (-1174435813/5000000000) (-1057325637/5000000000) (imul_py (-3570947/16000000) (-89267241/400000000) pt126.2 hd6.1 (by norm_num)) (imul_px (-117029751/10000000000) (117029751/10000000000) pt126.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (1944053067/2000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (9774557977/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-1174435813/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-1057325637/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (3216715767/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (1640141789/5000000000) := imul_nn (3216715767/10000000000) (1640141789/5000000000) hp6 hc6 (by norm_num)
  have hi6 : (-788267361/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-699799013/10000000000) := imul_px (-788267361/10000000000) (-699799013/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (627844451/2500000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (2841608283/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (2924641/156250000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (12234449/200000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (2524095/8388608) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (5125527/16777216) := rpow_mid 7 (by norm_num) rp130 rp131 h1 h2
  have hx7r : (6921602400186426103/256000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (13856339693891964633/512000000000000000) := imul_nn (6921602400186426103/256000000000000000) (13856339693891964633/512000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (249631/131072) (253025/131072) hx7r (by norm_num)
  have hd7 := dtrig _ (3927/2048) (1697/131072) (by norm_num) hx7
  have hc7r : (-879894729/2500000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-818939583/2500000000) := cos_encl2 _ (3927/2048) (isub (-879894729/2500000000) (-818939583/2500000000) (imul_py (-424726377/1250000000) (-424690779/1250000000) pt129.1 hd7.1 (by norm_num)) (imul_px (-1217679/100000000) (1217679/100000000) pt129.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (468013273/500000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (9449037211/10000000000) := sin_encl2 _ (3927/2048) (iadd (468013273/500000000) (9449037211/10000000000) (imul_nn (23510643/25000000) (9405045471/10000000000) pt129.2 hd7.1 (by norm_num)) (imul_nx (-2199587/500000000) (2199587/500000000) pt129.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-879894729/2500000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-818939583/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (468013273/500000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (9449037211/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-537624859/5000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-123207647/1250000000) := imul_px (-537624859/5000000000) (-123207647/1250000000) hp7 hc7 (by norm_num)
  have hi7 : (1408231213/5000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (721682539/2500000000) := imul_nn (1408231213/5000000000) (721682539/2500000000) hp7 hs7 (by norm_num)
  have hS7 : (718064043/5000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (1855947107/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (60072789/200000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (1749226303/5000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (36319/131072) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (4724977/16777216) := rpow_mid 8 (by norm_num) rp133 rp134 h1 h2
  have hx8r : (7396573563751850857/256000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (59228733431692147141/2048000000000000000) := imul_nn (7396573563751850857/256000000000000000) (59228733431692147141/2048000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (3942773/1048576) (3971723/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (7729/2048) (14475/1048576) (by norm_num) hx8
  have hc8r : (-4074047869/5000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3992075441/5000000000) := cos_encl2 _ (7729/2048) (isub (-4074047869/5000000000) (-3992075441/5000000000) (imul_py (-2016626901/2500000000) (-1008217377/1250000000) pt132.1 hd8.1 (by norm_num)) (imul_nx (-40794067/5000000000) (40794067/5000000000) pt132.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-6021637427/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2899183557/5000000000) := sin_encl2 _ (7729/2048) (iadd (-6021637427/10000000000) (-2899183557/5000000000) (imul_py (-5910283841/10000000000) (-59097207/100000000) pt132.2 hd8.1 (by norm_num)) (imul_nx (-55676793/5000000000) (55676793/5000000000) pt132.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-4074047869/5000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-3992075441/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-6021637427/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-2899183557/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-1147376447/5000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-138271511/625000000) := imul_px (-1147376447/5000000000) (-138271511/625000000) hp8 hc8 (by norm_num)
  have hi8 : (-339175443/2000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-25104391/156250000) := imul_px (-339175443/2000000000) (-25104391/156250000) hp8 hs8 (by norm_num)
  have hS8 : (-107328101/1250000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-356397069/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (261552447/2000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (945885791/5000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (4322879/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (4397731/16777216) := rpow_mid 9 (by norm_num) rp136 rp137 h1 h2
  have hx9r : (1953881955395401297/64000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (62583547636292932613/2048000000000000000) := imul_nn (1953881955395401297/64000000000000000) (62583547636292932613/2048000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (5658775/1048576) (5689193/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (5541/1024) (15209/1048576) (by norm_num) hx9
  have hc9r : (6320834143/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (6543617401/10000000000) := cos_encl2 _ (5541/1024) (isub (6320834143/10000000000) (6543617401/10000000000) (imul_nn (6431887453/10000000000) (6432564091/10000000000) pt135.1 hd9.1 (by norm_num)) (imul_nx (-11105331/1000000000) (11105331/1000000000) pt135.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-1549961797/2000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1512480443/2000000000) := sin_encl2 _ (5541/1024) (iadd (-1549961797/2000000000) (-1512480443/2000000000) (imul_py (-1914127073/2500000000) (-1913925727/2500000000) pt135.2 hd9.1 (by norm_num)) (imul_px (-93300693/10000000000) (93300693/10000000000) pt135.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (6320834143/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (6543617401/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-1549961797/2000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-1512480443/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (325729861/2000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (857623491/5000000000) := imul_nn (325729861/2000000000) (857623491/5000000000) hp9 hc9 (by norm_num)
  have hi9 : (-406284037/2000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-1948556287/10000000000) := imul_px (-406284037/2000000000) (-1948556287/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (770024497/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (1358849913/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-14473159/200000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-11356941/2000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (4050719/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (1031063/4194304) := rpow_mid 10 (by norm_num) rp139 rp140 h1 h2
  have hx10r : (819029517577649227/25600000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (32792265601887409527/1024000000000000000) := imul_nn (819029517577649227/25600000000000000) (32792265601887409527/1024000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (302729/524288) (318839/524288) hx10r (by norm_num)
  have hd10 := dtrig _ (607/1024) (8055/524288) (by norm_num) hx10
  have hc10r : (2051783581/2500000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (4189887933/5000000000) := cos_encl2 _ (607/1024) (isub (2051783581/2500000000) (4189887933/5000000000) (imul_nn (4146482831/5000000000) (518371533/625000000) pt138.1 hd10.1 (by norm_num)) (imul_px (-42915669/5000000000) (42915669/5000000000) pt138.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (2729274729/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (5714060043/10000000000) := sin_encl2 _ (607/1024) (iadd (2729274729/5000000000) (5714060043/10000000000) (imul_nn (2792987539/5000000000) (5586634423/10000000000) pt138.2 hd10.1 (by norm_num)) (imul_px (-6371281/500000000) (6371281/500000000) pt138.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (2051783581/2500000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (4189887933/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (2729274729/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (5714060043/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (1981544193/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (411990969/2000000000) := imul_nn (1981544193/10000000000) (411990969/2000000000) hp10 hc10 (by norm_num)
  have hi10 : (514813/3906250) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (280931277/2000000000) := imul_nn (514813/3906250) (280931277/2000000000) hp10 hs10 (by norm_num)
  have hS10 : (275156869/1000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (1709402379/5000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (59426333/1000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (4212099/31250000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (3819311/16777216) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (972885/4194304) := rpow_mid 11 (by norm_num) rp141 rp142 h1 h2
  have hx11r : (4264656742670236369/128000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (68299251055141408029/2048000000000000000) := imul_nn (4264656742670236369/128000000000000000) (68299251055141408029/2048000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (1994011/1048576) (2027237/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (3927/2048) (16613/1048576) (by norm_num) hx11
  have hc11r : (-3546818833/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-12993507/40000000) := cos_encl2 _ (3927/2048) (isub (-3546818833/10000000000) (-12993507/40000000) (imul_py (-424726377/1250000000) (-3397384567/10000000000) pt129.1 hd11.1 (by norm_num)) (imul_px (-149007817/10000000000) (149007817/10000000000) pt129.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (374001289/400000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (9458878321/10000000000) := sin_encl2 _ (3927/2048) (iadd (374001289/400000000) (9458878321/10000000000) (imul_nn (376154603/400000000) (9405045471/10000000000) pt129.2 hd11.1 (by norm_num)) (imul_nx (-1076657/200000000) (1076657/200000000) pt129.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-3546818833/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-12993507/40000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (374001289/400000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (9458878321/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-822698317/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-92436083/1250000000) := imul_px (-822698317/10000000000) (-92436083/1250000000) hp11 hc11 (by norm_num)
  have hi11 : (2128522451/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (548505833/2500000000) := imul_nn (2128522451/10000000000) (548505833/2500000000) hp11 hs11 (by norm_num)
  have hS11 : (1928870373/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (1339658047/5000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (2722785781/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (885473753/2500000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (3619615/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (230661/1048576) := rpow_mid 12 (by norm_num) rp144 rp145 h1 h2
  have hx12r : (8838812953292583091/256000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (70777596105937039319/2048000000000000000) := imul_nn (8838812953292583091/256000000000000000) (70777596105937039319/2048000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (1630773/524288) (1648075/524288) hx12r (by norm_num)
  have hd12 := dtrig _ (1601/512) (8651/524288) (by norm_num) hx12
  have hc12r : (-10001343947/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9995151751/10000000000) := cos_encl2 _ (1601/512) (isub (-10001343947/10000000000) (-9995151751/10000000000) (imul_py (-9998928441/10000000000) (-9997567257/10000000000) pt143.1 hd12.1 (by norm_num)) (imul_px (-1207753/5000000000) (1207753/5000000000) pt143.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-9308461/5000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (155688553/5000000000) := sin_encl2 _ (1601/512) (iadd (-9308461/5000000000) (155688553/5000000000) (imul_nn (146370127/10000000000) (146390057/10000000000) pt143.2 hd12.1 (by norm_num)) (imul_nx (-164987049/10000000000) (164987049/10000000000) pt143.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-10001343947/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-9995151751/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-9308461/5000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (155688553/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-2200050351/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-2156412673/10000000000) := imul_px (-2200050351/10000000000) (-2156412673/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (-4095267/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (34247663/5000000000) := imul_px (-4095267/10000000000) (34247663/5000000000) hp12 hs12 (by norm_num)
  have hS12 : (-135589989/5000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (522903421/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (1359345257/5000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (1805195169/5000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (1722573/8388608) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (878721/4194304) := rpow_mid 13 (by norm_num) rp147 rp148 h1 h2
  have hx13r : (9123524864487350643/256000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (7305745254860239369/204800000000000000) := imul_nn (9123524864487350643/256000000000000000) (7305745254860239369/204800000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (1106989/262144) (1115859/262144) hx13r (by norm_num)
  have hd13 := dtrig _ (8683/2048) (4435/262144) (by norm_num) hx13
  have hc13r : (-2351522137/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1100281129/2500000000) := cos_encl2 _ (8683/2048) (isub (-2351522137/5000000000) (-1100281129/2500000000) (imul_py (-4552410149/10000000000) (-4551758641/10000000000) pt146.1 hd13.1 (by norm_num)) (imul_nx (-1205073/80000000) (1205073/80000000) pt146.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-4490350497/5000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8825389753/10000000000) := sin_encl2 _ (8683/2048) (iadd (-4490350497/5000000000) (-8825389753/10000000000) (imul_py (-1112960311/1250000000) (-8902408259/10000000000) pt146.2 hd13.1 (by norm_num)) (imul_nx (-38509253/5000000000) (38509253/5000000000) pt146.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-2351522137/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-1100281129/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-4490350497/5000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-8825389753/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-61581489/625000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-903756411/10000000000) := imul_px (-61581489/625000000) (-903756411/10000000000) hp13 hc13 (by norm_num)
  have hi13 : (-1881487503/10000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-1812264693/10000000000) := imul_px (-1881487503/10000000000) (-1812264693/10000000000) hp13 hs13 (by norm_num)
  have hS13 : (-628241901/5000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-38085299/1000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (837203011/10000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (359625129/2000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (205695/1048576) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (839921/4194304) := rpow_mid 14 (by norm_num) rp150 rp151 h1 h2
  have hx14r : (117339086517976703/3200000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (9396033739932107177/256000000000000000) := imul_nn (117339086517976703/3200000000000000) (9396033739932107177/256000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (5507681/1048576) (5544351/1048576) hx14r (by norm_num)
  have hd14 := dtrig _ (10793/2048) (18335/1048576) (by norm_num) hx14
  have hc14r : (321412211/625000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (5440139267/10000000000) := cos_encl2 _ (10793/2048) (isub (321412211/625000000) (5440139267/10000000000) (imul_nn (1058192567/2000000000) (165367869/312500000) pt149.1 hd14.1 (by norm_num)) (imul_nx (-148367459/10000000000) (148367459/10000000000) pt149.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-4288821703/5000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-524455403/625000000) := sin_encl2 _ (10793/2048) (iadd (-4288821703/5000000000) (-524455403/625000000) (imul_py (-4242556751/5000000000) (-265119261/312500000) pt149.2 hd14.1 (by norm_num)) (imul_px (-5783119/625000000) (5783119/625000000) pt149.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (321412211/625000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (5440139267/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-4288821703/5000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-524455403/625000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (504401281/5000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (217880593/2000000000) := imul_nn (504401281/5000000000) (217880593/2000000000) hp14 hc14 (by norm_num)
  have hi14 : (-53678027/312500000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-82304271/500000000) := imul_px (-53678027/312500000) (-82304271/500000000) hp14 hs14 (by norm_num)
  have hS14 : (-6192031/250000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (28341999/400000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-880493853/10000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (6081609/400000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (385/2048) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (3221363/16777216) := rpow_mid 15 (by norm_num) rp153 rp154 h1 h2
  have hx15r : (9632534565317220947/256000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (301302319836014497/8000000000000000) := imul_nn (9632534565317220947/256000000000000000) (301302319836014497/8000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 5 (3256425/524288) (3275159/524288) hx15r (by norm_num)
  have hd15 := dtrig _ (12757/2048) (9367/524288) (by norm_num) hx15
  have hc15r : (997405643/1000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (9995000857/10000000000) := cos_encl2 _ (12757/2048) (isub (997405643/1000000000) (9995000857/10000000000) (imul_nn (9983731817/10000000000) (998532547/1000000000) pt152.1 hd15.1 (by norm_num)) (imul_nx (-9675387/10000000000) (9675387/10000000000) pt152.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (-1151917/16000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-363063353/10000000000) := sin_encl2 _ (12757/2048) (iadd (-1151917/16000000) (-363063353/10000000000) (imul_py (-108309791/2000000000) (-541462523/10000000000) pt152.2 hd15.1 (by norm_num)) (imul_px (-17839917/1000000000) (17839917/1000000000) pt152.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (997405643/1000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (9995000857/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (-1151917/16000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (-363063353/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (75000229/400000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (1919122097/10000000000) := imul_nn (75000229/400000000) (1919122097/10000000000) hp15 hc15 (by norm_num)
  have hi15 : (-69117971/5000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (-13650331/2000000000) := imul_px (-69117971/5000000000) (-13650331/2000000000) hp15 hs15 (by norm_num)
  have hS15 : (325464897/2000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (328459009/1250000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-203745959/2000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (8378857/1000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (3030761/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (3097131/16777216) := rpow_mid 16 (by norm_num) rp156 rp157 h1 h2
  have hx16r : (4931049042501780497/128000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (19742911143895293627/512000000000000000) := imul_nn (4931049042501780497/128000000000000000) (19742911143895293627/512000000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (864317/1048576) (903107/1048576) hx16r (by norm_num)
  have hd16 := dtrig _ (863/1024) (19395/1048576) (by norm_num) hx16
  have hc16r : (6514737287/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (6792025289/10000000000) := cos_encl2 _ (863/1024) (isub (6514737287/10000000000) (6792025289/10000000000) (imul_nn (6652812173/10000000000) (6653950403/10000000000) pt155.1 hd16.1 (by norm_num)) (imul_px (-69037443/5000000000) (69037443/5000000000) pt155.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (3670281183/5000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1517597817/2000000000) := sin_encl2 _ (863/1024) (iadd (3670281183/5000000000) (1517597817/2000000000) (imul_nn (7463637249/10000000000) (3732457101/5000000000) pt155.2 hd16.1 (by norm_num)) (imul_px (-123074883/10000000000) (123074883/10000000000) pt155.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (6514737287/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (6792025289/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (3670281183/5000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (1517597817/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (588435283/5000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (250766183/2000000000) := imul_nn (588435283/5000000000) (250766183/2000000000) hp16 hc16 (by norm_num)
  have hi16 : (663026873/5000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (350192133/2500000000) := imul_nn (663026873/5000000000) (350192133/2500000000) hp16 hs16 (by norm_num)
  have hS16 : (2804195051/10000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (3881502987/10000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (307323951/10000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (742278551/5000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (2919455/16777216) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (2984801/16777216) := rpow_mid 17 (by norm_num) rp159 rp160 h1 h2
  have hx17r : (2519434966201154183/64000000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (80698415678778692613/2048000000000000000) := imul_nn (2519434966201154183/64000000000000000) (80698415678778692613/2048000000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (873817/524288) (893607/524288) hx17r (by norm_num)
  have hd17 := dtrig _ (863/512) (9895/524288) (by norm_num) hx17
  have hc17r : (-166559967/1250000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-957293957/10000000000) := cos_encl2 _ (863/512) (isub (-166559967/1250000000) (-957293957/10000000000) (imul_py (-143123601/1250000000) (-228956977/2000000000) pt158.1 hd17.1 (by norm_num)) (imul_px (-11718183/625000000) (11718183/625000000) pt158.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (1238856859/1250000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (155560053/156250000) := sin_encl2 _ (863/512) (iadd (1238856859/1250000000) (155560053/156250000) (imul_nn (2483116123/2500000000) (2483558443/2500000000) pt158.2 hd17.1 (by norm_num)) (imul_nx (-1080481/500000000) (1080481/500000000) pt158.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (-166559967/1250000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-957293957/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (1238856859/1250000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (155560053/156250000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (-23705881/1000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-41645417/2500000000) := imul_px (-23705881/1000000000) (-41645417/2500000000) hp17 hc17 (by norm_num)
  have hi17 : (1724618363/10000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (88561211/500000000) := imul_nn (1724618363/10000000000) (88561211/500000000) hp17 hs17 (by norm_num)
  have hS17 : (2567136241/10000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (3714921319/10000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (1015971157/5000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (1627890661/5000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (704565/4194304) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (720657/4194304) := rpow_mid 18 (by norm_num) rp162 rp163 h1 h2
  have hx18r : (1285131542854163971/32000000000000000) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (4116322939009097999/102400000000000000) := imul_nn (1285131542854163971/32000000000000000) (4116322939009097999/102400000000000000) hT hL18 (by norm_num)
  have hx18 := ared 6 (1290401/524288) (1310559/524288) hx18r (by norm_num)
  have hd18 := dtrig _ (635/256) (10079/524288) (by norm_num) hx18
  have hc18r : (-1001382963/1250000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7773530757/10000000000) := cos_encl2 _ (635/256) (isub (-1001382963/1250000000) (-7773530757/10000000000) (imul_py (-1578605297/2000000000) (-986445997/1250000000) pt161.1 hd18.1 (by norm_num)) (imul_px (-118037219/10000000000) (118037219/10000000000) pt161.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18r : (5987171953/10000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (196618133/312500000) := sin_encl2 _ (635/256) (iadd (5987171953/10000000000) (196618133/312500000) (imul_nn (1534727203/2500000000) (6140043397/10000000000) pt161.2 hd18.1 (by norm_num)) (imul_nx (-151736859/10000000000) (151736859/10000000000) pt161.1 hd18.2 (by norm_num)) (by norm_num))
  have hc18 : (-1001382963/1250000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-7773530757/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc18r; exact hc18r
  have hs18 : (5987171953/10000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (196618133/312500000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs18r; exact hs18r
  have hr18 : (-43013909/312500000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-163226059/1250000000) := imul_px (-43013909/312500000) (-163226059/1250000000) hp18 hc18 (by norm_num)
  have hi18 : (1005733443/10000000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (540520607/5000000000) := imul_nn (1005733443/10000000000) (540520607/5000000000) hp18 hs18 (by norm_num)
  have hS18 : (1190691153/10000000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (2409112847/10000000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (3037675757/10000000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (542102817/1250000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (2725767/16777216) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (2789201/16777216) := rpow_mid 19 (by norm_num) rp165 rp166 h1 h2
  have hx19r : (10473369448891679943/256000000000000000) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (10483306930452903911/256000000000000000) := imul_nn (10473369448891679943/256000000000000000) (10483306930452903911/256000000000000000) hT hL19 (by norm_num)
  have hx19 := ared 6 (3368533/1048576) (3409323/1048576) hx19r (by norm_num)
  have hd19 := dtrig _ (6619/2048) (20395/1048576) (by norm_num) hx19
  have hc19r : (-9976767911/10000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2484947223/2500000000) := cos_encl2 _ (6619/2048) (isub (-9976767911/10000000000) (-2484947223/2500000000) (imul_py (-62245127/62500000) (-9957336483/10000000000) pt164.1 hd19.1 (by norm_num)) (imul_nx (-17547591/10000000000) (17547591/10000000000) pt164.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19r : (-273972437/2500000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-141660337/2000000000) := sin_encl2 _ (6619/2048) (iadd (-273972437/2500000000) (-141660337/2000000000) (imul_py (-902181043/10000000000) (-90201039/1000000000) pt164.2 hd19.1 (by norm_num)) (imul_nx (-38741741/2000000000) (38741741/2000000000) pt164.1 hd19.2 (by norm_num)) (by norm_num))
  have hc19 : (-9976767911/10000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-2484947223/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc19r; exact hc19r
  have hs19 : (-273972437/2500000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-141660337/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs19r; exact hs19r
  have hr19 : (-1658631029/10000000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-201862667/1250000000) := imul_px (-1658631029/10000000000) (-201862667/1250000000) hp19 hc19 (by norm_num)
  have hi19 : (-91095471/5000000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-57538311/5000000000) := imul_px (-91095471/5000000000) (-57538311/5000000000) hp19 hs19 (by norm_num)
  have hS19 : (-116984969/2500000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (794211511/10000000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (571096963/2000000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (2110872957/5000000000) := SI_step 18 hI18 hi19 (by norm_num)
  have e1 := imul_nx (-38779859/1250000000) (36557803/2000000000) hM hS19 (by norm_num)
  have e2 := imul_nn (7935124599/2000000000) (11742967663/2000000000) hT hI19 (by norm_num)
  have e3 := icmul (-31513989551/10000000000) (-3835390673/1250000000) (((19:ℕ)):ℝ) (by positivity) hr19 (by norm_num)
  have hPR : (1962848643/2500000000) ≤ PRe 19 σ t ∧ PRe 19 σ t ≤ (14107250973/5000000000) := iadd (1962848643/2500000000) (14107250973/5000000000) (iadd (39365384123/10000000000) (5889762733/1000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-162699359/250000000) (11045667221/10000000000) hT hS19 (by norm_num)
  have f2 := imul_py (-824559749/5000000000) (-13663941/125000000) hM hI19 (by norm_num)
  have f3 := icmul (-1730813949/5000000000) (-1093227909/5000000000) (((19:ℕ)):ℝ) (by positivity) hi19 (by norm_num)
  have hPI : (-1614201631/5000000000) ≤ PIm 19 σ t ∧ PIm 19 σ t ≤ (16156414617/10000000000) := isub (-1614201631/5000000000) (16156414617/10000000000) (isub (-135371477/250000000) (12694786719/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (39/64) ≤ σ ∧ σ ≤ (79/128) := ⟨h1, h2⟩
  have h2s : (7/32) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (15/64) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (618204417/10000000000) (323951373/5000000000) hM hr19 (by norm_num)
  have u2 := imul_px (-2533859669/10000000000) (-39973393/250000000) hT hi19 (by norm_num)
  have hY := iadd (-478913813/2500000000) (-475516487/5000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-23067767383/10000000000) (-11219148539/5000000000) hT hr19 (by norm_num)
  have v2 := imul_nx (44052769/10000000000) (71168337/10000000000) hM hi19 (by norm_num)
  have hYI := isub (-578473393/250000000) (-22482349847/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-75340271/312500000) (-2332763671/10000000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-1936656210423/10000000000) (-1932912750243/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (30394287109/10000000000) (16298103333/5000000000) hT h2s (by norm_num)
  have g1 := imul_nx (312146338273/10000000000) (40152476039/1250000000) hw hr19 (by norm_num)
  have g2 := imul_px (-7423417/125000000) (-87441797/2500000000) hwi hi19 (by norm_num)
  have hZ := iadd (311552464913/10000000000) (80217510281/2500000000) g1 g2 (by norm_num)
  have g3 := imul_px (-5406507981/10000000000) (-981675497/2000000000) hwi hr19 (by norm_num)
  have g4 := imul_nx (22243306991/10000000000) (35284121931/10000000000) hw hi19 (by norm_num)
  have hZI := isub (-5086328739/1250000000) (-6787921119/2500000000) g3 g4 (by norm_num)
  have hPR2 : (4846684619/5000000000) ≤ PRe2 19 σ t ∧ PRe2 19 σ t ≤ (15289827157/5000000000) := PRe2_encl 19 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (1566860797/2000000000) ≤ PIm2 19 σ t ∧ PIm2 19 σ t ≤ (13803398071/5000000000) := PIm2_encl 19 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (4846684619/5000000000)^2 ≤ PRe2 19 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (1566860797/2000000000)^2 ≤ PIm2 19 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 19 σ t (39/64) (79/128) (28483/2048) (2789201/16777216) (4846684619/5000000000) (1566860797/2000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp19.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile6 (σ t : ℝ) (h1 : (79/128) ≤ σ) (h2 : σ ≤ (5/8)) (h3 : (3557/256) ≤ t) (h4 : t ≤ (28483/2048)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (3557/256) ≤ t ∧ t ≤ (28483/2048) := ⟨h3, h4⟩
  have hM : (-49/128) ≤ σ - 1 ∧ σ - 1 ≤ (-3/8) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2719669/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (10937751/16777216) := rpow_mid 2 (by norm_num) rp167 rp168 h1 h2
  have hx2r : (1232762260624206399/128000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (9871455571957117411/1024000000000000000) := imul_nn (1232762260624206399/128000000000000000) (9871455571957117411/1024000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (1755195/524288) (1760197/524288) hx2r (by norm_num)
  have hd2 := dtrig _ (3433/1024) (2501/524288) (by norm_num) hx2
  have hc2r : (-4894160077/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9768232359/10000000000) := cos_encl2 _ (3433/1024) (isub (-4894160077/5000000000) (-9768232359/10000000000) (imul_py (-1955666377/2000000000) (-2444555157/2500000000) pt114.1 hd2.1 (by norm_num)) (imul_nx (-9988269/10000000000) (9988269/10000000000) pt114.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-2140499607/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-25589813/125000000) := sin_encl2 _ (3433/1024) (iadd (-2140499607/10000000000) (-25589813/125000000) (imul_py (-523463559/2500000000) (-2093830411/10000000000) pt114.2 hd2.1 (by norm_num)) (imul_nx (-46645371/10000000000) (46645371/10000000000) pt114.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-4894160077/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-9768232359/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-2140499607/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-25589813/125000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-638140491/1000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-12667827/20000000) := imul_px (-638140491/1000000000) (-12667827/20000000) hp2 hc2 (by norm_num)
  have hi2 : (-1395478947/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-663717471/5000000000) := imul_px (-1395478947/10000000000) (-663717471/5000000000) hp2 hs2 (by norm_num)
  have hS2 : (361859509/1000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (7332173/20000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-1395478947/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-663717471/5000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (8443431/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4258109/8388608) := rpow_mid 3 (by norm_num) rp169 rp170 h1 h2
  have hx3r : (1953881955394576073/128000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (31291773818159098517/2048000000000000000) := imul_nn (1953881955394576073/128000000000000000) (31291773818159098517/2048000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (2829387/1048576) (2844597/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (5541/2048) (7605/1048576) (by norm_num) hx3
  have hc3r : (-9095002023/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9033501447/10000000000) := cos_encl2 _ (5541/2048) (isub (-9095002023/10000000000) (-9033501447/10000000000) (imul_py (-1133046367/1250000000) (-4532066267/5000000000) pt117.1 hd3.1 (by norm_num)) (imul_px (-30631087/10000000000) (30631087/10000000000) pt117.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (4157556341/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (34313197/80000000) := sin_encl2 _ (5541/2048) (iadd (4157556341/10000000000) (34313197/80000000) (imul_nn (4223297443/10000000000) (4223408523/10000000000) pt117.2 hd3.1 (by norm_num)) (imul_nx (-32870551/5000000000) (32870551/5000000000) pt117.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-9095002023/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-9033501447/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (4157556341/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (34313197/80000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-92333579/200000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-909253909/2000000000) := imul_px (-92333579/200000000) (-909253909/2000000000) hp3 hc3 (by norm_num)
  have hi3 : (2092363839/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (2177198723/10000000000) := imul_nn (2092363839/10000000000) (2177198723/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (-49904193/500000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-176036609/2000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (174221223/2500000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (849763781/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (1763487/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (7130765/16777216) := rpow_mid 4 (by norm_num) rp171 rp172 h1 h2
  have hx4r : (2465524521250066803/128000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1974291114390158837/102400000000000000) := imul_nn (2465524521250066803/128000000000000000) (1974291114390158837/102400000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (216079/524288) (225777/524288) hx4r (by norm_num)
  have hd4 := dtrig _ (863/2048) (4849/524288) (by norm_num) hx4
  have hc4r : (9087006103/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (2290763971/2500000000) := cos_encl2 _ (863/2048) (isub (9087006103/10000000000) (2290763971/2500000000) (imul_nn (2281208963/2500000000) (1825045227/2000000000) pt120.1 hd4.1 (by norm_num)) (imul_px (-37829749/10000000000) (37829749/10000000000) pt120.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (4005690857/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4174659367/10000000000) := sin_encl2 _ (863/2048) (iadd (4005690857/10000000000) (4174659367/10000000000) (imul_nn (2045043821/5000000000) (2045131291/5000000000) pt120.2 hd4.1 (by norm_num)) (imul_px (-16879357/2000000000) (16879357/2000000000) pt120.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (9087006103/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (2290763971/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (4005690857/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (4174659367/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (382061413/1000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (194727177/500000000) := imul_nn (382061413/1000000000) (194727177/500000000) hp4 hc4 (by norm_num)
  have hi4 : (1684184969/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (1774341757/10000000000) := imul_nn (1684184969/10000000000) (1774341757/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (282253027/1000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (602872099/2000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (2381069861/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (1312052769/5000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (6135691/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (6213331/16777216) := rpow_mid 5 (by norm_num) rp173 rp174 h1 h2
  have hx5r : (5724770654524775019/256000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (4584162005988582017/204800000000000000) := imul_nn (5724770654524775019/256000000000000000) (4584162005988582017/204800000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (1841731/524288) (1852861/524288) hx5r (by norm_num)
  have hd5 := dtrig _ (451/128) (5565/524288) (by norm_num) hx5
  have hc5r : (-1164917549/1250000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9239712139/10000000000) := cos_encl2 _ (451/128) (isub (-1164917549/1250000000) (-9239712139/10000000000) (imul_py (-2319946911/2500000000) (-9279264887/10000000000) pt123.1 hd5.1 (by norm_num)) (imul_nx (-9888187/2500000000) (9888187/2500000000) pt123.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-1912415071/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-90690539/250000000) := sin_encl2 _ (451/128) (iadd (-1912415071/5000000000) (-90690539/250000000) (imul_py (-3726330809/10000000000) (-3726120893/10000000000) pt123.2 hd5.1 (by norm_num)) (imul_nx (-98499333/10000000000) (98499333/10000000000) pt123.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-1164917549/1250000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-9239712139/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-1912415071/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-90690539/250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-3451356087/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-3379107631/10000000000) := imul_px (-3451356087/10000000000) (-3379107631/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (-28330011/200000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-663339047/5000000000) := imul_px (-28330011/200000000) (-663339047/5000000000) hp5 hs5 (by norm_num)
  have hS5 : (-628825817/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-2849587/78125000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (964569311/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (324356861/2500000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (5474887/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (5552069/16777216) := rpow_mid 6 (by norm_num) rp175 rp176 h1 h2
  have hx6r : (6373288432040869397/256000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (10206936992409608087/409600000000000000) := imul_nn (6373288432040869397/256000000000000000) (10206936992409608087/409600000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (6339795/1048576) (6364973/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (12407/2048) (12589/1048576) (by norm_num) hx6
  have hc6r : (1944053067/2000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9774557977/10000000000) := cos_encl2 _ (12407/2048) (isub (1944053067/2000000000) (9774557977/10000000000) (imul_nn (2436765099/2500000000) (2436940729/2500000000) pt126.1 hd6.1 (by norm_num)) (imul_nx (-26795061/10000000000) (26795061/10000000000) pt126.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-1174435813/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1057325637/5000000000) := sin_encl2 _ (12407/2048) (iadd (-1174435813/5000000000) (-1057325637/5000000000) (imul_py (-3570947/16000000) (-89267241/400000000) pt126.2 hd6.1 (by norm_num)) (imul_px (-117029751/10000000000) (117029751/10000000000) pt126.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (1944053067/2000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (9774557977/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-1174435813/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-1057325637/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (6344003/20000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (40433571/125000000) := imul_nn (6344003/20000000) (40433571/125000000) hp6 hc6 (by norm_num)
  have hi6 : (-31092399/400000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-69007139/1000000000) := imul_px (-31092399/400000000) (-69007139/1000000000) hp6 hs6 (by norm_num)
  have hS6 : (2543175683/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (179371159/625000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (23407417/1250000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (303678027/5000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (2486013/8388608) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (5048195/16777216) := rpow_mid 7 (by norm_num) rp177 rp178 h1 h2
  have hx7r : (6921602400186426103/256000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (13856339693891964633/512000000000000000) := imul_nn (6921602400186426103/256000000000000000) (13856339693891964633/512000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (249631/131072) (253025/131072) hx7r (by norm_num)
  have hd7 := dtrig _ (3927/2048) (1697/131072) (by norm_num) hx7
  have hc7r : (-879894729/2500000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-818939583/2500000000) := cos_encl2 _ (3927/2048) (isub (-879894729/2500000000) (-818939583/2500000000) (imul_py (-424726377/1250000000) (-424690779/1250000000) pt129.1 hd7.1 (by norm_num)) (imul_px (-1217679/100000000) (1217679/100000000) pt129.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (468013273/500000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (9449037211/10000000000) := sin_encl2 _ (3927/2048) (iadd (468013273/500000000) (9449037211/10000000000) (imul_nn (23510643/25000000) (9405045471/10000000000) pt129.2 hd7.1 (by norm_num)) (imul_nx (-2199587/500000000) (2199587/500000000) pt129.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-879894729/2500000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-818939583/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (468013273/500000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (9449037211/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-26475669/250000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-970790123/10000000000) := imul_px (-26475669/250000000) (-970790123/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (1386984683/5000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (284317627/1000000000) := imul_nn (1386984683/5000000000) (284317627/1000000000) hp7 hs7 (by norm_num)
  have hS7 : (1484148923/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (1899148421/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (1480614351/5000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (862633081/2500000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (2286959/8388608) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (4648837/16777216) := rpow_mid 8 (by norm_num) rp179 rp180 h1 h2
  have hx8r : (7396573563751850857/256000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (59228733431692147141/2048000000000000000) := imul_nn (7396573563751850857/256000000000000000) (59228733431692147141/2048000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (3942773/1048576) (3971723/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (7729/2048) (14475/1048576) (by norm_num) hx8
  have hc8r : (-4074047869/5000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3992075441/5000000000) := cos_encl2 _ (7729/2048) (isub (-4074047869/5000000000) (-3992075441/5000000000) (imul_py (-2016626901/2500000000) (-1008217377/1250000000) pt132.1 hd8.1 (by norm_num)) (imul_nx (-40794067/5000000000) (40794067/5000000000) pt132.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-6021637427/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2899183557/5000000000) := sin_encl2 _ (7729/2048) (iadd (-6021637427/10000000000) (-2899183557/5000000000) (imul_py (-5910283841/10000000000) (-59097207/100000000) pt132.2 hd8.1 (by norm_num)) (imul_nx (-55676793/5000000000) (55676793/5000000000) pt132.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-4074047869/5000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-3992075441/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-6021637427/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-2899183557/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-225777441/1000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-2176693167/10000000000) := imul_px (-225777441/1000000000) (-2176693167/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (-104284327/625000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-63231601/400000000) := imul_px (-104284327/625000000) (-63231601/400000000) hp8 hs8 (by norm_num)
  have hS8 : (-773625487/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-138772373/5000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (129267947/1000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (1869742299/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (4249307/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (1080721/4194304) := rpow_mid 9 (by norm_num) rp181 rp182 h1 h2
  have hx9r : (1953881955395401297/64000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (62583547636292932613/2048000000000000000) := imul_nn (1953881955395401297/64000000000000000) (62583547636292932613/2048000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (5658775/1048576) (5689193/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (5541/1024) (15209/1048576) (by norm_num) hx9
  have hc9r : (6320834143/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (6543617401/10000000000) := cos_encl2 _ (5541/1024) (isub (6320834143/10000000000) (6543617401/10000000000) (imul_nn (6431887453/10000000000) (6432564091/10000000000) pt135.1 hd9.1 (by norm_num)) (imul_nx (-11105331/1000000000) (11105331/1000000000) pt135.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-1549961797/2000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1512480443/2000000000) := sin_encl2 _ (5541/1024) (iadd (-1549961797/2000000000) (-1512480443/2000000000) (imul_py (-1914127073/2500000000) (-1913925727/2500000000) pt135.2 hd9.1 (by norm_num)) (imul_px (-93300693/10000000000) (93300693/10000000000) pt135.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (6320834143/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (6543617401/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-1549961797/2000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-1512480443/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (64037239/400000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (1686054407/10000000000) := imul_nn (64037239/400000000) (1686054407/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (-1996846513/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-119712087/625000000) := imul_px (-1996846513/10000000000) (-119712087/625000000) hp9 hs9 (by norm_num)
  have hS9 : (51706593/625000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (1408509661/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-704167043/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-45651093/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (1989251/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (1012681/4194304) := rpow_mid 10 (by norm_num) rp183 rp184 h1 h2
  have hx10r : (819029517577649227/25600000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (32792265601887409527/1024000000000000000) := imul_nn (819029517577649227/25600000000000000) (32792265601887409527/1024000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (302729/524288) (318839/524288) hx10r (by norm_num)
  have hd10 := dtrig _ (607/1024) (8055/524288) (by norm_num) hx10
  have hc10r : (2051783581/2500000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (4189887933/5000000000) := cos_encl2 _ (607/1024) (isub (2051783581/2500000000) (4189887933/5000000000) (imul_nn (4146482831/5000000000) (518371533/625000000) pt138.1 hd10.1 (by norm_num)) (imul_px (-42915669/5000000000) (42915669/5000000000) pt138.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (2729274729/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (5714060043/10000000000) := sin_encl2 _ (607/1024) (iadd (2729274729/5000000000) (5714060043/10000000000) (imul_nn (2792987539/5000000000) (5586634423/10000000000) pt138.2 hd10.1 (by norm_num)) (imul_px (-6371281/500000000) (6371281/500000000) pt138.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (2051783581/2500000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (4189887933/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (2729274729/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (5714060043/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (48655421/250000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (2023229553/10000000000) := imul_nn (48655421/250000000) (2023229553/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (647212563/5000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (689806943/5000000000) := imul_nn (647212563/5000000000) (689806943/5000000000) hp10 hs10 (by norm_num)
  have hS10 : (346690291/1250000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (1715869607/5000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (590258083/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (1333962793/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (937107/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (954829/4194304) := rpow_mid 11 (by norm_num) rp185 rp186 h1 h2
  have hx11r : (4264656742670236369/128000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (68299251055141408029/2048000000000000000) := imul_nn (4264656742670236369/128000000000000000) (68299251055141408029/2048000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (1994011/1048576) (2027237/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (3927/2048) (16613/1048576) (by norm_num) hx11
  have hc11r : (-3546818833/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-12993507/40000000) := cos_encl2 _ (3927/2048) (isub (-3546818833/10000000000) (-12993507/40000000) (imul_py (-424726377/1250000000) (-3397384567/10000000000) pt129.1 hd11.1 (by norm_num)) (imul_px (-149007817/10000000000) (149007817/10000000000) pt129.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (374001289/400000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (9458878321/10000000000) := sin_encl2 _ (3927/2048) (iadd (374001289/400000000) (9458878321/10000000000) (imul_nn (376154603/400000000) (9405045471/10000000000) pt129.2 hd11.1 (by norm_num)) (imul_nx (-1076657/200000000) (1076657/200000000) pt129.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-3546818833/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-12993507/40000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (374001289/400000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (9458878321/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-807429667/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-145152883/2000000000) := imul_px (-807429667/10000000000) (-145152883/2000000000) hp11 hc11 (by norm_num)
  have hi11 : (65281843/312500000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (107665197/500000000) := imul_nn (65281843/312500000) (107665197/500000000) hp11 hs11 (by norm_num)
  have hS11 : (1966092661/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (2705974799/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (2679277059/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (3487266733/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (443753/2097152) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (904905/4194304) := rpow_mid 12 (by norm_num) rp187 rp188 h1 h2
  have hx12r : (8838812953292583091/256000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (70777596105937039319/2048000000000000000) := imul_nn (8838812953292583091/256000000000000000) (70777596105937039319/2048000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (1630773/524288) (1648075/524288) hx12r (by norm_num)
  have hd12 := dtrig _ (1601/512) (8651/524288) (by norm_num) hx12
  have hc12r : (-10001343947/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9995151751/10000000000) := cos_encl2 _ (1601/512) (isub (-10001343947/10000000000) (-9995151751/10000000000) (imul_py (-9998928441/10000000000) (-9997567257/10000000000) pt143.1 hd12.1 (by norm_num)) (imul_px (-1207753/5000000000) (1207753/5000000000) pt143.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-9308461/5000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (155688553/5000000000) := sin_encl2 _ (1601/512) (iadd (-9308461/5000000000) (155688553/5000000000) (imul_nn (146370127/10000000000) (146390057/10000000000) pt143.2 hd12.1 (by norm_num)) (imul_nx (-164987049/10000000000) (164987049/10000000000) pt143.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-10001343947/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-9995151751/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-9308461/5000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (155688553/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-431550319/2000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-422990663/2000000000) := imul_px (-431550319/2000000000) (-422990663/2000000000) hp12 hc12 (by norm_num)
  have hi12 : (-401653/1000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (67178417/10000000000) := imul_px (-401653/1000000000) (67178417/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (-95829467/5000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (147755371/2500000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (2675260529/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (71088903/200000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (3376797/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (3445151/16777216) := rpow_mid 13 (by norm_num) rp189 rp190 h1 h2
  have hx13r : (9123524864487350643/256000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (7305745254860239369/204800000000000000) := imul_nn (9123524864487350643/256000000000000000) (7305745254860239369/204800000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (1106989/262144) (1115859/262144) hx13r (by norm_num)
  have hd13 := dtrig _ (8683/2048) (4435/262144) (by norm_num) hx13
  have hc13r : (-2351522137/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1100281129/2500000000) := cos_encl2 _ (8683/2048) (isub (-2351522137/5000000000) (-1100281129/2500000000) (imul_py (-4552410149/10000000000) (-4551758641/10000000000) pt146.1 hd13.1 (by norm_num)) (imul_nx (-1205073/80000000) (1205073/80000000) pt146.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-4490350497/5000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8825389753/10000000000) := sin_encl2 _ (8683/2048) (iadd (-4490350497/5000000000) (-8825389753/10000000000) (imul_py (-1112960311/1250000000) (-8902408259/10000000000) pt146.2 hd13.1 (by norm_num)) (imul_nx (-38509253/5000000000) (38509253/5000000000) pt146.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-2351522137/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-1100281129/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-4490350497/5000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-8825389753/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-24143901/250000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-885826591/10000000000) := imul_px (-24143901/250000000) (-885826591/10000000000) hp13 hc13 (by norm_num)
  have hi13 : (-1844160021/10000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-88815539/500000000) := imul_px (-1844160021/10000000000) (-88815539/500000000) hp13 hs13 (by norm_num)
  have hS13 : (-578707487/5000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-294805107/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (207775127/2500000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (177813437/1000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (3223959/16777216) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (3291125/16777216) := rpow_mid 14 (by norm_num) rp191 rp192 h1 h2
  have hx14r : (117339086517976703/3200000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (9396033739932107177/256000000000000000) := imul_nn (117339086517976703/3200000000000000) (9396033739932107177/256000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (5507681/1048576) (5544351/1048576) hx14r (by norm_num)
  have hd14 := dtrig _ (10793/2048) (18335/1048576) (by norm_num) hx14
  have hc14r : (321412211/625000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (5440139267/10000000000) := cos_encl2 _ (10793/2048) (isub (321412211/625000000) (5440139267/10000000000) (imul_nn (1058192567/2000000000) (165367869/312500000) pt149.1 hd14.1 (by norm_num)) (imul_nx (-148367459/10000000000) (148367459/10000000000) pt149.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-4288821703/5000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-524455403/625000000) := sin_encl2 _ (10793/2048) (iadd (-4288821703/5000000000) (-524455403/625000000) (imul_py (-4242556751/5000000000) (-265119261/312500000) pt149.2 hd14.1 (by norm_num)) (imul_px (-5783119/625000000) (5783119/625000000) pt149.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (321412211/625000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (5440139267/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-4288821703/5000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-524455403/625000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (4941081/50000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (1067172191/10000000000) := imul_nn (4941081/50000000) (1067172191/10000000000) hp14 hc14 (by norm_num)
  have hi14 : (-420661221/2500000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-806247099/5000000000) := imul_px (-420661221/2500000000) (-806247099/5000000000) hp14 hs14 (by norm_num)
  have hS14 : (-84599387/5000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (193091771/2500000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-106443047/1250000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (41410043/2500000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (3087895/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (3153925/16777216) := rpow_mid 15 (by norm_num) rp193 rp194 h1 h2
  have hx15r : (9632534565317220947/256000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (301302319836014497/8000000000000000) := imul_nn (9632534565317220947/256000000000000000) (301302319836014497/8000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 5 (3256425/524288) (3275159/524288) hx15r (by norm_num)
  have hd15 := dtrig _ (12757/2048) (9367/524288) (by norm_num) hx15
  have hc15r : (997405643/1000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (9995000857/10000000000) := cos_encl2 _ (12757/2048) (isub (997405643/1000000000) (9995000857/10000000000) (imul_nn (9983731817/10000000000) (998532547/1000000000) pt152.1 hd15.1 (by norm_num)) (imul_nx (-9675387/10000000000) (9675387/10000000000) pt152.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (-1151917/16000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-363063353/10000000000) := sin_encl2 _ (12757/2048) (iadd (-1151917/16000000) (-363063353/10000000000) (imul_py (-108309791/2000000000) (-541462523/10000000000) pt152.2 hd15.1 (by norm_num)) (imul_px (-17839917/1000000000) (17839917/1000000000) pt152.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (997405643/1000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (9995000857/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (-1151917/16000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (-363063353/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (14341827/78125000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (1878946011/10000000000) := imul_nn (14341827/78125000) (1878946011/10000000000) hp15 hc15 (by norm_num)
  have hi15 : (-67671013/5000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (-66822857/10000000000) := imul_px (-67671013/5000000000) (-66822857/10000000000) hp15 hs15 (by norm_num)
  have hS15 : (833277541/5000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (530262619/2000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-493443201/5000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (19763463/2000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (1482909/8388608) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (1515383/8388608) := rpow_mid 16 (by norm_num) rp195 rp196 h1 h2
  have hx16r : (4931049042501780497/128000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (19742911143895293627/512000000000000000) := imul_nn (4931049042501780497/128000000000000000) (19742911143895293627/512000000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (864317/1048576) (903107/1048576) hx16r (by norm_num)
  have hd16 := dtrig _ (863/1024) (19395/1048576) (by norm_num) hx16
  have hc16r : (6514737287/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (6792025289/10000000000) := cos_encl2 _ (863/1024) (isub (6514737287/10000000000) (6792025289/10000000000) (imul_nn (6652812173/10000000000) (6653950403/10000000000) pt155.1 hd16.1 (by norm_num)) (imul_px (-69037443/5000000000) (69037443/5000000000) pt155.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (3670281183/5000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1517597817/2000000000) := sin_encl2 _ (863/1024) (iadd (3670281183/5000000000) (1517597817/2000000000) (imul_nn (7463637249/10000000000) (3732457101/5000000000) pt155.2 hd16.1 (by norm_num)) (imul_px (-123074883/10000000000) (123074883/10000000000) pt155.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (6514737287/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (6792025289/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (3670281183/5000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (1517597817/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (7197829/62500000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (1226963957/10000000000) := imul_nn (7197829/62500000) (1226963957/10000000000) hp16 hc16 (by norm_num)
  have hi16 : (1297639131/10000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (137075301/1000000000) := imul_nn (1297639131/10000000000) (137075301/1000000000) hp16 hs16 (by norm_num)
  have hS16 : (1409103861/5000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (969569263/2500000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (310752729/10000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (58782813/400000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (2855545/16777216) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (729865/4194304) := rpow_mid 17 (by norm_num) rp197 rp198 h1 h2
  have hx17r : (2519434966201154183/64000000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (80698415678778692613/2048000000000000000) := imul_nn (2519434966201154183/64000000000000000) (80698415678778692613/2048000000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (873817/524288) (893607/524288) hx17r (by norm_num)
  have hd17 := dtrig _ (863/512) (9895/524288) (by norm_num) hx17
  have hc17r : (-166559967/1250000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-957293957/10000000000) := cos_encl2 _ (863/512) (isub (-166559967/1250000000) (-957293957/10000000000) (imul_py (-143123601/1250000000) (-228956977/2000000000) pt158.1 hd17.1 (by norm_num)) (imul_px (-11718183/625000000) (11718183/625000000) pt158.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (1238856859/1250000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (155560053/156250000) := sin_encl2 _ (863/512) (iadd (1238856859/1250000000) (155560053/156250000) (imul_nn (2483116123/2500000000) (2483558443/2500000000) pt158.2 hd17.1 (by norm_num)) (imul_nx (-1080481/500000000) (1080481/500000000) pt158.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (-166559967/1250000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-957293957/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (1238856859/1250000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (155560053/156250000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (-115934649/5000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-20366877/1250000000) := imul_px (-115934649/5000000000) (-20366877/1250000000) hp17 hc17 (by norm_num)
  have hi17 : (843432309/5000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (866224961/5000000000) := imul_nn (843432309/5000000000) (866224961/5000000000) hp17 hs17 (by norm_num)
  have hS17 : (323292303/1250000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (928835509/2500000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (1997617347/10000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (3202020247/10000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (1377667/8388608) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (2818265/16777216) := rpow_mid 18 (by norm_num) rp199 rp200 h1 h2
  have hx18r : (1285131542854163971/32000000000000000) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (4116322939009097999/102400000000000000) := imul_nn (1285131542854163971/32000000000000000) (4116322939009097999/102400000000000000) hT hL18 (by norm_num)
  have hx18 := ared 6 (1290401/524288) (1310559/524288) hx18r (by norm_num)
  have hd18 := dtrig _ (635/256) (10079/524288) (by norm_num) hx18
  have hc18r : (-1001382963/1250000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7773530757/10000000000) := cos_encl2 _ (635/256) (isub (-1001382963/1250000000) (-7773530757/10000000000) (imul_py (-1578605297/2000000000) (-986445997/1250000000) pt161.1 hd18.1 (by norm_num)) (imul_px (-118037219/10000000000) (118037219/10000000000) pt161.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18r : (5987171953/10000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (196618133/312500000) := sin_encl2 _ (635/256) (iadd (5987171953/10000000000) (196618133/312500000) (imul_nn (1534727203/2500000000) (6140043397/10000000000) pt161.2 hd18.1 (by norm_num)) (imul_nx (-151736859/10000000000) (151736859/10000000000) pt161.1 hd18.2 (by norm_num)) (by norm_num))
  have hc18 : (-1001382963/1250000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-7773530757/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc18r; exact hc18r
  have hs18 : (5987171953/10000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (196618133/312500000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs18r; exact hs18r
  have hr18 : (-672855987/5000000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-1276652431/10000000000) := imul_px (-672855987/5000000000) (-1276652431/10000000000) hp18 hc18 (by norm_num)
  have hi18 : (491638733/5000000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (211380769/2000000000) := imul_nn (491638733/5000000000) (211380769/2000000000) hp18 hs18 (by norm_num)
  have hS18 : (24812529/200000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (487737921/2000000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (2980894813/10000000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (1064731023/2500000000) := SI_step 17 hI17 hi18 (by norm_num)
  have e1 := imul_py (-186712173/2000000000) (-232617459/5000000000) hM hS18 (by norm_num)
  have e2 := imul_nn (10354534033/2500000000) (59231901813/10000000000) hT hI18 (by norm_num)
  have e3 := icmul (-6055703883/2500000000) (-11489871879/5000000000) (((18:ℕ)):ℝ) (by positivity) hr18 (by norm_num)
  have hPR : (3252351947/2000000000) ≤ PRe 18 σ t ∧ PRe 18 σ t ≤ (35786923137/10000000000) := iadd (3252351947/2000000000) (35786923137/10000000000) (iadd (40484575267/10000000000) (11753333379/2000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (17237922979/10000000000) (33916599619/10000000000) hT hS18 (by norm_num)
  have f2 := imul_py (-1630369379/10000000000) (-558917777/5000000000) hM hI18 (by norm_num)
  have f3 := icmul (4424748597/2500000000) (1902426921/1000000000) (((18:ℕ)):ℝ) (by positivity) hi18 (by norm_num)
  have hPI : (-668510677/10000000000) ≤ PIm 18 σ t ∧ PIm 18 σ t ≤ (1784797461/1000000000) := isub (-668510677/10000000000) (1784797461/1000000000) (isub (18355758533/10000000000) (17773484499/5000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (79/128) ≤ σ ∧ σ ≤ (5/8) := ⟨h1, h2⟩
  have h2s : (15/64) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/4) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (478744661/10000000000) (257577683/5000000000) hM hr18 (by norm_num)
  have u2 := imul_nn (6831089739/5000000000) (7349558647/5000000000) hT hi18 (by norm_num)
  have hY := iadd (14140924139/10000000000) (760713633/500000000) u1 u2 (by norm_num)
  have v1 := imul_px (-18715778397/10000000000) (-17738487097/10000000000) hT hr18 (by norm_num)
  have v2 := imul_py (-101149001/2500000000) (-368729049/10000000000) hM hi18 (by norm_num)
  have hYI := isub (-4586762337/2500000000) (-17333891093/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-245/1024) (-237/1024) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-484159474969/2500000000) (-1932894439697/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (32565307617/10000000000) (3476928711/1000000000) hT h2s (by norm_num)
  have g1 := imul_nx (24676343853/1000000000) (260615681117/10000000000) hw hr18 (by norm_num)
  have g2 := imul_nn (640414663/2000000000) (918694831/2500000000) hwi hi18 (by norm_num)
  have hZ := iadd (49993102369/2000000000) (264290460441/10000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-23394723/50000000) (-4157457913/10000000000) hwi hr18 (by norm_num)
  have g4 := imul_py (-51171001069/2500000000) (-190057154671/10000000000) hw hi18 (by norm_num)
  have hZI := isub (185378210071/10000000000) (200526546363/10000000000) g3 g4 (by norm_num)
  have hPR2 : (1962374229/2000000000) ≤ PRe2 18 σ t ∧ PRe2 18 σ t ≤ (5988005603/2000000000) := PRe2_encl 18 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (8856667323/10000000000) ≤ PIm2 18 σ t ∧ PIm2 18 σ t ≤ (1117994517/400000000) := PIm2_encl 18 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (1962374229/2000000000)^2 ≤ PRe2 18 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (8856667323/10000000000)^2 ≤ PIm2 18 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 18 σ t (79/128) (5/8) (28483/2048) (2818265/16777216) (1962374229/2000000000) (8856667323/10000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp18.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile7 (σ t : ℝ) (h1 : (39/64) ≤ σ) (h2 : σ ≤ (79/128)) (h3 : (28483/2048) ≤ t) (h4 : t ≤ (56993/4096)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (28483/2048) ≤ t ∧ t ≤ (56993/4096) := ⟨h3, h4⟩
  have hM : (-25/64) ≤ σ - 1 ∧ σ - 1 ≤ (-49/128) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (5468873/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5498571/8388608) := rpow_mid 2 (by norm_num) rp115 rp116 h1 h2
  have hx2r : (9871455571931197881/1024000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (19752268630851806081/2048000000000000000) := imul_nn (9871455571931197881/1024000000000000000) (19752268630851806081/2048000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (879993/262144) (881287/262144) hx2r (by norm_num)
  have hd2 := dtrig _ (215/64) (647/262144) (by norm_num) hx2
  have hc2r : (-2442280697/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2439606903/2500000000) := cos_encl2 _ (215/64) (isub (-2442280697/2500000000) (-2439606903/2500000000) (imul_py (-976379007/1000000000) (-976376033/1000000000) pt45.1 hd2.1 (by norm_num)) (imul_nx (-2666359/5000000000) (2666359/5000000000) pt45.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-1092373479/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-133534011/625000000) := sin_encl2 _ (215/64) (iadd (-1092373479/5000000000) (-133534011/625000000) (imul_py (-1080324429/5000000000) (-540160569/2500000000) pt45.2 hd2.1 (by norm_num)) (imul_nx (-240981/100000000) (240981/100000000) pt45.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-2442280697/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-2439606903/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-1092373479/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-133534011/625000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-6403471859/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-3180956917/5000000000) := imul_px (-6403471859/10000000000) (-3180956917/5000000000) hp2 hc2 (by norm_num)
  have hi2 : (-1432059559/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-1392899603/10000000000) := imul_px (-1432059559/10000000000) (-1392899603/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (3596528141/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (1819043083/5000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-1432059559/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-1392899603/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (8516213/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4294813/8388608) := rpow_mid 3 (by norm_num) rp118 rp119 h1 h2
  have hx3r : (15645886909053615487/1024000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (62613210168112260007/4096000000000000000) := imul_nn (15645886909053615487/1024000000000000000) (62613210168112260007/4096000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (1422161/524288) (1426095/524288) hx3r (by norm_num)
  have hd3 := dtrig _ (5563/2048) (1967/524288) (by norm_num) hx3
  have hc3r : (-9124694699/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-28417727/31250000) := cos_encl2 _ (5563/2048) (isub (-9124694699/10000000000) (-28417727/31250000) (imul_py (-364368629/400000000) (-4554575807/5000000000) pt48.1 hd3.1 (by norm_num)) (imul_px (-7739487/5000000000) (7739487/5000000000) pt48.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (818318193/2000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (4159971091/10000000000) := sin_encl2 _ (5563/2048) (iadd (818318193/2000000000) (4159971091/10000000000) (imul_nn (4125766509/10000000000) (4125795547/10000000000) pt48.2 hd3.1 (by norm_num)) (imul_nx (-4271943/1250000000) (4271943/1250000000) pt48.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-9124694699/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-28417727/31250000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (818318193/2000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (4159971091/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-4671675851/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-1154000359/2500000000) := imul_px (-4671675851/10000000000) (-1154000359/2500000000) hp3 hc3 (by norm_num)
  have hi3 : (259614439/1250000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (2129828683/10000000000) := imul_nn (259614439/1250000000) (2129828683/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (-107514771/1000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-97791527/1000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (644855953/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (18423227/250000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (891345/2097152) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (3604207/8388608) := rpow_mid 4 (by norm_num) rp121 rp122 h1 h2
  have hx4r : (19742911143875640357/1024000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (3950453726167830727/204800000000000000) := imul_nn (19742911143875640357/1024000000000000000) (3950453726167830727/204800000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (28203/65536) (28821/65536) hx4r (by norm_num)
  have hd4 := dtrig _ (891/2048) (309/65536) (by norm_num) hx4
  have hc4r : (361939233/400000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (181766507/200000000) := cos_encl2 _ (891/2048) (isub (361939233/400000000) (181766507/200000000) (imul_nn (9068352687/10000000000) (566778343/625000000) pt51.1 hd4.1 (by norm_num)) (imul_px (-9935931/5000000000) (9935931/5000000000) pt51.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (2085915539/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (170295713/400000000) := sin_encl2 _ (891/2048) (iadd (2085915539/5000000000) (170295713/400000000) (imul_nn (4214588527/10000000000) (263414711/625000000) pt51.2 hd4.1 (by norm_num)) (imul_px (-42757449/10000000000) (42757449/10000000000) pt51.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (361939233/400000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (181766507/200000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (2085915539/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (170295713/400000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (1922921691/5000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (976211007/2500000000) := imul_nn (1922921691/5000000000) (976211007/2500000000) hp4 hc4 (by norm_num)
  have hi4 : (886569207/5000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (1829209927/10000000000) := imul_nn (886569207/5000000000) (1829209927/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (346336959/1250000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (1463464379/5000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (2417994367/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (2566139007/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (3106663/8388608) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (6291949/16777216) := rpow_mid 5 (by norm_num) rp124 rp125 h1 h2
  have hx5r : (45841620059833895661/2048000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (9172669494340738507/409600000000000000) := imul_nn (45841620059833895661/2048000000000000000) (9172669494340738507/409600000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3705715/1048576) (3717261/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (7249/2048) (5773/1048576) (by norm_num) hx5
  have hc5r : (-9239878241/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1839413273/2000000000) := cos_encl2 _ (7249/2048) (isub (-9239878241/10000000000) (-1839413273/2000000000) (imul_py (-115231777/125000000) (-4609201223/5000000000) pt54.1 hd5.1 (by norm_num)) (imul_nx (-21336081/10000000000) (21336081/10000000000) pt54.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-3926121683/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-95613911/250000000) := sin_encl2 _ (7249/2048) (iadd (-3926121683/10000000000) (-95613911/250000000) (imul_py (-3875368429/10000000000) (-1937654847/5000000000) pt54.2 hd5.1 (by norm_num)) (imul_nx (-25376627/5000000000) (25376627/5000000000) pt54.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-9239878241/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-1839413273/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-3926121683/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-95613911/250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-27072077/78125000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-212879373/625000000) := imul_px (-27072077/78125000) (-212879373/625000000) hp5 hc5 (by norm_num)
  have hi5 : (-1472411001/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-708199023/5000000000) := imul_px (-1472411001/10000000000) (-708199023/5000000000) hp5 hs5 (by norm_num)
  have hS5 : (-86816273/1250000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-47914121/1000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (472791683/5000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (1149740961/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (86751/262144) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (2815167/8388608) := rpow_mid 6 (by norm_num) rp127 rp128 h1 h2
  have hx6r : (51034684961996087443/2048000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (20423549485953052477/819200000000000000) := imul_nn (51034684961996087443/2048000000000000000) (20423549485953052477/819200000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (1591141/262144) (1594267/262144) hx6r (by norm_num)
  have hd6 := dtrig _ (12443/2048) (1563/262144) (by norm_num) hx6
  have hc6r : (1221628647/1250000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4898884989/5000000000) := cos_encl2 _ (12443/2048) (isub (1221628647/1250000000) (4898884989/5000000000) (imul_nn (305791019/312500000) (4892743273/5000000000) pt57.1 hd6.1 (by norm_num)) (imul_nx (-1535429/1250000000) (1535429/1250000000) pt57.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-1059251607/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2001777173/10000000000) := sin_encl2 _ (12443/2048) (iadd (-1059251607/5000000000) (-2001777173/10000000000) (imul_py (-257519813/1250000000) (-2060121883/10000000000) pt57.2 hd6.1 (by norm_num)) (imul_px (-5834471/1000000000) (5834471/1000000000) pt57.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (1221628647/1250000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (4898884989/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-1059251607/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-2001777173/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (3234176841/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (3288073387/10000000000) := imul_nn (3234176841/10000000000) (3288073387/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (-710957091/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-331222861/5000000000) := imul_px (-710957091/10000000000) (-331222861/5000000000) hp6 hs6 (by norm_num)
  have hS6 : (2539646657/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (2808932177/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (9385051/400000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (487295239/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (2524095/8388608) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (5125527/16777216) := rpow_mid 7 (by norm_num) rp130 rp131 h1 h2
  have hx7r : (55425358775515877057/2048000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (27725814281290058643/1024000000000000000) := imul_nn (55425358775515877057/2048000000000000000) (27725814281290058643/1024000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (2024191/1048576) (2038017/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (3967/2048) (6913/1048576) (by norm_num) hx7
  have hc7r : (-1821199687/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3519209947/10000000000) := cos_encl2 _ (3967/2048) (isub (-1821199687/5000000000) (-3519209947/10000000000) (imul_py (-3580843571/10000000000) (-14323063/40000000) pt60.1 hd7.1 (by norm_num)) (imul_px (-61555803/10000000000) (61555803/10000000000) pt60.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (9313081859/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (936049999/1000000000) := sin_encl2 _ (3967/2048) (iadd (9313081859/10000000000) (936049999/1000000000) (imul_nn (2334172367/2500000000) (9336892381/10000000000) pt60.2 hd7.1 (by norm_num)) (imul_nx (-23607609/10000000000) (23607609/10000000000) pt60.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-1821199687/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-3519209947/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (9313081859/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (936049999/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-139096501/1250000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-8272771/78125000) := imul_px (-139096501/1250000000) (-8272771/78125000) hp7 hc7 (by norm_num)
  have hi7 : (280226509/1000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (2859681573/10000000000) := imul_nn (280226509/1000000000) (2859681573/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (1426874649/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (1750017489/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (607378273/2000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (836744203/2500000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (36319/131072) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (4724977/16777216) := rpow_mid 8 (by norm_num) rp133 rp134 h1 h2
  have hx8r : (59228733431640137183/2048000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (118513611785009673911/4096000000000000000) := imul_nn (59228733431640137183/2048000000000000000) (118513611785009673911/4096000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (3971519/1048576) (3985985/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (7771/2048) (7233/1048576) (by norm_num) hx8
  have hc8r : (-159710281/200000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1975380691/2500000000) := cos_encl2 _ (7771/2048) (isub (-159710281/200000000) (-1975380691/2500000000) (imul_py (-79436129/100000000) (-3971711957/5000000000) pt63.1 hd8.1 (by norm_num)) (imul_nx (-838023/200000000) (838023/200000000) pt63.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-6129250327/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-188109903/312500000) := sin_encl2 _ (7771/2048) (iadd (-6129250327/10000000000) (-188109903/312500000) (imul_py (-607445587/1000000000) (-6074311353/10000000000) pt63.2 hd8.1 (by norm_num)) (imul_nx (-54794457/10000000000) (54794457/10000000000) pt63.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-159710281/200000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-1975380691/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-6129250327/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-188109903/312500000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-2248964919/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-2189448587/10000000000) := imul_px (-2248964919/10000000000) (-2189448587/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (-863092149/5000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-333591971/2000000000) := imul_px (-863092149/5000000000) (-333591971/2000000000) hp8 hs8 (by norm_num)
  have hS8 : (-82209027/1000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-219715549/5000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (1310707067/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (1679016957/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (4322879/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (4397731/16777216) := rpow_mid 9 (by norm_num) rp136 rp137 h1 h2
  have hx9r : (15645886909060223543/512000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (125226420336173967223/4096000000000000000) := imul_nn (15645886909060223543/512000000000000000) (125226420336173967223/4096000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (177787/32768) (178277/32768) hx9r (by norm_num)
  have hd9 := dtrig _ (11127/2048) (245/32768) (by norm_num) hx9
  have hc9r : (3271435723/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (6655407351/10000000000) := cos_encl2 _ (11127/2048) (isub (3271435723/5000000000) (6655407351/10000000000) (imul_nn (6599047169/10000000000) (1649807907/2500000000) pt66.1 hd9.1 (by norm_num)) (imul_nx (-56175723/10000000000) (56175723/10000000000) pt66.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-7562672127/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-93297247/125000000) := sin_encl2 _ (11127/2048) (iadd (-7562672127/10000000000) (-93297247/125000000) (imul_py (-1878332737/2500000000) (-7513120939/10000000000) pt66.2 hd9.1 (by norm_num)) (imul_px (-49341179/10000000000) (49341179/10000000000) pt66.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (3271435723/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (6655407351/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-7562672127/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-93297247/125000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (6743441/40000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (218068743/1250000000) := imul_nn (6743441/40000000) (218068743/1250000000) hp9 hc9 (by norm_num)
  have hi9 : (-1982366899/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-60098277/312500000) := imul_px (-1982366899/10000000000) (-60098277/312500000) hp9 hs9 (by norm_num)
  have hS9 : (43188499/500000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (652559423/5000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-83957479/1250000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-244127907/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (4050719/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (1031063/4194304) := rpow_mid 10 (by norm_num) rp139 rp140 h1 h2
  have hx10r : (6558453120372275213/204800000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (65615616102530250717/2048000000000000000) := imul_nn (6558453120372275213/204800000000000000) (65615616102530250717/2048000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (19907/32768) (20413/32768) hx10r (by norm_num)
  have hd10 := dtrig _ (315/512) (253/32768) (by norm_num) hx10
  have hc10r : (8121577143/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (4105471721/5000000000) := cos_encl2 _ (315/512) (isub (8121577143/10000000000) (4105471721/5000000000) (imul_nn (4083069293/5000000000) (8166381999/10000000000) pt69.1 hd10.1 (by norm_num)) (imul_px (-44561443/10000000000) (44561443/10000000000) pt69.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (5708275143/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (5834551583/10000000000) := sin_encl2 _ (315/512) (iadd (5708275143/10000000000) (5834551583/10000000000) (imul_nn (1442831837/2500000000) (2885749689/5000000000) pt69.2 hd10.1 (by norm_num)) (imul_px (-12610441/2000000000) (12610441/2000000000) pt69.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (8121577143/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (4105471721/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (5708275143/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (5834551583/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (490221781/2500000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (1009225843/5000000000) := imul_nn (490221781/2500000000) (1009225843/5000000000) hp10 hc10 (by norm_num)
  have hi10 : (689107733/5000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (717138083/5000000000) := imul_nn (689107733/5000000000) (717138083/5000000000) hp10 hs10 (by norm_num)
  have hS10 : (176541069/625000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (830892633/2500000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (353277817/5000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (1190148259/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (3819311/16777216) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (972885/4194304) := rpow_mid 11 (by norm_num) rp141 rp142 h1 h2
  have hx11r : (34149625527544656311/1024000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (136663245282648396159/4096000000000000000) := imul_nn (34149625527544656311/1024000000000000000) (136663245282648396159/4096000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (1013613/524288) (1022099/524288) hx11r (by norm_num)
  have hd11 := dtrig _ (497/256) (4243/524288) (by norm_num) hx11
  have hc11r : (-3697274401/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-221642953/625000000) := cos_encl2 _ (497/256) (isub (-3697274401/10000000000) (-221642953/625000000) (imul_py (-14147813/39062500) (-3621721521/10000000000) pt72.1 hd11.1 (by norm_num)) (imul_px (-75434273/10000000000) (75434273/10000000000) pt72.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (1858289957/2000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1870075453/2000000000) := sin_encl2 _ (497/256) (iadd (1858289957/2000000000) (1870075453/2000000000) (imul_nn (1165095113/1250000000) (4660533073/5000000000) pt72.2 hd11.1 (by norm_num)) (imul_nx (-29311119/10000000000) (29311119/10000000000) pt72.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-3697274401/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-221642953/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (1858289957/2000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (1870075453/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-857597067/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-403653797/5000000000) := imul_px (-857597067/10000000000) (-403653797/5000000000) hp11 hc11 (by norm_num)
  have hi11 : (528796559/2500000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (2168856093/10000000000) := imul_nn (528796559/2500000000) (2168856093/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (1967060037/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (1258131469/5000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (282174187/1000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (52484443/156250000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (3619615/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (230661/1048576) := rpow_mid 12 (by norm_num) rp144 rp145 h1 h2
  have hx12r : (70777596105884915429/2048000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (141622284691418378749/4096000000000000000) := imul_nn (70777596105884915429/2048000000000000000) (141622284691418378749/4096000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (1648069/524288) (1656891/524288) hx12r (by norm_num)
  have hd12 := dtrig _ (6455/2048) (4411/524288) (by norm_num) hx12
  have hc12r : (-5000168403/5000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-624891003/625000000) := cos_encl2 _ (6455/2048) (isub (-5000168403/5000000000) (-624891003/625000000) (imul_py (-4999736689/5000000000) (-2499779869/2500000000) pt75.1 hd12.1 (by norm_num)) (imul_nx (-215857/2500000000) (215857/2500000000) pt75.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-186755069/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-18493999/10000000000) := sin_encl2 _ (6455/2048) (iadd (-186755069/10000000000) (-18493999/10000000000) (imul_py (-102626351/10000000000) (-102622717/10000000000) pt75.2 hd12.1 (by norm_num)) (imul_nx (-42064359/5000000000) (42064359/5000000000) pt75.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-5000168403/5000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-624891003/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-186755069/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-18493999/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-439965761/2000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-539270603/2500000000) := imul_px (-439965761/2000000000) (-539270603/2500000000) hp12 hc12 (by norm_num)
  have hi12 : (-8216307/2000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-3990003/10000000000) := imul_px (-8216307/2000000000) (-3990003/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (-909253/39062500) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (179590263/5000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (556132067/2000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (3355014349/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (1722573/8388608) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (878721/4194304) := rpow_mid 13 (by norm_num) rp147 rp148 h1 h2
  have hx13r : (73057452548550241317/2048000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (14618415872985627299/409600000000000000) := imul_nn (73057452548550241317/2048000000000000000) (14618415872985627299/409600000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (4463425/1048576) (4481215/1048576) hx13r (by norm_num)
  have hd13 := dtrig _ (8735/2048) (8895/1048576) (by norm_num) hx13
  have hc13r : (-1100345611/2500000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1062063997/2500000000) := cos_encl2 _ (8735/2048) (isub (-1100345611/2500000000) (-1062063997/2500000000) (imul_py (-2162448511/5000000000) (-432474141/1000000000) pt78.1 hd13.1 (by norm_num)) (imul_nx (-38242711/5000000000) (38242711/5000000000) pt78.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-141454321/156250000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2244844127/2500000000) := sin_encl2 _ (8735/2048) (iadd (-141454321/156250000) (-2244844127/2500000000) (imul_py (-2254097183/2500000000) (-28175201/31250000) pt78.2 hd13.1 (by norm_num)) (imul_nx (-9171953/2500000000) (9171953/2500000000) pt78.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-1100345611/2500000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-1062063997/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-141454321/156250000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-2244844127/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-922104641/10000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-436182681/5000000000) := imul_px (-922104641/10000000000) (-436182681/5000000000) hp13 hc13 (by norm_num)
  have hi13 : (-474162607/2500000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-368777073/2000000000) := imul_px (-474162607/2500000000) (-368777073/2000000000) hp13 hs13 (by norm_num)
  have hS13 : (-1154873409/10000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-128296209/2500000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (884009907/10000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (188891123/1250000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (205695/1048576) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (839921/4194304) := rpow_mid 14 (by norm_num) rp150 rp151 h1 h2
  have hx14r : (939603373992558457/25600000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (18800974298351668867/512000000000000000) := imul_nn (939603373992558457/25600000000000000) (18800974298351668867/512000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (346493/65536) (347651/65536) hx14r (by norm_num)
  have hd14 := dtrig _ (5423/1024) (579/65536) (by norm_num) hx14
  have hc14r : (2717808039/5000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (2791645307/5000000000) := cos_encl2 _ (5423/1024) (isub (2717808039/5000000000) (2791645307/5000000000) (imul_nn (2754672917/5000000000) (2754780429/5000000000) pt81.1 hd14.1 (by norm_num)) (imul_nx (-18432439/2500000000) (18432439/2500000000) pt81.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-8394018447/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1037042573/1250000000) := sin_encl2 _ (5423/1024) (iadd (-8394018447/10000000000) (-1037042573/1250000000) (imul_py (-2086335591/2500000000) (-8345016667/10000000000) pt81.2 hd14.1 (by norm_num)) (imul_px (-48676083/10000000000) (48676083/10000000000) pt81.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (2717808039/5000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (2791645307/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-8394018447/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-1037042573/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (133285409/1250000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (1118069419/10000000000) := imul_nn (133285409/1250000000) (1118069419/10000000000) hp14 hc14 (by norm_num)
  have hi14 : (-840462729/5000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-813730133/5000000000) := imul_px (-840462729/5000000000) (-813730133/5000000000) hp14 hs14 (by norm_num)
  have hS14 : (-88590137/10000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (604884583/10000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-796915551/10000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (-58165641/5000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (385/2048) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (3221363/16777216) := rpow_mid 15 (by norm_num) rp153 rp154 h1 h2
  have hx15r : (77133393877967501893/2048000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (602890254341676587/16000000000000000) := imul_nn (77133393877967501893/2048000000000000000) (602890254341676587/16000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 5 (6550307/1048576) (6569181/1048576) hx15r (by norm_num)
  have hd15 := dtrig _ (3203/512) (9437/1048576) (by norm_num) hx15
  have hc15r : (1998680577/2000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (124984071/125000000) := cos_encl2 _ (3203/512) (isub (1998680577/2000000000) (124984071/125000000) (imul_nn (1999172373/2000000000) (99962667/100000000) pt84.1 hd15.1 (by norm_num)) (imul_nx (-122949/500000000) (122949/500000000) pt84.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (-363189963/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-91624801/5000000000) := sin_encl2 _ (3203/512) (iadd (-363189963/10000000000) (-91624801/5000000000) (imul_py (-68306329/2500000000) (-273214249/10000000000) pt84.2 hd15.1 (by norm_num)) (imul_px (-89964647/10000000000) (89964647/10000000000) pt84.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (1998680577/2000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (124984071/125000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (-363189963/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (-91624801/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (234830329/1250000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (959918647/5000000000) := imul_nn (234830329/1250000000) (959918647/5000000000) hp15 hc15 (by norm_num)
  have hi15 : (-69735451/10000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (-34448777/10000000000) := imul_px (-69735451/10000000000) (-34448777/10000000000) hp15 hs15 (by norm_num)
  have hS15 : (358010499/2000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (2524721877/10000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-433325501/5000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-150780059/10000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (3030761/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (3097131/16777216) := rpow_mid 16 (by norm_num) rp156 rp157 h1 h2
  have hx16r : (39485822287764468343/1024000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (39504537261665711817/1024000000000000000) := imul_nn (39485822287764468343/1024000000000000000) (39504537261665711817/1024000000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (903093/1048576) (922699/1048576) hx16r (by norm_num)
  have hd16 := dtrig _ (1783/2048) (9803/1048576) (by norm_num) hx16
  have hc16r : (1592965581/2500000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (6515129119/10000000000) := cos_encl2 _ (1783/2048) (isub (1592965581/2500000000) (6515129119/10000000000) (imul_nn (257734197/400000000) (3221818259/5000000000) pt87.1 hd16.1 (by norm_num)) (imul_px (-71492601/10000000000) (71492601/10000000000) pt87.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (948327161/1250000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (7707432909/10000000000) := sin_encl2 _ (1783/2048) (iadd (948327161/1250000000) (7707432909/10000000000) (imul_nn (1911714501/2500000000) (7647192193/10000000000) pt87.2 hd16.1 (by norm_num)) (imul_px (-15060179/2500000000) (15060179/2500000000) pt87.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (1592965581/2500000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (6515129119/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (948327161/1250000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (7707432909/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (1151060571/10000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (601357471/5000000000) := imul_nn (1151060571/10000000000) (601357471/5000000000) hp16 hc16 (by norm_num)
  have hi16 : (171312867/1250000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (1422818267/10000000000) := imul_nn (171312867/1250000000) (1422818267/10000000000) hp16 hs16 (by norm_num)
  have hS16 : (1470556533/5000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (3727436819/10000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (251925967/5000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (19875597/156250000) := SI_step 15 hI15 hi16 (by norm_num)
  have e1 := imul_py (-182003751/1250000000) (-225178969/2000000000) hM hS16 (by norm_num)
  have e2 := imul_nn (7007429021/10000000000) (3539905937/2000000000) hT hI16 (by norm_num)
  have e3 := icmul (1151060571/625000000) (601357471/312500000) (((16:ℕ)):ℝ) (by positivity) hr16 (by norm_num)
  have hPR : (23968368149/10000000000) ≤ PRe 16 σ t ∧ PRe 16 σ t ≤ (4477134239/1250000000) := iadd (23968368149/10000000000) (4477134239/1250000000) (iadd (5551399013/10000000000) (414340871/250000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (8180832369/2000000000) (12966174721/2500000000) hT hS16 (by norm_num)
  have f2 := imul_py (-19875597/400000000) (-96440409/5000000000) hM hI16 (by norm_num)
  have f3 := icmul (171312867/78125000) (1422818267/625000000) (((16:ℕ)):ℝ) (by positivity) hi16 (by norm_num)
  have hPI : (18331950391/10000000000) ≤ PIm 16 σ t ∧ PIm 16 σ t ≤ (30433541833/10000000000) := isub (18331950391/10000000000) (30433541833/10000000000) (isub (41097042663/10000000000) (52361588809/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (39/64) ≤ σ ∧ σ ≤ (79/128) := ⟨h1, h2⟩
  have h2s : (7/32) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (15/64) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-18792421/400000000) (-220320187/5000000000) hM hr16 (by norm_num)
  have u2 := imul_nn (9530282013/5000000000) (19797529661/10000000000) hT hi16 (by norm_num)
  have hY := iadd (18590753501/10000000000) (19356889287/10000000000) u1 u2 (by norm_num)
  have v1 := imul_nn (16008622189/10000000000) (3346988901/2000000000) hT hr16 (by norm_num)
  have v2 := imul_py (-277894193/5000000000) (-104929131/2000000000) hM hi16 (by norm_num)
  have hYI := isub (4133316961/2500000000) (17290732891/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-75340271/312500000) (-2332763671/10000000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-969245090783/5000000000) (-1936578085421/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (1521156311/500000000) (32611656189/10000000000) hT h2s (by norm_num)
  have g1 := imul_py (-233145110629/10000000000) (-222911867679/10000000000) hw hr16 (by norm_num)
  have g2 := imul_nn (208474919/500000000) (928009203/2000000000) hwi hi16 (by norm_num)
  have hZ := iadd (-228975612249/10000000000) (-6820994427/312500000) g1 g2 (by norm_num)
  have g3 := imul_nn (3501886103/10000000000) (3922252619/10000000000) hwi hr16 (by norm_num)
  have g4 := imul_py (-137905962037/5000000000) (-132704297593/5000000000) hw hi16 (by norm_num)
  have hZI := isub (268910481289/10000000000) (279734176693/10000000000) g3 g4 (by norm_num)
  have hPR2 : (13097342191/10000000000) ≤ PRe2 16 σ t ∧ PRe2 16 σ t ≤ (12692432379/5000000000) := PRe2_encl 16 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (1385894921/1250000000) ≤ PIm2 16 σ t ∧ PIm2 16 σ t ≤ (5905964187/2500000000) := PIm2_encl 16 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (13097342191/10000000000)^2 ≤ PRe2 16 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (1385894921/1250000000)^2 ≤ PIm2 16 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 16 σ t (39/64) (79/128) (56993/4096) (3097131/16777216) (13097342191/10000000000) (1385894921/1250000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp16.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile8 (σ t : ℝ) (h1 : (39/64) ≤ σ) (h2 : σ ≤ (79/128)) (h3 : (56993/4096) ≤ t) (h4 : t ≤ (14255/1024)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (56993/4096) ≤ t ∧ t ≤ (14255/1024) := ⟨h3, h4⟩
  have hM : (-25/64) ≤ σ - 1 ∧ σ - 1 ≤ (-49/128) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (5468873/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5498571/8388608) := rpow_mid 2 (by norm_num) rp115 rp116 h1 h2
  have hx2r : (19752268630799942451/2048000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (988081305889468867/102400000000000000) := imul_nn (19752268630799942451/2048000000000000000) (988081305889468867/102400000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (3524763/1048576) (3529573/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (6889/2048) (2405/1048576) (by norm_num) hx2
  have hc2r : (-4879627391/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4874560563/5000000000) := cos_encl2 _ (6889/2048) (isub (-4879627391/5000000000) (-4874560563/5000000000) (imul_py (-9754200783/10000000000) (-78033401/80000000) pt93.1 hd2.1 (by norm_num)) (imul_nx (-5053999/10000000000) (5053999/10000000000) pt93.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-2225907243/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1090578617/5000000000) := sin_encl2 _ (6889/2048) (iadd (-2225907243/10000000000) (-1090578617/5000000000) (imul_py (-2203535137/10000000000) (-110176467/500000000) pt93.2 hd2.1 (by norm_num)) (imul_nx (-11186053/5000000000) (11186053/5000000000) pt93.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-4879627391/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-4874560563/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-2225907243/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-1090578617/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-6397003571/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-6355846559/10000000000) := imul_px (-6397003571/10000000000) (-6355846559/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (-1459039333/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-1421984661/10000000000) := imul_px (-1459039333/10000000000) (-1421984661/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (3602996429/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (3644153441/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-1459039333/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-1421984661/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (8516213/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4294813/8388608) := rpow_mid 3 (by norm_num) rp118 rp119 h1 h2
  have hx3r : (31306605084004237877/2048000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (3132143634995316149/204800000000000000) := imul_nn (31306605084004237877/2048000000000000000) (3132143634995316149/204800000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (356511/131072) (357473/131072) hx3r (by norm_num)
  have hd3 := dtrig _ (2789/1024) (481/131072) (by norm_num) hx3
  have hc3r : (-2288521177/2500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4562116233/5000000000) := cos_encl2 _ (2789/1024) (isub (-2288521177/2500000000) (-4562116233/5000000000) (imul_py (-9139189357/10000000000) (-9139127817/10000000000) pt94.1 hd3.1 (by norm_num)) (imul_px (-14895351/10000000000) (14895351/10000000000) pt94.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (2012700911/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (4092506031/10000000000) := sin_encl2 _ (2789/1024) (iadd (2012700911/5000000000) (4092506031/10000000000) (imul_nn (202947013/500000000) (4058967593/10000000000) pt94.2 hd3.1 (by norm_num)) (imul_nx (-16769219/5000000000) (16769219/5000000000) pt94.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-2288521177/2500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-4562116233/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (2012700911/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (4092506031/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-937344599/2000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-2315756891/5000000000) := imul_px (-937344599/2000000000) (-2315756891/5000000000) hp3 hc3 (by norm_num)
  have hi3 : (510829379/2500000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (2095287813/10000000000) := imul_nn (510829379/2500000000) (2095287813/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (-541863283/5000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-987360341/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (584278183/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (42081447/625000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (891345/2097152) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (3604207/8388608) := rpow_mid 4 (by norm_num) rp121 rp122 h1 h2
  have hx4r : (39504537261626386647/2048000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (197616261177767189/10240000000000000) := imul_nn (39504537261626386647/2048000000000000000) (197616261177767189/10240000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (230561/524288) (235359/524288) hx4r (by norm_num)
  have hd4 := dtrig _ (455/1024) (2399/524288) (by norm_num) hx4
  have hc4r : (9009199493/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (904863233/1000000000) := cos_encl2 _ (455/1024) (isub (9009199493/10000000000) (904863233/1000000000) (imul_nn (180577373/200000000) (9028963173/10000000000) pt95.1 hd4.1 (by norm_num)) (imul_px (-19669157/10000000000) (19669157/10000000000) pt95.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (2128612431/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (67810907/156250000) := sin_encl2 _ (455/1024) (iadd (2128612431/5000000000) (67810907/156250000) (imul_nn (2149269477/5000000000) (1074645989/2500000000) pt95.2 hd4.1 (by norm_num)) (imul_px (-10328523/2500000000) (10328523/2500000000) pt95.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (9009199493/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (904863233/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (2128612431/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (67810907/156250000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (1914573889/5000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (155511589/400000000) := imul_nn (1914573889/5000000000) (155511589/400000000) hp4 hc4 (by norm_num)
  have hi4 : (452358257/2500000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (372931741/2000000000) := imul_nn (452358257/2500000000) (372931741/2000000000) hp4 hs4 (by norm_num)
  have hS4 : (686355303/2500000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (362553673/1250000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (2393711211/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (2537961857/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (3106663/8388608) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (6291949/16777216) := rpow_mid 5 (by norm_num) rp124 rp125 h1 h2
  have hx5r : (91726694943303486831/4096000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (458850748835215649/20480000000000000) := imul_nn (91726694943303486831/4096000000000000000) (458850748835215649/20480000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3716509/1048576) (3727971/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (3635/1024) (5731/1048576) (by norm_num) hx5
  have hc5r : (-9200016931/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9156487111/10000000000) := cos_encl2 _ (3635/1024) (isub (-9200016931/10000000000) (-9156487111/10000000000) (imul_py (-1835664113/2000000000) (-9178183477/10000000000) pt96.1 hd5.1 (by norm_num)) (imul_nx (-10848183/5000000000) (10848183/5000000000) pt96.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-502481661/1250000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-979866409/2500000000) := sin_encl2 _ (3635/1024) (iadd (-502481661/1250000000) (-979866409/2500000000) (imul_py (-992422277/2500000000) (-496203727/1250000000) pt96.2 hd5.1 (by norm_num)) (imul_nx (-2508209/500000000) (2508209/500000000) pt96.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-9200016931/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-9156487111/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-502481661/1250000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-979866409/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-3450276693/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-1695520861/5000000000) := imul_px (-3450276693/10000000000) (-1695520861/5000000000) hp5 hc5 (by norm_num)
  have hi5 : (-1507563107/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-1451547011/10000000000) := imul_px (-1507563107/10000000000) (-1451547011/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (-704855481/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-245306169/5000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (110768513/1250000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (543207423/5000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (86751/262144) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (2815167/8388608) := rpow_mid 6 (by norm_num) rp127 rp128 h1 h2
  have hx6r : (102117747429661307153/4096000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (1021661249354344439/40960000000000000) := imul_nn (102117747429661307153/4096000000000000000) (1021661249354344439/40960000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (6376867/1048576) (6389341/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (12467/2048) (6237/1048576) (by norm_num) hx6
  have hc6r : (9797212001/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9590359/9765625) := cos_encl2 _ (12467/2048) (isub (9797212001/10000000000) (9590359/9765625) (imul_nn (9808783049/10000000000) (1226119571/1250000000) pt97.1 hd6.1 (by norm_num)) (imul_nx (-1446381/1250000000) (1446381/1250000000) pt97.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-2003690329/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1886967257/10000000000) := sin_encl2 _ (12467/2048) (iadd (-2003690329/10000000000) (-1886967257/10000000000) (imul_py (-972673/5000000) (-972655793/5000000000) pt97.2 hd6.1 (by norm_num)) (imul_px (-58344329/10000000000) (58344329/10000000000) pt97.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (9797212001/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (9590359/9765625) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-2003690329/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-1886967257/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (648435927/2000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (659142143/2000000000) := imul_nn (648435927/2000000000) (659142143/2000000000) hp6 hc6 (by norm_num)
  have hi6 : (-672426569/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-312225907/5000000000) := imul_px (-672426569/10000000000) (-312225907/5000000000) hp6 hs6 (by norm_num)
  have hS6 : (1268662077/5000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (2805098377/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (42744307/2000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (57745379/1250000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (2524095/8388608) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (5125527/16777216) := rpow_mid 7 (by norm_num) rp130 rp131 h1 h2
  have hx7r : (110903257125056222347/4096000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (1386947458739809401/51200000000000000) := imul_nn (110903257125056222347/4096000000000000000) (1386947458739809401/51200000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (2037641/1048576) (2051191/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (3993/2048) (6775/1048576) (by norm_num) hx7
  have hc7r : (-3759115019/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-909745239/2500000000) := cos_encl2 _ (3993/2048) (isub (-3759115019/10000000000) (-909745239/2500000000) (imul_py (-1849543297/5000000000) (-3699009381/10000000000) pt98.1 hd7.1 (by norm_num)) (imul_px (-2401137/400000000) (2401137/400000000) pt98.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (72395211/78125000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (2328645399/2500000000) := sin_encl2 _ (3993/2048) (iadd (72395211/78125000) (2328645399/2500000000) (imul_nn (4645243669/5000000000) (4645340633/5000000000) pt98.2 hd7.1 (by norm_num)) (imul_nx (-2390033/1000000000) (2390033/1000000000) pt98.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-3759115019/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-909745239/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (72395211/78125000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (2328645399/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-1148429247/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-218990651/2000000000) := imul_px (-1148429247/10000000000) (-218990651/2000000000) hp7 hc7 (by norm_num)
  have hi7 : (557654999/2000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (177853329/625000000) := imul_nn (557654999/2000000000) (177853329/625000000) hp7 hs7 (by norm_num)
  have hS7 : (1388894907/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (855072561/5000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (300199653/1000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (413452037/1250000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (36319/131072) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (4724977/16777216) := rpow_mid 8 (by norm_num) rp133 rp134 h1 h2
  have hx8r : (118513611784905604693/4096000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (5928487835331752677/204800000000000000) := imul_nn (118513611784905604693/4096000000000000000) (5928487835331752677/204800000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (996473/262144) (1000071/262144) hx8r (by norm_num)
  have hd8 := dtrig _ (7799/2048) (1799/262144) (by norm_num) hx8
  have hc8r : (-1580450417/2000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1563442121/2000000000) := cos_encl2 _ (7799/2048) (isub (-1580450417/2000000000) (-1563442121/2000000000) (imul_py (-7859823887/10000000000) (-7859638803/10000000000) pt99.1 hd8.1 (by norm_num)) (imul_nx (-21214099/5000000000) (21214099/5000000000) pt99.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-1559107001/2500000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-191512629/312500000) := sin_encl2 _ (7799/2048) (iadd (-1559107001/2500000000) (-191512629/312500000) (imul_py (-6182488859/10000000000) (-6182343273/10000000000) pt99.2 hd8.1 (by norm_num)) (imul_nx (-10787829/2000000000) (10787829/2000000000) pt99.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-1580450417/2000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-1563442121/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-1559107001/2500000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-191512629/312500000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-556378951/2500000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-541521591/2500000000) := imul_px (-556378951/2500000000) (-541521591/2500000000) hp8 hc8 (by norm_num)
  have hi8 : (-1756368809/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-1698131633/10000000000) := imul_px (-1756368809/10000000000) (-1698131633/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (-836620897/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-227970621/5000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (1245627721/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (1609484663/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (4322879/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (4397731/16777216) := rpow_mid 9 (by norm_num) rp136 rp137 h1 h2
  have hx9r : (31306605084017460253/1024000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (6264287269988103461/204800000000000000) := imul_nn (31306605084017460253/1024000000000000000) (6264287269988103461/204800000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (356511/65536) (357473/65536) hx9r (by norm_num)
  have hd9 := dtrig _ (2789/512) (481/65536) (by norm_num) hx9
  have hc9r : (1662580813/2500000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (6759408991/10000000000) := cos_encl2 _ (2789/512) (isub (1662580813/2500000000) (6759408991/10000000000) (imul_nn (268191033/400000000) (3352478209/5000000000) pt100.1 hd9.1 (by norm_num)) (imul_nx (-54452573/10000000000) (54452573/10000000000) pt100.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-7468345561/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7369723977/10000000000) := sin_encl2 _ (2789/512) (iadd (-7468345561/10000000000) (-7369723977/10000000000) (imul_py (-7419134683/10000000000) (-1483786971/2000000000) pt100.2 hd9.1 (by norm_num)) (imul_px (-24605439/5000000000) (24605439/5000000000) pt100.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (1662580813/2500000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (6759408991/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-7468345561/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-7369723977/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (1713546677/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (885905697/5000000000) := imul_nn (1713546677/10000000000) (885905697/5000000000) hp9 hc9 (by norm_num)
  have hi9 : (-195764153/1000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-949455053/5000000000) := imul_px (-195764153/1000000000) (-949455053/5000000000) hp9 hs9 (by norm_num)
  have hS9 : (43846289/500000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (164483769/1250000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-712013809/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-289425443/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (4050719/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (1031063/4194304) := rpow_mid 10 (by norm_num) rp139 rp140 h1 h2
  have hx10r : (13123123220495631823/409600000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (3282335050064284119/102400000000000000) := imul_nn (13123123220495631823/409600000000000000) (3282335050064284119/102400000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (163213/262144) (167283/262144) hx10r (by norm_num)
  have hd10 := dtrig _ (1291/2048) (2035/262144) (by norm_num) hx10
  have hc10r : (8032086797/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (4061923147/5000000000) := cos_encl2 _ (1291/2048) (isub (8032086797/10000000000) (4061923147/5000000000) (imul_nn (8077844843/10000000000) (1009761031/1250000000) pt101.1 hd10.1 (by norm_num)) (imul_px (-22879023/5000000000) (22879023/5000000000) pt101.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (5831558641/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (2978577589/5000000000) := sin_encl2 _ (1291/2048) (iadd (5831558641/10000000000) (2978577589/5000000000) (imul_nn (1178853621/2000000000) (2947222857/5000000000) pt101.2 hd10.1 (by norm_num)) (imul_px (-7838683/1250000000) (7838683/1250000000) pt101.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (8032086797/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (4061923147/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (5831558641/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (2978577589/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (969640213/5000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (1997041067/10000000000) := imul_nn (969640213/5000000000) (1997041067/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (1407981239/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (1464415143/10000000000) := imul_nn (1407981239/10000000000) (1464415143/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (1408103103/5000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (3312911219/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (69596743/1000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (11749897/100000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (3819311/16777216) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (972885/4194304) := rpow_mid 11 (by norm_num) rp141 rp142 h1 h2
  have hx11r : (68331622641272077981/2048000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (6836399422750698813/204800000000000000) := imul_nn (68331622641272077981/2048000000000000000) (6836399422750698813/204800000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (255475/131072) (257549/131072) hx11r (by norm_num)
  have hd11 := dtrig _ (501/256) (1037/131072) (by norm_num) hx11
  have hc11r : (-3840322347/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3693627253/10000000000) := cos_encl2 _ (501/256) (isub (-3840322347/10000000000) (-3693627253/10000000000) (imul_py (-3013627/8000000) (-75338317/200000000) pt102.1 hd11.1 (by norm_num)) (imul_px (-73288597/10000000000) (73288597/10000000000) pt102.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (92332459/100000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1161642871/1250000000) := sin_encl2 _ (501/256) (iadd (92332459/100000000) (1161642871/1250000000) (imul_nn (4631524737/5000000000) (4631669697/5000000000) pt102.2 hd11.1 (by norm_num)) (imul_nx (-14901787/5000000000) (14901787/5000000000) pt102.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-3840322347/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-3693627253/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (92332459/100000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (1161642871/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-89077759/1000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-840849351/10000000000) := imul_px (-89077759/1000000000) (-840849351/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (2101936199/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (2155580377/10000000000) := imul_nn (2101936199/10000000000) (2155580377/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (240678577/1250000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (618015467/2500000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (2797903629/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (3330570077/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (3619615/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (230661/1048576) := rpow_mid 12 (by norm_num) rp144 rp145 h1 h2
  have hx12r : (141622284691314081559/4096000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (7084468858548133943/204800000000000000) := imul_nn (141622284691314081559/4096000000000000000) (7084468858548133943/204800000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (3313211/1048576) (3330501/1048576) hx12r (by norm_num)
  have hd12 := dtrig _ (811/256) (8645/1048576) (by norm_num) hx12
  have hc12r : (-9998696039/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4997003819/5000000000) := cos_encl2 _ (811/256) (isub (-9998696039/10000000000) (-4997003819/5000000000) (imul_py (-999652171/1000000000) (-9996181967/10000000000) pt103.1 hd12.1 (by norm_num)) (imul_nx (-2174329/10000000000) (2174329/10000000000) pt103.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-346146851/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3626099/200000000) := sin_encl2 _ (811/256) (iadd (-346146851/10000000000) (-3626099/200000000) (imul_py (-263730383/10000000000) (-131860709/5000000000) pt103.2 hd12.1 (by norm_num)) (imul_nx (-20604117/2500000000) (20604117/2500000000) pt103.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-9998696039/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-4997003819/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-346146851/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-3626099/200000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-549866969/2500000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-431233167/2000000000) := imul_px (-549866969/2500000000) (-431233167/2000000000) hp12 hc12 (by norm_num)
  have hi12 : (-76143817/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-39115793/10000000000) := imul_px (-76143817/10000000000) (-39115793/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (-13701963/500000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (315896033/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (680439953/2500000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (822863571/2500000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (1722573/8388608) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (878721/4194304) := rpow_mid 13 (by norm_num) rp147 rp148 h1 h2
  have hx13r : (146184158729751918807/4096000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (731267061812538793/20480000000000000) := imul_nn (146184158729751918807/4096000000000000000) (731267061812538793/20480000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (2240577/524288) (2249663/524288) hx13r (by norm_num)
  have hd13 := dtrig _ (4385/1024) (4543/524288) (by norm_num) hx13
  have hc13r : (-4248941079/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4091270949/10000000000) := cos_encl2 _ (4385/1024) (isub (-4248941079/10000000000) (-4091270949/10000000000) (imul_py (-4170184293/10000000000) (-834005547/2000000000) pt104.1 hd13.1 (by norm_num)) (imul_nx (-39378393/5000000000) (39378393/5000000000) pt104.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-4562557653/5000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1810500817/2000000000) := sin_encl2 _ (4385/1024) (iadd (-4562557653/5000000000) (-1810500817/2000000000) (imul_py (-1817796061/2000000000) (-4544319543/5000000000) pt104.2 hd13.1 (by norm_num)) (imul_nx (-36135001/10000000000) (36135001/10000000000) pt104.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-4248941079/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-4091270949/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-4562557653/5000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-1810500817/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-178033531/2000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-420064501/5000000000) := imul_px (-178033531/2000000000) (-420064501/5000000000) hp13 hc13 (by norm_num)
  have hi13 : (-955871397/5000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-116181367/625000000) := imul_px (-955871397/5000000000) (-116181367/625000000) hp13 hs13 (by norm_num)
  have hS13 : (-232841383/2000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-524232969/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (405008509/5000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (358138103/2500000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (205695/1048576) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (839921/4194304) := rpow_mid 14 (by norm_num) rp150 rp151 h1 h2
  have hx14r : (1880097429833861747/51200000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (940494055841956169/25600000000000000) := imul_nn (1880097429833861747/51200000000000000) (940494055841956169/25600000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (5562405/1048576) (5580763/1048576) hx14r (by norm_num)
  have hd14 := dtrig _ (5441/1024) (9179/1048576) (by norm_num) hx14
  have hc14r : (223319467/400000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (5727591833/10000000000) := cos_encl2 _ (5441/1024) (isub (223319467/400000000) (5727591833/10000000000) (imul_nn (353448807/625000000) (1413849399/2500000000) pt105.1 hd14.1 (by norm_num)) (imul_nx (-72194237/10000000000) (72194237/10000000000) pt105.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-4148358203/5000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2049347061/2500000000) := sin_encl2 _ (5441/1024) (iadd (-4148358203/5000000000) (-2049347061/2500000000) (imul_py (-8247210319/10000000000) (-8246894331/10000000000) pt105.2 hd14.1 (by norm_num)) (imul_px (-49506087/10000000000) (49506087/10000000000) pt105.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (223319467/400000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (5727591833/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-4148358203/5000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-2049347061/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (1095192379/10000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (573483069/5000000000) := imul_nn (1095192379/10000000000) (573483069/5000000000) hp14 hc14 (by norm_num)
  have hi14 : (-830720227/5000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-1608049177/10000000000) := imul_px (-830720227/5000000000) (-1608049177/10000000000) hp14 hs14 (by norm_num)
  have hS14 : (-8626817/1250000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (622733169/10000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-212855859/2500000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (-35099353/2000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (385/2048) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (3221363/16777216) := rpow_mid 15 (by norm_num) rp153 rp154 h1 h2
  have hx15r : (154339905111364738103/4096000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (30158793450566209/800000000000000) := imul_nn (154339905111364738103/4096000000000000000) (30158793450566209/800000000000000) hT hL15 (by norm_num)
  have hx15 := ared 5 (6568597/1048576) (6587755/1048576) hx15r (by norm_num)
  have hd15 := dtrig _ (803/128) (9579/1048576) (by norm_num) hx15
  have hc15r : (2499554297/2500000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (10000415379/10000000000) := cos_encl2 _ (803/128) (isub (2499554297/2500000000) (10000415379/10000000000) (imul_nn (9999107661/10000000000) (4999762453/5000000000) pt106.1 hd15.1 (by norm_num)) (imul_nx (-890473/10000000000) (890473/10000000000) pt106.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (-47206163/2500000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6124337/10000000000) := sin_encl2 _ (803/128) (iadd (-47206163/2500000000) (-6124337/10000000000) (imul_py (-97476529/10000000000) (-4873623/500000000) pt106.2 hd15.1 (by norm_num)) (imul_px (-91348123/10000000000) (91348123/10000000000) pt106.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (2499554297/2500000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (10000415379/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (-47206163/2500000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (-6124337/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (117471729/625000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (192016173/1000000000) := imul_nn (117471729/625000000) (192016173/1000000000) hp15 hc15 (by norm_num)
  have hi15 : (-18127941/5000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (-1151303/10000000000) := imul_px (-18127941/5000000000) (-1151303/10000000000) hp15 hs15 (by norm_num)
  have hS15 : (226316641/1250000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (2542894899/10000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-443839659/5000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-44162017/2500000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (3030761/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (3097131/16777216) := rpow_mid 16 (by norm_num) rp156 rp157 h1 h2
  have hx16r : (79009074523279161053/2048000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (1976162611777041819/51200000000000000) := imul_nn (79009074523279161053/2048000000000000000) (1976162611777041819/51200000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (922245/1048576) (941435/1048576) hx16r (by norm_num)
  have hd16 := dtrig _ (455/512) (9595/1048576) (by norm_num) hx16
  have hc16r : (6233141819/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (6375464631/10000000000) := cos_encl2 _ (455/512) (isub (6233141819/10000000000) (6375464631/10000000000) (imul_nn (3152085627/5000000000) (1576108799/2500000000) pt107.1 hd16.1 (by norm_num)) (imul_px (-14205887/2000000000) (14205887/2000000000) pt107.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (616347/800000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (7820040013/10000000000) := sin_encl2 _ (455/512) (iadd (616347/800000) (7820040013/10000000000) (imul_nn (7762026267/10000000000) (3881175623/5000000000) pt107.2 hd16.1 (by norm_num)) (imul_px (-57688767/10000000000) (57688767/10000000000) pt107.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (6233141819/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (6375464631/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (616347/800000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (7820040013/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (1126001067/10000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (294233101/2500000000) := imul_nn (1126001067/10000000000) (294233101/2500000000) hp16 hc16 (by norm_num)
  have hi16 : (139176879/1000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (1443605921/10000000000) := imul_nn (139176879/1000000000) (1443605921/10000000000) hp16 hs16 (by norm_num)
  have hS16 : (587306839/2000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (3719827303/10000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (3938199/78125000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (1266957853/10000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have e1 := imul_py (-1453057541/10000000000) (-281035499/2500000000) hM hS16 (by norm_num)
  have e2 := imul_nn (7014055487/10000000000) (17637191597/10000000000) hT hI16 (by norm_num)
  have e3 := icmul (1126001067/625000000) (294233101/156250000) (((16:ℕ)):ℝ) (by positivity) hr16 (by norm_num)
  have hPR : (11788507509/5000000000) ≤ PRe 16 σ t ∧ PRe 16 σ t ≤ (7068793613/2000000000) := iadd (11788507509/5000000000) (7068793613/2000000000) (iadd (2780498973/5000000000) (16513049601/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (40859837249/10000000000) (51783338091/10000000000) hT hS16 (by norm_num)
  have f2 := imul_py (-123726353/2500000000) (-192971751/10000000000) hM hI16 (by norm_num)
  have f3 := icmul (139176879/62500000) (1443605921/625000000) (((16:ℕ)):ℝ) (by positivity) hi16 (by norm_num)
  have hPI : (2244389283/1250000000) ≤ PIm 16 σ t ∧ PIm 16 σ t ≤ (30009942863/10000000000) := isub (2244389283/1250000000) (30009942863/10000000000) (isub (41052809/10000000) (52278243503/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (39/64) ≤ σ ∧ σ ≤ (79/128) := ⟨h1, h2⟩
  have h2s : (7/32) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (15/64) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-459739221/10000000000) (-431047283/10000000000) hM hr16 (by norm_num)
  have u2 := imul_nn (4841374429/2500000000) (20096291411/10000000000) hT hi16 (by norm_num)
  have hY := iadd (3781151699/2000000000) (614538879/312500000) u1 u2 (by norm_num)
  have v1 := imul_nn (15667524123/10000000000) (1023997279/625000000) hT hr16 (by norm_num)
  have v2 := imul_py (-563908563/10000000000) (-532786489/10000000000) hM hi16 (by norm_num)
  have hYI := isub (4050077653/2500000000) (16947865027/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-75340271/312500000) (-2332763671/10000000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-121270313859/625000000) (-484603014141/2500000000) hm hsq (by norm_num)
  have hwi := imul_nn (1902346611/625000000) (32627105713/10000000000) hT h2s (by norm_num)
  have g1 := imul_py (-228363139239/10000000000) (-218265404397/10000000000) hw hr16 (by norm_num)
  have g2 := imul_nn (33889621/80000000) (47100683/100000000) hwi hi16 (by norm_num)
  have hZ := iadd (-112063468307/5000000000) (-213555336097/10000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (1713635451/5000000000) (3839989797/10000000000) hwi hr16 (by norm_num)
  have g4 := imul_py (-140053234503/5000000000) (-33722767531/1250000000) hw hi16 (by norm_num)
  have hZI := isub (5464188223/200000000) (283946458803/10000000000) g3 g4 (by norm_num)
  have hPR2 : (12577065159/10000000000) ≤ PRe2 16 σ t ∧ PRe2 16 σ t ≤ (24778821443/10000000000) := PRe2_encl 16 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (10904147433/10000000000) ≤ PIm2 16 σ t ∧ PIm2 16 σ t ≤ (5847168841/2500000000) := PIm2_encl 16 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (12577065159/10000000000)^2 ≤ PRe2 16 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (10904147433/10000000000)^2 ≤ PIm2 16 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 16 σ t (39/64) (79/128) (14255/1024) (3097131/16777216) (12577065159/10000000000) (10904147433/10000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp16.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile9 (σ t : ℝ) (h1 : (79/128) ≤ σ) (h2 : σ ≤ (5/8)) (h3 : (28483/2048) ≤ t) (h4 : t ≤ (14255/1024)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (28483/2048) ≤ t ∧ t ≤ (14255/1024) := ⟨h3, h4⟩
  have hM : (-49/128) ≤ σ - 1 ∧ σ - 1 ≤ (-3/8) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2719669/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (10937751/16777216) := rpow_mid 2 (by norm_num) rp167 rp168 h1 h2
  have hx2r : (9871455571931197881/1024000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (988081305889468867/102400000000000000) := imul_nn (9871455571931197881/1024000000000000000) (988081305889468867/102400000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (3519659/1048576) (3529557/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (1721/512) (4949/1048576) (by norm_num) hx2
  have hc2r : (-4884919553/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1949831011/2000000000) := cos_encl2 _ (1721/512) (isub (-4884919553/5000000000) (-1949831011/2000000000) (imul_py (-1219943929/1250000000) (-9759442729/10000000000) pt201.1 hd2.1 (by norm_num)) (imul_nx (-5143837/5000000000) (5143837/5000000000) pt201.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-556444279/2500000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2133627859/10000000000) := sin_encl2 _ (1721/512) (iadd (-556444279/2500000000) (-2133627859/10000000000) (imul_py (-2179714627/10000000000) (-544922587/2500000000) pt201.2 hd2.1 (by norm_num)) (imul_nx (-46062489/10000000000) (46062489/10000000000) pt201.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-4884919553/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-1949831011/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-556444279/2500000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-2133627859/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-3184678181/5000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-3160771701/5000000000) := imul_px (-3184678181/5000000000) (-3160771701/5000000000) hp2 hc2 (by norm_num)
  have hi2 : (-90692177/625000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-691743081/5000000000) := imul_px (-90692177/625000000) (-691743081/5000000000) hp2 hs2 (by norm_num)
  have hS2 : (1815321819/5000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (1839228299/5000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-90692177/625000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-691743081/5000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (8443431/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4258109/8388608) := rpow_mid 3 (by norm_num) rp169 rp170 h1 h2
  have hx3r : (15645886909053615487/1024000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (3132143634995316149/204800000000000000) := imul_nn (15645886909053615487/1024000000000000000) (3132143634995316149/204800000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (177787/65536) (178757/65536) hx3r (by norm_num)
  have hd3 := dtrig _ (5571/2048) (485/65536) (by norm_num) hx3
  have hc3r : (-4577766007/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-36378973/40000000) := cos_encl2 _ (5571/2048) (isub (-4577766007/5000000000) (-36378973/40000000) (imul_py (-365010503/400000000) (-9125012689/10000000000) pt202.1 hd3.1 (by norm_num)) (imul_px (-30269439/10000000000) (30269439/10000000000) pt202.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (2011268829/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (1039428227/2500000000) := sin_encl2 _ (5571/2048) (iadd (2011268829/5000000000) (1039428227/2500000000) (imul_nn (25562933/62500000) (2045090643/5000000000) pt202.2 hd3.1 (by norm_num)) (imul_nx (-33765811/5000000000) (33765811/5000000000) pt202.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-4577766007/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-36378973/40000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (2011268829/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (1039428227/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-2323702173/5000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-2288545283/5000000000) := imul_px (-2323702173/5000000000) (-2288545283/5000000000) hp3 hc3 (by norm_num)
  have hi3 : (2024413297/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (2110480637/10000000000) := imul_nn (2024413297/10000000000) (2110480637/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (-254190177/2500000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-56164623/625000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (114667693/2000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (29079779/400000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (1763487/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (7130765/16777216) := rpow_mid 4 (by norm_num) rp171 rp172 h1 h2
  have hx4r : (19742911143875640357/1024000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (197616261177767189/10240000000000000) := imul_nn (19742911143875640357/1024000000000000000) (197616261177767189/10240000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (225773/524288) (235539/524288) hx4r (by norm_num)
  have hd4 := dtrig _ (901/2048) (4883/524288) (by norm_num) hx4
  have hc4r : (1801541697/2000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9087431481/10000000000) := cos_encl2 _ (901/2048) (isub (1801541697/2000000000) (9087431481/10000000000) (imul_nn (361894951/400000000) (9047766191/10000000000) pt203.1 hd4.1 (by norm_num)) (imul_px (-3966529/1000000000) (3966529/1000000000) pt203.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (4174412677/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4343131641/10000000000) := sin_encl2 _ (901/2048) (iadd (4174412677/10000000000) (4343131641/10000000000) (imul_nn (2129339901/5000000000) (1064716129/2500000000) pt203.2 hd4.1 (by norm_num)) (imul_px (-674137/80000000) (674137/80000000) pt203.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (1801541697/2000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (9087431481/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (4174412677/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (4343131641/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (1183523/3125000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (3862401149/10000000000) := imul_nn (1183523/3125000) (3862401149/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (1755123731/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (922973487/5000000000) := imul_nn (1755123731/10000000000) (922973487/5000000000) hp4 hs4 (by norm_num)
  have hS4 : (692628223/2500000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (2963767181/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (582115549/2500000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (2572941449/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (6135691/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (6213331/16777216) := rpow_mid 5 (by norm_num) rp173 rp174 h1 h2
  have hx5r : (45841620059833895661/2048000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (458850748835215649/20480000000000000) := imul_nn (45841620059833895661/2048000000000000000) (458850748835215649/20480000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3705245/1048576) (3727971/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (7259/2048) (11363/1048576) (by norm_num) hx5
  have hc5r : (-4620996373/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4578243191/5000000000) := cos_encl2 _ (7259/2048) (isub (-4620996373/5000000000) (-4578243191/5000000000) (imul_py (-2299877411/2500000000) (-2299742371/2500000000) pt204.1 hd5.1 (by norm_num)) (imul_nx (-21241551/5000000000) (21241551/5000000000) pt204.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-4020025883/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3820412859/10000000000) := sin_encl2 _ (7259/2048) (iadd (-4020025883/10000000000) (-3820412859/10000000000) (imul_py (-784066893/2000000000) (-3920104277/10000000000) pt204.2 hd5.1 (by norm_num)) (imul_nx (-49845709/5000000000) (49845709/5000000000) pt204.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-4620996373/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-4578243191/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-4020025883/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-3820412859/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-1711355449/5000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-1674335333/5000000000) := imul_px (-1711355449/5000000000) (-1674335333/5000000000) hp5 hc5 (by norm_num)
  have hi5 : (-744395001/5000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-10915507/78125000) := imul_px (-744395001/5000000000) (-10915507/78125000) hp5 hs5 (by norm_num)
  have hS5 : (-326099003/5000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-76980697/2000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (419836097/5000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (1175756553/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (5474887/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (5552069/16777216) := rpow_mid 6 (by norm_num) rp175 rp176 h1 h2
  have hx6r : (51034684961996087443/2048000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (1021661249354344439/40960000000000000) := imul_nn (51034684961996087443/2048000000000000000) (1021661249354344439/40960000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (1591141/262144) (1597339/262144) hx6r (by norm_num)
  have hd6 := dtrig _ (12455/2048) (3099/262144) (by norm_num) hx6
  have hc6r : (9773028691/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9821066177/10000000000) := cos_encl2 _ (12455/2048) (isub (9773028691/10000000000) (9821066177/10000000000) (imul_nn (1224588141/1250000000) (489869487/500000000) pt205.1 hd6.1 (by norm_num)) (imul_nx (-23676437/10000000000) (23676437/10000000000) pt205.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-1059304447/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-94341221/500000000) := sin_encl2 _ (12455/2048) (iadd (-1059304447/5000000000) (-94341221/500000000) (imul_py (-250348329/1250000000) (-1001323341/5000000000) pt205.2 hd6.1 (by norm_num)) (imul_px (-57911131/5000000000) (57911131/5000000000) pt205.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (9773028691/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (9821066177/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-1059304447/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-94341221/500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (3189219697/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (3250076597/10000000000) := imul_nn (3189219697/10000000000) (3250076597/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (-87638667/1250000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-12314499/200000000) := imul_px (-87638667/1250000000) (-12314499/200000000) hp6 hs6 (by norm_num)
  have hS6 : (2537021691/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (358146639/1250000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (69281429/5000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (560031603/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (2486013/8388608) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (5048195/16777216) := rpow_mid 7 (by norm_num) rp177 rp178 h1 h2
  have hx7r : (55425358775515877057/2048000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (1386947458739809401/51200000000000000) := imul_nn (55425358775515877057/2048000000000000000) (1386947458739809401/51200000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (2024191/1048576) (2051329/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (995/512) (13569/1048576) (by norm_num) hx7
  have hc7r : (-752113007/2000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1759603513/5000000000) := cos_encl2 _ (995/512) (isub (-752113007/2000000000) (-1759603513/5000000000) (imul_py (-227502401/625000000) (-727946729/2000000000) pt206.1 hd7.1 (by norm_num)) (imul_px (-120526619/10000000000) (120526619/10000000000) pt206.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (1853218211/2000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (2340269511/2500000000) := sin_encl2 _ (995/512) (iadd (1853218211/2000000000) (2340269511/2500000000) (imul_nn (9313194633/10000000000) (4656987233/5000000000) pt206.2 hd7.1 (by norm_num)) (imul_nx (-23551789/5000000000) (23551789/5000000000) pt206.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-752113007/2000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-1759603513/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (1853218211/2000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (2340269511/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-1131538487/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-521468783/5000000000) := imul_px (-1131538487/10000000000) (-521468783/5000000000) hp7 hc7 (by norm_num)
  have hi7 : (274606023/1000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (70417743/250000000) := imul_nn (274606023/1000000000) (70417743/250000000) hp7 hs7 (by norm_num)
  have hS7 : (351370801/2500000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (911117773/5000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (180288943/625000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (3376741323/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (2286959/8388608) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (4648837/16777216) := rpow_mid 8 (by norm_num) rp179 rp180 h1 h2
  have hx8r : (59228733431640137183/2048000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (5928487835331752677/204800000000000000) := imul_nn (59228733431640137183/2048000000000000000) (5928487835331752677/204800000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (3971519/1048576) (4000321/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (7785/2048) (14401/1048576) (by norm_num) hx8
  have hc8r : (-7986072593/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7816988223/10000000000) := cos_encl2 _ (7785/2048) (isub (-7986072593/10000000000) (-7816988223/10000000000) (imul_py (-7901903021/10000000000) (-1580231559/2000000000) pt207.1 hd8.1 (by norm_num)) (imul_nx (-21042393/2500000000) (21042393/2500000000) pt207.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-311856961/500000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-601951391/1000000000) := sin_encl2 _ (7785/2048) (iadd (-311856961/500000000) (-601951391/1000000000) (imul_py (-6128615559/10000000000) (-6128037571/10000000000) pt207.2 hd8.1 (by norm_num)) (imul_nx (-108523661/10000000000) (108523661/10000000000) pt207.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-7986072593/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-7816988223/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-311856961/500000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-601951391/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-276609881/1250000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-2131120153/10000000000) := imul_px (-276609881/1250000000) (-2131120153/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (-345652623/2000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-1641080559/10000000000) := imul_px (-345652623/2000000000) (-1641080559/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (-201848961/2500000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-308884607/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (1156359973/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (433915191/2500000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (4249307/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (1080721/4194304) := rpow_mid 9 (by norm_num) rp181 rp182 h1 h2
  have hx9r : (15645886909060223543/512000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (6264287269988103461/204800000000000000) := imul_nn (15645886909060223543/512000000000000000) (6264287269988103461/204800000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (355551/65536) (357473/65536) hx9r (by norm_num)
  have hd9 := dtrig _ (11141/2048) (961/65536) (by norm_num) hx9
  have hc9r : (102190837/156250000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (270397873/400000000) := cos_encl2 _ (11141/2048) (isub (102190837/156250000) (270397873/400000000) (imul_nn (1329944539/2000000000) (3325218849/5000000000) pt208.1 hd9.1 (by norm_num)) (imul_nx (-109509127/10000000000) (109509127/10000000000) pt208.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-1513112763/2000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7369720911/10000000000) := sin_encl2 _ (11141/2048) (iadd (-1513112763/2000000000) (-7369720911/10000000000) (imul_py (-933505477/1250000000) (-746724091/1000000000) pt208.2 hd9.1 (by norm_num)) (imul_px (-97519999/10000000000) (97519999/10000000000) pt208.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (102190837/156250000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (270397873/400000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-1513112763/2000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-7369720911/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (414123763/2500000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (108862169/625000000) := imul_nn (414123763/2500000000) (108862169/625000000) hp9 hc9 (by norm_num)
  have hi9 : (-487343293/2500000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-1866591373/10000000000) := imul_px (-487343293/2500000000) (-1866591373/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (106137401/1250000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (1432910097/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-793013199/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-130930609/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (1989251/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (1012681/4194304) := rpow_mid 10 (by norm_num) rp183 rp184 h1 h2
  have hx10r : (6558453120372275213/204800000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (3282335050064284119/102400000000000000) := imul_nn (6558453120372275213/204800000000000000) (3282335050064284119/102400000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (637289/1048576) (669335/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (319/512) (16023/1048576) (by norm_num) hx10
  have hc10r : (8030930373/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1026276037/1250000000) := cos_encl2 _ (319/512) (isub (8030930373/10000000000) (1026276037/1250000000) (imul_nn (8120095267/10000000000) (4060521701/5000000000) pt209.1 hd10.1 (by norm_num)) (imul_px (-44582447/5000000000) (44582447/5000000000) pt209.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (5710345783/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (5959217877/10000000000) := sin_encl2 _ (319/512) (iadd (5710345783/10000000000) (5959217877/10000000000) (imul_nn (5834441203/10000000000) (5835122457/10000000000) pt209.2 hd10.1 (by norm_num)) (imul_px (-6204771/500000000) (6204771/500000000) pt209.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (8030930373/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (1026276037/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (5710345783/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (5959217877/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (1904432329/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (79291553/400000000) := imul_nn (1904432329/10000000000) (79291553/400000000) hp10 hc10 (by norm_num)
  have hi10 : (1354135401/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (57552211/400000000) := imul_nn (1354135401/10000000000) (57552211/400000000) hp10 hs10 (by norm_num)
  have hS10 : (2753531537/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (1707599461/5000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (280561101/5000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (653937333/5000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (937107/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (954829/4194304) := rpow_mid 11 (by norm_num) rp185 rp186 h1 h2
  have hx11r : (34149625527544656311/1024000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (6836399422750698813/204800000000000000) := imul_nn (34149625527544656311/1024000000000000000) (6836399422750698813/204800000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (1013613/524288) (1030291/524288) hx11r (by norm_num)
  have hd11 := dtrig _ (499/256) (8339/524288) (by norm_num) hx11
  have hc11r : (-480293777/1250000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3546281831/10000000000) := cos_encl2 _ (499/256) (isub (-480293777/1250000000) (-3546281831/10000000000) (imul_py (-3694549687/10000000000) (-92352059/250000000) pt210.1 hd11.1 (by norm_num)) (imul_px (-147800529/10000000000) (147800529/10000000000) pt210.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (4616273861/5000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (9351249571/10000000000) := sin_encl2 _ (499/256) (iadd (4616273861/5000000000) (9351249571/10000000000) (imul_nn (464565547/500000000) (9292486353/10000000000) pt210.2 hd11.1 (by norm_num)) (imul_nx (-29381609/5000000000) (29381609/5000000000) pt210.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-480293777/1250000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-3546281831/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (4616273861/5000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (9351249571/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-874707083/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-198080869/2500000000) := imul_px (-874707083/10000000000) (-198080869/2500000000) hp11 hc11 (by norm_num)
  have hi11 : (2062770151/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (1064401183/5000000000) := imul_nn (2062770151/10000000000) (1064401183/5000000000) hp11 hs11 (by norm_num)
  have hS11 : (939412227/5000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (1311437723/5000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (2623892353/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (429584629/1250000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (443753/2097152) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (904905/4194304) := rpow_mid 12 (by norm_num) rp187 rp188 h1 h2
  have hx12r : (70777596105884915429/2048000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (7084468858548133943/204800000000000000) := imul_nn (70777596105884915429/2048000000000000000) (7084468858548133943/204800000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (3295803/1048576) (3330501/1048576) hx12r (by norm_num)
  have hd12 := dtrig _ (6471/2048) (17349/1048576) (by norm_num) hx12
  have hc12r : (-625084807/625000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1249250937/1250000000) := cos_encl2 _ (6471/2048) (isub (-625084807/625000000) (-1249250937/1250000000) (imul_py (-499918323/500000000) (-2499249487/2500000000) pt211.1 hd12.1 (by norm_num)) (imul_nx (-747613/2500000000) (747613/2500000000) pt211.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-8654231/250000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-95579/62500000) := sin_encl2 _ (6471/2048) (iadd (-8654231/250000000) (-95579/62500000) (imul_py (-18074331/1000000000) (-18071857/1000000000) pt211.2 hd12.1 (by norm_num)) (imul_nx (-16542593/1000000000) (16542593/1000000000) pt211.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-625084807/625000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-1249250937/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-8654231/250000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-95579/62500000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-269719299/1250000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-2114711193/10000000000) := imul_px (-269719299/1250000000) (-2114711193/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (-37342343/5000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-323589/1000000000) := imul_px (-37342343/5000000000) (-323589/1000000000) hp12 hs12 (by norm_num)
  have hS12 : (-139464969/5000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (508164253/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (2549207667/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (1716720571/5000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (3376797/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (3445151/16777216) := rpow_mid 13 (by norm_num) rp189 rp190 h1 h2
  have hx13r : (73057452548550241317/2048000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (731267061812538793/20480000000000000) := imul_nn (73057452548550241317/2048000000000000000) (731267061812538793/20480000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (2231577/524288) (2249447/524288) hx13r (by norm_num)
  have hd13 := dtrig _ (547/128) (8935/524288) (by norm_num) hx13
  have hc13r : (-2202085533/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4095023397/10000000000) := cos_encl2 _ (547/128) (isub (-2202085533/5000000000) (-4095023397/10000000000) (imul_py (-4249905813/10000000000) (-84985773/200000000) pt212.1 hd13.1 (by norm_num)) (imul_nx (-154265253/10000000000) (154265253/10000000000) pt212.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-2281101323/2500000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4489117817/5000000000) := sin_encl2 _ (547/128) (iadd (-2281101323/2500000000) (-4489117817/5000000000) (imul_py (-9051977717/10000000000) (-9050663209/10000000000) pt212.2 hd13.1 (by norm_num)) (imul_nx (-2897103/400000000) (2897103/400000000) pt212.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-2202085533/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-4095023397/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-2281101323/2500000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-4489117817/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-904383323/10000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-412108383/5000000000) := imul_px (-904383323/10000000000) (-412108383/5000000000) hp13 hc13 (by norm_num)
  have hi13 : (-468417317/2500000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-28235539/156250000) := imul_px (-468417317/2500000000) (-28235539/156250000) hp13 hs13 (by norm_num)
  have hS13 : (-1183313261/10000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-316052513/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (675538399/10000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (813183323/5000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (3223959/16777216) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (3291125/16777216) := rpow_mid 14 (by norm_num) rp191 rp192 h1 h2
  have hx14r : (939603373992558457/25600000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (940494055841956169/25600000000000000) := imul_nn (939603373992558457/25600000000000000) (940494055841956169/25600000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (5544079/1048576) (5580657/1048576) hx14r (by norm_num)
  have hd14 := dtrig _ (679/128) (18289/1048576) (by norm_num) hx14
  have hc14r : (5437138517/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1145480403/2000000000) := cos_encl2 _ (679/128) (isub (5437138517/10000000000) (1145480403/2000000000) (imul_nn (5581845681/10000000000) (5582694851/10000000000) pt213.1 hd14.1 (by norm_num)) (imul_nx (-36176791/2500000000) (36176791/2500000000) pt213.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-8393968751/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2049490711/2500000000) := sin_encl2 _ (679/128) (iadd (-8393968751/10000000000) (-2049490711/2500000000) (imul_py (-1659319357/2000000000) (-829533481/1000000000) pt213.2 hd14.1 (by norm_num)) (imul_px (-48685983/5000000000) (48685983/5000000000) pt213.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (5437138517/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (1145480403/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-8393968751/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-2049490711/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (1044816473/10000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (70220217/625000000) := imul_nn (1044816473/10000000000) (70220217/625000000) hp14 hc14 (by norm_num)
  have hi14 : (-1646614099/10000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-196918071/1250000000) := imul_px (-1646614099/10000000000) (-196918071/1250000000) hp14 hs14 (by norm_num)
  have hS14 : (-34624197/2500000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (807470959/10000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-9710757/100000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (25511039/5000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (3087895/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (3153925/16777216) := rpow_mid 15 (by norm_num) rp193 rp194 h1 h2
  have hx15r : (77133393877967501893/2048000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (30158793450566209/800000000000000) := imul_nn (77133393877967501893/2048000000000000000) (30158793450566209/800000000000000) hT hL15 (by norm_num)
  have hx15 := ared 5 (6550165/1048576) (6587755/1048576) hx15r (by norm_num)
  have hd15 := dtrig _ (6415/1024) (18795/1048576) (by norm_num) hx15
  have hc15r : (4996676713/5000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (2500401097/2500000000) := cos_encl2 _ (6415/1024) (isub (4996676713/5000000000) (2500401097/2500000000) (imul_nn (4998337921/5000000000) (2499570493/2500000000) pt214.1 hd15.1 (by norm_num)) (imul_nx (-207651/625000000) (207651/625000000) pt214.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (-45571297/1250000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-611601/1000000000) := sin_encl2 _ (6415/1024) (iadd (-45571297/1250000000) (-611601/1000000000) (imul_py (-92679041/5000000000) (-11583019/625000000) pt214.2 hd15.1 (by norm_num)) (imul_px (-89606147/5000000000) (89606147/5000000000) pt214.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (4996676713/5000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (2500401097/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (-45571297/1250000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (-611601/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (459826381/2500000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (9400937/50000000) := imul_nn (459826381/2500000000) (9400937/50000000) hp15 hc15 (by norm_num)
  have hi15 : (-17133767/2500000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (-1125669/10000000000) := imul_px (-17133767/2500000000) (-1125669/10000000000) hp15 hs15 (by norm_num)
  have hS15 : (53150273/312500000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (2687658359/10000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-64975673/625000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (49896409/10000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (1482909/8388608) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (1515383/8388608) := rpow_mid 16 (by norm_num) rp195 rp196 h1 h2
  have hx16r : (39485822287764468343/1024000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (1976162611777041819/51200000000000000) := imul_nn (39485822287764468343/1024000000000000000) (1976162611777041819/51200000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (902789/1048576) (941435/1048576) hx16r (by norm_num)
  have hd16 := dtrig _ (1801/2048) (19323/1048576) (by norm_num) hx16
  have hc16r : (6233134747/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (6518136337/10000000000) := cos_encl2 _ (1801/2048) (isub (6233134747/10000000000) (6518136337/10000000000) (imul_nn (6375094227/10000000000) (6376176857/10000000000) pt215.1 hd16.1 (by norm_num)) (imul_px (-3548987/250000000) (3548987/250000000) pt215.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (7584722397/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (156420577/200000000) := sin_encl2 _ (1801/2048) (iadd (7584722397/10000000000) (156420577/200000000) (imul_nn (7702221621/10000000000) (3851764813/5000000000) pt215.2 hd16.1 (by norm_num)) (imul_px (-14687403/1250000000) (14687403/1250000000) pt215.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (6233134747/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (6518136337/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (7584722397/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (156420577/200000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (1101871921/10000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (1177486539/10000000000) := imul_nn (1101871921/10000000000) (1177486539/10000000000) hp16 hc16 (by norm_num)
  have hi16 : (1340800893/10000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (282570223/2000000000) := imul_nn (1340800893/10000000000) (282570223/2000000000) hp16 hs16 (by norm_num)
  have hS16 : (2802680657/10000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (1932572449/5000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (2409521/80000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (365686881/2500000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (2855545/16777216) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (729865/4194304) := rpow_mid 17 (by norm_num) rp197 rp198 h1 h2
  have hx17r : (20174603919681606577/512000000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (8077491243906823461/204800000000000000) := imul_nn (20174603919681606577/512000000000000000) (8077491243906823461/204800000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (27925/16384) (28539/16384) hx17r (by norm_num)
  have hd17 := dtrig _ (3529/2048) (307/16384) (by norm_num) hx17
  have hc17r : (-425700791/2500000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1332121517/10000000000) := cos_encl2 _ (3529/2048) (isub (-425700791/2500000000) (-1332121517/10000000000) (imul_py (-30351911/200000000) (-1517329131/10000000000) pt216.1 hd17.1 (by norm_num)) (imul_px (-92603807/5000000000) (92603807/5000000000) pt216.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (394160113/400000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (9912610801/10000000000) := sin_encl2 _ (3529/2048) (iadd (394160113/400000000) (9912610801/10000000000) (imul_nn (9882439217/10000000000) (9884174409/10000000000) pt216.2 hd17.1 (by norm_num)) (imul_nx (-3554549/1250000000) (3554549/1250000000) pt216.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (-425700791/2500000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-1332121517/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (394160113/400000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (9912610801/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (-1157463/39062500) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-226732071/10000000000) := imul_px (-1157463/39062500) (-226732071/10000000000) hp17 hc17 (by norm_num)
  have hi17 : (1677188187/10000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (1724926873/10000000000) := imul_nn (1677188187/10000000000) (1724926873/10000000000) hp17 hs17 (by norm_num)
  have hS17 : (2506370129/10000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (3638412827/10000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (247297289/1250000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (3187674397/10000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (1377667/8388608) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (2818265/16777216) := rpow_mid 18 (by norm_num) rp199 rp200 h1 h2
  have hx18r : (10290807347516208149/256000000000000000) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (412022494088225903/10240000000000000) := imul_nn (10290807347516208149/256000000000000000) (412022494088225903/10240000000000000) hT hL18 (by norm_num)
  have hx18 := ared 6 (1310379/524288) (1330517/524288) hx18r (by norm_num)
  have hd18 := dtrig _ (2579/1024) (10069/524288) (by norm_num) hx18
  have hc18r : (-8233158069/10000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8007535027/10000000000) := cos_encl2 _ (2579/1024) (isub (-8233158069/10000000000) (-8007535027/10000000000) (imul_py (-4060547693/5000000000) (-811959771/1000000000) pt217.1 hd18.1 (by norm_num)) (imul_px (-112062683/10000000000) (112062683/10000000000) pt217.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18r : (2839003811/5000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (5991016503/10000000000) := sin_encl2 _ (2579/1024) (iadd (2839003811/5000000000) (5991016503/10000000000) (imul_nn (2916987009/5000000000) (5835050107/10000000000) pt217.2 hd18.1 (by norm_num)) (imul_nx (-38991599/2500000000) (38991599/2500000000) pt217.1 hd18.2 (by norm_num)) (by norm_num))
  have hc18 : (-8233158069/10000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-8007535027/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc18r; exact hc18r
  have hs18 : (2839003811/5000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (5991016503/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs18r; exact hs18r
  have hr18 : (-1383019759/10000000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-1315083117/10000000000) := imul_px (-1383019759/10000000000) (-1315083117/10000000000) hp18 hc18 (by norm_num)
  have hi18 : (93250319/1000000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (1006381043/10000000000) := imul_nn (93250319/1000000000) (1006381043/10000000000) hp18 hs18 (by norm_num)
  have hS18 : (112335037/1000000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (232332971/1000000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (1455440751/5000000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (52425693/125000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (2663781/16777216) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (681443/4194304) := rpow_mid 19 (by norm_num) rp219 rp220 h1 h2
  have hx19r : (83866455443570908017/2048000000000000000) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (1049324441200759367/25600000000000000) := imul_nn (83866455443570908017/2048000000000000000) (1049324441200759367/25600000000000000) hT hL19 (by norm_num)
  have hx19 := ared 6 (1704399/524288) (1724977/524288) hx19r (by norm_num)
  have hd19 := dtrig _ (3349/1024) (10289/524288) (by norm_num) hx19
  have hc19r : (-9942248637/10000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2472470137/2500000000) := cos_encl2 _ (3349/1024) (isub (-9942248637/10000000000) (-2472470137/2500000000) (imul_py (-9917019427/10000000000) (-4957554879/5000000000) pt218.1 hd19.1 (by norm_num)) (imul_nx (-2522921/1000000000) (2522921/1000000000) pt218.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19r : (-1480202427/10000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-272679401/2500000000) := sin_encl2 _ (3349/1024) (iadd (-1480202427/10000000000) (-272679401/2500000000) (imul_py (-257116759/2000000000) (-321334059/2500000000) pt218.2 hd19.1 (by norm_num)) (imul_nx (-24327329/1250000000) (24327329/1250000000) pt218.1 hd19.2 (by norm_num)) (by norm_num))
  have hc19 : (-9942248637/10000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-2472470137/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc19r; exact hc19r
  have hs19 : (-1480202427/10000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-272679401/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs19r; exact hs19r
  have hr19 : (-1615303931/10000000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-1570253127/10000000000) := imul_px (-1615303931/10000000000) (-1570253127/10000000000) hp19 hc19 (by norm_num)
  have hi19 : (-240486523/10000000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-173177291/10000000000) := imul_px (-240486523/10000000000) (-173177291/10000000000) hp19 hs19 (by norm_num)
  have hS19 : (-491953561/10000000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (753076583/10000000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (2670394979/10000000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (4020878149/10000000000) := SI_step 18 hI18 hi19 (by norm_num)
  have hL20 := logb20
  have hp20 : (2579739/16777216) ≤ (((20:ℕ)):ℝ)^(-σ) ∧ (((20:ℕ)):ℝ)^(-σ) ≤ (2640833/16777216) := rpow_mid 20 (by norm_num) rp222 rp223 h1 h2
  have hx20r : (85327442347611494667/2048000000000000000) ≤ t * Real.log (((20:ℕ)):ℝ) ∧ t * Real.log (((20:ℕ)):ℝ) ≤ (8540832711904982837/204800000000000000) := imul_nn (85327442347611494667/2048000000000000000) (8540832711904982837/204800000000000000) hT hL20 (by norm_num)
  have hx20 := ared 6 (129911/32768) (131209/32768) hx20r (by norm_num)
  have hd20 := dtrig _ (255/64) (649/32768) (by norm_num) hx20
  have hc20r : (-6801734479/10000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1300945649/2000000000) := cos_encl2 _ (255/64) (isub (-6801734479/10000000000) (-1300945649/2000000000) (imul_py (-6653883899/10000000000) (-266103153/400000000) pt221.1 hd20.1 (by norm_num)) (imul_nx (-7392529/500000000) (7392529/500000000) pt221.2 hd20.2 (by norm_num)) (by norm_num))
  have hs20r : (-1519351939/2000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1832930777/2500000000) := sin_encl2 _ (255/64) (iadd (-1519351939/2000000000) (-1832930777/2500000000) (imul_py (-7464973481/10000000000) (-3731754661/5000000000) pt221.2 hd20.1 (by norm_num)) (imul_nx (-65893107/5000000000) (65893107/5000000000) pt221.1 hd20.2 (by norm_num)) (by norm_num))
  have hc20 : (-6801734479/10000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ≤ (-1300945649/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc20r; exact hc20r
  have hs20 : (-1519351939/2000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ≤ (-1832930777/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs20r; exact hs20r
  have hr20 : (-42825329/400000000) ≤ rr 20 σ t ∧ rr 20 σ t ≤ (-1000195809/10000000000) := imul_px (-42825329/400000000) (-1000195809/10000000000) hp20 hc20 (by norm_num)
  have hi20 : (-239154979/2000000000) ≤ ii 20 σ t ∧ ii 20 σ t ≤ (-5636791/50000000) := imul_px (-239154979/2000000000) (-5636791/50000000) hp20 hs20 (by norm_num)
  have hS20 : (-781293393/5000000000) ≤ SR 20 σ t ∧ SR 20 σ t ≤ (-123559613/5000000000) := SR_step 19 hS19 hr20 (by norm_num)
  have hI20 : (368655021/2500000000) ≤ SI 20 σ t ∧ SI 20 σ t ≤ (2893519949/10000000000) := SI_step 19 hI19 hi20 (by norm_num)
  have hL21 := logb21
  have hp21 : (625565/4194304) ≤ (((21:ℕ)):ℝ)^(-σ) ∧ (((21:ℕ)):ℝ)^(-σ) ≤ (2562495/16777216) := rpow_mid 21 (by norm_num) rp225 rp226 h1 h2
  have hx21r : (86717132593649426323/2048000000000000000) ≤ t * Real.log (((21:ℕ)):ℝ) ∧ t * Real.log (((21:ℕ)):ℝ) ≤ (54249584187200227/1280000000000000) := imul_nn (86717132593649426323/2048000000000000000) (54249584187200227/1280000000000000) hT hL21 (by norm_num)
  have hx21 := ared 6 (1217079/262144) (1227721/262144) hx21r (by norm_num)
  have hd21 := dtrig _ (4775/1024) (5321/262144) (by norm_num) hx21
  have hc21r : (-347782051/5000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-289995793/10000000000) := cos_encl2 _ (4775/1024) (isub (-347782051/5000000000) (-289995793/10000000000) (imul_py (-492830711/10000000000) (-15397787/312500000) pt224.1 hd21.1 (by norm_num)) (imul_nx (-202733391/10000000000) (202733391/10000000000) pt224.2 hd21.2 (by norm_num)) (by norm_num))
  have hs21r : (-1249731499/1250000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9975787489/10000000000) := sin_encl2 _ (4775/1024) (iadd (-1249731499/1250000000) (-9975787489/10000000000) (imul_py (-156060133/156250000) (-9985790969/10000000000) pt224.2 hd21.1 (by norm_num)) (imul_nx (-250087/250000000) (250087/250000000) pt224.1 hd21.2 (by norm_num)) (by norm_num))
  have hc21 : (-347782051/5000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ≤ (-289995793/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc21r; exact hc21r
  have hs21 : (-1249731499/1250000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ≤ (-9975787489/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs21r; exact hs21r
  have hr21 : (-106238099/10000000000) ≤ rr 21 σ t ∧ rr 21 σ t ≤ (-10812951/2500000000) := imul_px (-106238099/10000000000) (-10812951/2500000000) hp21 hc21 (by norm_num)
  have hi21 : (-1527037963/10000000000) ≤ ii 21 σ t ∧ ii 21 σ t ≤ (-1487851977/10000000000) := imul_px (-1527037963/10000000000) (-1487851977/10000000000) hp21 hs21 (by norm_num)
  have hS21 : (-333764977/2000000000) ≤ SR 21 σ t ∧ SR 21 σ t ≤ (-29037103/1000000000) := SR_step 20 hS20 hr21 (by norm_num)
  have hI21 : (-52417879/10000000000) ≤ SI 21 σ t ∧ SI 21 σ t ≤ (351416993/2500000000) := SI_step 20 hI20 hi21 (by norm_num)
  have e1 := imul_nx (6805571/625000000) (638847027/10000000000) hM hS21 (by norm_num)
  have e2 := imul_px (-72970397/1000000000) (4892040269/2500000000) hT hI21 (by norm_num)
  have e3 := icmul (-2231000079/10000000000) (-227071971/2500000000) (((21:ℕ)):ℝ) (by positivity) hr21 (by norm_num)
  have hPR : (-2851814913/10000000000) ≤ PRe 21 σ t ∧ PRe 21 σ t ≤ (19298720219/10000000000) := iadd (-2851814913/10000000000) (19298720219/10000000000) (iadd (-310407417/5000000000) (20207008103/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-4646308347/2000000000) (-1009599371/2500000000) hT hS21 (by norm_num)
  have f2 := imul_nx (-538107271/10000000000) (1003311/500000000) hM hI21 (by norm_num)
  have f3 := icmul (-32067797223/10000000000) (-31244891517/10000000000) (((21:ℕ)):ℝ) (by positivity) hi21 (by norm_num)
  have hPI : (3996641781/5000000000) ≤ PIm 21 σ t ∧ PIm 21 σ t ≤ (2856750701/1000000000) := isub (3996641781/5000000000) (2856750701/1000000000) (isub (-4650321591/2000000000) (-3500290213/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (79/128) ≤ σ ∧ σ ≤ (5/8) := ⟨h1, h2⟩
  have h2s : (15/64) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/4) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (8109713/5000000000) (40669273/10000000000) hM hr21 (by norm_num)
  have u2 := imul_px (-10628870197/5000000000) (-827704841/400000000) hT hi21 (by norm_num)
  have hY := iadd (-2655190121/1250000000) (-2581493969/1250000000) u1 u2 (by norm_num)
  have v1 := imul_px (-1478929787/10000000000) (-150383439/2500000000) hT hr21 (by norm_num)
  have v2 := imul_nx (557944491/10000000000) (584569221/10000000000) hM hi21 (by norm_num)
  have hYI := isub (-8060543/39062500) (-1159478247/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-245/1024) (-237/1024) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-1940306711197/10000000000) (-15492478199/80000000) hm hsq (by norm_num)
  have hwi := imul_nn (6519241333/2000000000) (17401123047/5000000000) hT h2s (by norm_num)
  have g1 := imul_nx (8375970381/10000000000) (1288340603/625000000) hw hr21 (by norm_num)
  have g2 := imul_px (-5314435099/10000000000) (-1212458263/2500000000) hwi hi21 (by norm_num)
  have hZ := iadd (1530767641/5000000000) (3940904149/2500000000) g1 g2 (by norm_num)
  have g3 := imul_px (-369732447/10000000000) (-70492237/5000000000) hwi hr21 (by norm_num)
  have g4 := imul_nx (144065714481/5000000000) (296292200787/10000000000) hw hi21 (by norm_num)
  have hZI := isub (-148330966617/5000000000) (-72068103359/2500000000) g3 g4 (by norm_num)
  have hPR2 : (935788739/1250000000) ≤ PRe2 21 σ t ∧ PRe2 21 σ t ≤ (14991017369/5000000000) := PRe2_encl 21 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (7395792791/10000000000) ≤ PIm2 21 σ t ∧ PIm2 21 σ t ≤ (14227659183/5000000000) := PIm2_encl 21 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (935788739/1250000000)^2 ≤ PRe2 21 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (7395792791/10000000000)^2 ≤ PIm2 21 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 21 σ t (79/128) (5/8) (14255/1024) (2562495/16777216) (935788739/1250000000) (7395792791/10000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp21.2 hdR hdI (by norm_num)

end RB2_H_c75
end EM

#print axioms EM.RB2_H_c75.tile0
#print axioms EM.RB2_H_c75.tile1
#print axioms EM.RB2_H_c75.tile2
#print axioms EM.RB2_H_c75.tile3
#print axioms EM.RB2_H_c75.tile4
#print axioms EM.RB2_H_c75.tile5
#print axioms EM.RB2_H_c75.tile6
#print axioms EM.RB2_H_c75.tile7
#print axioms EM.RB2_H_c75.tile8
#print axioms EM.RB2_H_c75.tile9
