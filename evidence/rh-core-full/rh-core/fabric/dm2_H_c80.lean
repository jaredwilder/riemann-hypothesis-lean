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
namespace RB2_H_c80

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

theorem pt0 : ((-969030909/1000000000) ≤ Real.cos (6945/2048) ∧ Real.cos (6945/2048) ≤ (-9690309089/10000000000)) ∧ ((-2469394611/10000000000) ≤ Real.sin (6945/2048) ∧ Real.sin (6945/2048) ≤ (-246939461/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp1 : (11147029/16777216) ≤ (((2:ℕ)):ℝ)^(-((151/256):ℝ)) :=
  rpow_lo 2 (by norm_num) (151/256) 151 256 (11147029/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp2 : (((2:ℕ)):ℝ)^(-((75/128):ℝ)) ≤ (11177257/16777216) :=
  rpow_hi 2 (by norm_num) (75/128) 150 256 (11177257/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt3 : ((-465344807/500000000) ≤ Real.cos (5667/2048) ∧ Real.cos (5667/2048) ≤ (-9306896139/10000000000)) ∧ ((1829049223/5000000000) ≤ Real.sin (5667/2048) ∧ Real.sin (5667/2048) ≤ (3658098447/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp4 : (8775923/16777216) ≤ (((3:ℕ)):ℝ)^(-((151/256):ℝ)) :=
  rpow_lo 3 (by norm_num) (151/256) 151 256 (8775923/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp5 : (((3:ℕ)):ℝ)^(-((75/128):ℝ)) ≤ (4406835/8388608) :=
  rpow_hi 3 (by norm_num) (75/128) 150 256 (4406835/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt6 : ((8780503323/10000000000) ≤ Real.cos (511/1024) ∧ Real.cos (511/1024) ≤ (2195125831/2500000000)) ∧ ((4785682959/10000000000) ≤ Real.sin (511/1024) ∧ Real.sin (511/1024) ≤ (59821037/125000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp7 : (7406251/16777216) ≤ (((4:ℕ)):ℝ)^(-((151/256):ℝ)) :=
  rpow_lo 4 (by norm_num) (151/256) 151 256 (7406251/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp8 : (((4:ℕ)):ℝ)^(-((75/128):ℝ)) ≤ (7446471/16777216) :=
  rpow_hi 4 (by norm_num) (75/128) 150 256 (7446471/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt9 : ((-1781160597/2000000000) ≤ Real.cos (7401/2048) ∧ Real.cos (7401/2048) ≤ (-1113225373/1250000000)) ∧ ((-4548260459/10000000000) ≤ Real.sin (7401/2048) ∧ Real.sin (7401/2048) ≤ (-2274130229/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp10 : (6492869/16777216) ≤ (((5:ℕ)):ℝ)^(-((151/256):ℝ)) :=
  rpow_lo 5 (by norm_num) (151/256) 151 256 (6492869/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp11 : (((5:ℕ)):ℝ)^(-((75/128):ℝ)) ≤ (3266911/8388608) :=
  rpow_hi 5 (by norm_num) (75/128) 150 256 (3266911/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt12 : ((1984399777/2000000000) ≤ Real.cos (3153/512) ∧ Real.cos (3153/512) ≤ (4960999443/5000000000)) ∧ ((-623285273/5000000000) ≤ Real.sin (3153/512) ∧ Real.sin (3153/512) ≤ (-249314109/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp13 : (5830853/16777216) ≤ (((6:ℕ)):ℝ)^(-((151/256):ℝ)) :=
  rpow_lo 6 (by norm_num) (151/256) 151 256 (5830853/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp14 : (((6:ℕ)):ℝ)^(-((75/128):ℝ)) ≤ (5871811/16777216) :=
  rpow_hi 6 (by norm_num) (75/128) 150 256 (5871811/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt15 : ((-4404134531/10000000000) ≤ Real.cos (4151/2048) ∧ Real.cos (4151/2048) ≤ (-440413453/1000000000)) ∧ ((4488975357/5000000000) ≤ Real.sin (4151/2048) ∧ Real.sin (4151/2048) ≤ (1795590143/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp16 : (665509/2097152) ≤ (((7:ℕ)):ℝ)^(-((151/256):ℝ)) :=
  rpow_lo 7 (by norm_num) (151/256) 151 256 (665509/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp17 : (((7:ℕ)):ℝ)^(-((75/128):ℝ)) ≤ (1341175/4194304) :=
  rpow_hi 7 (by norm_num) (75/128) 150 256 (1341175/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt18 : ((-7326805147/10000000000) ≤ Real.cos (7967/2048) ∧ Real.cos (7967/2048) ≤ (-3663402573/5000000000)) ∧ ((-6805727467/10000000000) ≤ Real.sin (7967/2048) ∧ Real.sin (7967/2048) ≤ (-3402863733/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp19 : (2460411/8388608) ≤ (((8:ℕ)):ℝ)^(-((151/256):ℝ)) :=
  rpow_lo 8 (by norm_num) (151/256) 151 256 (2460411/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp20 : (((8:ℕ)):ℝ)^(-((75/128):ℝ)) ≤ (4960961/16777216) :=
  rpow_hi 8 (by norm_num) (75/128) 150 256 (4960961/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt21 : ((7323663151/10000000000) ≤ Real.cos (5667/1024) ∧ Real.cos (5667/1024) ≤ (457728947/625000000)) ∧ ((-3404554231/5000000000) ≤ Real.sin (5667/1024) ∧ Real.sin (5667/1024) ≤ (-6809108461/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp22 : (143455/524288) ≤ (((9:ℕ)):ℝ)^(-((151/256):ℝ)) :=
  rpow_lo 9 (by norm_num) (151/256) 151 256 (143455/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp23 : (((9:ℕ)):ℝ)^(-((75/128):ℝ)) ≤ (4630135/16777216) :=
  rpow_hi 9 (by norm_num) (75/128) 150 256 (4630135/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt24 : ((7506971089/10000000000) ≤ Real.cos (739/1024) ∧ Real.cos (739/1024) ≤ (750697109/1000000000)) ∧ ((3303232699/5000000000) ≤ Real.sin (739/1024) ∧ Real.sin (739/1024) ≤ (6606465399/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp25 : (2156979/8388608) ≤ (((10:ℕ)):ℝ)^(-((151/256):ℝ)) :=
  rpow_lo 10 (by norm_num) (151/256) 151 256 (2156979/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp26 : (((10:ℕ)):ℝ)^(-((75/128):ℝ)) ≤ (1088235/4194304) :=
  rpow_hi 10 (by norm_num) (75/128) 150 256 (1088235/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt27 : ((-92526359/200000000) ≤ Real.cos (2101/1024) ∧ Real.cos (2101/1024) ≤ (-4626317949/10000000000)) ∧ ((8865505187/10000000000) ≤ Real.sin (2101/1024) ∧ Real.sin (2101/1024) ≤ (2216376297/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp28 : (2039063/8388608) ≤ (((11:ℕ)):ℝ)^(-((151/256):ℝ)) :=
  rpow_lo 11 (by norm_num) (151/256) 151 256 (2039063/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp29 : (((11:ℕ)):ℝ)^(-((75/128):ℝ)) ≤ (2058255/8388608) :=
  rpow_hi 11 (by norm_num) (75/128) 150 256 (2058255/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt30 : ((-9922573189/10000000000) ≤ Real.cos (6689/2048) ∧ Real.cos (6689/2048) ≤ (-2480643297/2500000000)) ∧ ((-124199087/1000000000) ≤ Real.sin (6689/2048) ∧ Real.sin (6689/2048) ≤ (-1241990869/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp31 : (484263/2097152) ≤ (((12:ℕ)):ℝ)^(-((151/256):ℝ)) :=
  rpow_lo 12 (by norm_num) (151/256) 151 256 (484263/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp32 : (((12:ℕ)):ℝ)^(-((75/128):ℝ)) ≤ (3911897/16777216) :=
  rpow_hi 12 (by norm_num) (75/128) 150 256 (3911897/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt33 : ((-807950729/2500000000) ≤ Real.cos (8977/2048) ∧ Real.cos (8977/2048) ≤ (-646360583/2000000000)) ∧ ((-946337413/1000000000) ≤ Real.sin (8977/2048) ∧ Real.sin (8977/2048) ≤ (-9463374129/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp34 : (461931/2097152) ≤ (((13:ℕ)):ℝ)^(-((151/256):ℝ)) :=
  rpow_lo 13 (by norm_num) (151/256) 151 256 (461931/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp35 : (((13:ℕ)):ℝ)^(-((75/128):ℝ)) ≤ (3732665/16777216) :=
  rpow_hi 13 (by norm_num) (75/128) 150 256 (3732665/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt36 : ((3242376399/5000000000) ≤ Real.cos (1387/256) ∧ Real.cos (1387/256) ≤ (6484752799/10000000000)) ∧ ((-1522471427/2000000000) ≤ Real.sin (1387/256) ∧ Real.sin (1387/256) ≤ (-3806178567/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp37 : (221087/1048576) ≤ (((14:ℕ)):ℝ)^(-((151/256):ℝ)) :=
  rpow_lo 14 (by norm_num) (151/256) 151 256 (221087/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp38 : (((14:ℕ)):ℝ)^(-((75/128):ℝ)) ≤ (3574051/16777216) :=
  rpow_hi 14 (by norm_num) (75/128) 150 256 (3574051/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt39 : ((9952354167/10000000000) ≤ Real.cos (25/256) ∧ Real.cos (25/256) ≤ (1244044271/1250000000)) ∧ ((195002207/2000000000) ≤ Real.sin (25/256) ∧ Real.sin (25/256) ≤ (243752759/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp40 : (3396327/16777216) ≤ (((15:ℕ)):ℝ)^(-((151/256):ℝ)) :=
  rpow_lo 15 (by norm_num) (151/256) 151 256 (3396327/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp41 : (((15:ℕ)):ℝ)^(-((75/128):ℝ)) ≤ (1716225/8388608) :=
  rpow_hi 15 (by norm_num) (75/128) 150 256 (1716225/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt42 : ((1353835873/2500000000) ≤ Real.cos (2045/2048) ∧ Real.cos (2045/2048) ≤ (5415343493/10000000000)) ∧ ((4203393119/5000000000) ≤ Real.sin (2045/2048) ∧ Real.sin (2045/2048) ≤ (8406786239/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp43 : (3269467/16777216) ≤ (((16:ℕ)):ℝ)^(-((151/256):ℝ)) :=
  rpow_lo 16 (by norm_num) (151/256) 151 256 (3269467/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp44 : (((16:ℕ)):ℝ)^(-((75/128):ℝ)) ≤ (1652537/8388608) :=
  rpow_hi 16 (by norm_num) (75/128) 150 256 (1652537/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt45 : ((-2705172137/10000000000) ≤ Real.cos (1889/1024) ∧ Real.cos (1889/1024) ≤ (-338146517/1250000000)) ∧ ((481357569/500000000) ≤ Real.sin (1889/1024) ∧ Real.sin (1889/1024) ≤ (9627151381/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp46 : (3154619/16777216) ≤ (((17:ℕ)):ℝ)^(-((151/256):ℝ)) :=
  rpow_lo 17 (by norm_num) (151/256) 151 256 (3154619/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp47 : (((17:ℕ)):ℝ)^(-((75/128):ℝ)) ≤ (3189731/16777216) :=
  rpow_hi 17 (by norm_num) (75/128) 150 256 (3189731/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt48 : ((-8778208191/10000000000) ≤ Real.cos (5411/2048) ∧ Real.cos (5411/2048) ≤ (-877820819/1000000000)) ∧ ((4789891539/10000000000) ≤ Real.sin (5411/2048) ∧ Real.sin (5411/2048) ≤ (239494577/500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp49 : (762509/4194304) ≤ (((18:ℕ)):ℝ)^(-((151/256):ℝ)) :=
  rpow_lo 18 (by norm_num) (151/256) 151 256 (762509/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp50 : (((18:ℕ)):ℝ)^(-((75/128):ℝ)) ≤ (24099/131072) :=
  rpow_hi 18 (by norm_num) (75/128) 150 256 (24099/131072) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt51 : ((-9675673719/10000000000) ≤ Real.cos (6957/2048) ∧ Real.cos (6957/2048) ≤ (-4837836859/5000000000)) ∧ ((-2526131051/10000000000) ≤ Real.sin (6957/2048) ∧ Real.sin (6957/2048) ≤ (-50522621/200000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp52 : (2954301/16777216) ≤ (((19:ℕ)):ℝ)^(-((151/256):ℝ)) :=
  rpow_lo 19 (by norm_num) (151/256) 151 256 (2954301/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp53 : (((19:ℕ)):ℝ)^(-((75/128):ℝ)) ≤ (2988481/16777216) :=
  rpow_hi 19 (by norm_num) (75/128) 150 256 (2988481/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt54 : ((-2821545007/5000000000) ≤ Real.cos (8423/2048) ∧ Real.cos (8423/2048) ≤ (-5643090013/10000000000)) ∧ ((-4127818283/5000000000) ≤ Real.sin (8423/2048) ∧ Real.sin (8423/2048) ≤ (-1651127313/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp55 : (2866257/16777216) ≤ (((20:ℕ)):ℝ)^(-((151/256):ℝ)) :=
  rpow_lo 20 (by norm_num) (151/256) 151 256 (2866257/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp56 : (((20:ℕ)):ℝ)^(-((75/128):ℝ)) ≤ (90625/524288) :=
  rpow_hi 20 (by norm_num) (75/128) 150 256 (90625/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp57 : (1389611/2097152) ≤ (((2:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 2 (by norm_num) (19/32) 152 256 (1389611/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp58 : (((2:ℕ)):ℝ)^(-((151/256):ℝ)) ≤ (5573517/8388608) :=
  rpow_hi 2 (by norm_num) (151/256) 151 256 (5573517/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp59 : (4369171/8388608) ≤ (((3:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 3 (by norm_num) (19/32) 152 256 (4369171/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp60 : (((3:ℕ)):ℝ)^(-((151/256):ℝ)) ≤ (1096991/2097152) :=
  rpow_hi 3 (by norm_num) (151/256) 151 256 (1096991/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp61 : (7366253/16777216) ≤ (((4:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 4 (by norm_num) (19/32) 152 256 (7366253/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp62 : (((4:ℕ)):ℝ)^(-((151/256):ℝ)) ≤ (462891/1048576) :=
  rpow_hi 4 (by norm_num) (151/256) 151 256 (462891/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp63 : (6452177/16777216) ≤ (((5:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 5 (by norm_num) (19/32) 152 256 (6452177/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp64 : (((5:ℕ)):ℝ)^(-((151/256):ℝ)) ≤ (3246437/8388608) :=
  rpow_hi 5 (by norm_num) (151/256) 151 256 (3246437/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp65 : (5790185/16777216) ≤ (((6:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 6 (by norm_num) (19/32) 152 256 (5790185/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp66 : (((6:ℕ)):ℝ)^(-((151/256):ℝ)) ≤ (2915429/8388608) :=
  rpow_hi 6 (by norm_num) (151/256) 151 256 (2915429/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp67 : (1320939/4194304) ≤ (((7:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 7 (by norm_num) (19/32) 152 256 (1320939/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp68 : (((7:ℕ)):ℝ)^(-((151/256):ℝ)) ≤ (5324077/16777216) :=
  rpow_hi 7 (by norm_num) (151/256) 151 256 (5324077/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp69 : (4881013/16777216) ≤ (((8:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 8 (by norm_num) (19/32) 152 256 (4881013/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp70 : (((8:ℕ)):ℝ)^(-((151/256):ℝ)) ≤ (4920827/16777216) :=
  rpow_hi 8 (by norm_num) (151/256) 151 256 (4920827/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp71 : (142229/524288) ≤ (((9:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 9 (by norm_num) (19/32) 152 256 (142229/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp72 : (((9:ℕ)):ℝ)^(-((151/256):ℝ)) ≤ (4590565/16777216) :=
  rpow_hi 9 (by norm_num) (151/256) 151 256 (4590565/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp73 : (2137665/8388608) ≤ (((10:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 10 (by norm_num) (19/32) 152 256 (2137665/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp74 : (((10:ℕ)):ℝ)^(-((151/256):ℝ)) ≤ (4313963/16777216) :=
  rpow_hi 10 (by norm_num) (151/256) 151 256 (4313963/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp75 : (2020053/8388608) ≤ (((11:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 11 (by norm_num) (19/32) 152 256 (2020053/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp76 : (((11:ℕ)):ℝ)^(-((151/256):ℝ)) ≤ (4078131/16777216) :=
  rpow_hi 11 (by norm_num) (151/256) 151 256 (4078131/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp77 : (1918341/8388608) ≤ (((12:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 12 (by norm_num) (19/32) 152 256 (1918341/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp78 : (((12:ℕ)):ℝ)^(-((151/256):ℝ)) ≤ (3874109/16777216) :=
  rpow_hi 12 (by norm_num) (151/256) 151 256 (3874109/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp79 : (3658607/16777216) ≤ (((13:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 13 (by norm_num) (19/32) 152 256 (3658607/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp80 : (((13:ℕ)):ℝ)^(-((151/256):ℝ)) ≤ (3695453/16777216) :=
  rpow_hi 13 (by norm_num) (151/256) 151 256 (3695453/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp81 : (437639/2097152) ≤ (((14:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 14 (by norm_num) (19/32) 152 256 (437639/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp82 : (((14:ℕ)):ℝ)^(-((151/256):ℝ)) ≤ (3537397/16777216) :=
  rpow_hi 14 (by norm_num) (151/256) 151 256 (3537397/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp83 : (3360589/16777216) ≤ (((15:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 15 (by norm_num) (19/32) 152 256 (3360589/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp84 : (((15:ℕ)):ℝ)^(-((151/256):ℝ)) ≤ (849083/4194304) :=
  rpow_hi 15 (by norm_num) (151/256) 151 256 (849083/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp85 : (404281/2097152) ≤ (((16:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 16 (by norm_num) (19/32) 152 256 (404281/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp86 : (((16:ℕ)):ℝ)^(-((151/256):ℝ)) ≤ (102171/524288) :=
  rpow_hi 16 (by norm_num) (151/256) 151 256 (102171/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp87 : (3119899/16777216) ≤ (((17:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 17 (by norm_num) (19/32) 152 256 (3119899/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp88 : (((17:ℕ)):ℝ)^(-((151/256):ℝ)) ≤ (49291/262144) :=
  rpow_hi 17 (by norm_num) (151/256) 151 256 (49291/262144) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp89 : (3015793/16777216) ≤ (((18:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 18 (by norm_num) (19/32) 152 256 (3015793/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp90 : (((18:ℕ)):ℝ)^(-((151/256):ℝ)) ≤ (3050041/16777216) :=
  rpow_hi 18 (by norm_num) (151/256) 151 256 (3050041/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp91 : (730129/4194304) ≤ (((19:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 19 (by norm_num) (19/32) 152 256 (730129/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp92 : (((19:ℕ)):ℝ)^(-((151/256):ℝ)) ≤ (1477153/8388608) :=
  rpow_hi 19 (by norm_num) (151/256) 151 256 (1477153/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp93 : (2832911/16777216) ≤ (((20:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 20 (by norm_num) (19/32) 152 256 (2832911/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp94 : (((20:ℕ)):ℝ)^(-((151/256):ℝ)) ≤ (1433131/8388608) :=
  rpow_hi 20 (by norm_num) (151/256) 151 256 (1433131/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt95 : ((-387174549/400000000) ≤ Real.cos (3477/1024) ∧ Real.cos (3477/1024) ≤ (-2419840931/2500000000)) ∧ ((-627988749/2500000000) ≤ Real.sin (3477/1024) ∧ Real.sin (3477/1024) ≤ (-502390999/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp96 : (2801889/4194304) ≤ (((2:ℕ)):ℝ)^(-((149/256):ℝ)) :=
  rpow_lo 2 (by norm_num) (149/256) 149 256 (2801889/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp97 : (((2:ℕ)):ℝ)^(-((37/64):ℝ)) ≤ (2809487/4194304) :=
  rpow_hi 2 (by norm_num) (37/64) 148 256 (2809487/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt98 : ((-1866687797/2000000000) ≤ Real.cos (2841/1024) ∧ Real.cos (2841/1024) ≤ (-1166679873/1250000000)) ∧ ((1794917597/5000000000) ≤ Real.sin (2841/1024) ∧ Real.sin (2841/1024) ≤ (717967039/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp99 : (4425785/8388608) ≤ (((3:ℕ)):ℝ)^(-((149/256):ℝ)) :=
  rpow_lo 3 (by norm_num) (149/256) 149 256 (4425785/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp100 : (((3:ℕ)):ℝ)^(-((37/64):ℝ)) ≤ (4444821/8388608) :=
  rpow_hi 3 (by norm_num) (37/64) 148 256 (4444821/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt101 : ((1091965959/1250000000) ≤ Real.cos (1041/2048) ∧ Real.cos (1041/2048) ≤ (8735727673/10000000000)) ∧ ((4866935589/10000000000) ≤ Real.sin (1041/2048) ∧ Real.sin (1041/2048) ≤ (486693559/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp102 : (1871725/4194304) ≤ (((4:ℕ)):ℝ)^(-((149/256):ℝ)) :=
  rpow_lo 4 (by norm_num) (149/256) 149 256 (1871725/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp103 : (((4:ℕ)):ℝ)^(-((37/64):ℝ)) ≤ (3763779/8388608) :=
  rpow_hi 4 (by norm_num) (37/64) 148 256 (3763779/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt104 : ((-442934909/500000000) ≤ Real.cos (3711/1024) ∧ Real.cos (3711/1024) ≤ (-8858698179/10000000000)) ∧ ((-2319669511/5000000000) ≤ Real.sin (3711/1024) ∧ Real.sin (3711/1024) ≤ (-4639339021/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp105 : (410939/1048576) ≤ (((5:ℕ)):ℝ)^(-((149/256):ℝ)) :=
  rpow_lo 5 (by norm_num) (149/256) 149 256 (410939/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp106 : (((5:ℕ)):ℝ)^(-((37/64):ℝ)) ≤ (413531/1048576) :=
  rpow_hi 5 (by norm_num) (37/64) 148 256 (413531/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt107 : ((9935925517/10000000000) ≤ Real.cos (3159/512) ∧ Real.cos (3159/512) ≤ (4967962759/5000000000)) ∧ ((-1130214189/10000000000) ≤ Real.sin (3159/512) ∧ Real.sin (3159/512) ≤ (-282553547/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp108 : (5913047/16777216) ≤ (((6:ℕ)):ℝ)^(-((149/256):ℝ)) :=
  rpow_lo 6 (by norm_num) (149/256) 149 256 (5913047/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp109 : (((6:ℕ)):ℝ)^(-((37/64):ℝ)) ≤ (5954583/16777216) :=
  rpow_hi 6 (by norm_num) (37/64) 148 256 (5954583/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt110 : ((-903550891/2000000000) ≤ Real.cos (4177/2048) ∧ Real.cos (4177/2048) ≤ (-2258877227/5000000000)) ∧ ((8921316869/10000000000) ≤ Real.sin (4177/2048) ∧ Real.sin (4177/2048) ≤ (892131687/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp111 : (5405629/16777216) ≤ (((7:ℕ)):ℝ)^(-((149/256):ℝ)) :=
  rpow_lo 7 (by norm_num) (149/256) 149 256 (5405629/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp112 : (((7:ℕ)):ℝ)^(-((37/64):ℝ)) ≤ (170215/524288) :=
  rpow_hi 7 (by norm_num) (37/64) 148 256 (170215/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt113 : ((-7233076237/10000000000) ≤ Real.cos (7995/2048) ∧ Real.cos (7995/2048) ≤ (-1808269059/2500000000)) ∧ ((-107894679/156250000) ≤ Real.sin (7995/2048) ∧ Real.sin (7995/2048) ≤ (-1381051891/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp114 : (5001417/16777216) ≤ (((8:ℕ)):ℝ)^(-((149/256):ℝ)) :=
  rpow_lo 8 (by norm_num) (149/256) 149 256 (5001417/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp115 : (((8:ℕ)):ℝ)^(-((37/64):ℝ)) ≤ (5042213/16777216) :=
  rpow_hi 8 (by norm_num) (37/64) 148 256 (5042213/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt116 : ((3711308327/5000000000) ≤ Real.cos (2841/512) ∧ Real.cos (2841/512) ≤ (1484523331/2000000000)) ∧ ((-6701101551/10000000000) ≤ Real.sin (2841/512) ∧ Real.sin (2841/512) ≤ (-134022031/200000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp117 : (4670041/16777216) ≤ (((9:ℕ)):ℝ)^(-((149/256):ℝ)) :=
  rpow_lo 9 (by norm_num) (149/256) 149 256 (4670041/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp118 : (((9:ℕ)):ℝ)^(-((37/64):ℝ)) ≤ (4710301/16777216) :=
  rpow_hi 9 (by norm_num) (37/64) 148 256 (4710301/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt119 : ((1481222943/2000000000) ≤ Real.cos (1509/2048) ∧ Real.cos (1509/2048) ≤ (1851528679/2500000000)) ∧ ((3359667573/5000000000) ≤ Real.sin (1509/2048) ∧ Real.sin (1509/2048) ≤ (6719335147/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp120 : (549033/2097152) ≤ (((10:ℕ)):ℝ)^(-((149/256):ℝ)) :=
  rpow_lo 10 (by norm_num) (149/256) 149 256 (549033/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp121 : (((10:ℕ)):ℝ)^(-((37/64):ℝ)) ≤ (4431953/16777216) :=
  rpow_hi 10 (by norm_num) (37/64) 148 256 (4431953/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt122 : ((-596070447/1250000000) ≤ Real.cos (4235/2048) ∧ Real.cos (4235/2048) ≤ (-190742543/400000000)) ∧ ((1757962473/2000000000) ≤ Real.sin (4235/2048) ∧ Real.sin (4235/2048) ≤ (4394906183/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp123 : (1038811/4194304) ≤ (((11:ℕ)):ℝ)^(-((149/256):ℝ)) :=
  rpow_lo 11 (by norm_num) (149/256) 149 256 (1038811/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp124 : (((11:ℕ)):ℝ)^(-((37/64):ℝ)) ≤ (4194353/16777216) :=
  rpow_hi 11 (by norm_num) (37/64) 148 256 (4194353/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt125 : ((-9900587789/10000000000) ≤ Real.cos (6723/2048) ∧ Real.cos (6723/2048) ≤ (-2475146947/2500000000)) ∧ ((-351635593/2500000000) ≤ Real.sin (6723/2048) ∧ Real.sin (6723/2048) ≤ (-1406542371/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp126 : (123439/524288) ≤ (((12:ℕ)):ℝ)^(-((149/256):ℝ)) :=
  rpow_lo 12 (by norm_num) (149/256) 149 256 (123439/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp127 : (((12:ℕ)):ℝ)^(-((37/64):ℝ)) ≤ (1994291/8388608) :=
  rpow_hi 12 (by norm_num) (37/64) 148 256 (1994291/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt128 : ((-306961127/1000000000) ≤ Real.cos (2253/512) ∧ Real.cos (2253/512) ≤ (-3069611269/10000000000)) ∧ ((-2379305133/2500000000) ≤ Real.sin (2253/512) ∧ Real.sin (2253/512) ≤ (-9517220531/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp129 : (3770247/16777216) ≤ (((13:ℕ)):ℝ)^(-((149/256):ℝ)) :=
  rpow_lo 13 (by norm_num) (149/256) 149 256 (3770247/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp130 : (((13:ℕ)):ℝ)^(-((37/64):ℝ)) ≤ (3808217/16777216) :=
  rpow_hi 13 (by norm_num) (37/64) 148 256 (3808217/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt131 : ((1322778701/2000000000) ≤ Real.cos (11131/2048) ∧ Real.cos (11131/2048) ≤ (3306946753/5000000000)) ∧ ((-3750213751/5000000000) ≤ Real.sin (11131/2048) ∧ Real.sin (11131/2048) ≤ (-7500427501/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp132 : (3611081/16777216) ≤ (((14:ℕ)):ℝ)^(-((149/256):ℝ)) :=
  rpow_lo 14 (by norm_num) (149/256) 149 256 (3611081/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp133 : (((14:ℕ)):ℝ)^(-((37/64):ℝ)) ≤ (3648505/16777216) :=
  rpow_hi 14 (by norm_num) (37/64) 148 256 (3648505/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt134 : ((1241709829/1250000000) ≤ Real.cos (59/512) ∧ Real.cos (59/512) ≤ (9933678633/10000000000)) ∧ ((1149795121/10000000000) ≤ Real.sin (59/512) ∧ Real.sin (59/512) ≤ (574897561/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp135 : (3468947/16777216) ≤ (((15:ℕ)):ℝ)^(-((149/256):ℝ)) :=
  rpow_lo 15 (by norm_num) (149/256) 149 256 (3468947/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp136 : (((15:ℕ)):ℝ)^(-((37/64):ℝ)) ≤ (3505843/16777216) :=
  rpow_hi 15 (by norm_num) (37/64) 148 256 (3505843/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt137 : ((657823449/1250000000) ≤ Real.cos (1041/1024) ∧ Real.cos (1041/1024) ≤ (5262587593/10000000000)) ∧ ((4251622391/5000000000) ≤ Real.sin (1041/1024) ∧ Real.sin (1041/1024) ≤ (8503244783/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp138 : (3341059/16777216) ≤ (((16:ℕ)):ℝ)^(-((149/256):ℝ)) :=
  rpow_lo 16 (by norm_num) (149/256) 149 256 (3341059/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp139 : (((16:ℕ)):ℝ)^(-((37/64):ℝ)) ≤ (1688723/8388608) :=
  rpow_hi 16 (by norm_num) (37/64) 148 256 (1688723/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt140 : ((-2883325023/10000000000) ≤ Real.cos (477/256) ∧ Real.cos (477/256) ≤ (-1441662511/5000000000)) ∧ ((2393825871/2500000000) ≤ Real.sin (477/256) ∧ Real.sin (477/256) ≤ (1915060697/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp141 : (403153/2097152) ≤ (((17:ℕ)):ℝ)^(-((149/256):ℝ)) :=
  rpow_lo 17 (by norm_num) (149/256) 149 256 (403153/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp142 : (((17:ℕ)):ℝ)^(-((37/64):ℝ)) ≤ (3261121/16777216) :=
  rpow_hi 17 (by norm_num) (37/64) 148 256 (3261121/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt143 : ((-221695621/250000000) ≤ Real.cos (2725/1024) ∧ Real.cos (2725/1024) ≤ (-8867824839/10000000000)) ∧ ((2310935017/5000000000) ≤ Real.sin (2725/1024) ∧ Real.sin (2725/1024) ≤ (924374007/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp144 : (779923/4194304) ≤ (((18:ℕ)):ℝ)^(-((149/256):ℝ)) :=
  rpow_lo 18 (by norm_num) (149/256) 149 256 (779923/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp145 : (((18:ℕ)):ℝ)^(-((37/64):ℝ)) ≤ (197195/1048576) :=
  rpow_hi 18 (by norm_num) (37/64) 148 256 (197195/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt146 : ((-962449293/1000000000) ≤ Real.cos (6997/2048) ∧ Real.cos (6997/2048) ≤ (-9624492929/10000000000)) ∧ ((-2714615233/10000000000) ≤ Real.sin (6997/2048) ∧ Real.sin (6997/2048) ≤ (-42415863/156250000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp147 : (377881/2097152) ≤ (((19:ℕ)):ℝ)^(-((149/256):ℝ)) :=
  rpow_lo 19 (by norm_num) (149/256) 149 256 (377881/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp148 : (((19:ℕ)):ℝ)^(-((37/64):ℝ)) ≤ (382253/2097152) :=
  rpow_hi 19 (by norm_num) (37/64) 148 256 (382253/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt149 : ((-685097633/1250000000) ≤ Real.cos (8463/2048) ∧ Real.cos (8463/2048) ≤ (-5480781063/10000000000)) ∧ ((-8364271573/10000000000) ≤ Real.sin (8463/2048) ∧ Real.sin (8463/2048) ≤ (-2091067893/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp150 : (1467065/8388608) ≤ (((20:ℕ)):ℝ)^(-((149/256):ℝ)) :=
  rpow_lo 20 (by norm_num) (149/256) 149 256 (1467065/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp151 : (((20:ℕ)):ℝ)^(-((37/64):ℝ)) ≤ (2968673/16777216) :=
  rpow_hi 20 (by norm_num) (37/64) 148 256 (2968673/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt152 : ((507006413/5000000000) ≤ Real.cos (9859/2048) ∧ Real.cos (9859/2048) ≤ (1014012827/10000000000)) ∧ ((-9948456061/10000000000) ≤ Real.sin (9859/2048) ∧ Real.sin (9859/2048) ≤ (-497422803/500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp153 : (2851981/16777216) ≤ (((21:ℕ)):ℝ)^(-((149/256):ℝ)) :=
  rpow_lo 21 (by norm_num) (149/256) 149 256 (2851981/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp154 : (((21:ℕ)):ℝ)^(-((37/64):ℝ)) ≤ (1443053/8388608) :=
  rpow_hi 21 (by norm_num) (37/64) 148 256 (1443053/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt155 : ((1705906859/2500000000) ≤ Real.cos (11189/2048) ∧ Real.cos (11189/2048) ≤ (6823627437/10000000000)) ∧ ((-7310137387/10000000000) ≤ Real.sin (11189/2048) ∧ Real.sin (11189/2048) ≤ (-3655068693/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp156 : (693949/4194304) ≤ (((22:ℕ)):ℝ)^(-((149/256):ℝ)) :=
  rpow_lo 22 (by norm_num) (149/256) 149 256 (693949/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp157 : (((22:ℕ)):ℝ)^(-((37/64):ℝ)) ≤ (175595/1048576) :=
  rpow_hi 22 (by norm_num) (37/64) 148 256 (175595/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt158 : ((1225281269/1250000000) ≤ Real.cos (3115/512) ∧ Real.cos (3115/512) ≤ (9802250153/10000000000)) ∧ ((-989430639/5000000000) ≤ Real.sin (3115/512) ∧ Real.sin (3115/512) ≤ (-1978861277/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp159 : (2704901/16777216) ≤ (((23:ℕ)):ℝ)^(-((149/256):ℝ)) :=
  rpow_lo 23 (by norm_num) (149/256) 149 256 (2704901/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp160 : (((23:ℕ)):ℝ)^(-((37/64):ℝ)) ≤ (2738239/16777216) :=
  rpow_hi 23 (by norm_num) (37/64) 148 256 (2738239/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp161 : (2794313/4194304) ≤ (((2:ℕ)):ℝ)^(-((75/128):ℝ)) :=
  rpow_lo 2 (by norm_num) (75/128) 150 256 (2794313/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp162 : (((2:ℕ)):ℝ)^(-((149/256):ℝ)) ≤ (11207561/16777216) :=
  rpow_hi 2 (by norm_num) (149/256) 149 256 (11207561/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp163 : (8813665/16777216) ≤ (((3:ℕ)):ℝ)^(-((75/128):ℝ)) :=
  rpow_lo 3 (by norm_num) (75/128) 150 256 (8813665/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp164 : (((3:ℕ)):ℝ)^(-((149/256):ℝ)) ≤ (8851575/16777216) :=
  rpow_hi 3 (by norm_num) (149/256) 149 256 (8851575/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp165 : (3723233/8388608) ≤ (((4:ℕ)):ℝ)^(-((75/128):ℝ)) :=
  rpow_lo 4 (by norm_num) (75/128) 150 256 (3723233/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp166 : (((4:ℕ)):ℝ)^(-((149/256):ℝ)) ≤ (7486905/16777216) :=
  rpow_hi 4 (by norm_num) (149/256) 149 256 (7486905/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp167 : (6533817/16777216) ≤ (((5:ℕ)):ℝ)^(-((75/128):ℝ)) :=
  rpow_lo 5 (by norm_num) (75/128) 150 256 (6533817/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp168 : (((5:ℕ)):ℝ)^(-((149/256):ℝ)) ≤ (6575029/16777216) :=
  rpow_hi 5 (by norm_num) (149/256) 149 256 (6575029/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp169 : (2935903/8388608) ≤ (((6:ℕ)):ℝ)^(-((75/128):ℝ)) :=
  rpow_lo 6 (by norm_num) (75/128) 150 256 (2935903/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp170 : (((6:ℕ)):ℝ)^(-((149/256):ℝ)) ≤ (1478263/4194304) :=
  rpow_hi 6 (by norm_num) (149/256) 149 256 (1478263/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp171 : (5364695/16777216) ≤ (((7:ℕ)):ℝ)^(-((75/128):ℝ)) :=
  rpow_lo 7 (by norm_num) (75/128) 150 256 (5364695/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp172 : (((7:ℕ)):ℝ)^(-((149/256):ℝ)) ≤ (2702817/8388608) :=
  rpow_hi 7 (by norm_num) (149/256) 149 256 (2702817/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp173 : (1240239/4194304) ≤ (((8:ℕ)):ℝ)^(-((75/128):ℝ)) :=
  rpow_lo 8 (by norm_num) (75/128) 150 256 (1240239/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp174 : (((8:ℕ)):ℝ)^(-((149/256):ℝ)) ≤ (2500711/8388608) :=
  rpow_hi 8 (by norm_num) (149/256) 149 256 (2500711/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp175 : (2315065/8388608) ≤ (((9:ℕ)):ℝ)^(-((75/128):ℝ)) :=
  rpow_lo 9 (by norm_num) (75/128) 150 256 (2315065/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp176 : (((9:ℕ)):ℝ)^(-((149/256):ℝ)) ≤ (2335023/8388608) :=
  rpow_hi 9 (by norm_num) (149/256) 149 256 (2335023/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp177 : (4352935/16777216) ≤ (((10:ℕ)):ℝ)^(-((75/128):ℝ)) :=
  rpow_lo 10 (by norm_num) (75/128) 150 256 (4352935/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp178 : (((10:ℕ)):ℝ)^(-((149/256):ℝ)) ≤ (4392269/16777216) :=
  rpow_hi 10 (by norm_num) (149/256) 149 256 (4392269/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp179 : (4116505/16777216) ≤ (((11:ℕ)):ℝ)^(-((75/128):ℝ)) :=
  rpow_lo 11 (by norm_num) (75/128) 150 256 (4116505/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp180 : (((11:ℕ)):ℝ)^(-((149/256):ℝ)) ≤ (4155249/16777216) :=
  rpow_hi 11 (by norm_num) (149/256) 149 256 (4155249/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp181 : (977973/4194304) ≤ (((12:ℕ)):ℝ)^(-((75/128):ℝ)) :=
  rpow_lo 12 (by norm_num) (75/128) 150 256 (977973/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp182 : (((12:ℕ)):ℝ)^(-((149/256):ℝ)) ≤ (3950053/16777216) :=
  rpow_hi 12 (by norm_num) (149/256) 149 256 (3950053/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp183 : (933165/4194304) ≤ (((13:ℕ)):ℝ)^(-((75/128):ℝ)) :=
  rpow_lo 13 (by norm_num) (75/128) 150 256 (933165/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp184 : (((13:ℕ)):ℝ)^(-((149/256):ℝ)) ≤ (942563/4194304) :=
  rpow_hi 13 (by norm_num) (149/256) 149 256 (942563/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp185 : (1787023/8388608) ≤ (((14:ℕ)):ℝ)^(-((75/128):ℝ)) :=
  rpow_lo 14 (by norm_num) (75/128) 150 256 (1787023/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp186 : (((14:ℕ)):ℝ)^(-((149/256):ℝ)) ≤ (1805543/8388608) :=
  rpow_hi 14 (by norm_num) (149/256) 149 256 (1805543/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp187 : (3432445/16777216) ≤ (((15:ℕ)):ℝ)^(-((75/128):ℝ)) :=
  rpow_lo 15 (by norm_num) (75/128) 150 256 (3432445/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp188 : (((15:ℕ)):ℝ)^(-((149/256):ℝ)) ≤ (433619/2097152) :=
  rpow_hi 15 (by norm_num) (149/256) 149 256 (433619/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp189 : (3305069/16777216) ≤ (((16:ℕ)):ℝ)^(-((75/128):ℝ)) :=
  rpow_lo 16 (by norm_num) (75/128) 150 256 (3305069/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp190 : (((16:ℕ)):ℝ)^(-((149/256):ℝ)) ≤ (417633/2097152) :=
  rpow_hi 16 (by norm_num) (149/256) 149 256 (417633/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp191 : (1594863/8388608) ≤ (((17:ℕ)):ℝ)^(-((75/128):ℝ)) :=
  rpow_lo 17 (by norm_num) (75/128) 150 256 (1594863/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp192 : (((17:ℕ)):ℝ)^(-((149/256):ℝ)) ≤ (3225229/16777216) :=
  rpow_hi 17 (by norm_num) (149/256) 149 256 (3225229/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp193 : (3084667/16777216) ≤ (((18:ℕ)):ℝ)^(-((75/128):ℝ)) :=
  rpow_lo 18 (by norm_num) (75/128) 150 256 (3084667/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp194 : (((18:ℕ)):ℝ)^(-((149/256):ℝ)) ≤ (3119697/16777216) :=
  rpow_hi 18 (by norm_num) (149/256) 149 256 (3119697/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp195 : (747119/4194304) ≤ (((19:ℕ)):ℝ)^(-((75/128):ℝ)) :=
  rpow_lo 19 (by norm_num) (75/128) 150 256 (747119/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp196 : (((19:ℕ)):ℝ)^(-((149/256):ℝ)) ≤ (3023053/16777216) :=
  rpow_hi 19 (by norm_num) (149/256) 149 256 (3023053/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp197 : (2899995/16777216) ≤ (((20:ℕ)):ℝ)^(-((75/128):ℝ)) :=
  rpow_lo 20 (by norm_num) (75/128) 150 256 (2899995/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp198 : (((20:ℕ)):ℝ)^(-((149/256):ℝ)) ≤ (2934135/16777216) :=
  rpow_hi 20 (by norm_num) (149/256) 149 256 (2934135/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp199 : (352283/2097152) ≤ (((21:ℕ)):ℝ)^(-((75/128):ℝ)) :=
  rpow_lo 21 (by norm_num) (75/128) 150 256 (352283/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp200 : (((21:ℕ)):ℝ)^(-((149/256):ℝ)) ≤ (1425993/8388608) :=
  rpow_hi 21 (by norm_num) (149/256) 149 256 (1425993/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp201 : (1371241/8388608) ≤ (((22:ℕ)):ℝ)^(-((75/128):ℝ)) :=
  rpow_lo 22 (by norm_num) (75/128) 150 256 (1371241/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp202 : (((22:ℕ)):ℝ)^(-((149/256):ℝ)) ≤ (2775801/16777216) :=
  rpow_hi 22 (by norm_num) (149/256) 149 256 (2775801/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt203 : ((-9666982981/10000000000) ≤ Real.cos (1741/512) ∧ Real.cos (1741/512) ≤ (-483349149/500000000)) ∧ ((-2559187381/10000000000) ≤ Real.sin (1741/512) ∧ Real.sin (1741/512) ≤ (-127959369/500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt204 : ((-9359481147/10000000000) ≤ Real.cos (5697/2048) ∧ Real.cos (5697/2048) ≤ (-4679740573/5000000000)) ∧ ((352137937/1000000000) ≤ Real.sin (5697/2048) ∧ Real.sin (5697/2048) ≤ (3521379371/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt205 : ((8690200149/10000000000) ≤ Real.cos (265/512) ∧ Real.cos (265/512) ≤ (173804003/200000000)) ∧ ((4947769331/10000000000) ≤ Real.sin (265/512) ∧ Real.sin (265/512) ≤ (1236942333/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt206 : ((-8808351371/10000000000) ≤ Real.cos (1861/512) ∧ Real.cos (1861/512) ≤ (-880835137/1000000000)) ∧ ((-2367115657/5000000000) ≤ Real.sin (1861/512) ∧ Real.sin (1861/512) ≤ (-4734231313/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt207 : ((9948981459/10000000000) ≤ Real.cos (12661/2048) ∧ Real.cos (12661/2048) ≤ (497449073/500000000)) ∧ ((-1008844841/10000000000) ≤ Real.sin (12661/2048) ∧ Real.sin (12661/2048) ≤ (-25221121/250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt208 : ((-2315323129/5000000000) ≤ Real.cos (4203/2048) ∧ Real.cos (4203/2048) ≤ (-4630646257/10000000000)) ∧ ((4431622593/5000000000) ≤ Real.sin (4203/2048) ∧ Real.sin (4203/2048) ≤ (8863245187/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt209 : ((-1783643703/2500000000) ≤ Real.cos (1003/256) ∧ Real.cos (1003/256) ≤ (-7134574811/10000000000)) ∧ ((-218968289/312500000) ≤ Real.sin (1003/256) ∧ Real.sin (1003/256) ≤ (-7006985247/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt210 : ((3758378993/5000000000) ≤ Real.cos (11393/2048) ∧ Real.cos (11393/2048) ≤ (7516757987/10000000000)) ∧ ((-1648831961/2500000000) ≤ Real.sin (11393/2048) ∧ Real.sin (11393/2048) ≤ (-6595327843/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt211 : ((1825890371/2500000000) ≤ Real.cos (385/512) ∧ Real.cos (385/512) ≤ (1460712297/2000000000)) ∧ ((1707666347/2500000000) ≤ Real.sin (385/512) ∧ Real.sin (385/512) ≤ (6830665389/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt212 : ((-2452658359/5000000000) ≤ Real.cos (4267/2048) ∧ Real.cos (4267/2048) ≤ (-4905316717/10000000000)) ∧ ((4357116819/5000000000) ≤ Real.sin (4267/2048) ∧ Real.sin (4267/2048) ≤ (8714233639/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt213 : ((-9876639501/10000000000) ≤ Real.cos (1689/512) ∧ Real.cos (1689/512) ≤ (-19753279/20000000)) ∧ ((-1565883833/10000000000) ≤ Real.sin (1689/512) ∧ Real.sin (1689/512) ≤ (-195735479/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt214 : ((-2906523127/10000000000) ≤ Real.cos (9047/2048) ∧ Real.cos (9047/2048) ≤ (-1453261563/5000000000)) ∧ ((-9568287377/10000000000) ≤ Real.sin (9047/2048) ∧ Real.sin (9047/2048) ≤ (-598017961/625000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt215 : ((6744708379/10000000000) ≤ Real.cos (11167/2048) ∧ Real.cos (11167/2048) ≤ (337235419/500000000)) ∧ ((-7383014891/10000000000) ≤ Real.sin (11167/2048) ∧ Real.sin (11167/2048) ≤ (-738301489/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt216 : ((9911285989/10000000000) ≤ Real.cos (273/2048) ∧ Real.cos (273/2048) ≤ (991128599/1000000000)) ∧ ((1329063593/10000000000) ≤ Real.sin (273/2048) ∧ Real.sin (273/2048) ≤ (664531797/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt217 : ((638514257/1250000000) ≤ Real.cos (2119/2048) ∧ Real.cos (2119/2048) ≤ (5108114057/10000000000)) ∧ ((1719385597/2000000000) ≤ Real.sin (2119/2048) ∧ Real.sin (2119/2048) ≤ (4298463993/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt218 : ((-765121319/2500000000) ≤ Real.cos (1927/1024) ∧ Real.cos (1927/1024) ≤ (-122419411/400000000)) ∧ ((952015913/1000000000) ≤ Real.sin (1927/1024) ∧ Real.sin (1927/1024) ≤ (9520159131/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt219 : ((-4477112903/5000000000) ≤ Real.cos (5489/2048) ∧ Real.cos (5489/2048) ≤ (-1790845161/2000000000)) ∧ ((4452172529/10000000000) ≤ Real.sin (5489/2048) ∧ Real.sin (5489/2048) ≤ (445217253/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt220 : ((-4785528343/5000000000) ≤ Real.cos (1759/512) ∧ Real.cos (1759/512) ≤ (-1914211337/2000000000)) ∧ ((-1448695441/5000000000) ≤ Real.sin (1759/512) ∧ Real.sin (1759/512) ≤ (-2897390881/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt221 : ((-5312245191/10000000000) ≤ Real.cos (1063/256) ∧ Real.cos (1063/256) ≤ (-531224519/1000000000)) ∧ ((-2118077711/2500000000) ≤ Real.sin (1063/256) ∧ Real.sin (1063/256) ≤ (-8472310843/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt222 : ((606479879/5000000000) ≤ Real.cos (2475/512) ∧ Real.cos (2475/512) ≤ (1212959759/10000000000)) ∧ ((-9926163843/10000000000) ≤ Real.sin (2475/512) ∧ Real.sin (2475/512) ≤ (-4963081921/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt223 : ((6972096997/10000000000) ≤ Real.cos (11231/2048) ∧ Real.cos (11231/2048) ≤ (3486048499/5000000000)) ∧ ((-1792168091/2500000000) ≤ Real.sin (11231/2048) ∧ Real.sin (11231/2048) ≤ (-7168672363/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt224 : ((9841634943/10000000000) ≤ Real.cos (12503/2048) ∧ Real.cos (12503/2048) ≤ (76887773/78125000)) ∧ ((-443157819/2500000000) ≤ Real.sin (12503/2048) ∧ Real.sin (12503/2048) ≤ (-70905251/400000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt225 : ((2286765897/2500000000) ≤ Real.cos (213/512) ∧ Real.cos (213/512) ≤ (9147063589/10000000000)) ∧ ((1010297843/2500000000) ≤ Real.sin (213/512) ∧ Real.sin (213/512) ≤ (4041191373/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp226 : (2638721/16777216) ≤ (((24:ℕ)):ℝ)^(-((149/256):ℝ)) :=
  rpow_lo 24 (by norm_num) (149/256) 149 256 (2638721/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp227 : (((24:ℕ)):ℝ)^(-((37/64):ℝ)) ≤ (333961/2097152) :=
  rpow_hi 24 (by norm_num) (37/64) 148 256 (333961/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt228 : ((344847461/625000000) ≤ Real.cos (505/512) ∧ Real.cos (505/512) ≤ (5517559377/10000000000)) ∧ ((4170028133/5000000000) ≤ Real.sin (505/512) ∧ Real.sin (505/512) ≤ (8340056267/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp229 : (644191/4194304) ≤ (((25:ℕ)):ℝ)^(-((149/256):ℝ)) :=
  rpow_lo 25 (by norm_num) (149/256) 149 256 (644191/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp230 : (((25:ℕ)):ℝ)^(-((37/64):ℝ)) ≤ (2609373/16777216) :=
  rpow_hi 25 (by norm_num) (37/64) 148 256 (2609373/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt231 : ((366084573/10000000000) ≤ Real.cos (1571/1024) ∧ Real.cos (1571/1024) ≤ (183042287/5000000000)) ∧ ((9993296857/10000000000) ≤ Real.sin (1571/1024) ∧ Real.sin (1571/1024) ≤ (4996648429/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp232 : (2518609/16777216) ≤ (((26:ℕ)):ℝ)^(-((149/256):ℝ)) :=
  rpow_lo 26 (by norm_num) (149/256) 149 256 (2518609/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp233 : (((26:ℕ)):ℝ)^(-((37/64):ℝ)) ≤ (2550873/16777216) :=
  rpow_hi 26 (by norm_num) (37/64) 148 256 (2550873/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp234 : (2671973/16777216) ≤ (((23:ℕ)):ℝ)^(-((75/128):ℝ)) :=
  rpow_lo 23 (by norm_num) (75/128) 150 256 (2671973/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp235 : (((23:ℕ)):ℝ)^(-((149/256):ℝ)) ≤ (1352453/8388608) :=
  rpow_hi 23 (by norm_num) (149/256) 149 256 (1352453/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp236 : (2606165/16777216) ≤ (((24:ℕ)):ℝ)^(-((75/128):ℝ)) :=
  rpow_lo 24 (by norm_num) (75/128) 150 256 (2606165/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp237 : (((24:ℕ)):ℝ)^(-((149/256):ℝ)) ≤ (1319363/8388608) :=
  rpow_hi 24 (by norm_num) (149/256) 149 256 (1319363/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp238 : (1392473/8388608) ≤ (((21:ℕ)):ℝ)^(-((151/256):ℝ)) :=
  rpow_lo 21 (by norm_num) (151/256) 151 256 (1392473/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp239 : (((21:ℕ)):ℝ)^(-((75/128):ℝ)) ≤ (2818269/16777216) :=
  rpow_hi 21 (by norm_num) (75/128) 150 256 (2818269/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp240 : (2752021/16777216) ≤ (((21:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 21 (by norm_num) (19/32) 152 256 (2752021/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp241 : (((21:ℕ)):ℝ)^(-((151/256):ℝ)) ≤ (2784951/16777216) :=
  rpow_hi 21 (by norm_num) (151/256) 151 256 (2784951/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp242 : (2709567/16777216) ≤ (((22:ℕ)):ℝ)^(-((151/256):ℝ)) :=
  rpow_lo 22 (by norm_num) (151/256) 151 256 (2709567/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp243 : (((22:ℕ)):ℝ)^(-((75/128):ℝ)) ≤ (2742487/16777216) :=
  rpow_hi 22 (by norm_num) (75/128) 150 256 (2742487/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp244 : (1319723/8388608) ≤ (((23:ℕ)):ℝ)^(-((151/256):ℝ)) :=
  rpow_lo 23 (by norm_num) (151/256) 151 256 (1319723/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp245 : (((23:ℕ)):ℝ)^(-((75/128):ℝ)) ≤ (1335989/8388608) :=
  rpow_hi 23 (by norm_num) (75/128) 150 256 (1335989/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp246 : (2677047/16777216) ≤ (((22:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 22 (by norm_num) (19/32) 152 256 (2677047/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp247 : (((22:ℕ)):ℝ)^(-((151/256):ℝ)) ≤ (677393/4194304) :=
  rpow_hi 22 (by norm_num) (151/256) 151 256 (677393/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile0 (σ t : ℝ) (h1 : (75/128) ≤ σ) (h2 : σ ≤ (151/256)) (h3 : (57155/4096) ≤ t) (h4 : t ≤ (28591/2048)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (57155/4096) ≤ t ∧ t ≤ (28591/2048) := ⟨h3, h4⟩
  have hM : (-53/128) ≤ σ - 1 ∧ σ - 1 ≤ (-105/256) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11147029/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11177257/16777216) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2r : (3961682710485044517/409600000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (9908885519707402447/1024000000000000000) := imul_nn (3961682710485044517/409600000000000000) (9908885519707402447/1024000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (3553377/1048576) (3558303/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (6945/2048) (2463/1048576) (by norm_num) hx2
  have hc2r : (-9696109451/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1936896399/2000000000) := cos_encl2 _ (6945/2048) (isub (-9696109451/10000000000) (-1936896399/2000000000) (imul_py (-969030909/1000000000) (-2422570589/2500000000) pt0.1 hd2.1 (by norm_num)) (imul_nx (-5800361/10000000000) (5800361/10000000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-2492156177/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2446626231/10000000000) := sin_encl2 _ (6945/2048) (iadd (-2492156177/10000000000) (-2446626231/10000000000) (imul_py (-2469394611/10000000000) (-2469387797/10000000000) pt0.2 hd2.1 (by norm_num)) (imul_nx (-11380783/5000000000) (11380783/5000000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-9696109451/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-1936896399/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-2492156177/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-2446626231/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-6459707453/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-1608628059/2500000000) := imul_px (-6459707453/10000000000) (-1608628059/2500000000) hp2 hc2 (by norm_num)
  have hi2 : (-1660315399/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-812787221/5000000000) := imul_px (-1660315399/10000000000) (-812787221/5000000000) hp2 hs2 (by norm_num)
  have hS2 : (3540292547/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (891371941/2500000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-1660315399/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-812787221/5000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (8775923/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4406835/8388608) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3r : (6279118535877255859/409600000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (31410423945335350409/2048000000000000000) := imul_nn (6279118535877255859/409600000000000000) (31410423945335350409/2048000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (1448831/524288) (1452673/524288) hx3r (by norm_num)
  have hd3 := dtrig _ (5667/2048) (1921/524288) (by norm_num) hx3
  have hc3r : (-4660149737/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2323357583/2500000000) := cos_encl2 _ (5667/2048) (isub (-4660149737/5000000000) (-2323357583/2500000000) (imul_py (-465344807/500000000) (-4653416833/5000000000) pt3.1 hd3.1 (by norm_num)) (imul_px (-6701667/5000000000) (6701667/5000000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (1811986633/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (3692199071/10000000000) := sin_encl2 _ (5667/2048) (iadd (1811986633/5000000000) (3692199071/10000000000) (imul_nn (365807389/1000000000) (3658098447/10000000000) pt3.2 hd3.1 (by norm_num)) (imul_nx (-2131289/625000000) (2131289/625000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-4660149737/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-2323357583/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (1811986633/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (3692199071/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-979257153/2000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-1215315297/2500000000) := imul_px (-979257153/2000000000) (-1215315297/2500000000) hp3 hc3 (by norm_num)
  have hi3 : (1895648857/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (1939643871/10000000000) := imul_nn (1895648857/10000000000) (1939643871/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (-677996609/5000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-80985839/625000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (117666729/5000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (314069429/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (7406251/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (7446471/16777216) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4r : (7923365420975404449/409600000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1981777103940211049/102400000000000000) := imul_nn (7923365420975404449/409600000000000000) (1981777103940211049/102400000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (259159/524288) (264105/524288) hx4r (by norm_num)
  have hd4 := dtrig _ (511/1024) (2473/524288) (by norm_num) hx4
  have hc4r : (1094729023/1250000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (550192299/625000000) := cos_encl2 _ (511/1024) (isub (1094729023/1250000000) (550192299/625000000) (imul_nn (2195101411/2500000000) (2195125831/2500000000) pt6.1 hd4.1 (by norm_num)) (imul_px (-1128673/500000000) (1128673/500000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (4744213199/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4827099481/10000000000) := sin_encl2 _ (511/1024) (iadd (4744213199/10000000000) (4827099481/10000000000) (imul_nn (119640743/250000000) (59821037/125000000) pt6.2 hd4.1 (by norm_num)) (imul_px (-41416521/10000000000) (41416521/10000000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (1094729023/1250000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (550192299/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (4744213199/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (4827099481/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (3866118393/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (3907195091/10000000000) := imul_nn (3866118393/10000000000) (3907195091/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (1047159247/5000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (267810049/1250000000) := imul_nn (1047159247/5000000000) (267810049/1250000000) hp4 hs4 (by norm_num)
  have hS4 : (100405007/400000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (2611421667/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (145603247/625000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (2456549821/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (6492869/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3266911/8388608) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5r : (18397484777023531977/819200000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (4601543935442879909/204800000000000000) := imul_nn (18397484777023531977/819200000000000000) (4601543935442879909/204800000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (1891793/524288) (1897519/524288) hx5r (by norm_num)
  have hd5 := dtrig _ (7401/2048) (2863/524288) (by norm_num) hx5
  have hc5r : (-8930639849/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1776166667/2000000000) := cos_encl2 _ (7401/2048) (isub (-8930639849/10000000000) (-1776166667/2000000000) (imul_py (-1781160597/2000000000) (-8905670199/10000000000) pt9.1 hd5.1 (by norm_num)) (imul_nx (-97019/39062500) (97019/39062500) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-2298446363/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4499560377/10000000000) := sin_encl2 _ (7401/2048) (iadd (-2298446363/5000000000) (-4499560377/10000000000) (imul_py (-4548260459/10000000000) (-1137048161/2500000000) pt9.2 hd5.1 (by norm_num)) (imul_nx (-48632267/10000000000) (48632267/10000000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-8930639849/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-1776166667/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-2298446363/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-4499560377/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-3478003211/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-3436928239/10000000000) := imul_px (-3478003211/10000000000) (-3436928239/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (-895121063/5000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-21766913/125000000) := imul_px (-895121063/5000000000) (-21766913/125000000) hp5 hs5 (by norm_num)
  have hS5 : (-241969509/2500000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-206376643/2500000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (269704913/5000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (715196781/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (5830853/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (5871811/16777216) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6r : (20481602492735220151/819200000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (10245638996944953299/409600000000000000) := imul_nn (20481602492735220151/819200000000000000) (10245638996944953299/409600000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (201595/32768) (201989/32768) hx6r (by norm_num)
  have hd6 := dtrig _ (3153/512) (197/32768) (by norm_num) hx6
  have hc6r : (247858131/250000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4964746611/5000000000) := cos_encl2 _ (3153/512) (isub (247858131/250000000) (4964746611/5000000000) (imul_nn (1240227447/1250000000) (4960999443/5000000000) pt12.1 hd6.1 (by norm_num)) (imul_nx (-117099/156250000) (117099/156250000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-326555309/2500000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1186897327/10000000000) := sin_encl2 _ (3153/512) (iadd (-326555309/2500000000) (-1186897327/10000000000) (imul_py (-623285273/5000000000) (-1246548017/10000000000) pt12.2 hd6.1 (by norm_num)) (imul_px (-5965069/1000000000) (5965069/1000000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (247858131/250000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (4964746611/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-326555309/2500000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-1186897327/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (430710413/1250000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (1737597809/5000000000) := imul_nn (430710413/1250000000) (1737597809/5000000000) hp6 hc6 (by norm_num)
  have hi6 : (-18286429/400000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-16500053/400000000) := imul_px (-18286429/400000000) (-16500053/400000000) hp6 hs6 (by norm_num)
  have hS6 : (619451317/2500000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (1324844523/5000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (82249101/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (9459233/312500000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (665509/2097152) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (1341175/4194304) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7r : (22243698913840606349/819200000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (13908879267916482141/512000000000000000) := imul_nn (22243698913840606349/819200000000000000) (13908879267916482141/512000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (1059171/524288) (1066141/524288) hx7r (by norm_num)
  have hd7 := dtrig _ (4151/2048) (3485/524288) (by norm_num) hx7
  have hc7r : (-4463811957/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4344359807/10000000000) := cos_encl2 _ (4151/2048) (isub (-4463811957/10000000000) (-4344359807/10000000000) (imul_py (-4404134531/10000000000) (-4404037233/10000000000) pt15.1 hd7.1 (by norm_num)) (imul_px (-29838713/5000000000) (29838713/5000000000) pt15.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (1789695521/2000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (4503612741/5000000000) := sin_encl2 _ (4151/2048) (iadd (1789695521/2000000000) (4503612741/5000000000) (imul_nn (2244438093/2500000000) (1795590143/2000000000) pt15.2 hd7.1 (by norm_num)) (imul_nx (-29274767/10000000000) (29274767/10000000000) pt15.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-4463811957/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-4344359807/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (1789695521/2000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (4503612741/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-285470629/2000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-689318311/5000000000) := imul_px (-285470629/2000000000) (-689318311/5000000000) hp7 hc7 (by norm_num)
  have hi7 : (567940939/2000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (2880159769/10000000000) := imul_nn (567940939/2000000000) (2880159769/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (1050452123/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (158881553/1250000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (730488449/2500000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (127314209/400000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (2460411/8388608) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (4960961/16777216) := rpow_mid 8 (by norm_num) rp19 rp20 h1 h2
  have hx8r : (23770096262931517331/819200000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (59453313118193665657/2048000000000000000) := imul_nn (23770096262931517331/819200000000000000) (59453313118193665657/2048000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (4071695/1048576) (4086513/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (7967/2048) (7409/1048576) (by norm_num) hx8
  have hc8r : (-7374892873/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1819633631/2500000000) := cos_encl2 _ (7967/2048) (isub (-7374892873/10000000000) (-1819633631/2500000000) (imul_py (-7326805147/10000000000) (-29306489/40000000) pt18.1 hd8.1 (by norm_num)) (imul_nx (-24043863/5000000000) (24043863/5000000000) pt18.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-685749701/1000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3376894017/5000000000) := sin_encl2 _ (7967/2048) (iadd (-685749701/1000000000) (-3376894017/5000000000) (imul_py (-6805727467/10000000000) (-6805557577/10000000000) pt18.2 hd8.1 (by norm_num)) (imul_nx (-51769543/10000000000) (51769543/10000000000) pt18.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-7374892873/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-1819633631/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-685749701/1000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-3376894017/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-218072867/1000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-1067411089/5000000000) := imul_px (-218072867/1000000000) (-1067411089/5000000000) hp8 hc8 (by norm_num)
  have hi8 : (-1013868309/5000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-990456007/5000000000) := imul_px (-1013868309/5000000000) (-990456007/5000000000) hp8 hs8 (by norm_num)
  have hS8 : (-1130276547/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-431884877/5000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (447108589/5000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (1201943211/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (143455/524288) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (4630135/16777216) := rpow_mid 9 (by norm_num) rp22 rp23 h1 h2
  have hx9r : (6279118535879907851/204800000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (62820847890645340601/2048000000000000000) := imul_nn (6279118535879907851/204800000000000000) (62820847890645340601/2048000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (5795325/1048576) (5810691/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (5667/1024) (7683/1048576) (by norm_num) hx9
  have hc9r : (5682481/7812500) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (7373554033/10000000000) := cos_encl2 _ (5667/1024) (isub (5682481/7812500) (7373554033/10000000000) (imul_nn (7323466561/10000000000) (457728947/625000000) pt21.1 hd9.1 (by norm_num)) (imul_nx (-49890881/10000000000) (49890881/10000000000) pt21.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-6862769527/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3377632309/5000000000) := sin_encl2 _ (5667/1024) (iadd (-6862769527/10000000000) (-3377632309/5000000000) (imul_py (-3404554231/5000000000) (-6808925683/10000000000) pt21.2 hd9.1 (by norm_num)) (imul_px (-10732213/2000000000) (10732213/2000000000) pt21.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (5682481/7812500) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (7373554033/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-6862769527/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-3377632309/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (497546577/2500000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (63591731/312500000) := imul_nn (497546577/2500000000) (63591731/312500000) hp9 hc9 (by norm_num)
  have hi9 : (-946985167/5000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-184836671/1000000000) := imul_px (-946985167/5000000000) (-184836671/1000000000) hp9 hs9 (by norm_num)
  have hS9 : (859909761/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (585582819/5000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-249938289/2500000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-646423499/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2156979/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (1088235/4194304) := rpow_mid 10 (by norm_num) rp25 rp26 h1 h2
  have hx10r : (2632085019800424041/81920000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (32916605196909136179/1024000000000000000) := imul_nn (2632085019800424041/81920000000000000) (32916605196909136179/1024000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (374349/524288) (382387/524288) hx10r (by norm_num)
  have hd10 := dtrig _ (739/1024) (4019/524288) (by norm_num) hx10
  have hc10r : (7456107779/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (7557613837/10000000000) := cos_encl2 _ (739/1024) (isub (7456107779/10000000000) (7557613837/10000000000) (imul_nn (3753375263/5000000000) (750697109/1000000000) pt24.1 hd10.1 (by norm_num)) (imul_px (-50642747/10000000000) (50642747/10000000000) pt24.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (6548725599/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (6664011093/10000000000) := sin_encl2 _ (739/1024) (iadd (6548725599/10000000000) (6664011093/10000000000) (imul_nn (6606271293/10000000000) (6606465399/10000000000) pt24.2 hd10.1 (by norm_num)) (imul_px (-28772847/5000000000) (28772847/5000000000) pt24.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (7456107779/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (7557613837/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (6548725599/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (6664011093/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (958601707/5000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (980432021/5000000000) := imul_nn (958601707/5000000000) (980432021/5000000000) hp10 hc10 (by norm_num)
  have hi10 : (1683886479/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (1729013947/10000000000) := imul_nn (1683886479/10000000000) (1729013947/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (111084527/400000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (39150371/125000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (684133323/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (67661903/625000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (2039063/8388608) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (2058255/8388608) := rpow_mid 11 (by norm_num) rp28 rp29 h1 h2
  have hx11r : (13705170431673734027/409600000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (68558223744603728433/2048000000000000000) := imul_nn (13705170431673734027/409600000000000000) (68558223744603728433/2048000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (2143017/1048576) (2159831/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (2101/1024) (8407/1048576) (by norm_num) hx11
  have hc11r : (-4697397493/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4555089713/10000000000) := cos_encl2 _ (2101/1024) (isub (-4697397493/10000000000) (-4555089713/10000000000) (imul_py (-92526359/200000000) (-578271157/1250000000) pt27.1 hd11.1 (by norm_num)) (imul_px (-71079543/10000000000) (71079543/10000000000) pt27.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (1765625711/2000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (4451298439/5000000000) := sin_encl2 _ (2101/1024) (iadd (1765625711/2000000000) (4451298439/5000000000) (imul_nn (1773044049/2000000000) (2216376297/2500000000) pt27.2 hd11.1 (by norm_num)) (imul_nx (-3709169/1000000000) (3709169/1000000000) pt27.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-4697397493/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-4555089713/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (1765625711/2000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (4451298439/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-144071011/1250000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-1107229577/10000000000) := imul_px (-144071011/1250000000) (-1107229577/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (2145899569/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (2184368913/10000000000) := imul_nn (2145899569/10000000000) (2184368913/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (1624545087/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (2024800103/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (707508223/2500000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (3266959361/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (484263/2097152) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (3911897/16777216) := rpow_mid 12 (by norm_num) rp31 rp32 h1 h2
  have hx12r : (28404967913715917153/819200000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (71045966024114239763/2048000000000000000) := imul_nn (28404967913715917153/819200000000000000) (71045966024114239763/2048000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (3415981/1048576) (3433555/1048576) hx12r (by norm_num)
  have hd12 := dtrig _ (6689/2048) (8787/1048576) (by norm_num) hx12
  have hc12r : (-4966490497/5000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1238977123/1250000000) := cos_encl2 _ (6689/2048) (isub (-4966490497/5000000000) (-1238977123/1250000000) (imul_py (-9922573189/10000000000) (-9922224789/10000000000) pt30.1 hd12.1 (by norm_num)) (imul_nx (-2081561/2000000000) (2081561/2000000000) pt30.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-1325141401/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1158796729/10000000000) := sin_encl2 _ (6689/2048) (iadd (-1325141401/10000000000) (-1158796729/10000000000) (imul_py (-124199087/1000000000) (-62097363/500000000) pt30.2 hd12.1 (by norm_num)) (imul_nx (-83150531/10000000000) (83150531/10000000000) pt30.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-4966490497/5000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-1238977123/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-1325141401/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-1158796729/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-92641827/400000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-1144391591/5000000000) := imul_px (-92641827/400000000) (-1144391591/5000000000) hp12 hc12 (by norm_num)
  have hi12 : (-9655611/312500000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-133791537/5000000000) := imul_px (-9655611/312500000) (-133791537/5000000000) hp12 hs12 (by norm_num)
  have hS12 : (-172875147/2500000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-263983079/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (126052667/500000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (2999376287/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (461931/2097152) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (3732665/16777216) := rpow_mid 13 (by norm_num) rp34 rp35 h1 h2
  have hx13r : (29319936105132107169/819200000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (7333446707920833613/204800000000000000) := imul_nn (29319936105132107169/819200000000000000) (7333446707920833613/204800000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (1146795/262144) (1151317/262144) hx13r (by norm_num)
  have hd13 := dtrig _ (8977/2048) (2261/262144) (by norm_num) hx13
  have hc13r : (-3313424807/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-630012163/2000000000) := cos_encl2 _ (8977/2048) (isub (-3313424807/10000000000) (-630012163/2000000000) (imul_py (-807950729/2500000000) (-1615841353/5000000000) pt33.1 hd13.1 (by norm_num)) (imul_nx (-81621891/10000000000) (81621891/10000000000) pt33.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-9491248529/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4717573867/5000000000) := sin_encl2 _ (8977/2048) (iadd (-9491248529/10000000000) (-4717573867/5000000000) (imul_py (-946337413/1000000000) (-9463022133/10000000000) pt33.2 hd13.1 (by norm_num)) (imul_nx (-27874399/10000000000) (27874399/10000000000) pt33.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-3313424807/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-630012163/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-9491248529/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-4717573867/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-737184573/10000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-693850871/10000000000) := imul_px (-737184573/10000000000) (-693850871/10000000000) hp13 hc13 (by norm_num)
  have hi13 : (-422330513/2000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-103912049/500000000) := imul_px (-422330513/2000000000) (-103912049/500000000) hp13 hs13 (by norm_num)
  have hS13 : (-1428685161/10000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-19156679/200000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (16376031/400000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (921135307/10000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (221087/1048576) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (3574051/16777216) := rpow_mid 14 (by norm_num) rp37 rp38 h1 h2
  have hx14r : (377088304185266149/10240000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (9431661013881925229/256000000000000000) := imul_nn (377088304185266149/10240000000000000) (9431661013881925229/256000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (1417963/262144) (1422613/262144) hx14r (by norm_num)
  have hd14 := dtrig _ (1387/256) (2325/262144) (by norm_num) hx14
  have hc14r : (3208491223/5000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (3276134049/5000000000) := cos_encl2 _ (1387/256) (isub (3208491223/5000000000) (3276134049/5000000000) (imul_nn (1296899549/2000000000) (6484752799/10000000000) pt36.1 hd14.1 (by norm_num)) (imul_nx (-67515299/10000000000) (67515299/10000000000) pt36.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-3834935759/5000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1888635837/2500000000) := sin_encl2 _ (1387/256) (iadd (-3834935759/5000000000) (-1888635837/2500000000) (imul_py (-1522471427/2000000000) (-7612057731/10000000000) pt36.2 hd14.1 (by norm_num)) (imul_px (-57514383/10000000000) (57514383/10000000000) pt36.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (3208491223/5000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (3276134049/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-3834935759/5000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-1888635837/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (676494311/5000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (1395829937/10000000000) := imul_nn (676494311/5000000000) (1395829937/10000000000) hp14 hc14 (by norm_num)
  have hi14 : (-1633913039/10000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-1592837643/10000000000) := imul_px (-1633913039/10000000000) (-1592837643/10000000000) hp14 hs14 (by norm_num)
  have hS14 : (-75696539/10000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (437995987/10000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-153064033/1250000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (-10495349/156250000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (3396327/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (1716225/8388608) := rpow_mid 15 (by norm_num) rp40 rp41 h1 h2
  have hx15r : (30955721848788628801/819200000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (302444778514604869/8000000000000000) := imul_nn (30955721848788628801/819200000000000000) (302444778514604869/8000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 6 (92935/1048576) (111865/1048576) hx15r (by norm_num)
  have hd15 := dtrig _ (25/256) (9465/1048576) (by norm_num) hx15
  have hc15r : (9943147753/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (2490288783/2500000000) := cos_encl2 _ (25/256) (isub (9943147753/10000000000) (2490288783/2500000000) (imul_nn (9951948717/10000000000) (1244044271/1250000000) pt39.1 hd15.1 (by norm_num)) (imul_px (-2200241/2500000000) (2200241/2500000000) pt39.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (177027223/2000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (532423117/5000000000) := sin_encl2 _ (25/256) (iadd (177027223/2000000000) (532423117/5000000000) (imul_nn (974971313/10000000000) (243752759/2500000000) pt39.2 hd15.1 (by norm_num)) (imul_px (-44917599/5000000000) (44917599/5000000000) pt39.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (9943147753/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (2490288783/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (177027223/2000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (532423117/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (2012859653/10000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (50948809/250000000) := imul_nn (2012859653/10000000000) (50948809/250000000) hp15 hc15 (by norm_num)
  have hi15 : (179184179/10000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (54464213/2500000000) := imul_nn (179184179/10000000000) (54464213/2500000000) hp15 hs15 (by norm_num)
  have hS15 : (968581557/5000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (2475948347/10000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-209065617/2000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-113461371/2500000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (3269467/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (1652537/8388608) := rpow_mid 16 (by norm_num) rp43 rp44 h1 h2
  have hx16r : (15846730841956101451/409600000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (19817771039395791879/512000000000000000) := imul_nn (15846730841956101451/409600000000000000) (19817771039395791879/512000000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (518621/524288) (528419/524288) hx16r (by norm_num)
  have hd16 := dtrig _ (2045/2048) (4899/524288) (by norm_num) hx16
  have hc16r : (5336553219/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (5493897353/10000000000) := cos_encl2 _ (2045/2048) (isub (5336553219/10000000000) (5493897353/10000000000) (imul_nn (5415107079/10000000000) (5415343493/10000000000) pt42.1 hd16.1 (by norm_num)) (imul_px (-3927693/500000000) (3927693/500000000) pt42.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (8355817713/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (2114346939/2500000000) := sin_encl2 _ (2045/2048) (iadd (8355817713/10000000000) (2114346939/2500000000) (imul_nn (840641923/1000000000) (8406786239/10000000000) pt42.2 hd16.1 (by norm_num)) (imul_px (-50601517/10000000000) (50601517/10000000000) pt42.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (5336553219/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (5493897353/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (8355817713/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (2114346939/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (207992609/2000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (541142741/5000000000) := imul_nn (207992609/2000000000) (541142741/5000000000) hp16 hc16 (by norm_num)
  have hi16 : (1628343479/10000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (833043229/5000000000) := imul_nn (1628343479/10000000000) (833043229/5000000000) hp16 hs16 (by norm_num)
  have hS16 : (2977126159/10000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (3558233829/10000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (291507697/5000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (606120487/5000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (3154619/16777216) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (3189731/16777216) := rpow_mid 17 (by norm_num) rp46 rp47 h1 h2
  have hx17r : (8096615433973964989/204800000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (81004402719936860601/2048000000000000000) := imul_nn (8096615433973964989/204800000000000000) (81004402719936860601/2048000000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (962141/524288) (972195/524288) hx17r (by norm_num)
  have hd17 := dtrig _ (1889/1024) (5027/524288) (by norm_num) hx17
  have hc17r : (-2797479591/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-653185083/2500000000) := cos_encl2 _ (1889/1024) (isub (-2797479591/10000000000) (-653185083/2500000000) (imul_py (-2705172137/10000000000) (-1352523893/5000000000) pt45.1 hd17.1 (by norm_num)) (imul_px (-46153727/5000000000) (46153727/5000000000) pt45.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (4800385501/5000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (386123569/400000000) := sin_encl2 _ (1889/1024) (iadd (4800385501/5000000000) (386123569/400000000) (imul_nn (4813354423/5000000000) (9627151381/10000000000) pt45.2 hd17.1 (by norm_num)) (imul_nx (-6484461/2500000000) (6484461/2500000000) pt45.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (-2797479591/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-653185083/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (4800385501/5000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (386123569/400000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (-265932303/5000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-24563671/500000000) := imul_px (-265932303/5000000000) (-24563671/500000000) hp17 hc17 (by norm_num)
  have hi17 : (902616221/5000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (183527219/1000000000) := imul_nn (902616221/5000000000) (183527219/1000000000) hp17 hs17 (by norm_num)
  have hS17 : (2445261553/10000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (3066960409/10000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (597061959/2500000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (761878291/2500000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (762509/4194304) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (24099/131072) := rpow_mid 18 (by norm_num) rp49 rp50 h1 h2
  have hx18r : (4129979945562538193/102400000000000000) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (4131930946501742123/102400000000000000) := imul_nn (4129979945562538193/102400000000000000) (4131930946501742123/102400000000000000) hT hL18 (by norm_num)
  have hx18 := ared 6 (1380133/524288) (1390299/524288) hx18r (by norm_num)
  have hd18 := dtrig _ (5411/2048) (5083/524288) (by norm_num) hx18
  have hc18r : (-2206161611/2500000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8731357387/10000000000) := cos_encl2 _ (5411/2048) (isub (-2206161611/2500000000) (-8731357387/10000000000) (imul_py (-8778208191/10000000000) (-219444891/250000000) pt48.1 hd18.1 (by norm_num)) (imul_px (-46438253/10000000000) (46438253/10000000000) pt48.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18r : (4704561233/10000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (974999347/2000000000) := sin_encl2 _ (5411/2048) (iadd (4704561233/10000000000) (974999347/2000000000) (imul_nn (1197416607/2500000000) (239494577/500000000) pt48.2 hd18.1 (by norm_num)) (imul_nx (-17021039/2000000000) (17021039/2000000000) pt48.1 hd18.2 (by norm_num)) (by norm_num))
  have hc18 : (-2206161611/2500000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-8731357387/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc18r; exact hc18r
  have hs18 : (4704561233/10000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (974999347/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs18r; exact hs18r
  have hr18 : (-12675831/78125000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-793664287/5000000000) := imul_px (-12675831/78125000) (-793664287/5000000000) hp18 hc18 (by norm_num)
  have hi18 : (855271883/10000000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (896320697/10000000000) := imul_nn (855271883/10000000000) (896320697/10000000000) hp18 hs18 (by norm_num)
  have hS18 : (164551037/2000000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (295926367/2000000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (3243519719/10000000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (3943833861/10000000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (2954301/16777216) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (2988481/16777216) := rpow_mid 19 (by norm_num) rp52 rp53 h1 h2
  have hx19r : (33657881970840819069/819200000000000000) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (10523056856671662947/256000000000000000) := imul_nn (33657881970840819069/819200000000000000) (10523056856671662947/256000000000000000) hT hL19 (by norm_num)
  have hx19 := ared 6 (887925/262144) (893067/262144) hx19r (by norm_num)
  have hd19 := dtrig _ (6957/2048) (2571/262144) (by norm_num) hx19
  have hc19r : (-9700448969/10000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4825216561/5000000000) := cos_encl2 _ (6957/2048) (isub (-9700448969/10000000000) (-4825216561/5000000000) (imul_py (-9675673719/10000000000) (-2418802093/2500000000) pt51.1 hd19.1 (by norm_num)) (imul_nx (-99101/40000000) (99101/40000000) pt51.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19r : (-131051303/500000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-607778637/2500000000) := sin_encl2 _ (6957/2048) (iadd (-131051303/500000000) (-607778637/2500000000) (imul_py (-2526131051/10000000000) (-2526009557/10000000000) pt51.2 hd19.1 (by norm_num)) (imul_nx (-94895009/10000000000) (94895009/10000000000) pt51.1 hd19.2 (by norm_num)) (by norm_num))
  have hc19 : (-9700448969/10000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-4825216561/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc19r; exact hc19r
  have hs19 : (-131051303/500000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-607778637/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs19r; exact hs19r
  have hr19 : (-863957627/5000000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-1699345363/10000000000) := imul_px (-863957627/5000000000) (-1699345363/10000000000) hp19 hc19 (by norm_num)
  have hi19 : (-466876423/10000000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-42809511/1000000000) := imul_px (-466876423/10000000000) (-42809511/1000000000) hp19 hs19 (by norm_num)
  have hS19 : (-905160069/10000000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (-27464191/1250000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (86770103/312500000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (3515738751/10000000000) := SI_step 18 hI18 hi19 (by norm_num)
  have hL20 := logb20
  have hp20 : (2866257/16777216) ≤ (((20:ℕ)):ℝ)^(-σ) ∧ (((20:ℕ)):ℝ)^(-σ) ≤ (90625/524288) := rpow_mid 20 (by norm_num) rp55 rp56 h1 h2
  have hx20r : (34244215618984903119/819200000000000000) ≤ t * Real.log (((20:ℕ)):ℝ) ∧ t * Real.log (((20:ℕ)):ℝ) ≤ (85650981433207774217/2048000000000000000) := imul_nn (34244215618984903119/819200000000000000) (85650981433207774217/2048000000000000000) hT hL20 (by norm_num)
  have hx20 := ared 6 (4302207/1048576) (4322945/1048576) hx20r (by norm_num)
  have hd20 := dtrig _ (8423/2048) (10369/1048576) (by norm_num) hx20
  have hc20r : (-5724727107/10000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2780588507/5000000000) := cos_encl2 _ (8423/2048) (isub (-5724727107/10000000000) (-2780588507/5000000000) (imul_py (-2821545007/5000000000) (-5642814107/10000000000) pt54.1 hd20.1 (by norm_num)) (imul_nx (-81637093/10000000000) (81637093/10000000000) pt54.2 hd20.2 (by norm_num)) (by norm_num))
  have hs20r : (-8311439103/10000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8199430387/10000000000) := sin_encl2 _ (8423/2048) (iadd (-8311439103/10000000000) (-8199430387/10000000000) (imul_py (-4127818283/5000000000) (-2063808231/2500000000) pt54.2 hd20.1 (by norm_num)) (imul_nx (-55802537/10000000000) (55802537/10000000000) pt54.1 hd20.2 (by norm_num)) (by norm_num))
  have hc20 : (-5724727107/10000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ≤ (-2780588507/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc20r; exact hc20r
  have hs20 : (-8311439103/10000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ≤ (-8199430387/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs20r; exact hs20r
  have hr20 : (-197907789/2000000000) ≤ rr 20 σ t ∧ rr 20 σ t ≤ (-237520971/2500000000) := imul_px (-197907789/2000000000) (-237520971/2500000000) hp20 hc20 (by norm_num)
  have hi20 : (-1436661089/10000000000) ≤ ii 20 σ t ∧ ii 20 σ t ≤ (-700404487/5000000000) := imul_px (-1436661089/10000000000) (-700404487/5000000000) hp20 hs20 (by norm_num)
  have hS20 : (-947349507/5000000000) ≤ SR 20 σ t ∧ SR 20 σ t ≤ (-292449353/2500000000) := SR_step 19 hS19 hr20 (by norm_num)
  have hI20 : (1339982207/10000000000) ≤ SI 20 σ t ∧ SI 20 σ t ≤ (2114929777/10000000000) := SI_step 19 hI19 hi20 (by norm_num)
  have e1 := imul_nx (479799719/10000000000) (784523811/10000000000) hM hS20 (by norm_num)
  have e2 := imul_nn (2337240083/1250000000) (14762684877/5000000000) hT hI20 (by norm_num)
  have e3 := icmul (-197907789/100000000) (-237520971/125000000) (((20:ℕ)):ℝ) (by positivity) hr20 (by norm_num)
  have hPR : (-613058517/10000000000) ≤ PRe 20 σ t ∧ PRe 20 σ t ≤ (2261643177/2000000000) := iadd (-613058517/10000000000) (2261643177/2000000000) (iadd (19177720383/10000000000) (6061978713/2000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-2645084937/1000000000) (-16323186299/10000000000) hT hS20 (by norm_num)
  have f2 := imul_py (-875713111/10000000000) (-549602077/10000000000) hM hI20 (by norm_num)
  have f3 := icmul (-1436661089/500000000) (-700404487/250000000) (((20:ℕ)):ℝ) (by positivity) hi20 (by norm_num)
  have hPI : (2114932187/10000000000) ≤ PIm 20 σ t ∧ PIm 20 σ t ≤ (830359287/625000000) := isub (2114932187/10000000000) (830359287/625000000) (isub (-25901247293/10000000000) (-3861868297/2500000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (75/128) ≤ σ ∧ σ ≤ (151/256) := ⟨h1, h2⟩
  have h2s : (11/64) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (23/128) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (389682843/10000000000) (40973097/1000000000) hM hr20 (by norm_num)
  have u2 := imul_px (-10028217089/5000000000) (-9773344349/5000000000) hT hi20 (by norm_num)
  have hY := iadd (-3933350267/2000000000) (-598029929/312500000) u1 u2 (by norm_num)
  have v1 := imul_px (-13490633/9765625) (-828583441/625000000) hT hr20 (by norm_num)
  have v2 := imul_nx (114910111/2000000000) (594867483/10000000000) hM hi20 (by norm_num)
  have hYI := isub (-576371027/400000000) (-13831885611/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-1221160889/5000000000) (-2403259277/10000000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-1951383745671/10000000000) (-1949504628777/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (23983192443/10000000000) (2508518219/1000000000) hT h2s (by norm_num)
  have g1 := imul_nx (92609646479/5000000000) (193097021299/10000000000) hw hr20 (by norm_num)
  have g2 := imul_px (-3603890517/10000000000) (-3359587119/10000000000) hwi hi20 (by norm_num)
  have hZ := iadd (181615402441/10000000000) (9486871709/500000000) g1 g2 (by norm_num)
  have g3 := imul_px (-310284559/1250000000) (-1139302231/5000000000) hwi hr20 (by norm_num)
  have g4 := imul_nx (68272089471/2500000000) (17521731857/625000000) hw hi20 (by norm_num)
  have hZI := isub (-35353748273/1250000000) (-137683481173/5000000000) g3 g4 (by norm_num)
  have hPR2 : (971215119/1000000000) ≤ PRe2 20 σ t ∧ PRe2 20 σ t ≤ (5483041049/2500000000) := PRe2_encl 20 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (1963104179/2500000000) ≤ PIm2 20 σ t ∧ PIm2 20 σ t ≤ (19343024087/10000000000) := PIm2_encl 20 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (971215119/1000000000)^2 ≤ PRe2 20 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (1963104179/2500000000)^2 ≤ PIm2 20 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 20 σ t (75/128) (151/256) (28591/2048) (90625/524288) (971215119/1000000000) (1963104179/2500000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp20.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile1 (σ t : ℝ) (h1 : (151/256) ≤ σ) (h2 : σ ≤ (19/32)) (h3 : (57155/4096) ≤ t) (h4 : t ≤ (28591/2048)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (57155/4096) ≤ t ∧ t ≤ (28591/2048) := ⟨h3, h4⟩
  have hM : (-105/256) ≤ σ - 1 ∧ σ - 1 ≤ (-13/32) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (1389611/2097152) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5573517/8388608) := rpow_mid 2 (by norm_num) rp57 rp58 h1 h2
  have hx2r : (3961682710485044517/409600000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (9908885519707402447/1024000000000000000) := imul_nn (3961682710485044517/409600000000000000) (9908885519707402447/1024000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (3553377/1048576) (3558303/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (6945/2048) (2463/1048576) (by norm_num) hx2
  have hc2r : (-9696109451/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1936896399/2000000000) := cos_encl2 _ (6945/2048) (isub (-9696109451/10000000000) (-1936896399/2000000000) (imul_py (-969030909/1000000000) (-2422570589/2500000000) pt0.1 hd2.1 (by norm_num)) (imul_nx (-5800361/10000000000) (5800361/10000000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-2492156177/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2446626231/10000000000) := sin_encl2 _ (6945/2048) (iadd (-2492156177/10000000000) (-2446626231/10000000000) (imul_py (-2469394611/10000000000) (-2469387797/10000000000) pt0.2 hd2.1 (by norm_num)) (imul_nx (-11380783/5000000000) (11380783/5000000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-9696109451/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-1936896399/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-2492156177/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-2446626231/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-322112029/500000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-3208556821/5000000000) := imul_px (-322112029/500000000) (-3208556821/5000000000) hp2 hc2 (by norm_num)
  have hi2 : (-1655825951/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-1621178971/10000000000) := imul_px (-1655825951/10000000000) (-1621178971/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (177887971/500000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (1791443179/5000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-1655825951/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-1621178971/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (4369171/8388608) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (1096991/2097152) := rpow_mid 3 (by norm_num) rp59 rp60 h1 h2
  have hx3r : (6279118535877255859/409600000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (31410423945335350409/2048000000000000000) := imul_nn (6279118535877255859/409600000000000000) (31410423945335350409/2048000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (1448831/524288) (1452673/524288) hx3r (by norm_num)
  have hd3 := dtrig _ (5667/2048) (1921/524288) (by norm_num) hx3
  have hc3r : (-4660149737/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2323357583/2500000000) := cos_encl2 _ (5667/2048) (isub (-4660149737/5000000000) (-2323357583/2500000000) (imul_py (-465344807/500000000) (-4653416833/5000000000) pt3.1 hd3.1 (by norm_num)) (imul_px (-6701667/5000000000) (6701667/5000000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (1811986633/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (3692199071/10000000000) := sin_encl2 _ (5667/2048) (iadd (1811986633/5000000000) (3692199071/10000000000) (imul_nn (365807389/1000000000) (3658098447/10000000000) pt3.2 hd3.1 (by norm_num)) (imul_nx (-2131289/625000000) (2131289/625000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-4660149737/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-2323357583/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (1811986633/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (3692199071/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-4875318833/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-1210110971/2500000000) := imul_px (-4875318833/10000000000) (-1210110971/2500000000) hp3 hc3 (by norm_num)
  have hi3 : (1887531149/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (965668953/5000000000) := imul_nn (1887531149/10000000000) (965668953/5000000000) hp3 hs3 (by norm_num)
  have hS3 : (-1317559413/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-628778763/5000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (115852599/5000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (62031787/2000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (7366253/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (462891/1048576) := rpow_mid 4 (by norm_num) rp61 rp62 h1 h2
  have hx4r : (7923365420975404449/409600000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1981777103940211049/102400000000000000) := imul_nn (7923365420975404449/409600000000000000) (1981777103940211049/102400000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (259159/524288) (264105/524288) hx4r (by norm_num)
  have hd4 := dtrig _ (511/1024) (2473/524288) (by norm_num) hx4
  have hc4r : (1094729023/1250000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (550192299/625000000) := cos_encl2 _ (511/1024) (isub (1094729023/1250000000) (550192299/625000000) (imul_nn (2195101411/2500000000) (2195125831/2500000000) pt6.1 hd4.1 (by norm_num)) (imul_px (-1128673/500000000) (1128673/500000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (4744213199/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4827099481/10000000000) := sin_encl2 _ (511/1024) (iadd (4744213199/10000000000) (4827099481/10000000000) (imul_nn (119640743/250000000) (59821037/125000000) pt6.2 hd4.1 (by norm_num)) (imul_px (-41416521/10000000000) (41416521/10000000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (1094729023/1250000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (550192299/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (4744213199/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (4827099481/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (1922619569/5000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (3886094109/10000000000) := imul_nn (1922619569/5000000000) (3886094109/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (1041503987/5000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (213090983/1000000000) := imul_nn (1041503987/5000000000) (213090983/1000000000) hp4 hs4 (by norm_num)
  have hS4 : (101107189/400000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (2628536583/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (578678293/2500000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (488213753/2000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (6452177/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3246437/8388608) := rpow_mid 5 (by norm_num) rp63 rp64 h1 h2
  have hx5r : (18397484777023531977/819200000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (4601543935442879909/204800000000000000) := imul_nn (18397484777023531977/819200000000000000) (4601543935442879909/204800000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (1891793/524288) (1897519/524288) hx5r (by norm_num)
  have hd5 := dtrig _ (7401/2048) (2863/524288) (by norm_num) hx5
  have hc5r : (-8930639849/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1776166667/2000000000) := cos_encl2 _ (7401/2048) (isub (-8930639849/10000000000) (-1776166667/2000000000) (imul_py (-1781160597/2000000000) (-8905670199/10000000000) pt9.1 hd5.1 (by norm_num)) (imul_nx (-97019/39062500) (97019/39062500) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-2298446363/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4499560377/10000000000) := sin_encl2 _ (7401/2048) (iadd (-2298446363/5000000000) (-4499560377/10000000000) (imul_py (-4548260459/10000000000) (-1137048161/2500000000) pt9.2 hd5.1 (by norm_num)) (imul_nx (-48632267/10000000000) (48632267/10000000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-8930639849/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-1776166667/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-2298446363/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-4499560377/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-3456206279/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-170769419/500000000) := imul_px (-3456206279/10000000000) (-170769419/500000000) hp5 hc5 (by norm_num)
  have hi5 : (-1779022531/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-1730439661/10000000000) := imul_px (-1779022531/10000000000) (-1730439661/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (-464263277/5000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-786851797/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (535690641/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (44414319/625000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (5790185/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (2915429/8388608) := rpow_mid 6 (by norm_num) rp65 rp66 h1 h2
  have hx6r : (20481602492735220151/819200000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (10245638996944953299/409600000000000000) := imul_nn (20481602492735220151/819200000000000000) (10245638996944953299/409600000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (201595/32768) (201989/32768) hx6r (by norm_num)
  have hd6 := dtrig _ (3153/512) (197/32768) (by norm_num) hx6
  have hc6r : (247858131/250000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4964746611/5000000000) := cos_encl2 _ (3153/512) (isub (247858131/250000000) (4964746611/5000000000) (imul_nn (1240227447/1250000000) (4960999443/5000000000) pt12.1 hd6.1 (by norm_num)) (imul_nx (-117099/156250000) (117099/156250000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-326555309/2500000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1186897327/10000000000) := sin_encl2 _ (3153/512) (iadd (-326555309/2500000000) (-1186897327/10000000000) (imul_py (-623285273/5000000000) (-1246548017/10000000000) pt12.2 hd6.1 (by norm_num)) (imul_px (-5965069/1000000000) (5965069/1000000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (247858131/250000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (4964746611/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-326555309/2500000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-1186897327/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (3421650963/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (690191567/2000000000) := imul_nn (3421650963/10000000000) (690191567/2000000000) hp6 hc6 (by norm_num)
  have hi6 : (-453972253/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-102406071/2500000000) := imul_px (-453972253/10000000000) (-102406071/2500000000) hp6 hs6 (by norm_num)
  have hS6 : (2493124409/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (1332053019/5000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (20429597/2500000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (15050241/500000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (1320939/4194304) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (5324077/16777216) := rpow_mid 7 (by norm_num) rp67 rp68 h1 h2
  have hx7r : (22243698913840606349/819200000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (13908879267916482141/512000000000000000) := imul_nn (22243698913840606349/819200000000000000) (13908879267916482141/512000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (1059171/524288) (1066141/524288) hx7r (by norm_num)
  have hd7 := dtrig _ (4151/2048) (3485/524288) (by norm_num) hx7
  have hc7r : (-4463811957/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4344359807/10000000000) := cos_encl2 _ (4151/2048) (isub (-4463811957/10000000000) (-4344359807/10000000000) (imul_py (-4404134531/10000000000) (-4404037233/10000000000) pt15.1 hd7.1 (by norm_num)) (imul_px (-29838713/5000000000) (29838713/5000000000) pt15.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (1789695521/2000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (4503612741/5000000000) := sin_encl2 _ (4151/2048) (iadd (1789695521/2000000000) (4503612741/5000000000) (imul_nn (2244438093/2500000000) (1795590143/2000000000) pt15.2 hd7.1 (by norm_num)) (imul_nx (-29274767/10000000000) (29274767/10000000000) pt15.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-4463811957/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-4344359807/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (1789695521/2000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (4503612741/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-141654483/1000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-273639407/2000000000) := imul_px (-141654483/1000000000) (-273639407/2000000000) hp7 hc7 (by norm_num)
  have hi7 : (2818201317/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (1429175199/5000000000) := imul_nn (2818201317/10000000000) (1429175199/5000000000) hp7 hs7 (by norm_num)
  have hS7 : (1076579579/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (1295909003/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (579983941/2000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (1579677609/5000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (4881013/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (4920827/16777216) := rpow_mid 8 (by norm_num) rp69 rp70 h1 h2
  have hx8r : (23770096262931517331/819200000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (59453313118193665657/2048000000000000000) := imul_nn (23770096262931517331/819200000000000000) (59453313118193665657/2048000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (4071695/1048576) (4086513/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (7967/2048) (7409/1048576) (by norm_num) hx8
  have hc8r : (-7374892873/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1819633631/2500000000) := cos_encl2 _ (7967/2048) (isub (-7374892873/10000000000) (-1819633631/2500000000) (imul_py (-7326805147/10000000000) (-29306489/40000000) pt18.1 hd8.1 (by norm_num)) (imul_nx (-24043863/5000000000) (24043863/5000000000) pt18.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-685749701/1000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3376894017/5000000000) := sin_encl2 _ (7967/2048) (iadd (-685749701/1000000000) (-3376894017/5000000000) (imul_py (-6805727467/10000000000) (-6805557577/10000000000) pt18.2 hd8.1 (by norm_num)) (imul_nx (-51769543/10000000000) (51769543/10000000000) pt18.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-7374892873/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-1819633631/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-685749701/1000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-3376894017/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-540771663/2500000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-1058775831/5000000000) := imul_px (-540771663/2500000000) (-1058775831/5000000000) hp8 hc8 (by norm_num)
  have hi8 : (-20113323/100000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-1964886617/10000000000) := imul_px (-20113323/100000000) (-1964886617/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (-1086507073/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-821642659/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (177717481/2000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (1194468601/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (142229/524288) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (4590565/16777216) := rpow_mid 9 (by norm_num) rp71 rp72 h1 h2
  have hx9r : (6279118535879907851/204800000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (62820847890645340601/2048000000000000000) := imul_nn (6279118535879907851/204800000000000000) (62820847890645340601/2048000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (5795325/1048576) (5810691/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (5667/1024) (7683/1048576) (by norm_num) hx9
  have hc9r : (5682481/7812500) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (7373554033/10000000000) := cos_encl2 _ (5667/1024) (isub (5682481/7812500) (7373554033/10000000000) (imul_nn (7323466561/10000000000) (457728947/625000000) pt21.1 hd9.1 (by norm_num)) (imul_nx (-49890881/10000000000) (49890881/10000000000) pt21.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-6862769527/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3377632309/5000000000) := sin_encl2 _ (5667/1024) (iadd (-6862769527/10000000000) (-3377632309/5000000000) (imul_py (-3404554231/5000000000) (-6808925683/10000000000) pt21.2 hd9.1 (by norm_num)) (imul_px (-10732213/2000000000) (10732213/2000000000) pt21.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (5682481/7812500) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (7373554033/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-6862769527/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-3377632309/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (197317771/1000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (2017544453/10000000000) := imul_nn (197317771/1000000000) (2017544453/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (-1877784109/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-366514027/2000000000) := imul_px (-1877784109/10000000000) (-366514027/2000000000) hp9 hs9 (by norm_num)
  have hS9 : (886670637/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (597950897/5000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-30912397/312500000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-319050767/5000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2137665/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (4313963/16777216) := rpow_mid 10 (by norm_num) rp73 rp74 h1 h2
  have hx10r : (2632085019800424041/81920000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (32916605196909136179/1024000000000000000) := imul_nn (2632085019800424041/81920000000000000) (32916605196909136179/1024000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (374349/524288) (382387/524288) hx10r (by norm_num)
  have hd10 := dtrig _ (739/1024) (4019/524288) (by norm_num) hx10
  have hc10r : (7456107779/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (7557613837/10000000000) := cos_encl2 _ (739/1024) (isub (7456107779/10000000000) (7557613837/10000000000) (imul_nn (3753375263/5000000000) (750697109/1000000000) pt24.1 hd10.1 (by norm_num)) (imul_px (-50642747/10000000000) (50642747/10000000000) pt24.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (6548725599/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (6664011093/10000000000) := sin_encl2 _ (739/1024) (iadd (6548725599/10000000000) (6664011093/10000000000) (imul_nn (6606271293/10000000000) (6606465399/10000000000) pt24.2 hd10.1 (by norm_num)) (imul_px (-28772847/5000000000) (28772847/5000000000) pt24.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (7456107779/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (7557613837/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (6548725599/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (6664011093/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (190003641/1000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (485826529/2500000000) := imul_nn (190003641/1000000000) (485826529/2500000000) hp10 hc10 (by norm_num)
  have hi10 : (1668808639/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (107095753/625000000) := imul_nn (1668808639/10000000000) (107095753/625000000) hp10 hs10 (by norm_num)
  have hS10 : (2786707047/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (313920791/1000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (135922387/2000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (537715257/5000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (2020053/8388608) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4078131/16777216) := rpow_mid 11 (by norm_num) rp75 rp76 h1 h2
  have hx11r : (13705170431673734027/409600000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (68558223744603728433/2048000000000000000) := imul_nn (13705170431673734027/409600000000000000) (68558223744603728433/2048000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (2143017/1048576) (2159831/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (2101/1024) (8407/1048576) (by norm_num) hx11
  have hc11r : (-4697397493/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4555089713/10000000000) := cos_encl2 _ (2101/1024) (isub (-4697397493/10000000000) (-4555089713/10000000000) (imul_py (-92526359/200000000) (-578271157/1250000000) pt27.1 hd11.1 (by norm_num)) (imul_px (-71079543/10000000000) (71079543/10000000000) pt27.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (1765625711/2000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (4451298439/5000000000) := sin_encl2 _ (2101/1024) (iadd (1765625711/2000000000) (4451298439/5000000000) (imul_nn (1773044049/2000000000) (2216376297/2500000000) pt27.2 hd11.1 (by norm_num)) (imul_nx (-3709169/1000000000) (3709169/1000000000) pt27.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-4697397493/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-4555089713/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (1765625711/2000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (4451298439/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-570911239/5000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-34278343/312500000) := imul_px (-570911239/5000000000) (-34278343/312500000) hp11 hc11 (by norm_num)
  have hi11 : (2125893541/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (216400363/1000000000) := imul_nn (2125893541/10000000000) (216400363/1000000000) hp11 hs11 (by norm_num)
  have hS11 : (1644884569/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (1021150467/5000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (701376369/2500000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (101232317/312500000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (1918341/8388608) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (3874109/16777216) := rpow_mid 12 (by norm_num) rp77 rp78 h1 h2
  have hx12r : (28404967913715917153/819200000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (71045966024114239763/2048000000000000000) := imul_nn (28404967913715917153/819200000000000000) (71045966024114239763/2048000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (3415981/1048576) (3433555/1048576) hx12r (by norm_num)
  have hd12 := dtrig _ (6689/2048) (8787/1048576) (by norm_num) hx12
  have hc12r : (-4966490497/5000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1238977123/1250000000) := cos_encl2 _ (6689/2048) (isub (-4966490497/5000000000) (-1238977123/1250000000) (imul_py (-9922573189/10000000000) (-9922224789/10000000000) pt30.1 hd12.1 (by norm_num)) (imul_nx (-2081561/2000000000) (2081561/2000000000) pt30.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-1325141401/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1158796729/10000000000) := sin_encl2 _ (6689/2048) (iadd (-1325141401/10000000000) (-1158796729/10000000000) (imul_py (-124199087/1000000000) (-62097363/500000000) pt30.2 hd12.1 (by norm_num)) (imul_nx (-83150531/10000000000) (83150531/10000000000) pt30.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-4966490497/5000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-1238977123/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-1325141401/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-1158796729/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-1146836611/5000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-1133337313/5000000000) := imul_px (-1146836611/5000000000) (-1133337313/5000000000) hp12 hc12 (by norm_num)
  have hi12 : (-152997441/5000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-264998349/10000000000) := imul_px (-152997441/5000000000) (-264998349/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (-648788653/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-56093423/2500000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (1249755297/5000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (594887159/2000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (3658607/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (3695453/16777216) := rpow_mid 13 (by norm_num) rp79 rp80 h1 h2
  have hx13r : (29319936105132107169/819200000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (7333446707920833613/204800000000000000) := imul_nn (29319936105132107169/819200000000000000) (7333446707920833613/204800000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (1146795/262144) (1151317/262144) hx13r (by norm_num)
  have hd13 := dtrig _ (8977/2048) (2261/262144) (by norm_num) hx13
  have hc13r : (-3313424807/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-630012163/2000000000) := cos_encl2 _ (8977/2048) (isub (-3313424807/10000000000) (-630012163/2000000000) (imul_py (-807950729/2500000000) (-1615841353/5000000000) pt33.1 hd13.1 (by norm_num)) (imul_nx (-81621891/10000000000) (81621891/10000000000) pt33.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-9491248529/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4717573867/5000000000) := sin_encl2 _ (8977/2048) (iadd (-9491248529/10000000000) (-4717573867/5000000000) (imul_py (-946337413/1000000000) (-9463022133/10000000000) pt33.2 hd13.1 (by norm_num)) (imul_nx (-27874399/10000000000) (27874399/10000000000) pt33.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-3313424807/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-630012163/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-9491248529/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-4717573867/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-72983537/1000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-686933669/10000000000) := imul_px (-72983537/1000000000) (-686933669/10000000000) hp13 hc13 (by norm_num)
  have hi13 : (-2090600899/10000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-2057522389/10000000000) := imul_px (-2090600899/10000000000) (-2057522389/10000000000) hp13 hs13 (by norm_num)
  have hS13 : (-1378624023/10000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-911307361/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (81781939/2000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (458456703/5000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (437639/2097152) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (3537397/16777216) := rpow_mid 14 (by norm_num) rp81 rp82 h1 h2
  have hx14r : (377088304185266149/10240000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (9431661013881925229/256000000000000000) := imul_nn (377088304185266149/10240000000000000) (9431661013881925229/256000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (1417963/262144) (1422613/262144) hx14r (by norm_num)
  have hd14 := dtrig _ (1387/256) (2325/262144) (by norm_num) hx14
  have hc14r : (3208491223/5000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (3276134049/5000000000) := cos_encl2 _ (1387/256) (isub (3208491223/5000000000) (3276134049/5000000000) (imul_nn (1296899549/2000000000) (6484752799/10000000000) pt36.1 hd14.1 (by norm_num)) (imul_nx (-67515299/10000000000) (67515299/10000000000) pt36.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-3834935759/5000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1888635837/2500000000) := sin_encl2 _ (1387/256) (iadd (-3834935759/5000000000) (-1888635837/2500000000) (imul_py (-1522471427/2000000000) (-7612057731/10000000000) pt36.2 hd14.1 (by norm_num)) (imul_px (-57514383/10000000000) (57514383/10000000000) pt36.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (3208491223/5000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (3276134049/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-3834935759/5000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-1888635837/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (1339112177/10000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (690757439/5000000000) := imul_nn (1339112177/10000000000) (690757439/5000000000) hp14 hc14 (by norm_num)
  have hi14 : (-1617156297/10000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-197062659/1250000000) := imul_px (-1617156297/10000000000) (-197062659/1250000000) hp14 hs14 (by norm_num)
  have hS14 : (-19755923/5000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (470207517/10000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-604123301/5000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (-329793933/5000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (3360589/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (849083/4194304) := rpow_mid 15 (by norm_num) rp83 rp84 h1 h2
  have hx15r : (30955721848788628801/819200000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (302444778514604869/8000000000000000) := imul_nn (30955721848788628801/819200000000000000) (302444778514604869/8000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 6 (92935/1048576) (111865/1048576) hx15r (by norm_num)
  have hd15 := dtrig _ (25/256) (9465/1048576) (by norm_num) hx15
  have hc15r : (9943147753/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (2490288783/2500000000) := cos_encl2 _ (25/256) (isub (9943147753/10000000000) (2490288783/2500000000) (imul_nn (9951948717/10000000000) (1244044271/1250000000) pt39.1 hd15.1 (by norm_num)) (imul_px (-2200241/2500000000) (2200241/2500000000) pt39.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (177027223/2000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (532423117/5000000000) := sin_encl2 _ (25/256) (iadd (177027223/2000000000) (532423117/5000000000) (imul_nn (974971313/10000000000) (243752759/2500000000) pt39.2 hd15.1 (by norm_num)) (imul_px (-44917599/5000000000) (44917599/5000000000) pt39.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (9943147753/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (2490288783/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (177027223/2000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (532423117/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (1991679249/10000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (100825399/500000000) := imul_nn (1991679249/10000000000) (100825399/500000000) hp15 hc15 (by norm_num)
  have hi15 : (88649353/5000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (215564451/10000000000) := imul_nn (88649353/5000000000) (215564451/10000000000) hp15 hs15 (by norm_num)
  have hS15 : (1952167403/10000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (2486715497/10000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-128868487/1250000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-88804683/2000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (404281/2097152) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (102171/524288) := rpow_mid 16 (by norm_num) rp85 rp86 h1 h2
  have hx16r : (15846730841956101451/409600000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (19817771039395791879/512000000000000000) := imul_nn (15846730841956101451/409600000000000000) (19817771039395791879/512000000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (518621/524288) (528419/524288) hx16r (by norm_num)
  have hd16 := dtrig _ (2045/2048) (4899/524288) (by norm_num) hx16
  have hc16r : (5336553219/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (5493897353/10000000000) := cos_encl2 _ (2045/2048) (isub (5336553219/10000000000) (5493897353/10000000000) (imul_nn (5415107079/10000000000) (5415343493/10000000000) pt42.1 hd16.1 (by norm_num)) (imul_px (-3927693/500000000) (3927693/500000000) pt42.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (8355817713/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (2114346939/2500000000) := sin_encl2 _ (2045/2048) (iadd (8355817713/10000000000) (2114346939/2500000000) (imul_nn (840641923/1000000000) (8406786239/10000000000) pt42.2 hd16.1 (by norm_num)) (imul_px (-50601517/10000000000) (50601517/10000000000) pt42.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (5336553219/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (5493897353/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (8355817713/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (2114346939/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (1028760467/10000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (1070627187/10000000000) := imul_nn (1028760467/10000000000) (1070627187/10000000000) hp16 hc16 (by norm_num)
  have hi16 : (402700703/2500000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (329627901/2000000000) := imul_nn (402700703/2500000000) (329627901/2000000000) hp16 hs16 (by norm_num)
  have hS16 : (298092787/1000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (889335671/2500000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (144963729/2500000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (120411609/1000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (3119899/16777216) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (49291/262144) := rpow_mid 17 (by norm_num) rp87 rp88 h1 h2
  have hx17r : (8096615433973964989/204800000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (81004402719936860601/2048000000000000000) := imul_nn (8096615433973964989/204800000000000000) (81004402719936860601/2048000000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (962141/524288) (972195/524288) hx17r (by norm_num)
  have hd17 := dtrig _ (1889/1024) (5027/524288) (by norm_num) hx17
  have hc17r : (-2797479591/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-653185083/2500000000) := cos_encl2 _ (1889/1024) (isub (-2797479591/10000000000) (-653185083/2500000000) (imul_py (-2705172137/10000000000) (-1352523893/5000000000) pt45.1 hd17.1 (by norm_num)) (imul_px (-46153727/5000000000) (46153727/5000000000) pt45.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (4800385501/5000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (386123569/400000000) := sin_encl2 _ (1889/1024) (iadd (4800385501/5000000000) (386123569/400000000) (imul_nn (4813354423/5000000000) (9627151381/10000000000) pt45.2 hd17.1 (by norm_num)) (imul_nx (-6484461/2500000000) (6484461/2500000000) pt45.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (-2797479591/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-653185083/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (4800385501/5000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (386123569/400000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (-32875673/625000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-60733303/1250000000) := imul_px (-32875673/625000000) (-60733303/1250000000) hp17 hc17 (by norm_num)
  have hi17 : (1785363903/10000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (226884089/1250000000) := imul_nn (1785363903/10000000000) (226884089/1250000000) hp17 hs17 (by norm_num)
  have hS17 : (1227458551/5000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (153573813/500000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (2365218819/10000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (1509594401/5000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (3015793/16777216) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (3050041/16777216) := rpow_mid 18 (by norm_num) rp89 rp90 h1 h2
  have hx18r : (4129979945562538193/102400000000000000) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (4131930946501742123/102400000000000000) := imul_nn (4129979945562538193/102400000000000000) (4131930946501742123/102400000000000000) hT hL18 (by norm_num)
  have hx18 := ared 6 (1380133/524288) (1390299/524288) hx18r (by norm_num)
  have hd18 := dtrig _ (5411/2048) (5083/524288) (by norm_num) hx18
  have hc18r : (-2206161611/2500000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8731357387/10000000000) := cos_encl2 _ (5411/2048) (isub (-2206161611/2500000000) (-8731357387/10000000000) (imul_py (-8778208191/10000000000) (-219444891/250000000) pt48.1 hd18.1 (by norm_num)) (imul_px (-46438253/10000000000) (46438253/10000000000) pt48.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18r : (4704561233/10000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (974999347/2000000000) := sin_encl2 _ (5411/2048) (iadd (4704561233/10000000000) (974999347/2000000000) (imul_nn (1197416607/2500000000) (239494577/500000000) pt48.2 hd18.1 (by norm_num)) (imul_nx (-17021039/2000000000) (17021039/2000000000) pt48.1 hd18.2 (by norm_num)) (by norm_num))
  have hc18 : (-2206161611/2500000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-8731357387/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc18r; exact hc18r
  have hs18 : (4704561233/10000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (974999347/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs18r; exact hs18r
  have hr18 : (-401072703/2500000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-392376877/2500000000) := imul_px (-401072703/2500000000) (-392376877/2500000000) hp18 hc18 (by norm_num)
  have hi18 : (211417419/2500000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (443128941/5000000000) := imul_nn (211417419/2500000000) (443128941/5000000000) hp18 hs18 (by norm_num)
  have hS18 : (85062629/1000000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (93873047/625000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (642177699/2000000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (976361671/2500000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (730129/4194304) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (1477153/8388608) := rpow_mid 19 (by norm_num) rp91 rp92 h1 h2
  have hx19r : (33657881970840819069/819200000000000000) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (10523056856671662947/256000000000000000) := imul_nn (33657881970840819069/819200000000000000) (10523056856671662947/256000000000000000) hT hL19 (by norm_num)
  have hx19 := ared 6 (887925/262144) (893067/262144) hx19r (by norm_num)
  have hd19 := dtrig _ (6957/2048) (2571/262144) (by norm_num) hx19
  have hc19r : (-9700448969/10000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4825216561/5000000000) := cos_encl2 _ (6957/2048) (isub (-9700448969/10000000000) (-4825216561/5000000000) (imul_py (-9675673719/10000000000) (-2418802093/2500000000) pt51.1 hd19.1 (by norm_num)) (imul_nx (-99101/40000000) (99101/40000000) pt51.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19r : (-131051303/500000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-607778637/2500000000) := sin_encl2 _ (6957/2048) (iadd (-131051303/500000000) (-607778637/2500000000) (imul_py (-2526131051/10000000000) (-2526009557/10000000000) pt51.2 hd19.1 (by norm_num)) (imul_nx (-94895009/10000000000) (94895009/10000000000) pt51.1 hd19.2 (by norm_num)) (by norm_num))
  have hc19 : (-9700448969/10000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-4825216561/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc19r; exact hc19r
  have hs19 : (-131051303/500000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-607778637/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs19r; exact hs19r
  have hr19 : (-1708155549/10000000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-26248623/156250000) := imul_px (-1708155549/10000000000) (-26248623/156250000) hp19 hc19 (by norm_num)
  have hi19 : (-230768711/5000000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-42319947/1000000000) := imul_px (-230768711/5000000000) (-42319947/1000000000) hp19 hs19 (by norm_num)
  have hS19 : (-857529259/10000000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (-2224289/125000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (2749351073/10000000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (1741123607/5000000000) := SI_step 18 hI18 hi19 (by norm_num)
  have hL20 := logb20
  have hp20 : (2832911/16777216) ≤ (((20:ℕ)):ℝ)^(-σ) ∧ (((20:ℕ)):ℝ)^(-σ) ≤ (1433131/8388608) := rpow_mid 20 (by norm_num) rp93 rp94 h1 h2
  have hx20r : (34244215618984903119/819200000000000000) ≤ t * Real.log (((20:ℕ)):ℝ) ∧ t * Real.log (((20:ℕ)):ℝ) ≤ (85650981433207774217/2048000000000000000) := imul_nn (34244215618984903119/819200000000000000) (85650981433207774217/2048000000000000000) hT hL20 (by norm_num)
  have hx20 := ared 6 (4302207/1048576) (4322945/1048576) hx20r (by norm_num)
  have hd20 := dtrig _ (8423/2048) (10369/1048576) (by norm_num) hx20
  have hc20r : (-5724727107/10000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2780588507/5000000000) := cos_encl2 _ (8423/2048) (isub (-5724727107/10000000000) (-2780588507/5000000000) (imul_py (-2821545007/5000000000) (-5642814107/10000000000) pt54.1 hd20.1 (by norm_num)) (imul_nx (-81637093/10000000000) (81637093/10000000000) pt54.2 hd20.2 (by norm_num)) (by norm_num))
  have hs20r : (-8311439103/10000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8199430387/10000000000) := sin_encl2 _ (8423/2048) (iadd (-8311439103/10000000000) (-8199430387/10000000000) (imul_py (-4127818283/5000000000) (-2063808231/2500000000) pt54.2 hd20.1 (by norm_num)) (imul_nx (-55802537/10000000000) (55802537/10000000000) pt54.1 hd20.2 (by norm_num)) (by norm_num))
  have hc20 : (-5724727107/10000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ≤ (-2780588507/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc20r; exact hc20r
  have hs20 : (-8311439103/10000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ≤ (-8199430387/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs20r; exact hs20r
  have hr20 : (-489013427/5000000000) ≤ rr 20 σ t ∧ rr 20 σ t ≤ (-939030619/10000000000) := imul_px (-489013427/5000000000) (-939030619/10000000000) hp20 hc20 (by norm_num)
  have hi20 : (-1419947271/10000000000) ≤ ii 20 σ t ∧ ii 20 σ t ≤ (-1384511979/10000000000) := imul_px (-1419947271/10000000000) (-1384511979/10000000000) hp20 hs20 (by norm_num)
  have hS20 : (-1835556113/10000000000) ≤ SR 20 σ t ∧ SR 20 σ t ≤ (-1116973739/10000000000) := SR_step 19 hS19 hr20 (by norm_num)
  have hI20 : (664701901/5000000000) ≤ SI 20 σ t ∧ SI 20 σ t ≤ (419547047/2000000000) := SI_step 19 hI19 hi20 (by norm_num)
  have e1 := imul_nx (453770581/10000000000) (188216203/2500000000) hM hS20 (by norm_num)
  have e2 := imul_nn (18550311109/10000000000) (29285326223/10000000000) hT hI20 (by norm_num)
  have e3 := icmul (-489013427/250000000) (-939030619/500000000) (((20:ℕ)):ℝ) (by positivity) hr20 (by norm_num)
  have hPR : (-55645539/1000000000) ≤ PRe 20 σ t ∧ PRe 20 σ t ≤ (2251515731/2000000000) := iadd (-55645539/1000000000) (2251515731/2000000000) (iadd (1900408169/1000000000) (6007638207/2000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-400393561/156250000) (-15586092297/10000000000) hT hS20 (by norm_num)
  have f2 := imul_py (-430199609/5000000000) (-270035147/5000000000) hM hI20 (by norm_num)
  have f3 := icmul (-1419947271/500000000) (-1384511979/500000000) (((20:ℕ)):ℝ) (by positivity) hi20 (by norm_num)
  have hPI : (260512197/1000000000) ≤ PIm 20 σ t ∧ PIm 20 σ t ≤ (13673252341/10000000000) := isub (260512197/1000000000) (13673252341/10000000000) (isub (-2508511761/1000000000) (-14725693079/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (151/256) ≤ σ ∧ σ ≤ (19/32) := ⟨h1, h2⟩
  have h2s : (23/128) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (3/16) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (95370297/2500000000) (401143827/10000000000) hM hr20 (by norm_num)
  have u2 := imul_px (-19823101771/10000000000) (-19319282753/10000000000) hT hi20 (by norm_num)
  have hY := iadd (-19441620583/10000000000) (-9459069463/5000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-1365369423/1000000000) (-3275774843/2500000000) hT hr20 (by norm_num)
  have v2 := imul_nx (562457991/10000000000) (72800031/1250000000) hM hi20 (by norm_num)
  have hYI := isub (-7118047239/5000000000) (-13665557363/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-487060547/2000000000) (-1198120117/5000000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-487844181657/2500000000) (-974748804867/5000000000) hm hsq (by norm_num)
  have hwi := imul_nn (12536668777/5000000000) (13087921143/5000000000) hT h2s (by norm_num)
  have g1 := imul_nx (1144148717/62500000) (47712471023/2500000000) hw hr20 (by norm_num)
  have g2 := imul_px (-3716831583/10000000000) (-3471433619/10000000000) hwi hi20 (by norm_num)
  have hZ := iadd (179346963137/10000000000) (187378450473/10000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-2560067669/10000000000) (-36788487/156250000) hwi hr20 (by norm_num)
  have g4 := imul_nx (26991027937/1000000000) (277085205767/10000000000) hw hi20 (by norm_num)
  have hZI := isub (-69911318359/2500000000) (-136132371269/5000000000) g3 g4 (by norm_num)
  have hPR2 : (4824946543/5000000000) ≤ PRe2 20 σ t ∧ PRe2 20 σ t ≤ (21759132491/10000000000) := PRe2_encl 20 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (8272712011/10000000000) ≤ PIm2 20 σ t ∧ PIm2 20 σ t ≤ (19656863153/10000000000) := PIm2_encl 20 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (4824946543/5000000000)^2 ≤ PRe2 20 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (8272712011/10000000000)^2 ≤ PIm2 20 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 20 σ t (151/256) (19/32) (28591/2048) (1433131/8388608) (4824946543/5000000000) (8272712011/10000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp20.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile2 (σ t : ℝ) (h1 : (37/64) ≤ σ) (h2 : σ ≤ (149/256)) (h3 : (28591/2048) ≤ t) (h4 : t ≤ (57209/4096)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (28591/2048) ≤ t ∧ t ≤ (57209/4096) := ⟨h3, h4⟩
  have hM : (-27/64) ≤ σ - 1 ∧ σ - 1 ≤ (-107/256) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2801889/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (2809487/4194304) := rpow_mid 2 (by norm_num) rp96 rp97 h1 h2
  have hx2r : (9908885519681384637/1024000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (19827128526352376153/2048000000000000000) := imul_nn (9908885519681384637/1024000000000000000) (19827128526352376153/2048000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (1778901/524288) (1781547/524288) hx2r (by norm_num)
  have hd2 := dtrig _ (3477/1024) (1323/524288) (by norm_num) hx2
  have hc2r : (-9685702449/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4836497091/5000000000) := cos_encl2 _ (3477/1024) (isub (-9685702449/10000000000) (-4836497091/5000000000) (imul_py (-387174549/400000000) (-4839666453/5000000000) pt95.1 hd2.1 (by norm_num)) (imul_nx (-1584681/2500000000) (1584681/2500000000) pt95.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-1268190059/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-796007/3200000) := sin_encl2 _ (3477/1024) (iadd (-1268190059/5000000000) (-796007/3200000) (imul_py (-627988749/2500000000) (-2511946997/10000000000) pt95.2 hd2.1 (by norm_num)) (imul_nx (-12212561/5000000000) (12212561/5000000000) pt95.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-9685702449/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-4836497091/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-1268190059/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-796007/3200000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-810976479/1250000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-1615444183/2500000000) := imul_px (-810976479/1250000000) (-1615444183/2500000000) hp2 hc2 (by norm_num)
  have hi2 : (-1698953383/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-830860159/5000000000) := imul_px (-1698953383/10000000000) (-830860159/5000000000) hp2 hs2 (by norm_num)
  have hS2 : (439023521/1250000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (884555817/2500000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-1698953383/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-830860159/5000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (4425785/8388608) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4444821/8388608) := rpow_mid 3 (by norm_num) rp99 rp100 h1 h2
  have hx3r : (15705211972641643099/1024000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (62850510422464763791/4096000000000000000) := imul_nn (15705211972641643099/1024000000000000000) (62850510422464763791/4096000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (726335/262144) (728257/262144) hx3r (by norm_num)
  have hd3 := dtrig _ (2841/1024) (961/262144) (by norm_num) hx3
  have hc3r : (-9346599049/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9320216203/10000000000) := cos_encl2 _ (2841/1024) (isub (-9346599049/10000000000) (-9320216203/10000000000) (imul_py (-1866687797/2000000000) (-9333376267/10000000000) pt98.1 hd3.1 (by norm_num)) (imul_px (-102813/78125000) (102813/78125000) pt98.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (3555595393/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (1812025437/5000000000) := sin_encl2 _ (2841/1024) (iadd (3555595393/10000000000) (1812025437/5000000000) (imul_nn (28045399/78125000) (717967039/2000000000) pt98.2 hd3.1 (by norm_num)) (imul_nx (-34215679/10000000000) (34215679/10000000000) pt98.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-9346599049/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-9320216203/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (3555595393/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (1812025437/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-198097037/400000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-614662067/1250000000) := imul_px (-198097037/400000000) (-614662067/1250000000) hp3 hc3 (by norm_num)
  have hi3 : (1875913233/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (76810157/400000000) := imul_nn (1875913233/10000000000) (76810157/400000000) hp3 hs3 (by norm_num)
  have hS3 : (-1440237757/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-344768317/2500000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (3539197/200000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (258533607/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (1871725/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (3763779/8388608) := rpow_mid 4 (by norm_num) rp102 rp103 h1 h2
  have hx4r : (19817771039376064089/1024000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (3965425705267935151/204800000000000000) := imul_nn (19817771039376064089/1024000000000000000) (3965425705267935151/204800000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (8253/16384) (8403/16384) hx4r (by norm_num)
  have hd4 := dtrig _ (1041/2048) (75/16384) (by norm_num) hx4
  have hc4r : (217833927/250000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (8758006737/10000000000) := cos_encl2 _ (1041/2048) (isub (217833927/250000000) (8758006737/10000000000) (imul_nn (545977259/625000000) (8735727673/10000000000) pt101.1 hd4.1 (by norm_num)) (imul_px (-2784883/1250000000) (2784883/1250000000) pt101.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (603361951/1250000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (2453462289/5000000000) := sin_encl2 _ (1041/2048) (iadd (603361951/1250000000) (2453462289/5000000000) (imul_nn (1216721149/2500000000) (486693559/1000000000) pt101.2 hd4.1 (by norm_num)) (imul_px (-9997247/2500000000) (9997247/2500000000) pt101.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (217833927/250000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (8758006737/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (603361951/1250000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (2453462289/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (194418529/500000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (3929519873/10000000000) := imul_nn (194418529/500000000) (3929519873/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (269252693/1250000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (2201626263/10000000000) := imul_nn (269252693/1250000000) (2201626263/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (2448132823/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (510089321/2000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (1165490697/5000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (246015987/1000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (410939/1048576) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (413531/1048576) := rpow_mid 5 (by norm_num) rp105 rp106 h1 h2
  have hx5r : (46015439354376677697/2048000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (9207433353249334291/409600000000000000) := imul_nn (46015439354376677697/2048000000000000000) (9207433353249334291/409600000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (1897143/524288) (1902921/524288) hx5r (by norm_num)
  have hd5 := dtrig _ (3711/1024) (2889/524288) (by norm_num) hx5
  have hc5r : (-888426247/1000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8832999397/10000000000) := cos_encl2 _ (3711/1024) (isub (-888426247/1000000000) (-8832999397/10000000000) (imul_py (-442934909/500000000) (-8858563687/10000000000) pt104.1 hd5.1 (by norm_num)) (imul_nx (-2556429/1000000000) (2556429/1000000000) pt104.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-37505227/80000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2295227117/5000000000) := sin_encl2 _ (3711/1024) (iadd (-37505227/80000000) (-2295227117/5000000000) (imul_py (-2319669511/5000000000) (-4639268587/10000000000) pt104.2 hd5.1 (by norm_num)) (imul_nx (-48814353/10000000000) (48814353/10000000000) pt104.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-888426247/1000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-8832999397/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-37505227/80000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-2295227117/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-109491287/312500000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-3461669863/10000000000) := imul_px (-109491287/312500000) (-3461669863/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (-1848885301/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-1799008057/10000000000) := imul_px (-1848885301/10000000000) (-1799008057/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (-1055588361/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-455611629/5000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (482096093/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (661151813/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (5913047/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (5954583/16777216) := rpow_mid 6 (by norm_num) rp108 rp109 h1 h2
  have hx6r : (51228194984672616511/2048000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (20500953495023742901/819200000000000000) := imul_nn (51228194984672616511/2048000000000000000) (20500953495023742901/819200000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (6463231/1048576) (6476033/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (3159/512) (6401/1048576) (by norm_num) hx6
  have hc6r : (992884103/1000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (2485706219/2500000000) := cos_encl2 _ (3159/512) (isub (992884103/1000000000) (2485706219/2500000000) (imul_nn (2483935097/2500000000) (4967962759/5000000000) pt107.1 hd6.1 (by norm_num)) (imul_nx (-3449679/5000000000) (3449679/5000000000) pt107.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-595433871/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-133692447/1250000000) := sin_encl2 _ (3159/512) (iadd (-595433871/5000000000) (-133692447/1250000000) (imul_py (-1130214189/10000000000) (-1130193129/10000000000) pt107.2 hd6.1 (by norm_num)) (imul_px (-60653553/10000000000) (60653553/10000000000) pt107.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (992884103/1000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (2485706219/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-595433871/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-133692447/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (3499371031/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (882228851/2500000000) := imul_nn (3499371031/10000000000) (882228851/2500000000) hp6 hc6 (by norm_num)
  have hi6 : (-211331869/5000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-188476973/5000000000) := imul_px (-211331869/5000000000) (-188476973/5000000000) hp6 hs6 (by norm_num)
  have hS6 : (244378267/1000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (1308846073/5000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (11886471/2000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (284197867/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (5405629/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (170215/524288) := rpow_mid 7 (by norm_num) rp111 rp112 h1 h2
  have hx7r : (55635517071613749989/2048000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (27830893429339093659/1024000000000000000) := imul_nn (55635517071613749989/2048000000000000000) (27830893429339093659/1024000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (133237/65536) (134091/65536) hx7r (by norm_num)
  have hd7 := dtrig _ (4177/2048) (427/65536) (by norm_num) hx7
  have hc7r : (-2287940661/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4459531693/10000000000) := cos_encl2 _ (4177/2048) (isub (-2287940661/5000000000) (-4459531693/10000000000) (imul_py (-903550891/2000000000) (-14117683/31250000) pt110.1 hd7.1 (by norm_num)) (imul_px (-58126867/10000000000) (58126867/10000000000) pt110.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (8891692063/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (8950752313/10000000000) := sin_encl2 _ (4177/2048) (iadd (8891692063/10000000000) (8950752313/10000000000) (imul_nn (4460563753/5000000000) (892131687/1000000000) pt110.2 hd7.1 (by norm_num)) (imul_nx (-29435443/10000000000) (29435443/10000000000) pt110.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-2287940661/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-4459531693/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (8891692063/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (8950752313/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-297120529/2000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-143686377/1000000000) := imul_px (-297120529/2000000000) (-143686377/1000000000) hp7 hc7 (by norm_num)
  have hi7 : (572981697/2000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (1452972703/5000000000) := imul_nn (572981697/2000000000) (1452972703/5000000000) hp7 hs7 (by norm_num)
  have hS7 : (38327201/400000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (147603547/1250000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (73108521/250000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (3190143273/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5001417/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (5042213/16777216) := rpow_mid 8 (by norm_num) rp114 rp115 h1 h2
  have hx8r : (59453313118141458491/2048000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (118962771158012710943/4096000000000000000) := imul_nn (59453313118141458491/2048000000000000000) (118962771158012710943/4096000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (2042997/524288) (2050443/524288) hx8r (by norm_num)
  have hd8 := dtrig _ (7995/2048) (3723/524288) (by norm_num) hx8
  have hc8r : (-1820527723/2500000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-448991201/625000000) := cos_encl2 _ (7995/2048) (isub (-1820527723/2500000000) (-448991201/625000000) (imul_py (-7233076237/10000000000) (-7232893871/10000000000) pt113.1 hd8.1 (by norm_num)) (imul_nx (-9806931/2000000000) (9806931/2000000000) pt113.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-6956621957/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1370744571/2000000000) := sin_encl2 _ (7995/2048) (iadd (-6956621957/10000000000) (-1370744571/2000000000) (imul_py (-107894679/156250000) (-1726271339/2500000000) pt113.2 hd8.1 (by norm_num)) (imul_nx (-51362501/10000000000) (51362501/10000000000) pt113.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-1820527723/2500000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-448991201/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-6956621957/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-1370744571/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-1094280309/5000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-214156363/1000000000) := imul_px (-1094280309/5000000000) (-214156363/1000000000) hp8 hc8 (by norm_num)
  have hi8 : (-522684599/2500000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-510786861/2500000000) := imul_px (-522684599/2500000000) (-510786861/2500000000) hp8 hs8 (by norm_num)
  have hS8 : (-1230380593/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-480367627/5000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (208400611/2500000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (1146995829/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (4670041/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (4710301/16777216) := rpow_mid 9 (by norm_num) rp117 rp118 h1 h2
  have hx9r : (15705211972648276211/512000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (125701020844878783199/4096000000000000000) := imul_nn (15705211972648276211/512000000000000000) (125701020844878783199/4096000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (5810681/1048576) (5826055/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (2841/512) (7687/1048576) (by norm_num) hx9
  have hc9r : (7373292131/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (1867935431/2500000000) := cos_encl2 _ (2841/512) (isub (7373292131/10000000000) (1867935431/2500000000) (imul_nn (18556043/25000000) (1484523331/2000000000) pt116.1 hd9.1 (by norm_num)) (imul_nx (-49125069/10000000000) (49125069/10000000000) pt116.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-6755515971/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-830813383/1250000000) := sin_encl2 _ (2841/512) (iadd (-6755515971/10000000000) (-830813383/1250000000) (imul_py (-6701101551/10000000000) (-1675230371/2500000000) pt116.2 hd9.1 (by norm_num)) (imul_px (-2720721/500000000) (2720721/500000000) pt116.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (7373292131/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (1867935431/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-6755515971/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-830813383/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (2052401099/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (2097734959/10000000000) := imul_nn (2052401099/10000000000) (2097734959/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (-474162603/2500000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-115631001/625000000) := imul_px (-474162603/2500000000) (-115631001/625000000) hp9 hs9 (by norm_num)
  have hS9 : (411010253/5000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (227399941/2000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-33220249/312500000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-703100187/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (549033/2097152) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (4431953/16777216) := rpow_mid 10 (by norm_num) rp120 rp121 h1 h2
  have hx10r : (6583321039376600801/204800000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (65864295292573704021/2048000000000000000) := imul_nn (6583321039376600801/204800000000000000) (65864295292573704021/2048000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (764613/1048576) (780603/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (1509/2048) (7995/1048576) (by norm_num) hx10
  have hc10r : (7354667019/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1491469427/2000000000) := cos_encl2 _ (1509/2048) (isub (7354667019/10000000000) (1491469427/2000000000) (imul_nn (3702949719/5000000000) (1851528679/2500000000) pt119.1 hd10.1 (by norm_num)) (imul_px (-51232419/10000000000) (51232419/10000000000) pt119.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (3331335487/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1693951001/2500000000) := sin_encl2 _ (1509/2048) (iadd (3331335487/5000000000) (1693951001/2500000000) (imul_nn (6719139831/10000000000) (6719335147/10000000000) pt119.2 hd10.1 (by norm_num)) (imul_px (-56468857/10000000000) (56468857/10000000000) pt119.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (7354667019/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (1491469427/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (3331335487/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (1693951001/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (962723469/5000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (1969969989/10000000000) := imul_nn (962723469/5000000000) (1969969989/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (1744282833/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (894965079/5000000000) := imul_nn (1744282833/10000000000) (894965079/5000000000) hp10 hs10 (by norm_num)
  have hS10 : (686866861/2500000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (1553484847/5000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (136246973/2000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (1086829971/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1038811/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4194353/16777216) := rpow_mid 11 (by norm_num) rp123 rp124 h1 h2
  have hx11r : (34279111872275717747/1024000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (137181190661573036967/4096000000000000000) := imul_nn (34279111872275717747/1024000000000000000) (137181190661573036967/4096000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (539955/262144) (544205/262144) hx11r (by norm_num)
  have hd11 := dtrig _ (4235/2048) (2125/262144) (by norm_num) hx11
  have hc11r : (-604976979/1250000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-939430929/2000000000) := cos_encl2 _ (4235/2048) (isub (-604976979/1250000000) (-939430929/2000000000) (imul_py (-596070447/1250000000) (-4768406901/10000000000) pt122.1 hd11.1 (by norm_num)) (imul_px (-2226633/312500000) (2226633/312500000) pt122.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (8750868489/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1103558431/1250000000) := sin_encl2 _ (4235/2048) (iadd (8750868489/10000000000) (1103558431/1250000000) (imul_nn (8789523571/10000000000) (4394906183/5000000000) pt122.2 hd11.1 (by norm_num)) (imul_nx (-19327541/5000000000) (19327541/5000000000) pt122.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-604976979/1250000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-939430929/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (8750868489/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (1103558431/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-604984047/5000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-232670589/2000000000) := imul_px (-604984047/5000000000) (-232670589/2000000000) hp11 hc11 (by norm_num)
  have hi11 : (1083671861/5000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (2207142647/10000000000) := imul_nn (1083671861/5000000000) (2207142647/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (30749987/200000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (1943616749/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (2848578587/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (1646986309/5000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (123439/524288) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (1994291/8388608) := rpow_mid 12 (by norm_num) rp126 rp127 h1 h2
  have hx12r : (71045966024061918233/2048000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (142159024527772779637/4096000000000000000) := imul_nn (71045966024061918233/2048000000000000000) (142159024527772779637/4096000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (429193/131072) (431351/131072) hx12r (by norm_num)
  have hd12 := dtrig _ (6723/2048) (1079/131072) (by norm_num) hx12
  have hc12r : (-991216661/1000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1236084187/1250000000) := cos_encl2 _ (6723/2048) (isub (-991216661/1000000000) (-1236084187/1250000000) (imul_py (-9900587789/10000000000) (-9900252317/10000000000) pt125.1 hd12.1 (by norm_num)) (imul_nx (-11578821/10000000000) (11578821/10000000000) pt125.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-1488045167/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-331247979/2500000000) := sin_encl2 _ (6723/2048) (iadd (-1488045167/10000000000) (-331247979/2500000000) (imul_py (-351635593/2500000000) (-1406494711/10000000000) pt125.2 hd12.1 (by norm_num)) (imul_nx (-16300559/2000000000) (16300559/2000000000) pt125.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-991216661/1000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-1236084187/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-1488045167/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-331247979/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-1178249399/5000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-145512577/625000000) := imul_px (-1178249399/5000000000) (-145512577/625000000) hp12 hc12 (by norm_num)
  have hi12 : (-176882451/5000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-311957697/10000000000) := imul_px (-176882451/5000000000) (-311957697/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (-102374931/1250000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-384584483/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (498962737/2000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (2982014921/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (3770247/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (3808217/16777216) := rpow_mid 13 (by norm_num) rp129 rp130 h1 h2
  have hx13r : (73334467079155986009/2048000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (14673818779106815787/409600000000000000) := imul_nn (73334467079155986009/2048000000000000000) (14673818779106815787/409600000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (575657/131072) (577879/131072) hx13r (by norm_num)
  have hd13 := dtrig _ (2253/512) (1111/131072) (by norm_num) hx13
  have hc13r : (-3150281681/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1494415293/5000000000) := cos_encl2 _ (2253/512) (isub (-3150281681/10000000000) (-1494415293/5000000000) (imul_py (-306961127/1000000000) (-3069500997/10000000000) pt128.1 hd13.1 (by norm_num)) (imul_nx (-80670411/10000000000) (80670411/10000000000) pt128.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-2385809837/2500000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9490859823/10000000000) := sin_encl2 _ (2253/512) (iadd (-2385809837/2500000000) (-9490859823/10000000000) (imul_py (-2379305133/2500000000) (-9516878639/10000000000) pt128.2 hd13.1 (by norm_num)) (imul_nx (-25409/9765625) (25409/9765625) pt128.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-3150281681/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-1494415293/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-2385809837/2500000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-9490859823/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-178768579/2500000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-671662661/10000000000) := imul_px (-178768579/2500000000) (-671662661/10000000000) hp13 hc13 (by norm_num)
  have hi13 : (-2166195293/10000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-426565239/2000000000) := imul_px (-2166195293/10000000000) (-426565239/2000000000) hp13 hs13 (by norm_num)
  have hS13 : (-383518441/2500000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-132030893/1250000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (41077299/1250000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (424594363/5000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (3611081/16777216) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (3648505/16777216) := rpow_mid 14 (by norm_num) rp132 rp133 h1 h2
  have hx14r : (943166101387537789/25600000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (18872228846251304971/512000000000000000) := imul_nn (943166101387537789/25600000000000000) (18872228846251304971/512000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (5689799/1048576) (5708345/1048576) hx14r (by norm_num)
  have hd14 := dtrig _ (11131/2048) (9273/1048576) (by norm_num) hx14
  have hc14r : (1309461087/2000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (835027869/1250000000) := cos_encl2 _ (11131/2048) (isub (1309461087/2000000000) (835027869/1250000000) (imul_nn (6613634881/10000000000) (3306946753/5000000000) pt131.1 hd14.1 (by norm_num)) (imul_nx (-33164723/5000000000) (33164723/5000000000) pt131.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-7558916953/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-186041119/250000000) := sin_encl2 _ (11131/2048) (iadd (-7558916953/10000000000) (-186041119/250000000) (imul_py (-3750213751/5000000000) (-7500134211/10000000000) pt131.2 hd14.1 (by norm_num)) (imul_px (-58489451/10000000000) (58489451/10000000000) pt131.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (1309461087/2000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (835027869/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-7558916953/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-186041119/250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (1409223691/10000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (1452733687/10000000000) := imul_nn (1409223691/10000000000) (1452733687/10000000000) hp14 hc14 (by norm_num)
  have hi14 : (-1643821377/10000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-1601718783/10000000000) := imul_px (-1643821377/10000000000) (-1601718783/10000000000) hp14 hs14 (by norm_num)
  have hS14 : (-124850073/10000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (396486543/10000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-263040597/2000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (-752530057/10000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (3468947/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (3505843/16777216) := rpow_mid 15 (by norm_num) rp135 rp136 h1 h2
  have hx15r : (77425863299686439161/2048000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (605175171698857331/16000000000000000) := imul_nn (77425863299686439161/2048000000000000000) (605175171698857331/16000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 6 (111279/1048576) (130385/1048576) hx15r (by norm_num)
  have hd15 := dtrig _ (59/512) (9553/1048576) (by norm_num) hx15
  have hc15r : (992279123/1000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1988830757/2000000000) := cos_encl2 _ (59/512) (isub (992279123/1000000000) (1988830757/2000000000) (imul_nn (4966633191/5000000000) (9933678633/10000000000) pt134.1 hd15.1 (by norm_num)) (imul_px (-654697/625000000) (654697/625000000) pt134.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (529623557/5000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (310073853/2500000000) := sin_encl2 _ (59/512) (iadd (529623557/5000000000) (310073853/2500000000) (imul_nn (287436851/2500000000) (574897561/5000000000) pt134.2 hd15.1 (by norm_num)) (imul_px (-9050029/1000000000) (9050029/1000000000) pt134.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (992279123/1000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (1988830757/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (529623557/5000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (310073853/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (1025844719/5000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (2077975389/10000000000) := imul_nn (1025844719/5000000000) (2077975389/10000000000) hp15 hc15 (by norm_num)
  have hi15 : (54753901/2500000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (16198609/625000000) := imul_nn (54753901/2500000000) (16198609/625000000) hp15 hs15 (by norm_num)
  have hS15 : (385367873/2000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (618615483/2500000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-1096187381/10000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-493352313/10000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (3341059/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (1688723/8388608) := rpow_mid 16 (by norm_num) rp138 rp139 h1 h2
  have hx16r : (39635542078765365811/1024000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (39654257052666708321/1024000000000000000) := imul_nn (39635542078765365811/1024000000000000000) (39654257052666708321/1024000000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (8253/8192) (8403/8192) hx16r (by norm_num)
  have hd16 := dtrig _ (1041/1024) (75/8192) (by norm_num) hx16
  have hc16r : (5184517507/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (42723497/80000000) := cos_encl2 _ (1041/1024) (isub (5184517507/10000000000) (42723497/80000000) (imul_nn (5262367039/10000000000) (5262587593/10000000000) pt137.1 hd16.1 (by norm_num)) (imul_px (-19462383/2500000000) (19462383/2500000000) pt137.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (4227353993/5000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (2137856303/2500000000) := sin_encl2 _ (1041/1024) (iadd (4227353993/5000000000) (2137856303/2500000000) (imul_nn (1700577683/2000000000) (8503244783/10000000000) pt137.2 hd16.1 (by norm_num)) (imul_px (-48180429/10000000000) (48180429/10000000000) pt137.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (5184517507/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (42723497/80000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (4227353993/5000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (2137856303/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (258114619/2500000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (268772811/2500000000) := imul_nn (258114619/2500000000) (268772811/2500000000) hp16 hc16 (by norm_num)
  have hi16 : (67347713/400000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (1721499973/10000000000) := imul_nn (67347713/400000000) (1721499973/10000000000) hp16 hs16 (by norm_num)
  have hS16 : (2959297841/10000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (443694147/1250000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (146876361/2500000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (61407383/500000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (403153/2097152) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (3261121/16777216) := rpow_mid 17 (by norm_num) rp141 rp142 h1 h2
  have hx17r : (20251100679971099029/512000000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (162085302200163263199/4096000000000000000) := imul_nn (20251100679971099029/512000000000000000) (162085302200163263199/4096000000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (1943865/1048576) (1963719/1048576) hx17r (by norm_num)
  have hd17 := dtrig _ (477/256) (9927/1048576) (by norm_num) hx17
  have hc17r : (-1486987809/5000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-558509043/2000000000) := cos_encl2 _ (477/256) (isub (-1486987809/5000000000) (-558509043/2000000000) (imul_py (-2883325023/10000000000) (-288319581/1000000000) pt140.1 hd17.1 (by norm_num)) (imul_px (-18130119/2000000000) (18130119/2000000000) pt140.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (596723599/625000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (2400650071/2500000000) := sin_encl2 _ (477/256) (iadd (596723599/625000000) (2400650071/2500000000) (imul_nn (9574874383/10000000000) (1915060697/2000000000) pt140.2 hd17.1 (by norm_num)) (imul_nx (-27296799/10000000000) (27296799/10000000000) pt140.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (-1486987809/5000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-558509043/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (596723599/625000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (2400650071/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (-578075311/10000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-53683423/1000000000) := imul_px (-578075311/10000000000) (-53683423/1000000000) hp17 hc17 (by norm_num)
  have hi17 : (917705189/5000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (1866533843/10000000000) := imul_nn (917705189/5000000000) (1866533843/10000000000) hp17 hs17 (by norm_num)
  have hS17 : (238122253/1000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (1506359473/5000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (1211457911/5000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (3094681503/10000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (779923/4194304) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (197195/1048576) := rpow_mid 18 (by norm_num) rp144 rp145 h1 h2
  have hx18r : (10329827366247793673/256000000000000000) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (8267763894876645277/204800000000000000) := imul_nn (10329827366247793673/256000000000000000) (8267763894876645277/204800000000000000) hT hL18 (by norm_num)
  have hx18 := ared 6 (43441/16384) (43759/16384) hx18r (by norm_num)
  have hd18 := dtrig _ (2725/1024) (159/16384) (by norm_num) hx18
  have hc18r : (-4456339097/5000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8822553903/10000000000) := cos_encl2 _ (2725/1024) (isub (-4456339097/5000000000) (-8822553903/10000000000) (imul_py (-221695621/250000000) (-8867407257/10000000000) pt143.1 hd18.1 (by norm_num)) (imul_px (-22426677/5000000000) (22426677/5000000000) pt143.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18r : (4535593789/10000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (2353964319/5000000000) := sin_encl2 _ (2725/1024) (iadd (4535593789/10000000000) (2353964319/5000000000) (imul_nn (577706549/1250000000) (924374007/2000000000) pt143.2 hd18.1 (by norm_num)) (imul_nx (-86058603/10000000000) (86058603/10000000000) pt143.1 hd18.2 (by norm_num)) (by norm_num))
  have hc18 : (-4456339097/5000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-8822553903/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc18r; exact hc18r
  have hs18 : (4535593789/10000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (2353964319/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs18r; exact hs18r
  have hr18 : (-83805827/500000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-164053743/1000000000) := imul_px (-83805827/500000000) (-164053743/1000000000) hp18 hc18 (by norm_num)
  have hi18 : (843385199/10000000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (885372151/10000000000) := imul_nn (843385199/10000000000) (885372151/10000000000) hp18 hs18 (by norm_num)
  have hS18 : (70510599/1000000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (343045379/2500000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (3266301021/10000000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (1990026827/5000000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (377881/2097152) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (382253/2097152) := rpow_mid 19 (by norm_num) rp147 rp148 h1 h2
  have hx19r : (84184454853320781909/2048000000000000000) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (21056051194898015653/512000000000000000) := imul_nn (84184454853320781909/2048000000000000000) (21056051194898015653/512000000000000000) hT hL19 (by norm_num)
  have hx19 := ared 6 (893013/262144) (898219/262144) hx19r (by norm_num)
  have hd19 := dtrig _ (6997/2048) (2603/262144) (by norm_num) hx19
  have hc19r : (-9651448129/10000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9597063251/10000000000) := cos_encl2 _ (6997/2048) (isub (-9651448129/10000000000) (-9597063251/10000000000) (imul_py (-962449293/1000000000) (-192480369/200000000) pt146.1 hd19.1 (by norm_num)) (imul_nx (-26955199/10000000000) (26955199/10000000000) pt146.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19r : (-2810183147/10000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-261891349/1000000000) := sin_encl2 _ (6997/2048) (iadd (-2810183147/10000000000) (-261891349/1000000000) (imul_py (-2714615233/10000000000) (-678620351/2500000000) pt146.2 hd19.1 (by norm_num)) (imul_nx (-47783957/5000000000) (47783957/5000000000) pt146.1 hd19.2 (by norm_num)) (by norm_num))
  have hc19 : (-9651448129/10000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-9597063251/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc19r; exact hc19r
  have hs19 : (-2810183147/10000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-261891349/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs19r; exact hs19r
  have hr19 : (-351838589/2000000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-864636387/5000000000) := imul_px (-351838589/2000000000) (-864636387/5000000000) hp19 hc19 (by norm_num)
  have hi19 : (-512218923/10000000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-471896003/10000000000) := imul_px (-512218923/10000000000) (-471896003/10000000000) hp19 hs19 (by norm_num)
  have hS19 : (-210817391/2000000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (-178545629/5000000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (1377041049/5000000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (3508157651/10000000000) := SI_step 18 hI18 hi19 (by norm_num)
  have hL20 := logb20
  have hp20 : (1467065/8388608) ≤ (((20:ℕ)):ℝ)^(-σ) ∧ (((20:ℕ)):ℝ)^(-σ) ≤ (2968673/16777216) := rpow_mid 20 (by norm_num) rp150 rp151 h1 h2
  have hx20r : (85650981433155223959/2048000000000000000) ≤ t * Real.log (((20:ℕ)):ℝ) ∧ t * Real.log (((20:ℕ)):ℝ) ≤ (171382847637801530383/4096000000000000000) := imul_nn (85650981433155223959/2048000000000000000) (171382847637801530383/4096000000000000000) hT hL20 (by norm_num)
  have hx20 := ared 6 (2161239/524288) (2171817/524288) hx20r (by norm_num)
  have hd20 := dtrig _ (8463/2048) (5289/524288) (by norm_num) hx20
  have hc20r : (-5565159559/10000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2698061843/5000000000) := cos_encl2 _ (8463/2048) (isub (-5565159559/10000000000) (-2698061843/5000000000) (imul_py (-685097633/1250000000) (-5480502181/10000000000) pt149.1 hd20.1 (by norm_num)) (imul_nx (-16875699/2000000000) (16875699/2000000000) pt149.2 hd20.2 (by norm_num)) (by norm_num))
  have hs20r : (-1052445189/1250000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8308556029/10000000000) := sin_encl2 _ (8463/2048) (iadd (-1052445189/1250000000) (-8308556029/10000000000) (imul_py (-8364271573/10000000000) (-522740373/625000000) pt149.2 hd20.1 (by norm_num)) (imul_nx (-55289939/10000000000) (55289939/10000000000) pt149.1 hd20.2 (by norm_num)) (by norm_num))
  have hc20 : (-5565159559/10000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ≤ (-2698061843/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc20r; exact hc20r
  have hs20 : (-1052445189/1250000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ≤ (-8308556029/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs20r; exact hs20r
  have hr20 : (-984736617/10000000000) ≤ rr 20 σ t ∧ rr 20 σ t ≤ (-117964509/1250000000) := imul_px (-984736617/10000000000) (-117964509/1250000000) hp20 hc20 (by norm_num)
  have hi20 : (-744906811/5000000000) ≤ ii 20 σ t ∧ ii 20 σ t ≤ (-181633111/1250000000) := imul_px (-744906811/5000000000) (-181633111/1250000000) hp20 hs20 (by norm_num)
  have hS20 : (-509705893/2500000000) ≤ SR 20 σ t ∧ SR 20 σ t ≤ (-130080733/1000000000) := SR_step 19 hS19 hr20 (by norm_num)
  have hI20 : (316067119/2500000000) ≤ SI 20 σ t ∧ SI 20 σ t ≤ (2055092763/10000000000) := SI_step 19 hI19 hi20 (by norm_num)
  have hL21 := logb21
  have hp21 : (2851981/16777216) ≤ (((21:ℕ)):ℝ)^(-σ) ∧ (((21:ℕ)):ℝ)^(-σ) ≤ (1443053/8388608) := rpow_mid 21 (by norm_num) rp153 rp154 h1 h2
  have hx21r : (87045941016923454271/2048000000000000000) ≤ t * Real.log (((21:ℕ)):ℝ) ∧ t * Real.log (((21:ℕ)):ℝ) ≤ (1088588025873566393/25600000000000000) := imul_nn (87045941016923454271/2048000000000000000) (1088588025873566393/25600000000000000) hT hL21 (by norm_num)
  have hx21 := ared 6 (5037133/1048576) (5058483/1048576) hx21r (by norm_num)
  have hd21 := dtrig _ (9859/2048) (10675/1048576) (by norm_num) hx21
  have hc21r : (456340143/5000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1115292819/10000000000) := cos_encl2 _ (9859/2048) (isub (456340143/5000000000) (1115292819/10000000000) (imul_nn (506980139/5000000000) (1014012827/10000000000) pt152.1 hd21.1 (by norm_num)) (imul_nx (-12659999/1250000000) (12659999/1250000000) pt152.2 hd21.2 (by norm_num)) (by norm_num))
  have hs21r : (-1244847399/1250000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9937617389/10000000000) := sin_encl2 _ (9859/2048) (iadd (-1244847399/1250000000) (-9937617389/10000000000) (imul_py (-9948456061/10000000000) (-248698513/250000000) pt152.2 hd21.1 (by norm_num)) (imul_px (-10323131/10000000000) (10323131/10000000000) pt152.1 hd21.2 (by norm_num)) (by norm_num))
  have hc21 : (456340143/5000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ≤ (1115292819/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc21r; exact hc21r
  have hs21 : (-1244847399/1250000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ≤ (-9937617389/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs21r; exact hs21r
  have hr21 : (155147721/10000000000) ≤ rr 21 σ t ∧ rr 21 σ t ≤ (11991163/625000000) := imul_nn (155147721/10000000000) (11991163/625000000) hp21 hc21 (by norm_num)
  have hi21 : (-1713162207/10000000000) ≤ ii 21 σ t ∧ ii 21 σ t ≤ (-844654321/5000000000) := imul_px (-1713162207/10000000000) (-844654321/5000000000) hp21 hs21 (by norm_num)
  have hS21 : (-1883675851/10000000000) ≤ SR 21 σ t ∧ SR 21 σ t ≤ (-554474361/5000000000) := SR_step 20 hS20 hr21 (by norm_num)
  have hI21 : (-448893731/10000000000) ≤ SI 21 σ t ∧ SI 21 σ t ≤ (365784121/10000000000) := SI_step 20 hI20 hi21 (by norm_num)
  have hL22 := logb22
  have hp22 : (693949/4194304) ≤ (((22:ℕ)):ℝ)^(-σ) ∧ (((22:ℕ)):ℝ)^(-σ) ≤ (175595/1048576) := rpow_mid 22 (by norm_num) rp156 rp157 h1 h2
  have hx22r : (88375994783940651443/2048000000000000000) ≤ t * Real.log (((22:ℕ)):ℝ) ∧ t * Real.log (((22:ℕ)):ℝ) ≤ (176835447714227216517/4096000000000000000) := imul_nn (88375994783940651443/2048000000000000000) (176835447714227216517/4096000000000000000) hT hL22 (by norm_num)
  have hx22 := ared 6 (5718037/1048576) (5739499/1048576) hx22r (by norm_num)
  have hd22 := dtrig _ (11189/2048) (10731/1048576) (by norm_num) hx22
  have hc22r : (1349691809/2000000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (13796877/20000000) := cos_encl2 _ (11189/2048) (isub (1349691809/2000000000) (13796877/20000000) (imul_nn (1705817527/2500000000) (6823627437/10000000000) pt155.1 hd22.1 (by norm_num)) (imul_nx (-74811063/10000000000) (74811063/10000000000) pt155.2 hd22.2 (by norm_num)) (by norm_num))
  have hs22r : (-3689984783/5000000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7239922403/10000000000) := sin_encl2 _ (11189/2048) (iadd (-3689984783/5000000000) (-7239922403/10000000000) (imul_py (-7310137387/10000000000) (-3654877291/5000000000) pt155.2 hd22.1 (by norm_num)) (imul_px (-69832179/10000000000) (69832179/10000000000) pt155.1 hd22.2 (by norm_num)) (by norm_num))
  have hc22 : (1349691809/2000000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ≤ (13796877/20000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc22r; exact hc22r
  have hs22 : (-3689984783/5000000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ≤ (-7239922403/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs22r; exact hs22r
  have hr22 : (558267403/5000000000) ≤ rr 22 σ t ∧ rr 22 σ t ≤ (577607779/5000000000) := imul_nn (558267403/5000000000) (577607779/5000000000) hp22 hc22 (by norm_num)
  have hi22 : (-1235852963/10000000000) ≤ ii 22 σ t ∧ ii 22 σ t ≤ (-1197847583/10000000000) := imul_px (-1235852963/10000000000) (-1197847583/10000000000) hp22 hs22 (by norm_num)
  have hS22 : (-153428209/2000000000) ≤ SR 22 σ t ∧ SR 22 σ t ≤ (11566709/2500000000) := SR_step 21 hS21 hr22 (by norm_num)
  have hI22 : (-842373347/5000000000) ≤ SI 22 σ t ∧ SI 22 σ t ≤ (-416031731/5000000000) := SI_step 21 hI21 hi22 (by norm_num)
  have hL23 := logb23
  have hp23 : (2704901/16777216) ≤ (((23:ℕ)):ℝ)^(-σ) ∧ (((23:ℕ)):ℝ)^(-σ) ≤ (2738239/16777216) := rpow_mid 23 (by norm_num) rp159 rp160 h1 h2
  have hx23r : (44823457563801668873/1024000000000000000) ≤ t * Real.log (((23:ℕ)):ℝ) ∧ t * Real.log (((23:ℕ)):ℝ) ≤ (179378488599142058823/4096000000000000000) := imul_nn (44823457563801668873/1024000000000000000) (179378488599142058823/4096000000000000000) hT hL23 (by norm_num)
  have hx23 := ared 6 (3184261/524288) (3195259/524288) hx23r (by norm_num)
  have hd23 := dtrig _ (3115/512) (5499/524288) (by norm_num) hx23
  have hc23r : (9780955677/10000000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (491150273/500000000) := cos_encl2 _ (3115/512) (isub (9780955677/10000000000) (491150273/500000000) (imul_nn (1225213873/1250000000) (9802250153/10000000000) pt158.1 hd23.1 (by norm_num)) (imul_nx (-20755307/10000000000) (20755307/10000000000) pt158.2 hd23.2 (by norm_num)) (by norm_num))
  have hs23r : (-2081672279/10000000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1875941429/10000000000) := sin_encl2 _ (3115/512) (iadd (-2081672279/10000000000) (-1875941429/10000000000) (imul_py (-989430639/5000000000) (-197875243/1000000000) pt158.2 hd23.1 (by norm_num)) (imul_px (-102811001/10000000000) (102811001/10000000000) pt158.1 hd23.2 (by norm_num)) (by norm_num))
  have hc23 : (9780955677/10000000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ≤ (491150273/500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc23r; exact hc23r
  have hs23 : (-2081672279/10000000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ≤ (-1875941429/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs23r; exact hs23r
  have hr23 : (315386257/2000000000) ≤ rr 23 σ t ∧ rr 23 σ t ≤ (1603230039/10000000000) := imul_nn (315386257/2000000000) (1603230039/10000000000) hp23 hc23 (by norm_num)
  have hi23 : (-339753403/10000000000) ≤ ii 23 σ t ∧ ii 23 σ t ≤ (-12097921/400000000) := imul_px (-339753403/10000000000) (-12097921/400000000) hp23 hs23 (by norm_num)
  have hS23 : (5061189/62500000) ≤ SR 23 σ t ∧ SR 23 σ t ≤ (527839/3200000) := SR_step 22 hS22 hr23 (by norm_num)
  have hI23 : (-2024500097/10000000000) ≤ SI 23 σ t ∧ SI 23 σ t ≤ (-1134511487/10000000000) := SI_step 22 hI22 hi23 (by norm_num)
  have e1 := imul_py (-139176299/2000000000) (-169233507/5000000000) hM hS23 (by norm_num)
  have e2 := imul_px (-28276275891/10000000000) (-7919145001/5000000000) hT hI23 (by norm_num)
  have e3 := icmul (7253883911/2000000000) (36874290897/10000000000) (((23:ℕ)):ℝ) (by positivity) hr23 (by norm_num)
  have hPR : (7297262169/10000000000) ≤ PRe 23 σ t ∧ PRe 23 σ t ≤ (20697533881/10000000000) := iadd (7297262169/10000000000) (20697533881/10000000000) (iadd (-14486078693/5000000000) (-2022094627/1250000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (11305035523/10000000000) (23038590509/10000000000) hT hS23 (by norm_num)
  have f2 := imul_nx (118547587/2500000000) (854085979/10000000000) hM hI23 (by norm_num)
  have f3 := icmul (-7814328269/10000000000) (-278252183/400000000) (((23:ℕ)):ℝ) (by positivity) hi23 (by norm_num)
  have hPI : (17407254119/10000000000) ≤ PIm 23 σ t ∧ PIm 23 σ t ≤ (3037872843/1000000000) := isub (17407254119/10000000000) (3037872843/1000000000) (isub (1306368693/1250000000) (22564400161/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (37/64) ≤ σ ∧ σ ≤ (149/256) := ⟨h1, h2⟩
  have h2s : (5/32) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (21/128) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-676362673/10000000000) (-329553999/5000000000) hM hr23 (by norm_num)
  have u2 := imul_px (-949069943/2000000000) (-2111155147/5000000000) hT hi23 (by norm_num)
  have hY := iadd (-1355428097/2500000000) (-1220354573/2500000000) u1 u2 (by norm_num)
  have v1 := imul_nn (176117353/80000000) (22392379713/10000000000) hT hr23 (by norm_num)
  have v2 := imul_nx (63206911/5000000000) (143333467/10000000000) hM hi23 (by norm_num)
  have hYI := isub (10935667829/5000000000) (22265965891/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-153465271/625000000) (-483276367/2000000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-976618895829/5000000000) (-1951357805727/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (1363325119/625000000) (22914676667/10000000000) hT h2s (by norm_num)
  have g1 := imul_py (-31314895009/1000000000) (-307715717207/10000000000) hw hr23 (by norm_num)
  have g2 := imul_px (-389266969/5000000000) (-659735983/10000000000) hwi hi23 (by norm_num)
  have hZ := iadd (-78481871007/2500000000) (-30837545319/1000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (68795841/200000000) (3673749797/10000000000) hwi hr23 (by norm_num)
  have g4 := imul_nx (59018431441/10000000000) (66361918659/10000000000) hw hi23 (by norm_num)
  have hZI := isub (-62922126609/10000000000) (-13836170411/2500000000) g3 g4 (by norm_num)
  have hPR2 : (4300276447/5000000000) ≤ PRe2 23 σ t ∧ PRe2 23 σ t ≤ (22291087709/10000000000) := PRe2_encl 23 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (6046292453/10000000000) ≤ PIm2 23 σ t ∧ PIm2 23 σ t ≤ (19242536393/10000000000) := PIm2_encl 23 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (4300276447/5000000000)^2 ≤ PRe2 23 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (6046292453/10000000000)^2 ≤ PIm2 23 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 23 σ t (37/64) (149/256) (57209/4096) (2738239/16777216) (4300276447/5000000000) (6046292453/10000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp23.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile3 (σ t : ℝ) (h1 : (149/256) ≤ σ) (h2 : σ ≤ (75/128)) (h3 : (28591/2048) ≤ t) (h4 : t ≤ (57209/4096)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (28591/2048) ≤ t ∧ t ≤ (57209/4096) := ⟨h3, h4⟩
  have hM : (-107/256) ≤ σ - 1 ∧ σ - 1 ≤ (-53/128) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2794313/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11207561/16777216) := rpow_mid 2 (by norm_num) rp161 rp162 h1 h2
  have hx2r : (9908885519681384637/1024000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (19827128526352376153/2048000000000000000) := imul_nn (9908885519681384637/1024000000000000000) (19827128526352376153/2048000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (1778901/524288) (1781547/524288) hx2r (by norm_num)
  have hd2 := dtrig _ (3477/1024) (1323/524288) (by norm_num) hx2
  have hc2r : (-9685702449/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4836497091/5000000000) := cos_encl2 _ (3477/1024) (isub (-9685702449/10000000000) (-4836497091/5000000000) (imul_py (-387174549/400000000) (-4839666453/5000000000) pt95.1 hd2.1 (by norm_num)) (imul_nx (-1584681/2500000000) (1584681/2500000000) pt95.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-1268190059/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-796007/3200000) := sin_encl2 _ (3477/1024) (iadd (-1268190059/5000000000) (-796007/3200000) (imul_py (-627988749/2500000000) (-2511946997/10000000000) pt95.2 hd2.1 (by norm_num)) (imul_nx (-12212561/5000000000) (12212561/5000000000) pt95.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-9685702449/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-4836497091/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-1268190059/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-796007/3200000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-3235134513/5000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-3222152399/5000000000) := imul_px (-3235134513/5000000000) (-3222152399/5000000000) hp2 hc2 (by norm_num)
  have hi2 : (-67774379/400000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-1657227209/10000000000) := imul_px (-67774379/400000000) (-1657227209/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (1764865487/5000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (1777847601/5000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-67774379/400000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-1657227209/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (8813665/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (8851575/16777216) := rpow_mid 3 (by norm_num) rp163 rp164 h1 h2
  have hx3r : (15705211972641643099/1024000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (62850510422464763791/4096000000000000000) := imul_nn (15705211972641643099/1024000000000000000) (62850510422464763791/4096000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (726335/262144) (728257/262144) hx3r (by norm_num)
  have hd3 := dtrig _ (2841/1024) (961/262144) (by norm_num) hx3
  have hc3r : (-9346599049/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9320216203/10000000000) := cos_encl2 _ (2841/1024) (isub (-9346599049/10000000000) (-9320216203/10000000000) (imul_py (-1866687797/2000000000) (-9333376267/10000000000) pt98.1 hd3.1 (by norm_num)) (imul_px (-102813/78125000) (102813/78125000) pt98.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (3555595393/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (1812025437/5000000000) := sin_encl2 _ (2841/1024) (iadd (3555595393/10000000000) (1812025437/5000000000) (imul_nn (28045399/78125000) (717967039/2000000000) pt98.2 hd3.1 (by norm_num)) (imul_nx (-34215679/10000000000) (34215679/10000000000) pt98.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-9346599049/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-9320216203/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (3555595393/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (1812025437/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-1232804693/2500000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-4896239241/10000000000) := imul_px (-1232804693/2500000000) (-4896239241/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (933940013/5000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (956015531/5000000000) := imul_nn (933940013/5000000000) (956015531/5000000000) hp3 hs3 (by norm_num)
  have hS3 : (-700743899/5000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-1340544039/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (173520551/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (254803853/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (3723233/8388608) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (7486905/16777216) := rpow_mid 4 (by norm_num) rp165 rp166 h1 h2
  have hx4r : (19817771039376064089/1024000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (3965425705267935151/204800000000000000) := imul_nn (19817771039376064089/1024000000000000000) (3965425705267935151/204800000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (8253/16384) (8403/16384) hx4r (by norm_num)
  have hd4 := dtrig _ (1041/2048) (75/16384) (by norm_num) hx4
  have hc4r : (217833927/250000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (8758006737/10000000000) := cos_encl2 _ (1041/2048) (isub (217833927/250000000) (8758006737/10000000000) (imul_nn (545977259/625000000) (8735727673/10000000000) pt101.1 hd4.1 (by norm_num)) (imul_px (-2784883/1250000000) (2784883/1250000000) pt101.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (603361951/1250000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (2453462289/5000000000) := sin_encl2 _ (1041/2048) (iadd (603361951/1250000000) (2453462289/5000000000) (imul_nn (1216721149/2500000000) (486693559/1000000000) pt101.2 hd4.1 (by norm_num)) (imul_px (-9997247/2500000000) (9997247/2500000000) pt101.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (217833927/250000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (8758006737/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (603361951/1250000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (2453462289/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (3867370917/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (97707457/250000000) := imul_nn (3867370917/10000000000) (97707457/250000000) hp4 hc4 (by norm_num)
  have hi4 : (133899279/625000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (2189736257/10000000000) := imul_nn (133899279/625000000) (2189736257/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (2465883119/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (2567754241/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (463181803/2000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (244454011/1000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (6533817/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (6575029/16777216) := rpow_mid 5 (by norm_num) rp167 rp168 h1 h2
  have hx5r : (46015439354376677697/2048000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (9207433353249334291/409600000000000000) := imul_nn (46015439354376677697/2048000000000000000) (9207433353249334291/409600000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (1897143/524288) (1902921/524288) hx5r (by norm_num)
  have hd5 := dtrig _ (3711/1024) (2889/524288) (by norm_num) hx5
  have hc5r : (-888426247/1000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8832999397/10000000000) := cos_encl2 _ (3711/1024) (isub (-888426247/1000000000) (-8832999397/10000000000) (imul_py (-442934909/500000000) (-8858563687/10000000000) pt104.1 hd5.1 (by norm_num)) (imul_nx (-2556429/1000000000) (2556429/1000000000) pt104.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-37505227/80000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2295227117/5000000000) := sin_encl2 _ (3711/1024) (iadd (-37505227/80000000) (-2295227117/5000000000) (imul_py (-2319669511/5000000000) (-4639268587/10000000000) pt104.2 hd5.1 (by norm_num)) (imul_nx (-48814353/10000000000) (48814353/10000000000) pt104.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-888426247/1000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-8832999397/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-37505227/80000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-2295227117/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-3481762611/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-3439974881/10000000000) := imul_px (-3481762611/10000000000) (-3439974881/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (-1837297941/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-1787733311/10000000000) := imul_px (-1837297941/10000000000) (-1787733311/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (-253969873/2500000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-5451379/62500000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (239305537/5000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (656806799/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (2935903/8388608) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (1478263/4194304) := rpow_mid 6 (by norm_num) rp169 rp170 h1 h2
  have hx6r : (51228194984672616511/2048000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (20500953495023742901/819200000000000000) := imul_nn (51228194984672616511/2048000000000000000) (20500953495023742901/819200000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (6463231/1048576) (6476033/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (3159/512) (6401/1048576) (by norm_num) hx6
  have hc6r : (992884103/1000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (2485706219/2500000000) := cos_encl2 _ (3159/512) (isub (992884103/1000000000) (2485706219/2500000000) (imul_nn (2483935097/2500000000) (4967962759/5000000000) pt107.1 hd6.1 (by norm_num)) (imul_nx (-3449679/5000000000) (3449679/5000000000) pt107.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-595433871/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-133692447/1250000000) := sin_encl2 _ (3159/512) (iadd (-595433871/5000000000) (-133692447/1250000000) (imul_py (-1130214189/10000000000) (-1130193129/10000000000) pt107.2 hd6.1 (by norm_num)) (imul_px (-60653553/10000000000) (60653553/10000000000) pt107.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (992884103/1000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (2485706219/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-595433871/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-133692447/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (8687411/25000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (3504302533/10000000000) := imul_nn (8687411/25000000) (3504302533/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (-83943163/2000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-93581213/2500000000) := imul_px (-83943163/2000000000) (-93581213/2500000000) hp6 hs6 (by norm_num)
  have hS6 : (614771227/2500000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (2632081893/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (58895259/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (282481947/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (5364695/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (2702817/8388608) := rpow_mid 7 (by norm_num) rp171 rp172 h1 h2
  have hx7r : (55635517071613749989/2048000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (27830893429339093659/1024000000000000000) := imul_nn (55635517071613749989/2048000000000000000) (27830893429339093659/1024000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (133237/65536) (134091/65536) hx7r (by norm_num)
  have hd7 := dtrig _ (4177/2048) (427/65536) (by norm_num) hx7
  have hc7r : (-2287940661/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4459531693/10000000000) := cos_encl2 _ (4177/2048) (isub (-2287940661/5000000000) (-4459531693/10000000000) (imul_py (-903550891/2000000000) (-14117683/31250000) pt110.1 hd7.1 (by norm_num)) (imul_px (-58126867/10000000000) (58126867/10000000000) pt110.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (8891692063/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (8950752313/10000000000) := sin_encl2 _ (4177/2048) (iadd (8891692063/10000000000) (8950752313/10000000000) (imul_nn (4460563753/5000000000) (892131687/1000000000) pt110.2 hd7.1 (by norm_num)) (imul_nx (-29435443/10000000000) (29435443/10000000000) pt110.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-2287940661/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-4459531693/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (8891692063/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (8950752313/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-294870611/2000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-1425983153/10000000000) := imul_px (-294870611/2000000000) (-1425983153/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (177700877/625000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (2883940401/10000000000) := imul_nn (177700877/625000000) (2883940401/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (984731853/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (60304937/500000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (2902109291/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (791605587/2500000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (1240239/4194304) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (2500711/8388608) := rpow_mid 8 (by norm_num) rp173 rp174 h1 h2
  have hx8r : (59453313118141458491/2048000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (118962771158012710943/4096000000000000000) := imul_nn (59453313118141458491/2048000000000000000) (118962771158012710943/4096000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (2042997/524288) (2050443/524288) hx8r (by norm_num)
  have hd8 := dtrig _ (7995/2048) (3723/524288) (by norm_num) hx8
  have hc8r : (-1820527723/2500000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-448991201/625000000) := cos_encl2 _ (7995/2048) (isub (-1820527723/2500000000) (-448991201/625000000) (imul_py (-7233076237/10000000000) (-7232893871/10000000000) pt113.1 hd8.1 (by norm_num)) (imul_nx (-9806931/2000000000) (9806931/2000000000) pt113.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-6956621957/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1370744571/2000000000) := sin_encl2 _ (7995/2048) (iadd (-6956621957/10000000000) (-1370744571/2000000000) (imul_py (-107894679/156250000) (-1726271339/2500000000) pt113.2 hd8.1 (by norm_num)) (imul_nx (-51362501/10000000000) (51362501/10000000000) pt113.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-1820527723/2500000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-448991201/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-6956621957/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-1370744571/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-2170855381/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-2124238579/10000000000) := imul_px (-2170855381/10000000000) (-2124238579/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (-2073824531/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-2026618571/10000000000) := imul_px (-2073824531/10000000000) (-2026618571/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (-148265441/1250000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-918139839/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (20707119/250000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (1139803777/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (2315065/8388608) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (2335023/8388608) := rpow_mid 9 (by norm_num) rp175 rp176 h1 h2
  have hx9r : (15705211972648276211/512000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (125701020844878783199/4096000000000000000) := imul_nn (15705211972648276211/512000000000000000) (125701020844878783199/4096000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (5810681/1048576) (5826055/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (2841/512) (7687/1048576) (by norm_num) hx9
  have hc9r : (7373292131/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (1867935431/2500000000) := cos_encl2 _ (2841/512) (isub (7373292131/10000000000) (1867935431/2500000000) (imul_nn (18556043/25000000) (1484523331/2000000000) pt116.1 hd9.1 (by norm_num)) (imul_nx (-49125069/10000000000) (49125069/10000000000) pt116.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-6755515971/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-830813383/1250000000) := sin_encl2 _ (2841/512) (iadd (-6755515971/10000000000) (-830813383/1250000000) (imul_py (-6701101551/10000000000) (-1675230371/2500000000) pt116.2 hd9.1 (by norm_num)) (imul_px (-2720721/500000000) (2720721/500000000) pt116.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (7373292131/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (1867935431/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-6755515971/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-830813383/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (1017430457/5000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (1039903687/5000000000) := imul_nn (1017430457/5000000000) (1039903687/5000000000) hp9 hc9 (by norm_num)
  have hi9 : (-1880441329/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-1834284767/10000000000) := imul_px (-1880441329/10000000000) (-1834284767/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (424368693/5000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (232333507/2000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-1052156569/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-69448099/1000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (4352935/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (4392269/16777216) := rpow_mid 10 (by norm_num) rp177 rp178 h1 h2
  have hx10r : (6583321039376600801/204800000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (65864295292573704021/2048000000000000000) := imul_nn (6583321039376600801/204800000000000000) (65864295292573704021/2048000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (764613/1048576) (780603/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (1509/2048) (7995/1048576) (by norm_num) hx10
  have hc10r : (7354667019/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1491469427/2000000000) := cos_encl2 _ (1509/2048) (isub (7354667019/10000000000) (1491469427/2000000000) (imul_nn (3702949719/5000000000) (1851528679/2500000000) pt119.1 hd10.1 (by norm_num)) (imul_px (-51232419/10000000000) (51232419/10000000000) pt119.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (3331335487/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1693951001/2500000000) := sin_encl2 _ (1509/2048) (iadd (3331335487/5000000000) (1693951001/2500000000) (imul_nn (6719139831/10000000000) (6719335147/10000000000) pt119.2 hd10.1 (by norm_num)) (imul_px (-56468857/10000000000) (56468857/10000000000) pt119.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (7354667019/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (1491469427/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (3331335487/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (1693951001/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (1908206193/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (1952330747/10000000000) := imul_nn (1908206193/10000000000) (1952330747/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (1728664259/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (354780601/2000000000) := imul_nn (1728664259/10000000000) (354780601/2000000000) hp10 hs10 (by norm_num)
  have hS10 : (2756943579/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (1556999141/5000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (67650769/1000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (215884403/2000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (4116505/16777216) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4155249/16777216) := rpow_mid 11 (by norm_num) rp179 rp180 h1 h2
  have hx11r : (34279111872275717747/1024000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (137181190661573036967/4096000000000000000) := imul_nn (34279111872275717747/1024000000000000000) (137181190661573036967/4096000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (539955/262144) (544205/262144) hx11r (by norm_num)
  have hd11 := dtrig _ (4235/2048) (2125/262144) (by norm_num) hx11
  have hc11r : (-604976979/1250000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-939430929/2000000000) := cos_encl2 _ (4235/2048) (isub (-604976979/1250000000) (-939430929/2000000000) (imul_py (-596070447/1250000000) (-4768406901/10000000000) pt122.1 hd11.1 (by norm_num)) (imul_px (-2226633/312500000) (2226633/312500000) pt122.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (8750868489/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1103558431/1250000000) := sin_encl2 _ (4235/2048) (iadd (8750868489/10000000000) (1103558431/1250000000) (imul_nn (8789523571/10000000000) (4394906183/5000000000) pt122.2 hd11.1 (by norm_num)) (imul_nx (-19327541/5000000000) (19327541/5000000000) pt122.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-604976979/1250000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-939430929/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (8750868489/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (1103558431/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-299671887/2500000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-1152507101/10000000000) := imul_px (-299671887/2500000000) (-1152507101/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (1073568877/5000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (273320679/1250000000) := imul_nn (1073568877/5000000000) (273320679/1250000000) hp11 hs11 (by norm_num)
  have hS11 : (1558256031/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (1961491181/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (705911361/2500000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (3265987447/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (977973/4194304) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (3950053/16777216) := rpow_mid 12 (by norm_num) rp181 rp182 h1 h2
  have hx12r : (71045966024061918233/2048000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (142159024527772779637/4096000000000000000) := imul_nn (71045966024061918233/2048000000000000000) (142159024527772779637/4096000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (429193/131072) (431351/131072) hx12r (by norm_num)
  have hd12 := dtrig _ (6723/2048) (1079/131072) (by norm_num) hx12
  have hc12r : (-991216661/1000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1236084187/1250000000) := cos_encl2 _ (6723/2048) (isub (-991216661/1000000000) (-1236084187/1250000000) (imul_py (-9900587789/10000000000) (-9900252317/10000000000) pt125.1 hd12.1 (by norm_num)) (imul_nx (-11578821/10000000000) (11578821/10000000000) pt125.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-1488045167/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-331247979/2500000000) := sin_encl2 _ (6723/2048) (iadd (-1488045167/10000000000) (-331247979/2500000000) (imul_py (-351635593/2500000000) (-1406494711/10000000000) pt125.2 hd12.1 (by norm_num)) (imul_nx (-16300559/2000000000) (16300559/2000000000) pt125.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-991216661/1000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-1236084187/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-1488045167/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-331247979/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-1166867717/5000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-2305711671/10000000000) := imul_px (-1166867717/5000000000) (-2305711671/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (-70069519/2000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-308944301/10000000000) := imul_px (-70069519/2000000000) (-308944301/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (-775479403/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-34422049/1000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (2473297849/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (1478521573/5000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (933165/4194304) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (942563/4194304) := rpow_mid 13 (by norm_num) rp183 rp184 h1 h2
  have hx13r : (73334467079155986009/2048000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (14673818779106815787/409600000000000000) := imul_nn (73334467079155986009/2048000000000000000) (14673818779106815787/409600000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (575657/131072) (577879/131072) hx13r (by norm_num)
  have hd13 := dtrig _ (2253/512) (1111/131072) (by norm_num) hx13
  have hc13r : (-3150281681/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1494415293/5000000000) := cos_encl2 _ (2253/512) (isub (-3150281681/10000000000) (-1494415293/5000000000) (imul_py (-306961127/1000000000) (-3069500997/10000000000) pt128.1 hd13.1 (by norm_num)) (imul_nx (-80670411/10000000000) (80670411/10000000000) pt128.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-2385809837/2500000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9490859823/10000000000) := sin_encl2 _ (2253/512) (iadd (-2385809837/2500000000) (-9490859823/10000000000) (imul_py (-2379305133/2500000000) (-9516878639/10000000000) pt128.2 hd13.1 (by norm_num)) (imul_nx (-25409/9765625) (25409/9765625) pt128.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-3150281681/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-1494415293/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-2385809837/2500000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-9490859823/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-353972787/5000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-132993321/2000000000) := imul_px (-353972787/5000000000) (-132993321/2000000000) hp13 hc13 (by norm_num)
  have hi13 : (-2144599989/10000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-422312651/2000000000) := imul_px (-2144599989/10000000000) (-422312651/2000000000) hp13 hs13 (by norm_num)
  have hS13 : (-1483424977/10000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-201837419/2000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (16434893/500000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (845479891/10000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (1787023/8388608) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (1805543/8388608) := rpow_mid 14 (by norm_num) rp185 rp186 h1 h2
  have hx14r : (943166101387537789/25600000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (18872228846251304971/512000000000000000) := imul_nn (943166101387537789/25600000000000000) (18872228846251304971/512000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (5689799/1048576) (5708345/1048576) hx14r (by norm_num)
  have hd14 := dtrig _ (11131/2048) (9273/1048576) (by norm_num) hx14
  have hc14r : (1309461087/2000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (835027869/1250000000) := cos_encl2 _ (11131/2048) (isub (1309461087/2000000000) (835027869/1250000000) (imul_nn (6613634881/10000000000) (3306946753/5000000000) pt131.1 hd14.1 (by norm_num)) (imul_nx (-33164723/5000000000) (33164723/5000000000) pt131.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-7558916953/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-186041119/250000000) := sin_encl2 _ (11131/2048) (iadd (-7558916953/10000000000) (-186041119/250000000) (imul_py (-3750213751/5000000000) (-7500134211/10000000000) pt131.2 hd14.1 (by norm_num)) (imul_px (-58489451/10000000000) (58489451/10000000000) pt131.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (1309461087/2000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (835027869/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-7558916953/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-186041119/250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (1394770789/10000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (1437834477/10000000000) := imul_nn (1394770789/10000000000) (1437834477/10000000000) hp14 hc14 (by norm_num)
  have hi14 : (-13015699/80000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-317058333/2000000000) := imul_px (-13015699/80000000) (-317058333/2000000000) hp14 hs14 (by norm_num)
  have hS14 : (-22163547/2500000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (214323691/5000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-259652903/2000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (-369905887/5000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (3432445/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (433619/2097152) := rpow_mid 15 (by norm_num) rp187 rp188 h1 h2
  have hx15r : (77425863299686439161/2048000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (605175171698857331/16000000000000000) := imul_nn (77425863299686439161/2048000000000000000) (605175171698857331/16000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 6 (111279/1048576) (130385/1048576) hx15r (by norm_num)
  have hd15 := dtrig _ (59/512) (9553/1048576) (by norm_num) hx15
  have hc15r : (992279123/1000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1988830757/2000000000) := cos_encl2 _ (59/512) (isub (992279123/1000000000) (1988830757/2000000000) (imul_nn (4966633191/5000000000) (9933678633/10000000000) pt134.1 hd15.1 (by norm_num)) (imul_px (-654697/625000000) (654697/625000000) pt134.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (529623557/5000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (310073853/2500000000) := sin_encl2 _ (59/512) (iadd (529623557/5000000000) (310073853/2500000000) (imul_nn (287436851/2500000000) (574897561/5000000000) pt134.2 hd15.1 (by norm_num)) (imul_px (-9050029/1000000000) (9050029/1000000000) pt134.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (992279123/1000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (1988830757/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (529623557/5000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (310073853/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (507525133/2500000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (1028054719/5000000000) := imul_nn (507525133/2500000000) (1028054719/5000000000) hp15 hc15 (by norm_num)
  have hi15 : (54177753/2500000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (25645049/1000000000) := imul_nn (54177753/2500000000) (25645049/1000000000) hp15 hs15 (by norm_num)
  have hS15 : (242680793/1250000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (124237841/500000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-1081553503/10000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-120840321/2500000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (3305069/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (417633/2097152) := rpow_mid 16 (by norm_num) rp189 rp190 h1 h2
  have hx16r : (39635542078765365811/1024000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (39654257052666708321/1024000000000000000) := imul_nn (39635542078765365811/1024000000000000000) (39654257052666708321/1024000000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (8253/8192) (8403/8192) hx16r (by norm_num)
  have hd16 := dtrig _ (1041/1024) (75/8192) (by norm_num) hx16
  have hc16r : (5184517507/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (42723497/80000000) := cos_encl2 _ (1041/1024) (isub (5184517507/10000000000) (42723497/80000000) (imul_nn (5262367039/10000000000) (5262587593/10000000000) pt137.1 hd16.1 (by norm_num)) (imul_px (-19462383/2500000000) (19462383/2500000000) pt137.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (4227353993/5000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (2137856303/2500000000) := sin_encl2 _ (1041/1024) (iadd (4227353993/5000000000) (2137856303/2500000000) (imul_nn (1700577683/2000000000) (8503244783/10000000000) pt137.2 hd16.1 (by norm_num)) (imul_px (-48180429/10000000000) (48180429/10000000000) pt137.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (5184517507/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (42723497/80000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (4227353993/5000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (2137856303/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (1021336799/10000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (132938789/1250000000) := imul_nn (1021336799/10000000000) (132938789/1250000000) hp16 hc16 (by norm_num)
  have hi16 : (1665556029/10000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (851477949/5000000000) := imul_nn (1665556029/10000000000) (851477949/5000000000) hp16 hs16 (by norm_num)
  have hS16 : (2962783143/10000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (887066783/2500000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (292001263/5000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (609797307/5000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (1594863/8388608) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (3225229/16777216) := rpow_mid 17 (by norm_num) rp191 rp192 h1 h2
  have hx17r : (20251100679971099029/512000000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (162085302200163263199/4096000000000000000) := imul_nn (20251100679971099029/512000000000000000) (162085302200163263199/4096000000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (1943865/1048576) (1963719/1048576) hx17r (by norm_num)
  have hd17 := dtrig _ (477/256) (9927/1048576) (by norm_num) hx17
  have hc17r : (-1486987809/5000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-558509043/2000000000) := cos_encl2 _ (477/256) (isub (-1486987809/5000000000) (-558509043/2000000000) (imul_py (-2883325023/10000000000) (-288319581/1000000000) pt140.1 hd17.1 (by norm_num)) (imul_px (-18130119/2000000000) (18130119/2000000000) pt140.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (596723599/625000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (2400650071/2500000000) := sin_encl2 _ (477/256) (iadd (596723599/625000000) (2400650071/2500000000) (imul_nn (9574874383/10000000000) (1915060697/2000000000) pt140.2 hd17.1 (by norm_num)) (imul_nx (-27296799/10000000000) (27296799/10000000000) pt140.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (-1486987809/5000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-558509043/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (596723599/625000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (2400650071/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (-142928249/2500000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-132731409/2500000000) := imul_px (-142928249/2500000000) (-132731409/2500000000) hp17 hc17 (by norm_num)
  have hi17 : (1815209177/10000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (1845990713/10000000000) := imul_nn (1815209177/10000000000) (1845990713/10000000000) hp17 hs17 (by norm_num)
  have hS17 : (2391070147/10000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (377167687/1250000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (2399211703/10000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (3065585327/10000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (3084667/16777216) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (3119697/16777216) := rpow_mid 18 (by norm_num) rp193 rp194 h1 h2
  have hx18r : (10329827366247793673/256000000000000000) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (8267763894876645277/204800000000000000) := imul_nn (10329827366247793673/256000000000000000) (8267763894876645277/204800000000000000) hT hL18 (by norm_num)
  have hx18 := ared 6 (43441/16384) (43759/16384) hx18r (by norm_num)
  have hd18 := dtrig _ (2725/1024) (159/16384) (by norm_num) hx18
  have hc18r : (-4456339097/5000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8822553903/10000000000) := cos_encl2 _ (2725/1024) (isub (-4456339097/5000000000) (-8822553903/10000000000) (imul_py (-221695621/250000000) (-8867407257/10000000000) pt143.1 hd18.1 (by norm_num)) (imul_px (-22426677/5000000000) (22426677/5000000000) pt143.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18r : (4535593789/10000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (2353964319/5000000000) := sin_encl2 _ (2725/1024) (iadd (4535593789/10000000000) (2353964319/5000000000) (imul_nn (577706549/1250000000) (924374007/2000000000) pt143.2 hd18.1 (by norm_num)) (imul_nx (-86058603/10000000000) (86058603/10000000000) pt143.1 hd18.2 (by norm_num)) (by norm_num))
  have hc18 : (-4456339097/5000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-8822553903/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc18r; exact hc18r
  have hs18 : (4535593789/10000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (2353964319/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs18r; exact hs18r
  have hr18 : (-1657298531/10000000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-811059501/5000000000) := imul_px (-1657298531/10000000000) (-811059501/5000000000) hp18 hc18 (by norm_num)
  have hi18 : (416958227/5000000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (437715973/5000000000) := imul_nn (416958227/5000000000) (437715973/5000000000) hp18 hs18 (by norm_num)
  have hS18 : (22930363/312500000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (697611247/5000000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (3233128157/10000000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (3941017273/10000000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (747119/4194304) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (3023053/16777216) := rpow_mid 19 (by norm_num) rp195 rp196 h1 h2
  have hx19r : (84184454853320781909/2048000000000000000) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (21056051194898015653/512000000000000000) := imul_nn (84184454853320781909/2048000000000000000) (21056051194898015653/512000000000000000) hT hL19 (by norm_num)
  have hx19 := ared 6 (893013/262144) (898219/262144) hx19r (by norm_num)
  have hd19 := dtrig _ (6997/2048) (2603/262144) (by norm_num) hx19
  have hc19r : (-9651448129/10000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9597063251/10000000000) := cos_encl2 _ (6997/2048) (isub (-9651448129/10000000000) (-9597063251/10000000000) (imul_py (-962449293/1000000000) (-192480369/200000000) pt146.1 hd19.1 (by norm_num)) (imul_nx (-26955199/10000000000) (26955199/10000000000) pt146.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19r : (-2810183147/10000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-261891349/1000000000) := sin_encl2 _ (6997/2048) (iadd (-2810183147/10000000000) (-261891349/1000000000) (imul_py (-2714615233/10000000000) (-678620351/2500000000) pt146.2 hd19.1 (by norm_num)) (imul_nx (-47783957/5000000000) (47783957/5000000000) pt146.1 hd19.2 (by norm_num)) (by norm_num))
  have hc19 : (-9651448129/10000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-9597063251/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc19r; exact hc19r
  have hs19 : (-2810183147/10000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-261891349/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs19r; exact hs19r
  have hr19 : (-869537569/5000000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-1709496569/10000000000) := imul_px (-869537569/5000000000) (-1709496569/10000000000) hp19 hc19 (by norm_num)
  have hi19 : (-253180641/5000000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-93299867/2000000000) := imul_px (-253180641/5000000000) (-93299867/2000000000) hp19 hs19 (by norm_num)
  have hS19 : (-502651761/5000000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (-12570963/400000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (4362827/16000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (1737258969/5000000000) := SI_step 18 hI18 hi19 (by norm_num)
  have hL20 := logb20
  have hp20 : (2899995/16777216) ≤ (((20:ℕ)):ℝ)^(-σ) ∧ (((20:ℕ)):ℝ)^(-σ) ≤ (2934135/16777216) := rpow_mid 20 (by norm_num) rp197 rp198 h1 h2
  have hx20r : (85650981433155223959/2048000000000000000) ≤ t * Real.log (((20:ℕ)):ℝ) ∧ t * Real.log (((20:ℕ)):ℝ) ≤ (171382847637801530383/4096000000000000000) := imul_nn (85650981433155223959/2048000000000000000) (171382847637801530383/4096000000000000000) hT hL20 (by norm_num)
  have hx20 := ared 6 (2161239/524288) (2171817/524288) hx20r (by norm_num)
  have hd20 := dtrig _ (8463/2048) (5289/524288) (by norm_num) hx20
  have hc20r : (-5565159559/10000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2698061843/5000000000) := cos_encl2 _ (8463/2048) (isub (-5565159559/10000000000) (-2698061843/5000000000) (imul_py (-685097633/1250000000) (-5480502181/10000000000) pt149.1 hd20.1 (by norm_num)) (imul_nx (-16875699/2000000000) (16875699/2000000000) pt149.2 hd20.2 (by norm_num)) (by norm_num))
  have hs20r : (-1052445189/1250000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8308556029/10000000000) := sin_encl2 _ (8463/2048) (iadd (-1052445189/1250000000) (-8308556029/10000000000) (imul_py (-8364271573/10000000000) (-522740373/625000000) pt149.2 hd20.1 (by norm_num)) (imul_nx (-55289939/10000000000) (55289939/10000000000) pt149.1 hd20.2 (by norm_num)) (by norm_num))
  have hc20 : (-5565159559/10000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ≤ (-2698061843/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc20r; exact hc20r
  have hs20 : (-1052445189/1250000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ≤ (-8308556029/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs20r; exact hs20r
  have hr20 : (-973280039/10000000000) ≤ rr 20 σ t ∧ rr 20 σ t ≤ (-466368547/5000000000) := imul_px (-973280039/10000000000) (-466368547/5000000000) hp20 hc20 (by norm_num)
  have hi20 : (-1472480901/10000000000) ≤ ii 20 σ t ∧ ii 20 σ t ≤ (-718080131/5000000000) := imul_px (-1472480901/10000000000) (-718080131/5000000000) hp20 hs20 (by norm_num)
  have hS20 : (-1978583561/10000000000) ≤ SR 20 σ t ∧ SR 20 σ t ≤ (-1247011169/10000000000) := SR_step 19 hS19 hr20 (by norm_num)
  have hI20 : (627142987/5000000000) ≤ SI 20 σ t ∧ SI 20 σ t ≤ (509589419/2500000000) := SI_step 19 hI19 hi20 (by norm_num)
  have hL21 := logb21
  have hp21 : (352283/2097152) ≤ (((21:ℕ)):ℝ)^(-σ) ∧ (((21:ℕ)):ℝ)^(-σ) ≤ (1425993/8388608) := rpow_mid 21 (by norm_num) rp199 rp200 h1 h2
  have hx21r : (87045941016923454271/2048000000000000000) ≤ t * Real.log (((21:ℕ)):ℝ) ∧ t * Real.log (((21:ℕ)):ℝ) ≤ (1088588025873566393/25600000000000000) := imul_nn (87045941016923454271/2048000000000000000) (1088588025873566393/25600000000000000) hT hL21 (by norm_num)
  have hx21 := ared 6 (5037133/1048576) (5058483/1048576) hx21r (by norm_num)
  have hd21 := dtrig _ (9859/2048) (10675/1048576) (by norm_num) hx21
  have hc21r : (456340143/5000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1115292819/10000000000) := cos_encl2 _ (9859/2048) (isub (456340143/5000000000) (1115292819/10000000000) (imul_nn (506980139/5000000000) (1014012827/10000000000) pt152.1 hd21.1 (by norm_num)) (imul_nx (-12659999/1250000000) (12659999/1250000000) pt152.2 hd21.2 (by norm_num)) (by norm_num))
  have hs21r : (-1244847399/1250000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9937617389/10000000000) := sin_encl2 _ (9859/2048) (iadd (-1244847399/1250000000) (-9937617389/10000000000) (imul_py (-9948456061/10000000000) (-248698513/250000000) pt152.2 hd21.1 (by norm_num)) (imul_px (-10323131/10000000000) (10323131/10000000000) pt152.1 hd21.2 (by norm_num)) (by norm_num))
  have hc21 : (456340143/5000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ≤ (1115292819/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc21r; exact hc21r
  have hs21 : (-1244847399/1250000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ≤ (-9937617389/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs21r; exact hs21r
  have hr21 : (153313517/10000000000) ≤ rr 21 σ t ∧ rr 21 σ t ≤ (7583617/400000000) := imul_nn (153313517/10000000000) (7583617/400000000) hp21 hc21 (by norm_num)
  have hi21 : (-1692908933/10000000000) ≤ ii 21 σ t ∧ ii 21 σ t ≤ (-1669337113/10000000000) := imul_px (-1692908933/10000000000) (-1669337113/10000000000) hp21 hs21 (by norm_num)
  have hS21 : (-456317511/2500000000) ≤ SR 21 σ t ∧ SR 21 σ t ≤ (-132177593/1250000000) := SR_step 20 hS20 hr21 (by norm_num)
  have hI21 : (-438622959/10000000000) ≤ SI 21 σ t ∧ SI 21 σ t ≤ (369020563/10000000000) := SI_step 20 hI20 hi21 (by norm_num)
  have hL22 := logb22
  have hp22 : (1371241/8388608) ≤ (((22:ℕ)):ℝ)^(-σ) ∧ (((22:ℕ)):ℝ)^(-σ) ≤ (2775801/16777216) := rpow_mid 22 (by norm_num) rp201 rp202 h1 h2
  have hx22r : (88375994783940651443/2048000000000000000) ≤ t * Real.log (((22:ℕ)):ℝ) ∧ t * Real.log (((22:ℕ)):ℝ) ≤ (176835447714227216517/4096000000000000000) := imul_nn (88375994783940651443/2048000000000000000) (176835447714227216517/4096000000000000000) hT hL22 (by norm_num)
  have hx22 := ared 6 (5718037/1048576) (5739499/1048576) hx22r (by norm_num)
  have hd22 := dtrig _ (11189/2048) (10731/1048576) (by norm_num) hx22
  have hc22r : (1349691809/2000000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (13796877/20000000) := cos_encl2 _ (11189/2048) (isub (1349691809/2000000000) (13796877/20000000) (imul_nn (1705817527/2500000000) (6823627437/10000000000) pt155.1 hd22.1 (by norm_num)) (imul_nx (-74811063/10000000000) (74811063/10000000000) pt155.2 hd22.2 (by norm_num)) (by norm_num))
  have hs22r : (-3689984783/5000000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7239922403/10000000000) := sin_encl2 _ (11189/2048) (iadd (-3689984783/5000000000) (-7239922403/10000000000) (imul_py (-7310137387/10000000000) (-3654877291/5000000000) pt155.2 hd22.1 (by norm_num)) (imul_px (-69832179/10000000000) (69832179/10000000000) pt155.1 hd22.2 (by norm_num)) (by norm_num))
  have hc22 : (1349691809/2000000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ≤ (13796877/20000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc22r; exact hc22r
  have hs22 : (-3689984783/5000000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ≤ (-7239922403/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs22r; exact hs22r
  have hr22 : (1103134599/10000000000) ≤ rr 22 σ t ∧ rr 22 σ t ≤ (570675507/5000000000) := imul_nn (1103134599/10000000000) (570675507/5000000000) hp22 hc22 (by norm_num)
  have hi22 : (-610510317/5000000000) ≤ ii 22 σ t ∧ ii 22 σ t ≤ (-1183471493/10000000000) := imul_px (-610510317/5000000000) (-1183471493/10000000000) hp22 hs22 (by norm_num)
  have hS22 : (-144427089/2000000000) ≤ SR 22 σ t ∧ SR 22 σ t ≤ (8393027/1000000000) := SR_step 21 hS21 hr22 (by norm_num)
  have hI22 : (-1659643593/10000000000) ≤ SI 22 σ t ∧ SI 22 σ t ≤ (-81445093/1000000000) := SI_step 21 hI21 hi22 (by norm_num)
  have e1 := imul_nx (-35080231/10000000000) (6036601/200000000) hM hS22 (by norm_num)
  have e2 := imul_px (-4636062027/2000000000) (-11370100849/10000000000) hT hI22 (by norm_num)
  have e3 := icmul (12134480589/5000000000) (6277430577/2500000000) (((22:ℕ)):ℝ) (by positivity) hr22 (by norm_num)
  have hPR : (263392703/2500000000) ≤ PRe 22 σ t ∧ PRe 22 σ t ≤ (14041451509/10000000000) := iadd (263392703/2500000000) (14041451509/10000000000) (iadd (-11607695183/5000000000) (-11068270799/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-504304769/500000000) (293064381/2500000000) hT hS22 (by norm_num)
  have f2 := imul_nx (84308397/2500000000) (693679159/10000000000) hM hI22 (by norm_num)
  have f3 := icmul (-6715613487/2500000000) (-13018186423/5000000000) (((22:ℕ)):ℝ) (by positivity) hi22 (by norm_num)
  have hPI : (15256598307/10000000000) ≤ PIm 22 σ t ∧ PIm 22 σ t ≤ (6924369471/2500000000) := isub (15256598307/10000000000) (6924369471/2500000000) (isub (-10779774539/10000000000) (13047249/156250000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (149/256) ≤ σ ∧ σ ≤ (75/128) := ⟨h1, h2⟩
  have h2s : (21/128) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (11/64) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-477049057/10000000000) (-456766669/10000000000) hM hr22 (by norm_num)
  have u2 := imul_px (-17054045277/10000000000) (-16521793679/10000000000) hT hi22 (by norm_num)
  have hY := iadd (-8765547167/5000000000) (-4244640087/2500000000) u1 u2 (by norm_num)
  have v1 := imul_nn (308005091/200000000) (7970648213/5000000000) hT hr22 (by norm_num)
  have v2 := imul_nx (98006233/2000000000) (510348469/10000000000) hM hi22 (by norm_num)
  have hYI := isub (14889906081/10000000000) (15451265261/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-489807129/2000000000) (-301246643/1250000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-1953231382967/10000000000) (-487837849259/2500000000) hm hsq (by norm_num)
  have hwi := imul_nn (22903861999/10000000000) (12002925873/5000000000) hT h2s (by norm_num)
  have g1 := imul_py (-222932261953/10000000000) (-215260324087/10000000000) hw hr22 (by norm_num)
  have g2 := imul_px (-22899719/78125000) (-108424271/400000000) hwi hi22 (by norm_num)
  have hZ := iadd (-45172685197/2000000000) (-108985465431/5000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (1263302131/5000000000) (684977581/2500000000) hwi hr22 (by norm_num)
  have g4 := imul_nx (230936875121/10000000000) (119246791079/5000000000) hw hi22 (by norm_num)
  have hZI := isub (-29495872237/1250000000) (-228196964797/10000000000) g3 g4 (by norm_num)
  have hPR2 : (1737461541/2000000000) ≤ PRe2 22 σ t ∧ PRe2 22 σ t ≤ (21981351211/10000000000) := PRe2_encl 22 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (1327430273/2000000000) ≤ PIm2 22 σ t ∧ PIm2 22 σ t ≤ (9694071201/5000000000) := PIm2_encl 22 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (1737461541/2000000000)^2 ≤ PRe2 22 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (1327430273/2000000000)^2 ≤ PIm2 22 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 22 σ t (149/256) (75/128) (57209/4096) (2775801/16777216) (1737461541/2000000000) (1327430273/2000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp22.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile4 (σ t : ℝ) (h1 : (37/64) ≤ σ) (h2 : σ ≤ (149/256)) (h3 : (57209/4096) ≤ t) (h4 : t ≤ (14309/1024)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (57209/4096) ≤ t ∧ t ≤ (14309/1024) := ⟨h3, h4⟩
  have hM : (-27/64) ≤ σ - 1 ∧ σ - 1 ≤ (-107/256) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2801889/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (2809487/4194304) := rpow_mid 2 (by norm_num) rp96 rp97 h1 h2
  have hx2r : (19827128526300315963/2048000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (4959121503322486853/512000000000000000) := imul_nn (19827128526300315963/2048000000000000000) (4959121503322486853/512000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (3563091/1048576) (3568045/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (1741/512) (2477/1048576) (by norm_num) hx2
  have hc2r : (-386921137/400000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2415227641/2500000000) := cos_encl2 _ (1741/512) (isub (-386921137/400000000) (-2415227641/2500000000) (imul_py (-9666982981/10000000000) (-1208369501/1250000000) pt203.1 hd2.1 (by norm_num)) (imul_nx (-1511361/2500000000) (1511361/2500000000) pt203.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-322752903/1250000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-634086099/2500000000) := sin_encl2 _ (1741/512) (iadd (-322752903/1250000000) (-634086099/2500000000) (imul_py (-2559187381/10000000000) (-2559180239/10000000000) pt203.2 hd2.1 (by norm_num)) (imul_nx (-22835843/10000000000) (22835843/10000000000) pt203.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-386921137/400000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-2415227641/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-322752903/1250000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-634086099/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-6479322341/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-1613426151/2500000000) := imul_px (-6479322341/10000000000) (-1613426151/2500000000) hp2 hc2 (by norm_num)
  have hi2 : (-1729526683/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-338866971/2000000000) := imul_px (-1729526683/10000000000) (-338866971/2000000000) hp2 hs2 (by norm_num)
  have hS2 : (3520677659/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (886573849/2500000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-1729526683/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-338866971/2000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (4425785/8388608) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4444821/8388608) := rpow_mid 3 (by norm_num) rp99 rp100 h1 h2
  have hx3r : (31425255211180293101/2048000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (15720043238564706691/1024000000000000000) := imul_nn (31425255211180293101/2048000000000000000) (15720043238564706691/1024000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (1456467/524288) (1460397/524288) hx3r (by norm_num)
  have hd3 := dtrig _ (5697/2048) (1965/524288) (by norm_num) hx3
  have hc3r : (-4686339533/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-934621749/1000000000) := cos_encl2 _ (5697/2048) (isub (-4686339533/5000000000) (-934621749/1000000000) (imul_py (-9359481147/10000000000) (-9359415409/10000000000) pt204.1 hd3.1 (by norm_num)) (imul_px (-13197919/10000000000) (13197919/10000000000) pt204.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (1743137931/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (1778229073/5000000000) := sin_encl2 _ (5697/2048) (iadd (1743137931/5000000000) (1778229073/5000000000) (imul_nn (3521354637/10000000000) (3521379371/10000000000) pt204.2 hd3.1 (by norm_num)) (imul_nx (-1403151/400000000) (1403151/400000000) pt204.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-4686339533/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-934621749/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (1743137931/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (1778229073/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-2483122393/5000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-4931014677/10000000000) := imul_px (-2483122393/5000000000) (-4931014677/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (1839340617/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (75377559/400000000) := imul_nn (1839340617/10000000000) (75377559/400000000) hp3 hs3 (by norm_num)
  have hS3 : (-1445567127/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-1384719281/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (54906967/5000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (4752603/250000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (1871725/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (3763779/8388608) := rpow_mid 4 (by norm_num) rp102 rp103 h1 h2
  have hx4r : (39654257052627234111/2048000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (991824300663862051/51200000000000000) := imul_nn (39654257052627234111/2048000000000000000) (991824300663862051/51200000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (537785/1048576) (547655/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (265/512) (4935/1048576) (by norm_num) hx4
  have hc4r : (8666817807/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (8713486247/10000000000) := cos_encl2 _ (265/512) (isub (8666817807/10000000000) (8713486247/10000000000) (imul_nn (271565747/312500000) (173804003/200000000) pt205.1 hd4.1 (by norm_num)) (imul_px (-23286097/10000000000) (23286097/10000000000) pt205.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (39254521/80000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4988668741/10000000000) := sin_encl2 _ (265/512) (iadd (39254521/80000000) (4988668741/10000000000) (imul_nn (2473857267/5000000000) (1236942333/2500000000) pt205.2 hd4.1 (by norm_num)) (imul_px (-40899409/10000000000) (40899409/10000000000) pt205.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (8666817807/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (8713486247/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (39254521/80000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (4988668741/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (3867602243/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (1954772267/5000000000) := imul_nn (3867602243/10000000000) (1954772267/5000000000) hp4 hc4 (by norm_num)
  have hi4 : (43793719/200000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (139893939/625000000) := imul_nn (43793719/200000000) (139893939/625000000) hp4 hs4 (by norm_num)
  have hS4 : (605508779/2500000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (2524825253/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (574874971/2500000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (303550893/1250000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (410939/1048576) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (413531/1048576) := rpow_mid 5 (by norm_num) rp105 rp106 h1 h2
  have hx5r : (92074333532389050903/4096000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (2302944708903227191/102400000000000000) := imul_nn (92074333532389050903/4096000000000000000) (2302944708903227191/102400000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (1902845/524288) (1908483/524288) hx5r (by norm_num)
  have hd5 := dtrig _ (1861/512) (2819/524288) (by norm_num) hx5
  have hc5r : (-8833806461/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4391384477/5000000000) := cos_encl2 _ (1861/512) (isub (-8833806461/10000000000) (-4391384477/5000000000) (imul_py (-8808351371/10000000000) (-2202056011/2500000000) pt206.1 hd5.1 (by norm_num)) (imul_nx (-2545509/1000000000) (2545509/1000000000) pt206.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-4781592197/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1171700499/2500000000) := sin_encl2 _ (1861/512) (iadd (-4781592197/10000000000) (-1171700499/2500000000) (imul_py (-2367115657/5000000000) (-4734162879/10000000000) pt206.2 hd5.1 (by norm_num)) (imul_nx (-47360883/10000000000) (47360883/10000000000) pt206.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-8833806461/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-4391384477/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-4781592197/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-1171700499/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-3483822651/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-1720992227/5000000000) := imul_px (-3483822651/10000000000) (-1720992227/5000000000) hp5 hc5 (by norm_num)
  have hi5 : (-1885735133/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-918383467/5000000000) := imul_px (-1885735133/10000000000) (-918383467/5000000000) hp5 hs5 (by norm_num)
  have hS5 : (-212357507/2000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-917159201/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (413764751/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (59164021/1000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (5913047/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (5954583/16777216) := rpow_mid 6 (by norm_num) rp108 rp109 h1 h2
  have hx6r : (102504767475014365289/4096000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (5127657249039394801/204800000000000000) := imul_nn (102504767475014365289/4096000000000000000) (5127657249039394801/204800000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (3238013/524288) (3244419/524288) hx6r (by norm_num)
  have hd6 := dtrig _ (12661/2048) (3203/524288) (by norm_num) hx6
  have hc6r : (2485658131/2500000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9955144733/10000000000) := cos_encl2 _ (12661/2048) (isub (2485658131/2500000000) (9955144733/10000000000) (imul_nn (9948795797/10000000000) (497449073/500000000) pt207.1 hd6.1 (by norm_num)) (imul_nx (-6163273/10000000000) (6163273/10000000000) pt207.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-534812767/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-23701133/250000000) := sin_encl2 _ (12661/2048) (iadd (-534812767/5000000000) (-23701133/250000000) (imul_py (-1008844841/10000000000) (-1008826013/10000000000) pt207.2 hd6.1 (by norm_num)) (imul_px (-60780693/10000000000) (60780693/10000000000) pt207.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (2485658131/2500000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (9955144733/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-534812767/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-23701133/250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (140169271/400000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (1766643989/5000000000) := imul_nn (140169271/400000000) (1766643989/5000000000) hp6 hc6 (by norm_num)
  have hi6 : (-94908089/2500000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-66826779/2000000000) := imul_px (-94908089/2500000000) (-66826779/2000000000) hp6 hs6 (by norm_num)
  have hS6 : (30530553/125000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (2616128777/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (6826479/2000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (51501263/2000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (5405629/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (170215/524288) := rpow_mid 7 (by norm_num) rp111 rp112 h1 h2
  have hx7r : (111323573717251968211/4096000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (6961007080711305759/256000000000000000) := imul_nn (111323573717251968211/4096000000000000000) (6961007080711305759/256000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (1072585/524288) (1079351/524288) hx7r (by norm_num)
  have hd7 := dtrig _ (4203/2048) (3383/524288) (by norm_num) hx7
  have hc7r : (-1171959221/2500000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4573359231/10000000000) := cos_encl2 _ (4203/2048) (isub (-1171959221/2500000000) (-4573359231/10000000000) (imul_py (-2315323129/5000000000) (-4630549857/10000000000) pt208.1 hd7.1 (by norm_num)) (imul_px (-28595313/5000000000) (28595313/5000000000) pt208.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (2208295287/2500000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (1111640589/1250000000) := sin_encl2 _ (4203/2048) (iadd (2208295287/2500000000) (1111640589/1250000000) (imul_nn (8863060673/10000000000) (8863245187/10000000000) pt208.2 hd7.1 (by norm_num)) (imul_nx (-1195181/400000000) (1195181/400000000) pt208.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-1171959221/2500000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-4573359231/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (2208295287/2500000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (1111640589/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-304390013/2000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-1473539071/10000000000) := imul_px (-304390013/2000000000) (-1473539071/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (2846056233/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (2887236067/10000000000) := imul_nn (2846056233/10000000000) (2887236067/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (36819767/400000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (571294853/5000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (720047157/2500000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (1572371191/5000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5001417/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (5042213/16777216) := rpow_mid 8 (by norm_num) rp114 rp115 h1 h2
  have hx8r : (118962771157908247309/4096000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (29754729019909522643/1024000000000000000) := imul_nn (118962771157908247309/4096000000000000000) (29754729019909522643/1024000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (4100877/1048576) (4115699/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (1003/256) (7411/1048576) (by norm_num) hx8
  have hc8r : (-1436819589/2000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1771218371/2500000000) := cos_encl2 _ (1003/256) (isub (-1436819589/2000000000) (-1771218371/2500000000) (imul_py (-1783643703/2500000000) (-7134396617/10000000000) pt209.1 hd8.1 (by norm_num)) (imul_nx (-49523133/10000000000) (49523133/10000000000) pt209.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-7057410143/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1391277069/2000000000) := sin_encl2 _ (1003/256) (iadd (-7057410143/10000000000) (-1391277069/2000000000) (imul_py (-218968289/312500000) (-10948141/15625000) pt209.2 hd8.1 (by norm_num)) (imul_nx (-10084979/2000000000) (10084979/2000000000) pt209.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-1436819589/2000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-1771218371/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-7057410143/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-1391277069/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-1079551937/5000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-2112055223/10000000000) := imul_px (-1079551937/5000000000) (-2112055223/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (-2121029209/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-2073751921/10000000000) := imul_px (-2121029209/10000000000) (-2073751921/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (-1238609699/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-969465517/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (759159419/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (1070990461/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (4670041/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (4710301/16777216) := rpow_mid 9 (by norm_num) rp117 rp118 h1 h2
  have hx9r : (31425255211193565589/1024000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (31440086477116721299/1024000000000000000) := imul_nn (31425255211193565589/1024000000000000000) (31440086477116721299/1024000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (5825367/1048576) (5841065/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (11393/2048) (7849/1048576) (by norm_num) hx9
  have hc9r : (18667947/25000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (7566126587/10000000000) := cos_encl2 _ (11393/2048) (isub (18667947/25000000) (7566126587/10000000000) (imul_nn (37582737/50000000) (7516757987/10000000000) pt210.1 hd9.1 (by norm_num)) (imul_nx (-246843/50000000) (246843/50000000) pt210.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-6651593707/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-817359651/1250000000) := sin_encl2 _ (11393/2048) (iadd (-6651593707/10000000000) (-817359651/1250000000) (imul_py (-1648831961/2500000000) (-6595143071/10000000000) pt210.2 hd9.1 (by norm_num)) (imul_px (-56265863/10000000000) (56265863/10000000000) pt210.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (18667947/25000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (7566126587/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-6651593707/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-817359651/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (2078535029/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (2124234059/10000000000) := imul_nn (2078535029/10000000000) (2124234059/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (-58358551/312500000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-910068293/5000000000) := imul_px (-58358551/312500000) (-910068293/5000000000) hp9 hs9 (by norm_num)
  have hS9 : (83992533/1000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (577384271/5000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-1108314213/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-5993169/80000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (549033/2097152) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (4431953/16777216) := rpow_mid 10 (by norm_num) rp120 rp121 h1 h2
  have hx10r : (13172859058504282999/409600000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (16473845047832283921/512000000000000000) := imul_nn (13172859058504282999/409600000000000000) (16473845047832283921/512000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (780505/1048576) (796455/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (385/512) (7975/1048576) (by norm_num) hx10
  have hc10r : (3625699631/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (7355512471/10000000000) := cos_encl2 _ (385/512) (isub (3625699631/5000000000) (7355512471/10000000000) (imul_nn (912918781/1250000000) (1460712297/2000000000) pt211.1 hd10.1 (by norm_num)) (imul_px (-25975493/5000000000) (25975493/5000000000) pt211.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (423432513/625000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (6886213011/10000000000) := sin_encl2 _ (385/512) (iadd (423432513/625000000) (6886213011/10000000000) (imul_nn (683046783/1000000000) (6830665389/10000000000) pt211.2 hd10.1 (by norm_num)) (imul_px (-27773811/5000000000) (27773811/5000000000) pt211.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (3625699631/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (7355512471/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (423432513/625000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (6886213011/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (474602877/2500000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (485767209/2500000000) := imul_nn (474602877/2500000000) (485767209/2500000000) hp10 hc10 (by norm_num)
  have hi10 : (221708701/1250000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (56846761/312500000) := imul_nn (221708701/1250000000) (56846761/312500000) hp10 hs10 (by norm_num)
  have hS10 : (1369168419/5000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (1548918689/5000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (133071079/2000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (1069950227/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1038811/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4194353/16777216) := rpow_mid 11 (by norm_num) rp123 rp124 h1 h2
  have hx11r : (68590595330734200853/2048000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (34311483458484654267/1024000000000000000) := imul_nn (68590595330734200853/2048000000000000000) (34311483458484654267/1024000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (1088197/524288) (1096507/524288) hx11r (by norm_num)
  have hd11 := dtrig _ (4267/2048) (4155/524288) (by norm_num) hx11
  have hc11r : (-4974377313/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4836102079/10000000000) := cos_encl2 _ (4267/2048) (isub (-4974377313/10000000000) (-4836102079/10000000000) (imul_py (-2452658359/5000000000) (-2452581337/5000000000) pt212.1 hd11.1 (by norm_num)) (imul_px (-13812119/2000000000) (13812119/2000000000) pt212.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (67774103/78125000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (8753108439/10000000000) := sin_encl2 _ (4267/2048) (iadd (67774103/78125000) (8753108439/10000000000) (imul_nn (544622499/625000000) (8714233639/10000000000) pt212.2 hd11.1 (by norm_num)) (imul_nx (-97187/25000000) (97187/25000000) pt212.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-4974377313/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-4836102079/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (67774103/78125000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (8753108439/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-1243608857/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-149720789/1250000000) := imul_px (-1243608857/10000000000) (-149720789/1250000000) hp11 hc11 (by norm_num)
  have hi11 : (537143583/2500000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (87532107/400000000) := imul_nn (537143583/2500000000) (87532107/400000000) hp11 hs11 (by norm_num)
  have hS11 : (1494727981/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (950035533/5000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (2813929727/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (1629126451/5000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (123439/524288) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (1994291/8388608) := rpow_mid 12 (by norm_num) rp126 rp127 h1 h2
  have hx12r : (142159024527668087167/4096000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (35556529251829269937/1024000000000000000) := imul_nn (142159024527668087167/4096000000000000000) (35556529251829269937/1024000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (3450237/1048576) (3467907/1048576) hx12r (by norm_num)
  have hd12 := dtrig _ (1689/512) (8835/1048576) (by norm_num) hx12
  have hc12r : (-9889833189/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9863095227/10000000000) := cos_encl2 _ (1689/512) (isub (-9889833189/10000000000) (-9863095227/10000000000) (imul_py (-9876639501/10000000000) (-1975257783/2000000000) pt213.1 hd12.1 (by norm_num)) (imul_nx (-1649211/1250000000) (1649211/1250000000) pt213.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-1649101559/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-741305261/5000000000) := sin_encl2 _ (1689/512) (iadd (-1649101559/10000000000) (-741305261/5000000000) (imul_py (-1565883833/10000000000) (-195728531/1250000000) pt213.2 hd12.1 (by norm_num)) (imul_nx (-41608863/5000000000) (41608863/5000000000) pt213.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-9889833189/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-9863095227/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-1649101559/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-741305261/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-1175594647/5000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-2322179053/10000000000) := imul_px (-1175594647/5000000000) (-2322179053/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (-392054129/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-87266903/2500000000) := imul_px (-392054129/10000000000) (-87266903/2500000000) hp12 hs12 (by norm_num)
  have hS12 : (-856461313/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-422107987/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (1210937799/5000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (290918529/1000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (3770247/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (3808217/16777216) := rpow_mid 13 (by norm_num) rp129 rp130 h1 h2
  have hx13r : (146738187790963408191/4096000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (3670186035592991087/102400000000000000) := imul_nn (146738187790963408191/4096000000000000000) (3670186035592991087/102400000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (4622985/1048576) (4641143/1048576) hx13r (by norm_num)
  have hd13 := dtrig _ (9047/2048) (9079/1048576) (by norm_num) hx13
  have hc13r : (-1494684637/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-282356803/1000000000) := cos_encl2 _ (9047/2048) (isub (-1494684637/5000000000) (-282356803/1000000000) (imul_py (-2906523127/10000000000) (-2906414177/10000000000) pt214.1 hd13.1 (by norm_num)) (imul_nx (-82846147/10000000000) (82846147/10000000000) pt214.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-2398363311/2500000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9542762851/10000000000) := sin_encl2 _ (9047/2048) (iadd (-2398363311/2500000000) (-9542762851/10000000000) (imul_py (-9568287377/10000000000) (-4783964359/5000000000) pt214.2 hd13.1 (by norm_num)) (imul_nx (-25165867/10000000000) (25165867/10000000000) pt214.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-1494684637/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-282356803/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-2398363311/2500000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-9542762851/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-84818653/1250000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-247861/3906250) := imul_px (-84818653/1250000000) (-247861/3906250) hp13 hc13 (by norm_num)
  have hi13 : (-17012447/78125000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-2144490063/10000000000) := imul_px (-17012447/78125000) (-2144490063/10000000000) hp13 hs13 (by norm_num)
  have hS13 : (-1535010537/10000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-1056632147/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (122141191/5000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (764695227/10000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (3611081/16777216) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (3648505/16777216) := rpow_mid 14 (by norm_num) rp132 rp133 h1 h2
  have hx14r : (1887222884623820411/51200000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (4720283916184689871/128000000000000000) := imul_nn (1887222884623820411/51200000000000000) (4720283916184689871/128000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (2854167/524288) (2863337/524288) hx14r (by norm_num)
  have hd14 := dtrig _ (11167/2048) (4585/524288) (by norm_num) hx14
  have hc14r : (1669971143/2500000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (3404637137/5000000000) := cos_encl2 _ (11167/2048) (isub (1669971143/2500000000) (3404637137/5000000000) (imul_nn (3372225233/5000000000) (337235419/500000000) pt215.1 hd14.1 (by norm_num)) (imul_nx (-32282947/5000000000) (32282947/5000000000) pt215.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-7441998671/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7323748789/10000000000) := sin_encl2 _ (11167/2048) (iadd (-7441998671/10000000000) (-7323748789/10000000000) (imul_py (-7383014891/10000000000) (-7382732569/10000000000) pt215.2 hd14.1 (by norm_num)) (imul_px (-2949189/500000000) (2949189/500000000) pt215.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (1669971143/2500000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (3404637137/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-7441998671/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-7323748789/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (1437759653/10000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (1480798199/10000000000) := imul_nn (1437759653/10000000000) (1480798199/10000000000) hp14 hc14 (by norm_num)
  have hi14 : (-161839541/1000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-98521449/625000000) := imul_px (-161839541/1000000000) (-98521449/625000000) hp14 hs14 (by norm_num)
  have hS14 : (-24312721/2500000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (106041513/2500000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-343528257/2500000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (-811647957/10000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (3468947/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (3505843/16777216) := rpow_mid 15 (by norm_num) rp135 rp136 h1 h2
  have hx15r : (154924843954802612639/4096000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (151365196592126231/4000000000000000) := imul_nn (154924843954802612639/4096000000000000000) (151365196592126231/4000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 6 (130371/1048576) (149181/1048576) hx15r (by norm_num)
  have hd15 := dtrig _ (273/2048) (9405/1048576) (by norm_num) hx15
  have hc15r : (1979793307/2000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (992320677/1000000000) := cos_encl2 _ (273/2048) (isub (1979793307/2000000000) (992320677/1000000000) (imul_nn (1982177463/2000000000) (991128599/1000000000) pt216.1 hd15.1 (by norm_num)) (imul_px (-596039/500000000) (596039/500000000) pt216.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (248022553/2000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1417960961/10000000000) := sin_encl2 _ (273/2048) (iadd (248022553/2000000000) (1417960961/10000000000) (imul_nn (332252533/2500000000) (664531797/5000000000) pt216.2 hd15.1 (by norm_num)) (imul_px (-88897367/10000000000) (88897367/10000000000) pt216.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (1979793307/2000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (992320677/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (248022553/2000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (1417960961/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (511690829/2500000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (1036799103/5000000000) := imul_nn (511690829/2500000000) (1036799103/5000000000) hp15 hc15 (by norm_num)
  have hi15 : (128206177/5000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (148151771/5000000000) := imul_nn (128206177/5000000000) (148151771/5000000000) hp15 hs15 (by norm_num)
  have hS15 : (121844527/625000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (1248882129/5000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-558850337/5000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-103068883/2000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (3341059/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (1688723/8388608) := rpow_mid 16 (by norm_num) rp138 rp139 h1 h2
  have hx16r : (79308514105280955989/2048000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (9918243006635458221/256000000000000000) := imul_nn (79308514105280955989/2048000000000000000) (9918243006635458221/256000000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (268777/262144) (273687/262144) hx16r (by norm_num)
  have hd16 := dtrig _ (2119/2048) (2455/262144) (by norm_num) hx16
  have hc16r : (5027379119/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (5188624991/10000000000) := cos_encl2 _ (2119/2048) (isub (5027379119/10000000000) (5188624991/10000000000) (imul_nn (5107890053/10000000000) (5108114057/10000000000) pt217.1 hd16.1 (by norm_num)) (imul_px (-40255467/5000000000) (40255467/5000000000) pt217.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (8548713083/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (2161191473/2500000000) := sin_encl2 _ (2119/2048) (iadd (8548713083/10000000000) (2161191473/2500000000) (imul_nn (8596550989/10000000000) (4298463993/5000000000) pt217.2 hd16.1 (by norm_num)) (imul_px (-23918953/5000000000) (23918953/5000000000) pt217.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (5027379119/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (5188624991/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (8548713083/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (2161191473/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (250291381/2500000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (26113243/250000000) := imul_nn (250291381/2500000000) (26113243/250000000) hp16 hc16 (by norm_num)
  have hi16 : (26600207/156250000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (870145261/5000000000) := imul_nn (26600207/156250000) (870145261/5000000000) hp16 hs16 (by norm_num)
  have hS16 : (737669489/2500000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (1771146989/5000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (292356287/5000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (1224946107/10000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (403153/2097152) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (3261121/16777216) := rpow_mid 17 (by norm_num) rp141 rp142 h1 h2
  have hx17r : (40521325550014571171/1024000000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (40540449740113201299/1024000000000000000) := imul_nn (40521325550014571171/1024000000000000000) (40540449740113201299/1024000000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (1963449/1048576) (1983047/1048576) hx17r (by norm_num)
  have hd17 := dtrig _ (1927/1024) (9799/1048576) (by norm_num) hx17
  have hc17r : (-787362921/2500000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-297138523/1000000000) := cos_encl2 _ (1927/1024) (isub (-787362921/2500000000) (-297138523/1000000000) (imul_py (-765121319/2500000000) (-1530175819/5000000000) pt218.1 hd17.1 (by norm_num)) (imul_px (-11120801/1250000000) (11120801/1250000000) pt218.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (9491143029/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (4774379767/5000000000) := sin_encl2 _ (1927/1024) (iadd (9491143029/10000000000) (4774379767/5000000000) (imul_nn (1189967929/1250000000) (9520159131/10000000000) pt218.2 hd17.1 (by norm_num)) (imul_nx (-28600403/10000000000) (28600403/10000000000) pt218.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (-787362921/2500000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-297138523/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (9491143029/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (4774379767/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (-61218399/1000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-71401767/1250000000) := imul_px (-61218399/1000000000) (-71401767/1250000000) hp17 hc17 (by norm_num)
  have hi17 : (1824561493/10000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (464017097/2500000000) := imul_nn (1824561493/10000000000) (464017097/2500000000) hp17 hs17 (by norm_num)
  have hS17 : (1169246983/5000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (1485539921/5000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (2409274067/10000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (616202899/2000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (779923/4194304) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (197195/1048576) := rpow_mid 18 (by norm_num) rp144 rp145 h1 h2
  have hx18r : (20669409737178483727/512000000000000000) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (2067916474187451577/51200000000000000) := imul_nn (20669409737178483727/512000000000000000) (2067916474187451577/51200000000000000) hT hL18 (by norm_num)
  have hx18 := ared 6 (1400091/524288) (1410277/524288) hx18r (by norm_num)
  have hd18 := dtrig _ (5489/2048) (5093/524288) (by norm_num) hx18
  have hc18r : (-4498737387/5000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8910554357/10000000000) := cos_encl2 _ (5489/2048) (isub (-4498737387/5000000000) (-8910554357/10000000000) (imul_py (-4477112903/5000000000) (-358152133/400000000) pt219.1 hd18.1 (by norm_num)) (imul_px (-5406121/1250000000) (5406121/1250000000) pt219.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18r : (4364979983/10000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (4539155013/10000000000) := sin_encl2 _ (5489/2048) (iadd (4364979983/10000000000) (4539155013/10000000000) (imul_nn (2225981233/5000000000) (445217253/1000000000) pt219.2 hd18.1 (by norm_num)) (imul_nx (-86982483/10000000000) (86982483/10000000000) pt219.1 hd18.2 (by norm_num)) (by norm_num))
  have hc18 : (-4498737387/5000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-8910554357/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc18r; exact hc18r
  have hs18 : (4364979983/10000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (4539155013/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs18r; exact hs18r
  have hr18 : (-211507921/1250000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-33138019/200000000) := imul_px (-211507921/1250000000) (-33138019/200000000) hp18 hc18 (by norm_num)
  have hi18 : (20291497/250000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (170726523/2000000000) := imul_nn (20291497/250000000) (170726523/2000000000) hp18 hs18 (by norm_num)
  have hS18 : (323215299/5000000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (328544723/2500000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (3220933947/10000000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (393464711/1000000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (377881/2097152) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (382253/2097152) := rpow_mid 19 (by norm_num) rp147 rp148 h1 h2
  have hx19r : (168448409559079032291/4096000000000000000) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (5266497169113176353/128000000000000000) := imul_nn (168448409559079032291/4096000000000000000) (5266497169113176353/128000000000000000) hT hL19 (by norm_num)
  have hx19 := ared 6 (1796047/524288) (1806385/524288) hx19r (by norm_num)
  have hd19 := dtrig _ (1759/512) (5169/524288) (by norm_num) hx19
  have hc19r : (-959962231/1000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-95420259/100000000) := cos_encl2 _ (1759/512) (isub (-959962231/1000000000) (-95420259/100000000) (imul_py (-4785528343/5000000000) (-2392647881/2500000000) pt220.1 hd19.1 (by norm_num)) (imul_nx (-3570703/1250000000) (3570703/1250000000) pt220.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19r : (-598350549/2000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1401444101/5000000000) := sin_encl2 _ (1759/512) (iadd (-598350549/2000000000) (-1401444101/5000000000) (imul_py (-1448695441/5000000000) (-579450013/2000000000) pt220.2 hd19.1 (by norm_num)) (imul_nx (-94361863/10000000000) (94361863/10000000000) pt220.1 hd19.2 (by norm_num)) (by norm_num))
  have hc19 : (-959962231/1000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-95420259/100000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc19r; exact hc19r
  have hs19 : (-598350549/2000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-1401444101/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs19r; exact hs19r
  have hr19 : (-1749746527/10000000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-1719355721/10000000000) := imul_px (-1749746527/10000000000) (-1719355721/10000000000) hp19 hc19 (by norm_num)
  have hi19 : (-68164257/1250000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-15782687/312500000) := imul_px (-68164257/1250000000) (-15782687/312500000) hp19 hs19 (by norm_num)
  have hS19 : (-1103315929/10000000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (-405176829/10000000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (2675619891/10000000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (1714800563/5000000000) := SI_step 18 hI18 hi19 (by norm_num)
  have hL20 := logb20
  have hp20 : (1467065/8388608) ≤ (((20:ℕ)):ℝ)^(-σ) ∧ (((20:ℕ)):ℝ)^(-σ) ≤ (2968673/16777216) := rpow_mid 20 (by norm_num) rp150 rp151 h1 h2
  have hx20r : (171382847637696380241/4096000000000000000) ≤ t * Real.log (((20:ℕ)):ℝ) ∧ t * Real.log (((20:ℕ)):ℝ) ≤ (42865933102296878083/1024000000000000000) := imul_nn (171382847637696380241/4096000000000000000) (42865933102296878083/1024000000000000000) hT hL20 (by norm_num)
  have hx20 := ared 6 (1085905/262144) (1091119/262144) hx20r (by norm_num)
  have hd20 := dtrig _ (1063/256) (2607/262144) (by norm_num) hx20
  have hc20r : (-5396501609/10000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-5227726077/10000000000) := cos_encl2 _ (1063/256) (isub (-5396501609/10000000000) (-5227726077/10000000000) (imul_py (-5312245191/10000000000) (-1062396499/2000000000) pt221.1 hd20.1 (by norm_num)) (imul_nx (-42128209/5000000000) (42128209/5000000000) pt221.2 hd20.2 (by norm_num)) (by norm_num))
  have hs20r : (-341005627/400000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-168381241/200000000) := sin_encl2 _ (1063/256) (iadd (-341005627/400000000) (-168381241/200000000) (imul_py (-2118077711/2500000000) (-8471891881/10000000000) pt221.2 hd20.1 (by norm_num)) (imul_nx (-52829831/10000000000) (52829831/10000000000) pt221.1 hd20.2 (by norm_num)) (by norm_num))
  have hc20 : (-5396501609/10000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ≤ (-5227726077/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc20r; exact hc20r
  have hs20 : (-341005627/400000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ≤ (-168381241/200000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs20r; exact hs20r
  have hr20 : (-19097863/200000000) ≤ rr 20 σ t ∧ rr 20 σ t ≤ (-914265389/10000000000) := imul_px (-19097863/200000000) (-914265389/10000000000) hp20 hc20 (by norm_num)
  have hi20 : (-1508495507/10000000000) ≤ ii 20 σ t ∧ ii 20 σ t ≤ (-1472391041/10000000000) := imul_px (-1508495507/10000000000) (-1472391041/10000000000) hp20 hs20 (by norm_num)
  have hS20 : (-2058209079/10000000000) ≤ SR 20 σ t ∧ SR 20 σ t ≤ (-659721109/5000000000) := SR_step 19 hS19 hr20 (by norm_num)
  have hI20 : (36472637/312500000) ≤ SI 20 σ t ∧ SI 20 σ t ≤ (391442017/2000000000) := SI_step 19 hI19 hi20 (by norm_num)
  have hL21 := logb21
  have hp21 : (2851981/16777216) ≤ (((21:ℕ)):ℝ)^(-σ) ∧ (((21:ℕ)):ℝ)^(-σ) ≤ (1443053/8388608) := rpow_mid 21 (by norm_num) rp153 rp154 h1 h2
  have hx21r : (174174084139665415529/4096000000000000000) ≤ t * Real.log (((21:ℕ)):ℝ) ∧ t * Real.log (((21:ℕ)):ℝ) ≤ (272275447258733093/6400000000000000) := imul_nn (174174084139665415529/4096000000000000000) (272275447258733093/6400000000000000) hT hL21 (by norm_num)
  have hx21 := ared 6 (5058177/1048576) (5079423/1048576) hx21r (by norm_num)
  have hd21 := dtrig _ (2475/512) (10623/1048576) (by norm_num) hx21
  have hc21r : (556168357/5000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1313520557/10000000000) := cos_encl2 _ (2475/512) (isub (556168357/5000000000) (1313520557/10000000000) (imul_nn (151612189/1250000000) (1212959759/10000000000) pt222.1 hd21.1 (by norm_num)) (imul_nx (-50280399/5000000000) (50280399/5000000000) pt222.2 hd21.2 (by norm_num)) (by norm_num))
  have hs21r : (-2484613049/2500000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1239170763/1250000000) := sin_encl2 _ (2475/512) (iadd (-2484613049/2500000000) (-1239170763/1250000000) (imul_py (-9926163843/10000000000) (-9925654457/10000000000) pt222.2 hd21.1 (by norm_num)) (imul_px (-12288353/10000000000) (12288353/10000000000) pt222.1 hd21.2 (by norm_num)) (by norm_num))
  have hc21 : (556168357/5000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ≤ (1313520557/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc21r; exact hc21r
  have hs21 : (-2484613049/2500000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ≤ (-1239170763/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs21r; exact hs21r
  have hr21 : (9454379/500000000) ≤ rr 21 σ t ∧ rr 21 σ t ≤ (112979399/5000000000) := imul_nn (9454379/500000000) (112979399/5000000000) hp21 hc21 (by norm_num)
  have hi21 : (-1709665449/10000000000) ≤ ii 21 σ t ∧ ii 21 σ t ≤ (-842593067/5000000000) := imul_px (-1709665449/10000000000) (-842593067/5000000000) hp21 hs21 (by norm_num)
  have hS21 : (-1869121499/10000000000) ≤ SR 21 σ t ∧ SR 21 σ t ≤ (-54674171/500000000) := SR_step 20 hS20 hr21 (by norm_num)
  have hI21 : (-108508213/2000000000) ≤ SI 21 σ t ∧ SI 21 σ t ≤ (272023951/10000000000) := SI_step 20 hI20 hi21 (by norm_num)
  have hL22 := logb22
  have hp22 : (693949/4194304) ≤ (((22:ℕ)):ℝ)^(-σ) ∧ (((22:ℕ)):ℝ)^(-σ) ≤ (175595/1048576) := rpow_mid 22 (by norm_num) rp156 rp157 h1 h2
  have hx22r : (176835447714121951957/4096000000000000000) ≤ t * Real.log (((22:ℕ)):ℝ) ∧ t * Real.log (((22:ℕ)):ℝ) ≤ (44229726465116978817/1024000000000000000) := imul_nn (176835447714121951957/4096000000000000000) (44229726465116978817/1024000000000000000) hT hL22 (by norm_num)
  have hx22 := ared 6 (2869743/524288) (2880529/524288) hx22r (by norm_num)
  have hd22 := dtrig _ (11231/2048) (5393/524288) (by norm_num) hx22
  have hc22r : (1724497201/2500000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (7045836337/10000000000) := cos_encl2 _ (11231/2048) (isub (1724497201/2500000000) (7045836337/10000000000) (imul_nn (6971728143/10000000000) (3486048499/5000000000) pt223.1 hd22.1 (by norm_num)) (imul_nx (-73739339/10000000000) (73739339/10000000000) pt223.2 hd22.2 (by norm_num)) (by norm_num))
  have hs22r : (-7240389663/10000000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-709657581/1000000000) := sin_encl2 _ (11231/2048) (iadd (-7240389663/10000000000) (-709657581/1000000000) (imul_py (-1792168091/2500000000) (-7168293109/10000000000) pt223.2 hd22.1 (by norm_num)) (imul_px (-71717299/10000000000) (71717299/10000000000) pt223.1 hd22.2 (by norm_num)) (by norm_num))
  have hc22 : (1724497201/2500000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ≤ (7045836337/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc22r; exact hc22r
  have hs22 : (-7240389663/10000000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ≤ (-709657581/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs22r; exact hs22r
  have hr22 : (228254911/2000000000) ≤ rr 22 σ t ∧ rr 22 σ t ≤ (235979773/2000000000) := imul_nn (228254911/2000000000) (235979773/2000000000) hp22 hc22 (by norm_num)
  have hi22 : (-1212478851/10000000000) ≤ ii 22 σ t ∧ ii 22 σ t ≤ (-1174130841/10000000000) := imul_px (-1212478851/10000000000) (-1174130841/10000000000) hp22 hs22 (by norm_num)
  have hS22 : (-22745217/312500000) ≤ SR 22 σ t ∧ SR 22 σ t ≤ (17283089/2000000000) := SR_step 21 hS21 hr22 (by norm_num)
  have hI22 : (-438754979/2500000000) ≤ SI 22 σ t ∧ SI 22 σ t ≤ (-90210689/1000000000) := SI_step 21 hI21 hi22 (by norm_num)
  have hL23 := logb23
  have hp23 : (2704901/16777216) ≤ (((23:ℕ)):ℝ)^(-σ) ∧ (((23:ℕ)):ℝ)^(-σ) ≤ (2738239/16777216) := rpow_mid 23 (by norm_num) rp159 rp160 h1 h2
  have hx23r : (89689244299518368527/2048000000000000000) ≤ t * Real.log (((23:ℕ)):ℝ) ∧ t * Real.log (((23:ℕ)):ℝ) ≤ (44865786735743042523/1024000000000000000) := imul_nn (89689244299518368527/2048000000000000000) (44865786735743042523/1024000000000000000) hT hL23 (by norm_num)
  have hx23 := ared 6 (798813/131072) (801571/131072) hx23r (by norm_num)
  have hd23 := dtrig _ (12503/2048) (1379/131072) (by norm_num) hx23
  have hc23r : (4911220259/5000000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (9860284683/10000000000) := cos_encl2 _ (12503/2048) (isub (4911220259/5000000000) (9860284683/10000000000) (imul_nn (9841090257/10000000000) (76887773/78125000) pt224.1 hd23.1 (by norm_num)) (imul_nx (-18649739/10000000000) (18649739/10000000000) pt224.2 hd23.2 (by norm_num)) (by norm_num))
  have hs23r : (-1876174479/10000000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-333797993/2000000000) := sin_encl2 _ (12503/2048) (iadd (-1876174479/10000000000) (-333797993/2000000000) (imul_py (-443157819/2500000000) (-110783323/625000000) pt224.2 hd23.1 (by norm_num)) (imul_px (-103543203/10000000000) (103543203/10000000000) pt224.1 hd23.2 (by norm_num)) (by norm_num))
  have hc23 : (4911220259/5000000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ≤ (9860284683/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc23r; exact hc23r
  have hs23 : (-1876174479/10000000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ≤ (-333797993/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs23r; exact hs23r
  have hr23 : (98976229/625000000) ≤ rr 23 σ t ∧ rr 23 σ t ≤ (804657223/5000000000) := imul_nn (98976229/625000000) (804657223/5000000000) hp23 hc23 (by norm_num)
  have hi23 : (-61242749/2000000000) ≤ ii 23 σ t ∧ ii 23 σ t ≤ (-53816469/2000000000) := imul_px (-61242749/2000000000) (-53816469/2000000000) hp23 hs23 (by norm_num)
  have hS23 : (10697159/125000000) ≤ SR 23 σ t ∧ SR 23 σ t ≤ (1695729891/10000000000) := SR_step 22 hS22 hr23 (by norm_num)
  have hI23 : (-2061233661/10000000000) ≤ SI 23 σ t ∧ SI 23 σ t ≤ (-234237847/2000000000) := SI_step 22 hI22 hi23 (by norm_num)
  have hL24 := logb24
  have hp24 : (2638721/16777216) ≤ (((24:ℕ)):ℝ)^(-σ) ∧ (((24:ℕ)):ℝ)^(-σ) ≤ (333961/2097152) := rpow_mid 24 (by norm_num) rp226 rp227 h1 h2
  have hx24r : (181813281580321580209/4096000000000000000) ≤ t * Real.log (((24:ℕ)):ℝ) ∧ t * Real.log (((24:ℕ)):ℝ) ≤ (45474772258461594487/1024000000000000000) := imul_nn (181813281580321580209/4096000000000000000) (45474772258461594487/1024000000000000000) hT hL24 (by norm_num)
  have hx24 := ared 7 (106263/262144) (111849/262144) hx24r (by norm_num)
  have hd24 := dtrig _ (213/512) (2793/262144) (by norm_num) hx24
  have hc24r : (9103487743/10000000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (9190120259/10000000000) := cos_encl2 _ (213/512) (isub (9103487743/10000000000) (9190120259/10000000000) (imul_nn (9146544413/10000000000) (9147063589/10000000000) pt225.1 hd24.1 (by norm_num)) (imul_px (-4305667/1000000000) (4305667/1000000000) pt225.2 hd24.2 (by norm_num)) (by norm_num))
  have hs24r : (246469067/625000000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (41386483/100000000) := sin_encl2 _ (213/512) (iadd (246469067/625000000) (41386483/100000000) (imul_nn (4040961999/10000000000) (4041191373/10000000000) pt225.2 hd24.1 (by norm_num)) (imul_px (-97456927/10000000000) (97456927/10000000000) pt225.1 hd24.2 (by norm_num)) (by norm_num))
  have hc24 : (9103487743/10000000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ≤ (9190120259/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc24r; exact hc24r
  have hs24 : (246469067/625000000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ≤ (41386483/100000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs24r; exact hs24r
  have hr24 : (286359361/2000000000) ≤ rr 24 σ t ∧ rr 24 σ t ≤ (2858361/19531250) := imul_nn (286359361/2000000000) (2858361/19531250) hp24 hc24 (by norm_num)
  have hi24 : (620234587/10000000000) ≤ ii 24 σ t ∧ ii 24 σ t ≤ (164764777/2500000000) := imul_nn (620234587/10000000000) (164764777/2500000000) hp24 hs24 (by norm_num)
  have hS24 : (91502781/400000000) ≤ SR 24 σ t ∧ SR 24 σ t ≤ (3159210723/10000000000) := SR_step 23 hS23 hr24 (by norm_num)
  have hI24 : (-720499537/5000000000) ≤ SI 24 σ t ∧ SI 24 σ t ≤ (-512130127/10000000000) := SI_step 23 hI23 hi24 (by norm_num)
  have hL25 := logb25
  have hp25 : (644191/4194304) ≤ (((25:ℕ)):ℝ)^(-σ) ∧ (((25:ℕ)):ℝ)^(-σ) ≤ (2609373/16777216) := rpow_mid 25 (by norm_num) rp229 rp230 h1 h2
  have hx25r : (23018583383103856063/512000000000000000) ≤ t * Real.log (((25:ℕ)):ℝ) ∧ t * Real.log (((25:ℕ)):ℝ) ≤ (46058894178051937591/1024000000000000000) := imul_nn (23018583383103856063/512000000000000000) (46058894178051937591/1024000000000000000) hT hL25 (by norm_num)
  have hx25 := ared 7 (1022943/1048576) (1045537/1048576) hx25r (by norm_num)
  have hd25 := dtrig _ (505/512) (11297/1048576) (by norm_num) hx25
  have hc25r : (2713693119/5000000000) ≤ Real.cos (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (2803706149/5000000000) := cos_encl2 _ (505/512) (isub (2713693119/5000000000) (2803706149/5000000000) (imul_nn (5517239159/10000000000) (5517559377/10000000000) pt228.1 hd25.1 (by norm_num)) (imul_px (-89852921/10000000000) (89852921/10000000000) pt228.2 hd25.2 (by norm_num)) (by norm_num))
  have hs25r : (8280127941/10000000000) ≤ Real.sin (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (8399500569/10000000000) := sin_encl2 _ (505/512) (iadd (8280127941/10000000000) (8399500569/10000000000) (imul_nn (8339572243/10000000000) (8340056267/10000000000) pt228.2 hd25.1 (by norm_num)) (imul_px (-29722151/5000000000) (29722151/5000000000) pt228.1 hd25.2 (by norm_num)) (by norm_num))
  have hc25 : (2713693119/5000000000) ≤ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ≤ (2803706149/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc25r; exact hc25r
  have hs25 : (8280127941/10000000000) ≤ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ≤ (8399500569/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs25r; exact hs25r
  have hr25 : (52098533/625000000) ≤ rr 25 σ t ∧ rr 25 σ t ≤ (174425009/2000000000) := imul_nn (52098533/625000000) (174425009/2000000000) hp25 hc25 (by norm_num)
  have hi25 : (635860431/5000000000) ≤ ii 25 σ t ∧ ii 25 σ t ≤ (130638063/1000000000) := imul_nn (635860431/5000000000) (130638063/1000000000) hp25 hs25 (by norm_num)
  have hS25 : (3121146053/10000000000) ≤ SR 25 σ t ∧ SR 25 σ t ≤ (503916971/1250000000) := SR_step 24 hS24 hr25 (by norm_num)
  have hI25 : (-42319553/2500000000) ≤ SI 25 σ t ∧ SI 25 σ t ≤ (794250503/10000000000) := SI_step 24 hI24 hi25 (by norm_num)
  have hL26 := logb26
  have hp26 : (2518609/16777216) ≤ (((26:ℕ)):ℝ)^(-σ) ∧ (((26:ℕ)):ℝ)^(-σ) ≤ (2550873/16777216) := rpow_mid 26 (by norm_num) rp232 rp233 h1 h2
  have hx26r : (186392444843616901233/4096000000000000000) ≤ t * Real.log (((26:ℕ)):ℝ) ∧ t * Real.log (((26:ℕ)):ℝ) ≤ (46620103362562249729/1024000000000000000) := imul_nn (186392444843616901233/4096000000000000000) (46620103362562249729/1024000000000000000) hT hL26 (by norm_num)
  have hx26 := ared 7 (1597193/1048576) (1620215/1048576) hx26r (by norm_num)
  have hd26 := dtrig _ (1571/1024) (11511/1048576) (by norm_num) hx26
  have hc26r : (32044831/1250000000) ≤ Real.cos (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (11894711/250000000) := cos_encl2 _ (1571/1024) (isub (32044831/1250000000) (11894711/250000000) (imul_nn (183031257/5000000000) (183042287/5000000000) pt231.1 hd26.1 (by norm_num)) (imul_px (-54851933/5000000000) (54851933/5000000000) pt231.2 hd26.2 (by norm_num)) (by norm_num))
  have hs26r : (4994337961/5000000000) ≤ Real.sin (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (4998657821/5000000000) := sin_encl2 _ (1571/1024) (iadd (4994337961/5000000000) (4998657821/5000000000) (imul_nn (4996347353/5000000000) (4996648429/5000000000) pt231.2 hd26.1 (by norm_num)) (imul_px (-125587/312500000) (125587/312500000) pt231.1 hd26.2 (by norm_num)) (by norm_num))
  have hc26 : (32044831/1250000000) ≤ Real.cos (t * Real.log (((26:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((26:ℕ)):ℝ)) ≤ (11894711/250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc26r; exact hc26r
  have hs26 : (4994337961/5000000000) ≤ Real.sin (t * Real.log (((26:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((26:ℕ)):ℝ)) ≤ (4998657821/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs26r; exact hs26r
  have hr26 : (38484763/10000000000) ≤ rr 26 σ t ∧ rr 26 σ t ≤ (72340721/10000000000) := imul_nn (38484763/10000000000) (72340721/10000000000) hp26 hc26 (by norm_num)
  have hi26 : (5857453/39062500) ≤ ii 26 σ t ∧ ii 26 σ t ≤ (1520030651/10000000000) := imul_nn (5857453/39062500) (1520030651/10000000000) hp26 hs26 (by norm_num)
  have hS26 : (98738463/312500000) ≤ SR 26 σ t ∧ SR 26 σ t ≤ (4103676489/10000000000) := SR_step 25 hS25 hr26 (by norm_num)
  have hI26 : (332557439/2500000000) ≤ SI 26 σ t ∧ SI 26 σ t ≤ (1157140577/5000000000) := SI_step 25 hI25 hi26 (by norm_num)
  have e1 := imul_py (-1731238519/10000000000) (-660313471/5000000000) hM hS26 (by norm_num)
  have e2 := imul_nn (9289686781/5000000000) (32338915071/10000000000) hT hI26 (by norm_num)
  have e3 := icmul (500301919/5000000000) (940429373/5000000000) (((26:ℕ)):ℝ) (by positivity) hr26 (by norm_num)
  have hPR : (17848738881/10000000000) ≤ PRe 26 σ t ∧ PRe 26 σ t ≤ (10527727/3200000) := iadd (17848738881/10000000000) (10527727/3200000) (iadd (16848135043/10000000000) (31018288129/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (44130693201/10000000000) (57343268439/10000000000) hT hS26 (by norm_num)
  have f2 := imul_py (-488168681/5000000000) (-138998617/2500000000) hM hI26 (by norm_num)
  have f3 := icmul (76146889/19531250) (19760398463/5000000000) (((26:ℕ)):ℝ) (by positivity) hi26 (by norm_num)
  have hPI : (5165890743/10000000000) ≤ PIm 26 σ t ∧ PIm 26 σ t ≤ (19332398633/10000000000) := isub (5165890743/10000000000) (19332398633/10000000000) (isub (44686687669/10000000000) (58319605801/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (37/64) ≤ σ ∧ σ ≤ (149/256) := ⟨h1, h2⟩
  have h2s : (5/32) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (21/128) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-15259371/5000000000) (-4021357/2500000000) hM hr26 (by norm_num)
  have u2 := imul_nn (5235922323/2500000000) (21240350181/10000000000) hT hi26 (by norm_num)
  have hY := iadd (418263411/200000000) (21224264753/10000000000) u1 u2 (by norm_num)
  have v1 := imul_nn (537518263/10000000000) (1010862673/10000000000) hT hr26 (by norm_num)
  have v2 := imul_py (-641262931/10000000000) (-626747471/10000000000) hM hi26 (by norm_num)
  have hYI := isub (582132867/5000000000) (413031401/2500000000) v1 v2 (by norm_num)
  have hm := imul_py (-153465271/625000000) (-483276367/2000000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-977539792061/5000000000) (-488299682289/2500000000) hm hsq (by norm_num)
  have hwi := imul_nn (10911750793/5000000000) (11462745667/5000000000) hT h2s (by norm_num)
  have g1 := imul_py (-14143186673/10000000000) (-3758419509/5000000000) hw hr26 (by norm_num)
  have g2 := imul_nn (3272451451/10000000000) (435593119/1250000000) hwi hi26 (by norm_num)
  have hZ := iadd (-5435367611/5000000000) (-2016047033/5000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (20996807/2500000000) (82922329/5000000000) hwi hr26 (by norm_num)
  have g4 := imul_py (-297178089301/10000000000) (-58576741149/2000000000) hw hi26 (by norm_num)
  have hZI := isub (292967692973/10000000000) (297343933959/10000000000) g3 g4 (by norm_num)
  have hPR2 : (7201764403/10000000000) ≤ PRe2 26 σ t ∧ PRe2 26 σ t ≤ (11214819111/5000000000) := PRe2_encl 26 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (1319706739/2500000000) ≤ PIm2 26 σ t ∧ PIm2 26 σ t ≤ (4925822799/2500000000) := PIm2_encl 26 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (7201764403/10000000000)^2 ≤ PRe2 26 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (1319706739/2500000000)^2 ≤ PIm2 26 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 26 σ t (37/64) (149/256) (14309/1024) (2550873/16777216) (7201764403/10000000000) (1319706739/2500000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp26.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile5 (σ t : ℝ) (h1 : (149/256) ≤ σ) (h2 : σ ≤ (75/128)) (h3 : (57209/4096) ≤ t) (h4 : t ≤ (14309/1024)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (57209/4096) ≤ t ∧ t ≤ (14309/1024) := ⟨h3, h4⟩
  have hM : (-107/256) ≤ σ - 1 ∧ σ - 1 ≤ (-53/128) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2794313/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11207561/16777216) := rpow_mid 2 (by norm_num) rp161 rp162 h1 h2
  have hx2r : (19827128526300315963/2048000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (4959121503322486853/512000000000000000) := imul_nn (19827128526300315963/2048000000000000000) (4959121503322486853/512000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (3563091/1048576) (3568045/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (1741/512) (2477/1048576) (by norm_num) hx2
  have hc2r : (-386921137/400000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2415227641/2500000000) := cos_encl2 _ (1741/512) (isub (-386921137/400000000) (-2415227641/2500000000) (imul_py (-9666982981/10000000000) (-1208369501/1250000000) pt203.1 hd2.1 (by norm_num)) (imul_nx (-1511361/2500000000) (1511361/2500000000) pt203.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-322752903/1250000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-634086099/2500000000) := sin_encl2 _ (1741/512) (iadd (-322752903/1250000000) (-634086099/2500000000) (imul_py (-2559187381/10000000000) (-2559180239/10000000000) pt203.2 hd2.1 (by norm_num)) (imul_nx (-22835843/10000000000) (22835843/10000000000) pt203.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-386921137/400000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-2415227641/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-322752903/1250000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-634086099/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-6461802491/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-201132953/312500000) := imul_px (-6461802491/10000000000) (-201132953/312500000) hp2 hc2 (by norm_num)
  have hi2 : (-862425053/5000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-42243839/250000000) := imul_px (-862425053/5000000000) (-42243839/250000000) hp2 hs2 (by norm_num)
  have hS2 : (3538197509/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (111367047/312500000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-862425053/5000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-42243839/250000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (8813665/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (8851575/16777216) := rpow_mid 3 (by norm_num) rp163 rp164 h1 h2
  have hx3r : (31425255211180293101/2048000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (15720043238564706691/1024000000000000000) := imul_nn (31425255211180293101/2048000000000000000) (15720043238564706691/1024000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (1456467/524288) (1460397/524288) hx3r (by norm_num)
  have hd3 := dtrig _ (5697/2048) (1965/524288) (by norm_num) hx3
  have hc3r : (-4686339533/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-934621749/1000000000) := cos_encl2 _ (5697/2048) (isub (-4686339533/5000000000) (-934621749/1000000000) (imul_py (-9359481147/10000000000) (-9359415409/10000000000) pt204.1 hd3.1 (by norm_num)) (imul_px (-13197919/10000000000) (13197919/10000000000) pt204.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (1743137931/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (1778229073/5000000000) := sin_encl2 _ (5697/2048) (iadd (1743137931/5000000000) (1778229073/5000000000) (imul_nn (3521354637/10000000000) (3521379371/10000000000) pt204.2 hd3.1 (by norm_num)) (imul_nx (-1403151/400000000) (1403151/400000000) pt204.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-4686339533/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-934621749/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (1743137931/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (1778229073/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-2472489229/5000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-4909898637/10000000000) := imul_px (-2472489229/5000000000) (-4909898637/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (73258561/400000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (938184739/5000000000) := imul_nn (73258561/400000000) (938184739/5000000000) hp3 hs3 (by norm_num)
  have hS3 : (-1406780949/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-1346153133/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (106613919/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (93307959/5000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (3723233/8388608) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (7486905/16777216) := rpow_mid 4 (by norm_num) rp165 rp166 h1 h2
  have hx4r : (39654257052627234111/2048000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (991824300663862051/51200000000000000) := imul_nn (39654257052627234111/2048000000000000000) (991824300663862051/51200000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (537785/1048576) (547655/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (265/512) (4935/1048576) (by norm_num) hx4
  have hc4r : (8666817807/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (8713486247/10000000000) := cos_encl2 _ (265/512) (isub (8666817807/10000000000) (8713486247/10000000000) (imul_nn (271565747/312500000) (173804003/200000000) pt205.1 hd4.1 (by norm_num)) (imul_px (-23286097/10000000000) (23286097/10000000000) pt205.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (39254521/80000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4988668741/10000000000) := sin_encl2 _ (265/512) (iadd (39254521/80000000) (4988668741/10000000000) (imul_nn (2473857267/5000000000) (1236942333/2500000000) pt205.2 hd4.1 (by norm_num)) (imul_px (-40899409/10000000000) (40899409/10000000000) pt205.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (8666817807/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (8713486247/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (39254521/80000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (4988668741/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (1923357371/5000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (3888430819/10000000000) := imul_nn (1923357371/5000000000) (3888430819/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (2177860259/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (1113107471/5000000000) := imul_nn (2177860259/10000000000) (1113107471/5000000000) hp4 hs4 (by norm_num)
  have hS4 : (2439933793/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (1271138843/5000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (1142237089/5000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (120641543/500000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (6533817/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (6575029/16777216) := rpow_mid 5 (by norm_num) rp167 rp168 h1 h2
  have hx5r : (92074333532389050903/4096000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (2302944708903227191/102400000000000000) := imul_nn (92074333532389050903/4096000000000000000) (2302944708903227191/102400000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (1902845/524288) (1908483/524288) hx5r (by norm_num)
  have hd5 := dtrig _ (1861/512) (2819/524288) (by norm_num) hx5
  have hc5r : (-8833806461/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4391384477/5000000000) := cos_encl2 _ (1861/512) (isub (-8833806461/10000000000) (-4391384477/5000000000) (imul_py (-8808351371/10000000000) (-2202056011/2500000000) pt206.1 hd5.1 (by norm_num)) (imul_nx (-2545509/1000000000) (2545509/1000000000) pt206.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-4781592197/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1171700499/2500000000) := sin_encl2 _ (1861/512) (iadd (-4781592197/10000000000) (-1171700499/2500000000) (imul_py (-2367115657/5000000000) (-4734162879/10000000000) pt206.2 hd5.1 (by norm_num)) (imul_nx (-47360883/10000000000) (47360883/10000000000) pt206.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-8833806461/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-4391384477/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-4781592197/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-1171700499/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-3461988787/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-855103211/2500000000) := imul_px (-3461988787/10000000000) (-855103211/2500000000) hp5 hc5 (by norm_num)
  have hi5 : (-1873916827/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-912627773/5000000000) := imul_px (-1873916827/10000000000) (-912627773/5000000000) hp5 hs5 (by norm_num)
  have hS5 : (-511027497/5000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-439067579/5000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (410557351/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (293787657/5000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (2935903/8388608) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (1478263/4194304) := rpow_mid 6 (by norm_num) rp169 rp170 h1 h2
  have hx6r : (102504767475014365289/4096000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (5127657249039394801/204800000000000000) := imul_nn (102504767475014365289/4096000000000000000) (5127657249039394801/204800000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (3238013/524288) (3244419/524288) hx6r (by norm_num)
  have hd6 := dtrig _ (12661/2048) (3203/524288) (by norm_num) hx6
  have hc6r : (2485658131/2500000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9955144733/10000000000) := cos_encl2 _ (12661/2048) (isub (2485658131/2500000000) (9955144733/10000000000) (imul_nn (9948795797/10000000000) (497449073/500000000) pt207.1 hd6.1 (by norm_num)) (imul_nx (-6163273/10000000000) (6163273/10000000000) pt207.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-534812767/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-23701133/250000000) := sin_encl2 _ (12661/2048) (iadd (-534812767/5000000000) (-23701133/250000000) (imul_py (-1008844841/10000000000) (-1008826013/10000000000) pt207.2 hd6.1 (by norm_num)) (imul_px (-60780693/10000000000) (60780693/10000000000) pt207.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (2485658131/2500000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (9955144733/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-534812767/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-23701133/250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (1739895621/5000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (350864461/1000000000) := imul_nn (1739895621/5000000000) (350864461/1000000000) hp6 hc6 (by norm_num)
  have hi6 : (-376984561/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-82950863/2500000000) := imul_px (-376984561/10000000000) (-82950863/2500000000) hp6 hs6 (by norm_num)
  have hS6 : (307217031/1250000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (657627363/2500000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (3357279/1000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (127885931/5000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (5364695/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (2702817/8388608) := rpow_mid 7 (by norm_num) rp171 rp172 h1 h2
  have hx7r : (111323573717251968211/4096000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (6961007080711305759/256000000000000000) := imul_nn (111323573717251968211/4096000000000000000) (6961007080711305759/256000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (1072585/524288) (1079351/524288) hx7r (by norm_num)
  have hd7 := dtrig _ (4203/2048) (3383/524288) (by norm_num) hx7
  have hc7r : (-1171959221/2500000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4573359231/10000000000) := cos_encl2 _ (4203/2048) (isub (-1171959221/2500000000) (-4573359231/10000000000) (imul_py (-2315323129/5000000000) (-4630549857/10000000000) pt208.1 hd7.1 (by norm_num)) (imul_px (-28595313/5000000000) (28595313/5000000000) pt208.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (2208295287/2500000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (1111640589/1250000000) := sin_encl2 _ (4203/2048) (iadd (2208295287/2500000000) (1111640589/1250000000) (imul_nn (8863060673/10000000000) (8863245187/10000000000) pt208.2 hd7.1 (by norm_num)) (imul_nx (-1195181/400000000) (1195181/400000000) pt208.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-1171959221/2500000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-4573359231/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (2208295287/2500000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (1111640589/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-1510425237/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-1462380731/10000000000) := imul_px (-1510425237/10000000000) (-1462380731/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (1412252269/5000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (44771449/156250000) := imul_nn (1412252269/5000000000) (44771449/156250000) hp7 hs7 (by norm_num)
  have hS7 : (947311011/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (1168128721/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (178629833/625000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (1560572299/5000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (1240239/4194304) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (2500711/8388608) := rpow_mid 8 (by norm_num) rp173 rp174 h1 h2
  have hx8r : (118962771157908247309/4096000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (29754729019909522643/1024000000000000000) := imul_nn (118962771157908247309/4096000000000000000) (29754729019909522643/1024000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (4100877/1048576) (4115699/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (1003/256) (7411/1048576) (by norm_num) hx8
  have hc8r : (-1436819589/2000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1771218371/2500000000) := cos_encl2 _ (1003/256) (isub (-1436819589/2000000000) (-1771218371/2500000000) (imul_py (-1783643703/2500000000) (-7134396617/10000000000) pt209.1 hd8.1 (by norm_num)) (imul_nx (-49523133/10000000000) (49523133/10000000000) pt209.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-7057410143/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1391277069/2000000000) := sin_encl2 _ (1003/256) (iadd (-7057410143/10000000000) (-1391277069/2000000000) (imul_py (-218968289/312500000) (-10948141/15625000) pt209.2 hd8.1 (by norm_num)) (imul_nx (-10084979/2000000000) (10084979/2000000000) pt209.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-1436819589/2000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-1771218371/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-7057410143/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-1391277069/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-2141636939/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-523742223/2500000000) := imul_px (-2141636939/10000000000) (-523742223/2500000000) hp8 hc8 (by norm_num)
  have hi8 : (-1051935147/5000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-102848773/500000000) := imul_px (-1051935147/5000000000) (-102848773/500000000) hp8 hs8 (by norm_num)
  have hS8 : (-149290741/1250000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-926840171/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (377103517/5000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (532084569/5000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (2315065/8388608) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (2335023/8388608) := rpow_mid 9 (by norm_num) rp175 rp176 h1 h2
  have hx9r : (31425255211193565589/1024000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (31440086477116721299/1024000000000000000) := imul_nn (31425255211193565589/1024000000000000000) (31440086477116721299/1024000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (5825367/1048576) (5841065/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (11393/2048) (7849/1048576) (by norm_num) hx9
  have hc9r : (18667947/25000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (7566126587/10000000000) := cos_encl2 _ (11393/2048) (isub (18667947/25000000) (7566126587/10000000000) (imul_nn (37582737/50000000) (7516757987/10000000000) pt210.1 hd9.1 (by norm_num)) (imul_nx (-246843/50000000) (246843/50000000) pt210.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-6651593707/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-817359651/1250000000) := sin_encl2 _ (11393/2048) (iadd (-6651593707/10000000000) (-817359651/1250000000) (imul_py (-1648831961/2500000000) (-6595143071/10000000000) pt210.2 hd9.1 (by norm_num)) (imul_px (-56265863/10000000000) (56265863/10000000000) pt210.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (18667947/25000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (7566126587/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-6651593707/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-817359651/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (2060771499/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (263260001/1250000000) := imul_nn (2060771499/10000000000) (263260001/1250000000) hp9 hc9 (by norm_num)
  have hi9 : (-925756949/5000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-14436651/80000000) := imul_px (-925756949/5000000000) (-14436651/80000000) hp9 hs9 (by norm_num)
  have hS9 : (866445571/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (1179239837/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-68581679/625000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-740412237/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (4352935/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (4392269/16777216) := rpow_mid 10 (by norm_num) rp177 rp178 h1 h2
  have hx10r : (13172859058504282999/409600000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (16473845047832283921/512000000000000000) := imul_nn (13172859058504282999/409600000000000000) (16473845047832283921/512000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (780505/1048576) (796455/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (385/512) (7975/1048576) (by norm_num) hx10
  have hc10r : (3625699631/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (7355512471/10000000000) := cos_encl2 _ (385/512) (isub (3625699631/5000000000) (7355512471/10000000000) (imul_nn (912918781/1250000000) (1460712297/2000000000) pt211.1 hd10.1 (by norm_num)) (imul_px (-25975493/5000000000) (25975493/5000000000) pt211.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (423432513/625000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (6886213011/10000000000) := sin_encl2 _ (385/512) (iadd (423432513/625000000) (6886213011/10000000000) (imul_nn (683046783/1000000000) (6830665389/10000000000) pt211.2 hd10.1 (by norm_num)) (imul_px (-27773811/5000000000) (27773811/5000000000) pt211.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (3625699631/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (7355512471/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (423432513/625000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (6886213011/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (940706421/5000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (192567047/1000000000) := imul_nn (940706421/5000000000) (192567047/1000000000) hp10 hc10 (by norm_num)
  have hi10 : (17577879/100000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (1802808043/10000000000) := imul_nn (17577879/100000000) (1802808043/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (2747858413/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (3104910307/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (165120259/2500000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (531197903/5000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (4116505/16777216) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4155249/16777216) := rpow_mid 11 (by norm_num) rp179 rp180 h1 h2
  have hx11r : (68590595330734200853/2048000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (34311483458484654267/1024000000000000000) := imul_nn (68590595330734200853/2048000000000000000) (34311483458484654267/1024000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (1088197/524288) (1096507/524288) hx11r (by norm_num)
  have hd11 := dtrig _ (4267/2048) (4155/524288) (by norm_num) hx11
  have hc11r : (-4974377313/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4836102079/10000000000) := cos_encl2 _ (4267/2048) (isub (-4974377313/10000000000) (-4836102079/10000000000) (imul_py (-2452658359/5000000000) (-2452581337/5000000000) pt212.1 hd11.1 (by norm_num)) (imul_px (-13812119/2000000000) (13812119/2000000000) pt212.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (67774103/78125000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (8753108439/10000000000) := sin_encl2 _ (4267/2048) (iadd (67774103/78125000) (8753108439/10000000000) (imul_nn (544622499/625000000) (8714233639/10000000000) pt212.2 hd11.1 (by norm_num)) (imul_nx (-97187/25000000) (97187/25000000) pt212.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-4974377313/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-4836102079/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (67774103/78125000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (8753108439/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-616007339/5000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-237319927/2000000000) := imul_px (-616007339/5000000000) (-237319927/2000000000) hp11 hc11 (by norm_num)
  have hi11 : (2128543349/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (135493819/625000000) := imul_nn (2128543349/10000000000) (135493819/625000000) hp11 hs11 (by norm_num)
  have hS11 : (303168747/2000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (119894417/625000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (557804877/2000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (323029691/1000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (977973/4194304) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (3950053/16777216) := rpow_mid 12 (by norm_num) rp181 rp182 h1 h2
  have hx12r : (142159024527668087167/4096000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (35556529251829269937/1024000000000000000) := imul_nn (142159024527668087167/4096000000000000000) (35556529251829269937/1024000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (3450237/1048576) (3467907/1048576) hx12r (by norm_num)
  have hd12 := dtrig _ (1689/512) (8835/1048576) (by norm_num) hx12
  have hc12r : (-9889833189/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9863095227/10000000000) := cos_encl2 _ (1689/512) (isub (-9889833189/10000000000) (-9863095227/10000000000) (imul_py (-9876639501/10000000000) (-1975257783/2000000000) pt213.1 hd12.1 (by norm_num)) (imul_nx (-1649211/1250000000) (1649211/1250000000) pt213.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-1649101559/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-741305261/5000000000) := sin_encl2 _ (1689/512) (iadd (-1649101559/10000000000) (-741305261/5000000000) (imul_py (-1565883833/10000000000) (-195728531/1250000000) pt213.2 hd12.1 (by norm_num)) (imul_nx (-41608863/5000000000) (41608863/5000000000) pt213.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-9889833189/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-9863095227/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-1649101559/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-741305261/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-116423861/500000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-143734229/625000000) := imul_px (-116423861/500000000) (-143734229/625000000) hp12 hc12 (by norm_num)
  have hi12 : (-77653391/2000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-86423937/2500000000) := imul_px (-77653391/2000000000) (-86423937/2500000000) hp12 hs12 (by norm_num)
  have hS12 : (-162526697/2000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-5959953/156250000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (240075743/1000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (1442300581/5000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (933165/4194304) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (942563/4194304) := rpow_mid 13 (by norm_num) rp183 rp184 h1 h2
  have hx13r : (146738187790963408191/4096000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (3670186035592991087/102400000000000000) := imul_nn (146738187790963408191/4096000000000000000) (3670186035592991087/102400000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (4622985/1048576) (4641143/1048576) hx13r (by norm_num)
  have hd13 := dtrig _ (9047/2048) (9079/1048576) (by norm_num) hx13
  have hc13r : (-1494684637/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-282356803/1000000000) := cos_encl2 _ (9047/2048) (isub (-1494684637/5000000000) (-282356803/1000000000) (imul_py (-2906523127/10000000000) (-2906414177/10000000000) pt214.1 hd13.1 (by norm_num)) (imul_nx (-82846147/10000000000) (82846147/10000000000) pt214.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-2398363311/2500000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9542762851/10000000000) := sin_encl2 _ (9047/2048) (iadd (-2398363311/2500000000) (-9542762851/10000000000) (imul_py (-9568287377/10000000000) (-4783964359/5000000000) pt214.2 hd13.1 (by norm_num)) (imul_nx (-25165867/10000000000) (25165867/10000000000) pt214.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-1494684637/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-282356803/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-2398363311/2500000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-9542762851/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-671784609/10000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-39262397/625000000) := imul_px (-671784609/10000000000) (-39262397/625000000) hp13 hc13 (by norm_num)
  have hi13 : (-2155884283/10000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-2123110841/10000000000) := imul_px (-2155884283/10000000000) (-2123110841/10000000000) hp13 hs13 (by norm_num)
  have hS13 : (-742209047/5000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-63102209/625000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (244873147/10000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (761490321/10000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (1787023/8388608) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (1805543/8388608) := rpow_mid 14 (by norm_num) rp185 rp186 h1 h2
  have hx14r : (1887222884623820411/51200000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (4720283916184689871/128000000000000000) := imul_nn (1887222884623820411/51200000000000000) (4720283916184689871/128000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (2854167/524288) (2863337/524288) hx14r (by norm_num)
  have hd14 := dtrig _ (11167/2048) (4585/524288) (by norm_num) hx14
  have hc14r : (1669971143/2500000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (3404637137/5000000000) := cos_encl2 _ (11167/2048) (isub (1669971143/2500000000) (3404637137/5000000000) (imul_nn (3372225233/5000000000) (337235419/500000000) pt215.1 hd14.1 (by norm_num)) (imul_nx (-32282947/5000000000) (32282947/5000000000) pt215.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-7441998671/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7323748789/10000000000) := sin_encl2 _ (11167/2048) (iadd (-7441998671/10000000000) (-7323748789/10000000000) (imul_py (-7383014891/10000000000) (-7382732569/10000000000) pt215.2 hd14.1 (by norm_num)) (imul_px (-2949189/500000000) (2949189/500000000) pt215.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (1669971143/2500000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (3404637137/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-7441998671/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-7323748789/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (177876761/1250000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (36640279/250000000) := imul_nn (177876761/1250000000) (36640279/250000000) hp14 hc14 (by norm_num)
  have hi14 : (-1601797177/10000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-390044079/2500000000) := imul_px (-1601797177/10000000000) (-390044079/2500000000) hp14 hs14 (by norm_num)
  have hS14 : (-30702003/5000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (56996977/1250000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-135692403/1000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (-159737199/2000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (3432445/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (433619/2097152) := rpow_mid 15 (by norm_num) rp187 rp188 h1 h2
  have hx15r : (154924843954802612639/4096000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (151365196592126231/4000000000000000) := imul_nn (154924843954802612639/4096000000000000000) (151365196592126231/4000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 6 (130371/1048576) (149181/1048576) hx15r (by norm_num)
  have hd15 := dtrig _ (273/2048) (9405/1048576) (by norm_num) hx15
  have hc15r : (1979793307/2000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (992320677/1000000000) := cos_encl2 _ (273/2048) (isub (1979793307/2000000000) (992320677/1000000000) (imul_nn (1982177463/2000000000) (991128599/1000000000) pt216.1 hd15.1 (by norm_num)) (imul_px (-596039/500000000) (596039/500000000) pt216.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (248022553/2000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1417960961/10000000000) := sin_encl2 _ (273/2048) (iadd (248022553/2000000000) (1417960961/10000000000) (imul_nn (332252533/2500000000) (664531797/5000000000) pt216.2 hd15.1 (by norm_num)) (imul_px (-88897367/10000000000) (88897367/10000000000) pt216.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (1979793307/2000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (992320677/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (248022553/2000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (1417960961/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (1012613123/5000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (410355663/2000000000) := imul_nn (1012613123/5000000000) (410355663/2000000000) hp15 hc15 (by norm_num)
  have hi15 : (50742851/2000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (293185623/10000000000) := imul_nn (50742851/2000000000) (293185623/10000000000) hp15 hs15 (by norm_num)
  have hS15 : (12273889/62500000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (2507754131/10000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-44128391/400000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-126375093/2500000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (3305069/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (417633/2097152) := rpow_mid 16 (by norm_num) rp189 rp190 h1 h2
  have hx16r : (79308514105280955989/2048000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (9918243006635458221/256000000000000000) := imul_nn (79308514105280955989/2048000000000000000) (9918243006635458221/256000000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (268777/262144) (273687/262144) hx16r (by norm_num)
  have hd16 := dtrig _ (2119/2048) (2455/262144) (by norm_num) hx16
  have hc16r : (5027379119/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (5188624991/10000000000) := cos_encl2 _ (2119/2048) (isub (5027379119/10000000000) (5188624991/10000000000) (imul_nn (5107890053/10000000000) (5108114057/10000000000) pt217.1 hd16.1 (by norm_num)) (imul_px (-40255467/5000000000) (40255467/5000000000) pt217.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (8548713083/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (2161191473/2500000000) := sin_encl2 _ (2119/2048) (iadd (8548713083/10000000000) (2161191473/2500000000) (imul_nn (8596550989/10000000000) (4298463993/5000000000) pt217.2 hd16.1 (by norm_num)) (imul_px (-23918953/5000000000) (23918953/5000000000) pt217.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (5027379119/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (5188624991/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (8548713083/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (2161191473/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (198076187/2000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (1033277999/10000000000) := imul_nn (198076187/2000000000) (1033277999/10000000000) hp16 hc16 (by norm_num)
  have hi16 : (336814959/2000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (860772017/5000000000) := imul_nn (336814959/2000000000) (860772017/5000000000) hp16 hs16 (by norm_num)
  have hS16 : (118168127/400000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (354103213/1000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (29043251/500000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (608021831/5000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (1594863/8388608) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (3225229/16777216) := rpow_mid 17 (by norm_num) rp191 rp192 h1 h2
  have hx17r : (40521325550014571171/1024000000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (40540449740113201299/1024000000000000000) := imul_nn (40521325550014571171/1024000000000000000) (40540449740113201299/1024000000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (1963449/1048576) (1983047/1048576) hx17r (by norm_num)
  have hd17 := dtrig _ (1927/1024) (9799/1048576) (by norm_num) hx17
  have hc17r : (-787362921/2500000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-297138523/1000000000) := cos_encl2 _ (1927/1024) (isub (-787362921/2500000000) (-297138523/1000000000) (imul_py (-765121319/2500000000) (-1530175819/5000000000) pt218.1 hd17.1 (by norm_num)) (imul_px (-11120801/1250000000) (11120801/1250000000) pt218.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (9491143029/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (4774379767/5000000000) := sin_encl2 _ (1927/1024) (iadd (9491143029/10000000000) (4774379767/5000000000) (imul_nn (1189967929/1250000000) (9520159131/10000000000) pt218.2 hd17.1 (by norm_num)) (imul_nx (-28600403/10000000000) (28600403/10000000000) pt218.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (-787362921/2500000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-297138523/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (9491143029/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (4774379767/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (-302723137/5000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-70615893/1250000000) := imul_px (-302723137/5000000000) (-70615893/1250000000) hp17 hc17 (by norm_num)
  have hi17 : (1804479699/10000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (1835640441/10000000000) := imul_nn (1804479699/10000000000) (1835640441/10000000000) hp17 hs17 (by norm_num)
  have hS17 : (2348756901/10000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (1488052493/5000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (2385344719/10000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (3051684103/10000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (3084667/16777216) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (3119697/16777216) := rpow_mid 18 (by norm_num) rp193 rp194 h1 h2
  have hx18r : (20669409737178483727/512000000000000000) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (2067916474187451577/51200000000000000) := imul_nn (20669409737178483727/512000000000000000) (2067916474187451577/51200000000000000) hT hL18 (by norm_num)
  have hx18 := ared 6 (1400091/524288) (1410277/524288) hx18r (by norm_num)
  have hd18 := dtrig _ (5489/2048) (5093/524288) (by norm_num) hx18
  have hc18r : (-4498737387/5000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8910554357/10000000000) := cos_encl2 _ (5489/2048) (isub (-4498737387/5000000000) (-8910554357/10000000000) (imul_py (-4477112903/5000000000) (-358152133/400000000) pt219.1 hd18.1 (by norm_num)) (imul_px (-5406121/1250000000) (5406121/1250000000) pt219.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18r : (4364979983/10000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (4539155013/10000000000) := sin_encl2 _ (5489/2048) (iadd (4364979983/10000000000) (4539155013/10000000000) (imul_nn (2225981233/5000000000) (445217253/1000000000) pt219.2 hd18.1 (by norm_num)) (imul_nx (-86982483/10000000000) (86982483/10000000000) pt219.1 hd18.2 (by norm_num)) (by norm_num))
  have hc18 : (-4498737387/5000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-8910554357/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc18r; exact hc18r
  have hs18 : (4364979983/10000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (4539155013/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs18r; exact hs18r
  have hr18 : (-836533161/5000000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-204787351/1250000000) := imul_px (-836533161/5000000000) (-204787351/1250000000) hp18 hc18 (by norm_num)
  have hi18 : (401273659/5000000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (168809751/2000000000) := imul_nn (401273659/5000000000) (168809751/2000000000) hp18 hs18 (by norm_num)
  have hS18 : (675690579/10000000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (668903089/5000000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (3187892037/10000000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (1947866429/5000000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (747119/4194304) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (3023053/16777216) := rpow_mid 19 (by norm_num) rp195 rp196 h1 h2
  have hx19r : (168448409559079032291/4096000000000000000) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (5266497169113176353/128000000000000000) := imul_nn (168448409559079032291/4096000000000000000) (5266497169113176353/128000000000000000) hT hL19 (by norm_num)
  have hx19 := ared 6 (1796047/524288) (1806385/524288) hx19r (by norm_num)
  have hd19 := dtrig _ (1759/512) (5169/524288) (by norm_num) hx19
  have hc19r : (-959962231/1000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-95420259/100000000) := cos_encl2 _ (1759/512) (isub (-959962231/1000000000) (-95420259/100000000) (imul_py (-4785528343/5000000000) (-2392647881/2500000000) pt220.1 hd19.1 (by norm_num)) (imul_nx (-3570703/1250000000) (3570703/1250000000) pt220.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19r : (-598350549/2000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1401444101/5000000000) := sin_encl2 _ (1759/512) (iadd (-598350549/2000000000) (-1401444101/5000000000) (imul_py (-1448695441/5000000000) (-579450013/2000000000) pt220.2 hd19.1 (by norm_num)) (imul_nx (-94361863/10000000000) (94361863/10000000000) pt220.1 hd19.2 (by norm_num)) (by norm_num))
  have hc19 : (-959962231/1000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-95420259/100000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc19r; exact hc19r
  have hs19 : (-598350549/2000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-1401444101/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs19r; exact hs19r
  have hr19 : (-1729736747/10000000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-13278851/78125000) := imul_px (-1729736747/10000000000) (-13278851/78125000) hp19 hc19 (by norm_num)
  have hi19 : (-107815589/2000000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-7801097/156250000) := imul_px (-107815589/2000000000) (-7801097/156250000) hp19 hs19 (by norm_num)
  have hS19 : (-131755771/1250000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (-1447547/40000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (662203523/2500000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (67929253/200000000) := SI_step 18 hI18 hi19 (by norm_num)
  have hL20 := logb20
  have hp20 : (2899995/16777216) ≤ (((20:ℕ)):ℝ)^(-σ) ∧ (((20:ℕ)):ℝ)^(-σ) ≤ (2934135/16777216) := rpow_mid 20 (by norm_num) rp197 rp198 h1 h2
  have hx20r : (171382847637696380241/4096000000000000000) ≤ t * Real.log (((20:ℕ)):ℝ) ∧ t * Real.log (((20:ℕ)):ℝ) ≤ (42865933102296878083/1024000000000000000) := imul_nn (171382847637696380241/4096000000000000000) (42865933102296878083/1024000000000000000) hT hL20 (by norm_num)
  have hx20 := ared 6 (1085905/262144) (1091119/262144) hx20r (by norm_num)
  have hd20 := dtrig _ (1063/256) (2607/262144) (by norm_num) hx20
  have hc20r : (-5396501609/10000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-5227726077/10000000000) := cos_encl2 _ (1063/256) (isub (-5396501609/10000000000) (-5227726077/10000000000) (imul_py (-5312245191/10000000000) (-1062396499/2000000000) pt221.1 hd20.1 (by norm_num)) (imul_nx (-42128209/5000000000) (42128209/5000000000) pt221.2 hd20.2 (by norm_num)) (by norm_num))
  have hs20r : (-341005627/400000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-168381241/200000000) := sin_encl2 _ (1063/256) (iadd (-341005627/400000000) (-168381241/200000000) (imul_py (-2118077711/2500000000) (-8471891881/10000000000) pt221.2 hd20.1 (by norm_num)) (imul_nx (-52829831/10000000000) (52829831/10000000000) pt221.1 hd20.2 (by norm_num)) (by norm_num))
  have hc20 : (-5396501609/10000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ≤ (-5227726077/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc20r; exact hc20r
  have hs20 : (-341005627/400000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ≤ (-168381241/200000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs20r; exact hs20r
  have hr20 : (-37751351/400000000) ≤ rr 20 σ t ∧ rr 20 σ t ≤ (-903629033/10000000000) := imul_px (-37751351/400000000) (-903629033/10000000000) hp20 hc20 (by norm_num)
  have hi20 : (-1490945437/10000000000) ≤ ii 20 σ t ∧ ii 20 σ t ≤ (-1455261579/10000000000) := imul_px (-1490945437/10000000000) (-1455261579/10000000000) hp20 hs20 (by norm_num)
  have hS20 : (-1997829943/10000000000) ≤ SR 20 σ t ∧ SR 20 σ t ≤ (-1265515783/10000000000) := SR_step 19 hS19 hr20 (by norm_num)
  have hI20 : (231573731/2000000000) ≤ SI 20 σ t ∧ SI 20 σ t ≤ (1941201071/10000000000) := SI_step 19 hI19 hi20 (by norm_num)
  have hL21 := logb21
  have hp21 : (352283/2097152) ≤ (((21:ℕ)):ℝ)^(-σ) ∧ (((21:ℕ)):ℝ)^(-σ) ≤ (1425993/8388608) := rpow_mid 21 (by norm_num) rp199 rp200 h1 h2
  have hx21r : (174174084139665415529/4096000000000000000) ≤ t * Real.log (((21:ℕ)):ℝ) ∧ t * Real.log (((21:ℕ)):ℝ) ≤ (272275447258733093/6400000000000000) := imul_nn (174174084139665415529/4096000000000000000) (272275447258733093/6400000000000000) hT hL21 (by norm_num)
  have hx21 := ared 6 (5058177/1048576) (5079423/1048576) hx21r (by norm_num)
  have hd21 := dtrig _ (2475/512) (10623/1048576) (by norm_num) hx21
  have hc21r : (556168357/5000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1313520557/10000000000) := cos_encl2 _ (2475/512) (isub (556168357/5000000000) (1313520557/10000000000) (imul_nn (151612189/1250000000) (1212959759/10000000000) pt222.1 hd21.1 (by norm_num)) (imul_nx (-50280399/5000000000) (50280399/5000000000) pt222.2 hd21.2 (by norm_num)) (by norm_num))
  have hs21r : (-2484613049/2500000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1239170763/1250000000) := sin_encl2 _ (2475/512) (iadd (-2484613049/2500000000) (-1239170763/1250000000) (imul_py (-9926163843/10000000000) (-9925654457/10000000000) pt222.2 hd21.1 (by norm_num)) (imul_px (-12288353/10000000000) (12288353/10000000000) pt222.1 hd21.2 (by norm_num)) (by norm_num))
  have hc21 : (556168357/5000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ≤ (1313520557/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc21r; exact hc21r
  have hs21 : (-2484613049/2500000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ≤ (-1239170763/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs21r; exact hs21r
  have hr21 : (5839129/312500000) ≤ rr 21 σ t ∧ rr 21 σ t ≤ (111643739/5000000000) := imul_nn (5839129/312500000) (111643739/5000000000) hp21 hc21 (by norm_num)
  have hi21 : (-844726757/5000000000) ≤ ii 21 σ t ∧ ii 21 σ t ≤ (-1665263343/10000000000) := imul_px (-844726757/5000000000) (-1665263343/10000000000) hp21 hs21 (by norm_num)
  have hS21 : (-362195563/2000000000) ≤ SR 21 σ t ∧ SR 21 σ t ≤ (-208445661/2000000000) := SR_step 20 hS20 hr21 (by norm_num)
  have hI21 : (-531584859/10000000000) ≤ SI 21 σ t ∧ SI 21 σ t ≤ (4311527/156250000) := SI_step 20 hI20 hi21 (by norm_num)
  have hL22 := logb22
  have hp22 : (1371241/8388608) ≤ (((22:ℕ)):ℝ)^(-σ) ∧ (((22:ℕ)):ℝ)^(-σ) ≤ (2775801/16777216) := rpow_mid 22 (by norm_num) rp201 rp202 h1 h2
  have hx22r : (176835447714121951957/4096000000000000000) ≤ t * Real.log (((22:ℕ)):ℝ) ∧ t * Real.log (((22:ℕ)):ℝ) ≤ (44229726465116978817/1024000000000000000) := imul_nn (176835447714121951957/4096000000000000000) (44229726465116978817/1024000000000000000) hT hL22 (by norm_num)
  have hx22 := ared 6 (2869743/524288) (2880529/524288) hx22r (by norm_num)
  have hd22 := dtrig _ (11231/2048) (5393/524288) (by norm_num) hx22
  have hc22r : (1724497201/2500000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (7045836337/10000000000) := cos_encl2 _ (11231/2048) (isub (1724497201/2500000000) (7045836337/10000000000) (imul_nn (6971728143/10000000000) (3486048499/5000000000) pt223.1 hd22.1 (by norm_num)) (imul_nx (-73739339/10000000000) (73739339/10000000000) pt223.2 hd22.2 (by norm_num)) (by norm_num))
  have hs22r : (-7240389663/10000000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-709657581/1000000000) := sin_encl2 _ (11231/2048) (iadd (-7240389663/10000000000) (-709657581/1000000000) (imul_py (-1792168091/2500000000) (-7168293109/10000000000) pt223.2 hd22.1 (by norm_num)) (imul_px (-71717299/10000000000) (71717299/10000000000) pt223.1 hd22.2 (by norm_num)) (by norm_num))
  have hc22 : (1724497201/2500000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ≤ (7045836337/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc22r; exact hc22r
  have hs22 : (-7240389663/10000000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ≤ (-709657581/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs22r; exact hs22r
  have hr22 : (1127577431/10000000000) ≤ rr 22 σ t ∧ rr 22 σ t ≤ (1165738079/10000000000) := imul_nn (1127577431/10000000000) (1165738079/10000000000) hp22 hc22 (by norm_num)
  have hi22 : (-23958541/200000000) ≤ ii 22 σ t ∧ ii 22 σ t ≤ (-116003939/1000000000) := imul_px (-23958541/200000000) (-116003939/1000000000) hp22 hs22 (by norm_num)
  have hS22 : (-10678131/156250000) ≤ SR 22 σ t ∧ SR 22 σ t ≤ (61754887/5000000000) := SR_step 21 hS21 hr22 (by norm_num)
  have hI22 : (-1729511909/10000000000) ≤ SI 22 σ t ∧ SI 22 σ t ≤ (-442050831/5000000000) := SI_step 21 hI21 hi22 (by norm_num)
  have hL23 := logb23
  have hp23 : (2671973/16777216) ≤ (((23:ℕ)):ℝ)^(-σ) ∧ (((23:ℕ)):ℝ)^(-σ) ≤ (1352453/8388608) := rpow_mid 23 (by norm_num) rp234 rp235 h1 h2
  have hx23r : (89689244299518368527/2048000000000000000) ≤ t * Real.log (((23:ℕ)):ℝ) ∧ t * Real.log (((23:ℕ)):ℝ) ≤ (44865786735743042523/1024000000000000000) := imul_nn (89689244299518368527/2048000000000000000) (44865786735743042523/1024000000000000000) hT hL23 (by norm_num)
  have hx23 := ared 6 (798813/131072) (801571/131072) hx23r (by norm_num)
  have hd23 := dtrig _ (12503/2048) (1379/131072) (by norm_num) hx23
  have hc23r : (4911220259/5000000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (9860284683/10000000000) := cos_encl2 _ (12503/2048) (isub (4911220259/5000000000) (9860284683/10000000000) (imul_nn (9841090257/10000000000) (76887773/78125000) pt224.1 hd23.1 (by norm_num)) (imul_nx (-18649739/10000000000) (18649739/10000000000) pt224.2 hd23.2 (by norm_num)) (by norm_num))
  have hs23r : (-1876174479/10000000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-333797993/2000000000) := sin_encl2 _ (12503/2048) (iadd (-1876174479/10000000000) (-333797993/2000000000) (imul_py (-443157819/2500000000) (-110783323/625000000) pt224.2 hd23.1 (by norm_num)) (imul_px (-103543203/10000000000) (103543203/10000000000) pt224.1 hd23.2 (by norm_num)) (by norm_num))
  have hc23 : (4911220259/5000000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ≤ (9860284683/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc23r; exact hc23r
  have hs23 : (-1876174479/10000000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ≤ (-333797993/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs23r; exact hs23r
  have hr23 : (48885673/312500000) ≤ rr 23 σ t ∧ rr 23 σ t ≤ (1589724017/10000000000) := imul_nn (48885673/312500000) (1589724017/10000000000) hp23 hc23 (by norm_num)
  have hi23 : (-151243079/5000000000) ≤ ii 23 σ t ∧ ii 23 σ t ≤ (-132903341/5000000000) := imul_px (-151243079/5000000000) (-132903341/5000000000) hp23 hs23 (by norm_num)
  have hS23 : (27529411/312500000) ≤ SR 23 σ t ∧ SR 23 σ t ≤ (1713233791/10000000000) := SR_step 22 hS22 hr23 (by norm_num)
  have hI23 : (-2031998067/10000000000) ≤ SI 23 σ t ∧ SI 23 σ t ≤ (-143738543/1250000000) := SI_step 22 hI22 hi23 (by norm_num)
  have hL24 := logb24
  have hp24 : (2606165/16777216) ≤ (((24:ℕ)):ℝ)^(-σ) ∧ (((24:ℕ)):ℝ)^(-σ) ≤ (1319363/8388608) := rpow_mid 24 (by norm_num) rp236 rp237 h1 h2
  have hx24r : (181813281580321580209/4096000000000000000) ≤ t * Real.log (((24:ℕ)):ℝ) ∧ t * Real.log (((24:ℕ)):ℝ) ≤ (45474772258461594487/1024000000000000000) := imul_nn (181813281580321580209/4096000000000000000) (45474772258461594487/1024000000000000000) hT hL24 (by norm_num)
  have hx24 := ared 7 (106263/262144) (111849/262144) hx24r (by norm_num)
  have hd24 := dtrig _ (213/512) (2793/262144) (by norm_num) hx24
  have hc24r : (9103487743/10000000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (9190120259/10000000000) := cos_encl2 _ (213/512) (isub (9103487743/10000000000) (9190120259/10000000000) (imul_nn (9146544413/10000000000) (9147063589/10000000000) pt225.1 hd24.1 (by norm_num)) (imul_px (-4305667/1000000000) (4305667/1000000000) pt225.2 hd24.2 (by norm_num)) (by norm_num))
  have hs24r : (246469067/625000000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (41386483/100000000) := sin_encl2 _ (213/512) (iadd (246469067/625000000) (41386483/100000000) (imul_nn (4040961999/10000000000) (4041191373/10000000000) pt225.2 hd24.1 (by norm_num)) (imul_px (-97456927/10000000000) (97456927/10000000000) pt225.1 hd24.2 (by norm_num)) (by norm_num))
  have hc24 : (9103487743/10000000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ≤ (9190120259/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc24r; exact hc24r
  have hs24 : (246469067/625000000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ≤ (41386483/100000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs24r; exact hs24r
  have hr24 : (1414131589/10000000000) ≤ rr 24 σ t ∧ rr 24 σ t ≤ (144542511/1000000000) := imul_nn (1414131589/10000000000) (144542511/1000000000) hp24 hc24 (by norm_num)
  have hi24 : (30629113/500000000) ≤ ii 24 σ t ∧ ii 24 σ t ≤ (325463977/5000000000) := imul_nn (30629113/500000000) (325463977/5000000000) hp24 hs24 (by norm_num)
  have hS24 : (2295072741/10000000000) ≤ SR 24 σ t ∧ SR 24 σ t ≤ (3158658901/10000000000) := SR_step 23 hS23 hr24 (by norm_num)
  have hI24 : (-1419415807/10000000000) ≤ SI 24 σ t ∧ SI 24 σ t ≤ (-49898039/1000000000) := SI_step 23 hI23 hi24 (by norm_num)
  have e1 := imul_py (-1320220713/10000000000) (-237575889/2500000000) hM hS24 (by norm_num)
  have e2 := imul_px (-619824853/312500000) (-6969279573/10000000000) hT hI24 (by norm_num)
  have e3 := icmul (4242394767/1250000000) (433627533/125000000) (((24:ℕ)):ℝ) (by positivity) hr24 (by norm_num)
  have hPR : (12784542127/10000000000) ≤ PRe 24 σ t ∧ PRe 24 σ t ≤ (26770619511/10000000000) := iadd (12784542127/10000000000) (26770619511/10000000000) (iadd (-21154616009/10000000000) (-7919583129/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (32055375107/10000000000) (44137939663/10000000000) hT hS24 (by norm_num)
  have f2 := imul_nx (206609067/10000000000) (593271451/10000000000) hM hI24 (by norm_num)
  have f3 := icmul (91887339/62500000) (976391931/625000000) (((24:ℕ)):ℝ) (by positivity) hi24 (by norm_num)
  have hPI : (395995819/250000000) ≤ PIm 24 σ t ∧ PIm 24 σ t ≤ (7307339089/2500000000) := isub (395995819/250000000) (7307339089/2500000000) (isub (3932762957/1250000000) (10982832649/2500000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (149/256) ≤ σ ∧ σ ≤ (75/128) := ⟨h1, h2⟩
  have h2s : (21/128) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (11/64) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-604142527/10000000000) (-585538861/10000000000) hM hr24 (by norm_num)
  have u2 := imul_nn (171119231/200000000) (9095828217/10000000000) hT hi24 (by norm_num)
  have hY := iadd (7951819023/10000000000) (2127572339/2500000000) u1 u2 (by norm_num)
  have v1 := imul_nn (3950246781/2000000000) (10098919873/5000000000) hT hr24 (by norm_num)
  have v2 := imul_py (-34008443/1250000000) (-126823671/5000000000) hM hi24 (by norm_num)
  have hYI := isub (20004881247/10000000000) (2046990729/1000000000) v1 v2 (by norm_num)
  have hm := imul_py (-489807129/2000000000) (-301246643/1250000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-1955073175431/10000000000) (-390638464093/2000000000) hm hsq (by norm_num)
  have hwi := imul_nn (11457338333/5000000000) (24017181397/10000000000) hT h2s (by norm_num)
  have g1 := imul_py (-141295592983/5000000000) (-34525886997/1250000000) hw hr24 (by norm_num)
  have g2 := imul_nn (1403712441/10000000000) (62533819/400000000) hwi hi24 (by norm_num)
  have hZ := iadd (-11247498941/400000000) (-274643750501/10000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (810109203/2500000000) (3471503707/10000000000) hwi hr24 (by norm_num)
  have g4 := imul_py (-127261178201/10000000000) (-29912274147/2500000000) hw hi24 (by norm_num)
  have hZI := isub (614447667/50000000) (32683170477/2500000000) g3 g4 (by norm_num)
  have hPR2 : (3776526027/5000000000) ≤ PRe2 24 σ t ∧ PRe2 24 σ t ≤ (21841085867/10000000000) := PRe2_encl 24 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (6031578883/10000000000) ≤ PIm2 24 σ t ∧ PIm2 24 σ t ≤ (19680848657/10000000000) := PIm2_encl 24 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (3776526027/5000000000)^2 ≤ PRe2 24 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (6031578883/10000000000)^2 ≤ PIm2 24 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 24 σ t (149/256) (75/128) (14309/1024) (1319363/8388608) (3776526027/5000000000) (6031578883/10000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp24.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile6 (σ t : ℝ) (h1 : (75/128) ≤ σ) (h2 : σ ≤ (151/256)) (h3 : (28591/2048) ≤ t) (h4 : t ≤ (57209/4096)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (28591/2048) ≤ t ∧ t ≤ (57209/4096) := ⟨h3, h4⟩
  have hM : (-53/128) ≤ σ - 1 ∧ σ - 1 ≤ (-105/256) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11147029/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11177257/16777216) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2r : (9908885519681384637/1024000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (19827128526352376153/2048000000000000000) := imul_nn (9908885519681384637/1024000000000000000) (19827128526352376153/2048000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (1778901/524288) (1781547/524288) hx2r (by norm_num)
  have hd2 := dtrig _ (3477/1024) (1323/524288) (by norm_num) hx2
  have hc2r : (-9685702449/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4836497091/5000000000) := cos_encl2 _ (3477/1024) (isub (-9685702449/10000000000) (-4836497091/5000000000) (imul_py (-387174549/400000000) (-4839666453/5000000000) pt95.1 hd2.1 (by norm_num)) (imul_nx (-1584681/2500000000) (1584681/2500000000) pt95.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-1268190059/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-796007/3200000) := sin_encl2 _ (3477/1024) (iadd (-1268190059/5000000000) (-796007/3200000) (imul_py (-627988749/2500000000) (-2511946997/10000000000) pt95.2 hd2.1 (by norm_num)) (imul_nx (-12212561/5000000000) (12212561/5000000000) pt95.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-9685702449/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-4836497091/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-1268190059/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-796007/3200000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-3226387069/5000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-1606719891/2500000000) := imul_px (-3226387069/5000000000) (-1606719891/2500000000) hp2 hc2 (by norm_num)
  have hi2 : (-422444529/2500000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-1652746109/10000000000) := imul_px (-422444529/2500000000) (-1652746109/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (1773612931/5000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (893280109/2500000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-422444529/2500000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-1652746109/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (8775923/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4406835/8388608) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3r : (15705211972641643099/1024000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (62850510422464763791/4096000000000000000) := imul_nn (15705211972641643099/1024000000000000000) (62850510422464763791/4096000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (726335/262144) (728257/262144) hx3r (by norm_num)
  have hd3 := dtrig _ (2841/1024) (961/262144) (by norm_num) hx3
  have hc3r : (-9346599049/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9320216203/10000000000) := cos_encl2 _ (2841/1024) (isub (-9346599049/10000000000) (-9320216203/10000000000) (imul_py (-1866687797/2000000000) (-9333376267/10000000000) pt98.1 hd3.1 (by norm_num)) (imul_px (-102813/78125000) (102813/78125000) pt98.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (3555595393/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (1812025437/5000000000) := sin_encl2 _ (2841/1024) (iadd (3555595393/10000000000) (1812025437/5000000000) (imul_nn (28045399/78125000) (717967039/2000000000) pt98.2 hd3.1 (by norm_num)) (imul_nx (-34215679/10000000000) (34215679/10000000000) pt98.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-9346599049/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-9320216203/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (3555595393/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (1812025437/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-491010187/1000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-304704531/625000000) := imul_px (-491010187/1000000000) (-304704531/625000000) hp3 hc3 (by norm_num)
  have hi3 : (464970341/2500000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (1903843193/10000000000) := imul_nn (464970341/2500000000) (1903843193/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (-170359501/1250000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-65107603/500000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (10631453/625000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (62774271/2500000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (7406251/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (7446471/16777216) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4r : (19817771039376064089/1024000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (3965425705267935151/204800000000000000) := imul_nn (19817771039376064089/1024000000000000000) (3965425705267935151/204800000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (8253/16384) (8403/16384) hx4r (by norm_num)
  have hd4 := dtrig _ (1041/2048) (75/16384) (by norm_num) hx4
  have hc4r : (217833927/250000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (8758006737/10000000000) := cos_encl2 _ (1041/2048) (isub (217833927/250000000) (8758006737/10000000000) (imul_nn (545977259/625000000) (8735727673/10000000000) pt101.1 hd4.1 (by norm_num)) (imul_px (-2784883/1250000000) (2784883/1250000000) pt101.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (603361951/1250000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (2453462289/5000000000) := sin_encl2 _ (1041/2048) (iadd (603361951/1250000000) (2453462289/5000000000) (imul_nn (1216721149/2500000000) (486693559/1000000000) pt101.2 hd4.1 (by norm_num)) (imul_px (-9997247/2500000000) (9997247/2500000000) pt101.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (217833927/250000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (8758006737/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (603361951/1250000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (2453462289/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (1923242497/5000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (3887191009/10000000000) := imul_nn (1923242497/5000000000) (3887191009/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (266352299/1250000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (2177910303/10000000000) := imul_nn (266352299/1250000000) (2177910303/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (1241804493/5000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (2585038949/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (57523041/250000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (2429007387/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (6492869/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3266911/8388608) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5r : (46015439354376677697/2048000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (9207433353249334291/409600000000000000) := imul_nn (46015439354376677697/2048000000000000000) (9207433353249334291/409600000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (1897143/524288) (1902921/524288) hx5r (by norm_num)
  have hd5 := dtrig _ (3711/1024) (2889/524288) (by norm_num) hx5
  have hc5r : (-888426247/1000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8832999397/10000000000) := cos_encl2 _ (3711/1024) (isub (-888426247/1000000000) (-8832999397/10000000000) (imul_py (-442934909/500000000) (-8858563687/10000000000) pt104.1 hd5.1 (by norm_num)) (imul_nx (-2556429/1000000000) (2556429/1000000000) pt104.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-37505227/80000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2295227117/5000000000) := sin_encl2 _ (3711/1024) (iadd (-37505227/80000000) (-2295227117/5000000000) (imul_py (-2319669511/5000000000) (-4639268587/10000000000) pt104.2 hd5.1 (by norm_num)) (imul_nx (-48814353/10000000000) (48814353/10000000000) pt104.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-888426247/1000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-8832999397/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-37505227/80000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-2295227117/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-86498543/250000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-3418416259/10000000000) := imul_px (-86498543/250000000) (-3418416259/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (-1825783233/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-177652943/1000000000) := imul_px (-1825783233/10000000000) (-177652943/1000000000) hp5 hs5 (by norm_num)
  have hS5 : (-488166367/5000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-83337731/1000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (475138407/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (652477957/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (5830853/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (5871811/16777216) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6r : (51228194984672616511/2048000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (20500953495023742901/819200000000000000) := imul_nn (51228194984672616511/2048000000000000000) (20500953495023742901/819200000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (6463231/1048576) (6476033/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (3159/512) (6401/1048576) (by norm_num) hx6
  have hc6r : (992884103/1000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (2485706219/2500000000) := cos_encl2 _ (3159/512) (isub (992884103/1000000000) (2485706219/2500000000) (imul_nn (2483935097/2500000000) (4967962759/5000000000) pt107.1 hd6.1 (by norm_num)) (imul_nx (-3449679/5000000000) (3449679/5000000000) pt107.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-595433871/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-133692447/1250000000) := sin_encl2 _ (3159/512) (iadd (-595433871/5000000000) (-133692447/1250000000) (imul_py (-1130214189/10000000000) (-1130193129/10000000000) pt107.2 hd6.1 (by norm_num)) (imul_px (-60653553/10000000000) (60653553/10000000000) pt107.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (992884103/1000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (2485706219/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-595433871/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-133692447/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (215670513/625000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (3479861527/10000000000) := imul_nn (215670513/625000000) (3479861527/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (-208394239/5000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-371714117/10000000000) := imul_px (-208394239/5000000000) (-371714117/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (1237197737/5000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (2646484217/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (58349929/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (877387/31250000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (665509/2097152) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (1341175/4194304) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7r : (55635517071613749989/2048000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (27830893429339093659/1024000000000000000) := imul_nn (55635517071613749989/2048000000000000000) (27830893429339093659/1024000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (133237/65536) (134091/65536) hx7r (by norm_num)
  have hd7 := dtrig _ (4177/2048) (427/65536) (by norm_num) hx7
  have hc7r : (-2287940661/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4459531693/10000000000) := cos_encl2 _ (4177/2048) (isub (-2287940661/5000000000) (-4459531693/10000000000) (imul_py (-903550891/2000000000) (-14117683/31250000) pt110.1 hd7.1 (by norm_num)) (imul_px (-58126867/10000000000) (58126867/10000000000) pt110.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (8891692063/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (8950752313/10000000000) := sin_encl2 _ (4177/2048) (iadd (8891692063/10000000000) (8950752313/10000000000) (imul_nn (4460563753/5000000000) (892131687/1000000000) pt110.2 hd7.1 (by norm_num)) (imul_nx (-29435443/10000000000) (29435443/10000000000) pt110.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-2287940661/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-4459531693/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (8891692063/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (8950752313/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-1463188561/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-707592601/5000000000) := imul_px (-1463188561/10000000000) (-707592601/5000000000) hp7 hc7 (by norm_num)
  have hi7 : (705421101/2500000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (2862101849/10000000000) := imul_nn (705421101/2500000000) (2862101849/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (1011206913/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (246259803/2000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (2880034333/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (3142865689/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (2460411/8388608) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (4960961/16777216) := rpow_mid 8 (by norm_num) rp19 rp20 h1 h2
  have hx8r : (59453313118141458491/2048000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (118962771158012710943/4096000000000000000) := imul_nn (59453313118141458491/2048000000000000000) (118962771158012710943/4096000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (2042997/524288) (2050443/524288) hx8r (by norm_num)
  have hd8 := dtrig _ (7995/2048) (3723/524288) (by norm_num) hx8
  have hc8r : (-1820527723/2500000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-448991201/625000000) := cos_encl2 _ (7995/2048) (isub (-1820527723/2500000000) (-448991201/625000000) (imul_py (-7233076237/10000000000) (-7232893871/10000000000) pt113.1 hd8.1 (by norm_num)) (imul_nx (-9806931/2000000000) (9806931/2000000000) pt113.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-6956621957/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1370744571/2000000000) := sin_encl2 _ (7995/2048) (iadd (-6956621957/10000000000) (-1370744571/2000000000) (imul_py (-107894679/156250000) (-1726271339/2500000000) pt113.2 hd8.1 (by norm_num)) (imul_nx (-51362501/10000000000) (51362501/10000000000) pt113.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-1820527723/2500000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-448991201/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-6956621957/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-1370744571/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-107664669/500000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-1053526773/5000000000) := imul_px (-107664669/500000000) (-1053526773/5000000000) hp8 hc8 (by norm_num)
  have hi8 : (-822819/4000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-2010223281/10000000000) := imul_px (-822819/4000000) (-2010223281/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (-1142086467/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-875754531/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (822986833/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (141580301/1250000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (143455/524288) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (4630135/16777216) := rpow_mid 9 (by norm_num) rp22 rp23 h1 h2
  have hx9r : (15705211972648276211/512000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (125701020844878783199/4096000000000000000) := imul_nn (15705211972648276211/512000000000000000) (125701020844878783199/4096000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (5810681/1048576) (5826055/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (2841/512) (7687/1048576) (by norm_num) hx9
  have hc9r : (7373292131/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (1867935431/2500000000) := cos_encl2 _ (2841/512) (isub (7373292131/10000000000) (1867935431/2500000000) (imul_nn (18556043/25000000) (1484523331/2000000000) pt116.1 hd9.1 (by norm_num)) (imul_nx (-49125069/10000000000) (49125069/10000000000) pt116.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-6755515971/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-830813383/1250000000) := sin_encl2 _ (2841/512) (iadd (-6755515971/10000000000) (-830813383/1250000000) (imul_py (-6701101551/10000000000) (-1675230371/2500000000) pt116.2 hd9.1 (by norm_num)) (imul_px (-2720721/500000000) (2720721/500000000) pt116.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (7373292131/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (1867935431/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-6755515971/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-830813383/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (2017470593/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (206203299/1000000000) := imul_nn (2017470593/10000000000) (206203299/1000000000) hp9 hc9 (by norm_num)
  have hi9 : (-46609269/250000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-1818608609/10000000000) := imul_px (-46609269/250000000) (-1818608609/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (437692063/5000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (1186278459/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-1041383927/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-685966201/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2156979/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (1088235/4194304) := rpow_mid 10 (by norm_num) rp25 rp26 h1 h2
  have hx10r : (6583321039376600801/204800000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (65864295292573704021/2048000000000000000) := imul_nn (6583321039376600801/204800000000000000) (65864295292573704021/2048000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (764613/1048576) (780603/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (1509/2048) (7995/1048576) (by norm_num) hx10
  have hc10r : (7354667019/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1491469427/2000000000) := cos_encl2 _ (1509/2048) (isub (7354667019/10000000000) (1491469427/2000000000) (imul_nn (3702949719/5000000000) (1851528679/2500000000) pt119.1 hd10.1 (by norm_num)) (imul_px (-51232419/10000000000) (51232419/10000000000) pt119.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (3331335487/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1693951001/2500000000) := sin_encl2 _ (1509/2048) (iadd (3331335487/5000000000) (1693951001/2500000000) (imul_nn (6719139831/10000000000) (6719335147/10000000000) pt119.2 hd10.1 (by norm_num)) (imul_px (-56468857/10000000000) (56468857/10000000000) pt119.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (7354667019/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (1491469427/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (3331335487/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (1693951001/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (378223951/2000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (1934849301/10000000000) := imul_nn (378223951/2000000000) (1934849301/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (856592737/5000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (879009613/5000000000) := imul_nn (856592737/5000000000) (879009613/5000000000) hp10 hs10 (by norm_num)
  have hS10 : (2766503881/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (39014097/125000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (671801547/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (42882121/400000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (2039063/8388608) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (2058255/8388608) := rpow_mid 11 (by norm_num) rp28 rp29 h1 h2
  have hx11r : (34279111872275717747/1024000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (137181190661573036967/4096000000000000000) := imul_nn (34279111872275717747/1024000000000000000) (137181190661573036967/4096000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (539955/262144) (544205/262144) hx11r (by norm_num)
  have hd11 := dtrig _ (4235/2048) (2125/262144) (by norm_num) hx11
  have hc11r : (-604976979/1250000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-939430929/2000000000) := cos_encl2 _ (4235/2048) (isub (-604976979/1250000000) (-939430929/2000000000) (imul_py (-596070447/1250000000) (-4768406901/10000000000) pt122.1 hd11.1 (by norm_num)) (imul_px (-2226633/312500000) (2226633/312500000) pt122.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (8750868489/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1103558431/1250000000) := sin_encl2 _ (4235/2048) (iadd (8750868489/10000000000) (1103558431/1250000000) (imul_nn (8789523571/10000000000) (4394906183/5000000000) pt122.2 hd11.1 (by norm_num)) (imul_nx (-19327541/5000000000) (19327541/5000000000) pt122.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-604976979/1250000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-939430929/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (8750868489/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (1103558431/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-237502459/2000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-1141762047/10000000000) := imul_px (-237502459/2000000000) (-1141762047/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (2127119559/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (433236057/2000000000) := imul_nn (2127119559/10000000000) (433236057/2000000000) hp11 hs11 (by norm_num)
  have hS11 : (789495793/5000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (1979365713/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (1399460553/5000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (323823331/1000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (484263/2097152) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (3911897/16777216) := rpow_mid 12 (by norm_num) rp31 rp32 h1 h2
  have hx12r : (71045966024061918233/2048000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (142159024527772779637/4096000000000000000) := imul_nn (71045966024061918233/2048000000000000000) (142159024527772779637/4096000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (429193/131072) (431351/131072) hx12r (by norm_num)
  have hd12 := dtrig _ (6723/2048) (1079/131072) (by norm_num) hx12
  have hc12r : (-991216661/1000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1236084187/1250000000) := cos_encl2 _ (6723/2048) (isub (-991216661/1000000000) (-1236084187/1250000000) (imul_py (-9900587789/10000000000) (-9900252317/10000000000) pt125.1 hd12.1 (by norm_num)) (imul_nx (-11578821/10000000000) (11578821/10000000000) pt125.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-1488045167/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-331247979/2500000000) := sin_encl2 _ (6723/2048) (iadd (-1488045167/10000000000) (-331247979/2500000000) (imul_py (-351635593/2500000000) (-1406494711/10000000000) pt125.2 hd12.1 (by norm_num)) (imul_nx (-16300559/2000000000) (16300559/2000000000) pt125.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-991216661/1000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-1236084187/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-1488045167/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-331247979/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-2311192443/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-2283439013/10000000000) := imul_px (-2311192443/10000000000) (-2283439013/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (-86740843/2500000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-9561249/312500000) := imul_px (-86740843/2500000000) (-9561249/312500000) hp12 hs12 (by norm_num)
  have hS12 : (-732200857/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-3040733/100000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (1225978867/5000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (1466136671/5000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (461931/2097152) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (3732665/16777216) := rpow_mid 13 (by norm_num) rp34 rp35 h1 h2
  have hx13r : (73334467079155986009/2048000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (14673818779106815787/409600000000000000) := imul_nn (73334467079155986009/2048000000000000000) (14673818779106815787/409600000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (575657/131072) (577879/131072) hx13r (by norm_num)
  have hd13 := dtrig _ (2253/512) (1111/131072) (by norm_num) hx13
  have hc13r : (-3150281681/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1494415293/5000000000) := cos_encl2 _ (2253/512) (isub (-3150281681/10000000000) (-1494415293/5000000000) (imul_py (-306961127/1000000000) (-3069500997/10000000000) pt128.1 hd13.1 (by norm_num)) (imul_nx (-80670411/10000000000) (80670411/10000000000) pt128.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-2385809837/2500000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9490859823/10000000000) := sin_encl2 _ (2253/512) (iadd (-2385809837/2500000000) (-9490859823/10000000000) (imul_py (-2379305133/2500000000) (-9516878639/10000000000) pt128.2 hd13.1 (by norm_num)) (imul_nx (-25409/9765625) (25409/9765625) pt128.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-3150281681/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-1494415293/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-2385809837/2500000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-9490859823/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-70088781/1000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-131667471/2000000000) := imul_px (-70088781/1000000000) (-131667471/2000000000) hp13 hc13 (by norm_num)
  have hi13 : (-2123219699/10000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-2090512451/10000000000) := imul_px (-2123219699/10000000000) (-2090512451/10000000000) hp13 hs13 (by norm_num)
  have hS13 : (-1433088667/10000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-192482131/2000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (65747607/2000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (841760891/10000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (221087/1048576) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (3574051/16777216) := rpow_mid 14 (by norm_num) rp37 rp38 h1 h2
  have hx14r : (943166101387537789/25600000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (18872228846251304971/512000000000000000) := imul_nn (943166101387537789/25600000000000000) (18872228846251304971/512000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (5689799/1048576) (5708345/1048576) hx14r (by norm_num)
  have hd14 := dtrig _ (11131/2048) (9273/1048576) (by norm_num) hx14
  have hc14r : (1309461087/2000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (835027869/1250000000) := cos_encl2 _ (11131/2048) (isub (1309461087/2000000000) (835027869/1250000000) (imul_nn (6613634881/10000000000) (3306946753/5000000000) pt131.1 hd14.1 (by norm_num)) (imul_nx (-33164723/5000000000) (33164723/5000000000) pt131.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-7558916953/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-186041119/250000000) := sin_encl2 _ (11131/2048) (iadd (-7558916953/10000000000) (-186041119/250000000) (imul_py (-3750213751/5000000000) (-7500134211/10000000000) pt131.2 hd14.1 (by norm_num)) (imul_px (-58489451/10000000000) (58489451/10000000000) pt131.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (1309461087/2000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (835027869/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-7558916953/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-186041119/250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (345116643/2500000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (284617633/2000000000) := imul_nn (345116643/2500000000) (284617633/2000000000) hp14 hc14 (by norm_num)
  have hi14 : (-1610276383/10000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-1569033541/10000000000) := imul_px (-1610276383/10000000000) (-1569033541/10000000000) hp14 hs14 (by norm_num)
  have hS14 : (-10524419/2000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (46067751/1000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-320384587/2500000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (-14545453/200000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (3396327/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (1716225/8388608) := rpow_mid 15 (by norm_num) rp40 rp41 h1 h2
  have hx15r : (77425863299686439161/2048000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (605175171698857331/16000000000000000) := imul_nn (77425863299686439161/2048000000000000000) (605175171698857331/16000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 6 (111279/1048576) (130385/1048576) hx15r (by norm_num)
  have hd15 := dtrig _ (59/512) (9553/1048576) (by norm_num) hx15
  have hc15r : (992279123/1000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1988830757/2000000000) := cos_encl2 _ (59/512) (isub (992279123/1000000000) (1988830757/2000000000) (imul_nn (4966633191/5000000000) (9933678633/10000000000) pt134.1 hd15.1 (by norm_num)) (imul_px (-654697/625000000) (654697/625000000) pt134.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (529623557/5000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (310073853/2500000000) := sin_encl2 _ (59/512) (iadd (529623557/5000000000) (310073853/2500000000) (imul_nn (287436851/2500000000) (574897561/5000000000) pt134.2 hd15.1 (by norm_num)) (imul_px (-9050029/1000000000) (9050029/1000000000) pt134.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (992279123/1000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (1988830757/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (529623557/5000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (310073853/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (1004369371/5000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (406894811/2000000000) := imul_nn (1004369371/5000000000) (406894811/2000000000) hp15 hc15 (by norm_num)
  have hi15 : (26803833/1250000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (253751993/10000000000) := imul_nn (26803833/1250000000) (253751993/10000000000) hp15 hs15 (by norm_num)
  have hS15 : (1956116647/10000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (499030313/2000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-266776921/2500000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-473520657/10000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (3269467/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (1652537/8388608) := rpow_mid 16 (by norm_num) rp43 rp44 h1 h2
  have hx16r : (39635542078765365811/1024000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (39654257052666708321/1024000000000000000) := imul_nn (39635542078765365811/1024000000000000000) (39654257052666708321/1024000000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (8253/8192) (8403/8192) hx16r (by norm_num)
  have hd16 := dtrig _ (1041/1024) (75/8192) (by norm_num) hx16
  have hc16r : (5184517507/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (42723497/80000000) := cos_encl2 _ (1041/1024) (isub (5184517507/10000000000) (42723497/80000000) (imul_nn (5262367039/10000000000) (5262587593/10000000000) pt137.1 hd16.1 (by norm_num)) (imul_px (-19462383/2500000000) (19462383/2500000000) pt137.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (4227353993/5000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (2137856303/2500000000) := sin_encl2 _ (1041/1024) (iadd (4227353993/5000000000) (2137856303/2500000000) (imul_nn (1700577683/2000000000) (8503244783/10000000000) pt137.2 hd16.1 (by norm_num)) (imul_px (-48180429/10000000000) (48180429/10000000000) pt137.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (5184517507/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (42723497/80000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (4227353993/5000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (2137856303/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (505167511/5000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (1052054161/10000000000) := imul_nn (505167511/5000000000) (1052054161/10000000000) hp16 hc16 (by norm_num)
  have hi16 : (823807381/5000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (1684611627/10000000000) := imul_nn (823807381/5000000000) (1684611627/10000000000) hp16 hs16 (by norm_num)
  have hS16 : (2966451669/10000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (1773602863/5000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (290253539/5000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (121109097/1000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (3154619/16777216) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (3189731/16777216) := rpow_mid 17 (by norm_num) rp46 rp47 h1 h2
  have hx17r : (20251100679971099029/512000000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (162085302200163263199/4096000000000000000) := imul_nn (20251100679971099029/512000000000000000) (162085302200163263199/4096000000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (1943865/1048576) (1963719/1048576) hx17r (by norm_num)
  have hd17 := dtrig _ (477/256) (9927/1048576) (by norm_num) hx17
  have hc17r : (-1486987809/5000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-558509043/2000000000) := cos_encl2 _ (477/256) (isub (-1486987809/5000000000) (-558509043/2000000000) (imul_py (-2883325023/10000000000) (-288319581/1000000000) pt140.1 hd17.1 (by norm_num)) (imul_px (-18130119/2000000000) (18130119/2000000000) pt140.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (596723599/625000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (2400650071/2500000000) := sin_encl2 _ (477/256) (iadd (596723599/625000000) (2400650071/2500000000) (imul_nn (9574874383/10000000000) (1915060697/2000000000) pt140.2 hd17.1 (by norm_num)) (imul_nx (-27296799/10000000000) (27296799/10000000000) pt140.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (-1486987809/5000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-558509043/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (596723599/625000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (2400650071/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (-282710261/5000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-262541061/5000000000) := imul_px (-282710261/5000000000) (-262541061/5000000000) hp17 hc17 (by norm_num)
  have hi17 : (1795230487/10000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (456418273/2500000000) := imul_nn (1795230487/10000000000) (456418273/2500000000) hp17 hs17 (by norm_num)
  have hS17 : (2401031147/10000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (755530901/2500000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (475147513/2000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (1518382031/5000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (762509/4194304) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (24099/131072) := rpow_mid 18 (by norm_num) rp49 rp50 h1 h2
  have hx18r : (10329827366247793673/256000000000000000) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (8267763894876645277/204800000000000000) := imul_nn (10329827366247793673/256000000000000000) (8267763894876645277/204800000000000000) hT hL18 (by norm_num)
  have hx18 := ared 6 (43441/16384) (43759/16384) hx18r (by norm_num)
  have hd18 := dtrig _ (2725/1024) (159/16384) (by norm_num) hx18
  have hc18r : (-4456339097/5000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8822553903/10000000000) := cos_encl2 _ (2725/1024) (isub (-4456339097/5000000000) (-8822553903/10000000000) (imul_py (-221695621/250000000) (-8867407257/10000000000) pt143.1 hd18.1 (by norm_num)) (imul_px (-22426677/5000000000) (22426677/5000000000) pt143.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18r : (4535593789/10000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (2353964319/5000000000) := sin_encl2 _ (2725/1024) (iadd (4535593789/10000000000) (2353964319/5000000000) (imul_nn (577706549/1250000000) (924374007/2000000000) pt143.2 hd18.1 (by norm_num)) (imul_nx (-86058603/10000000000) (86058603/10000000000) pt143.1 hd18.2 (by norm_num)) (by norm_num))
  have hc18 : (-4456339097/5000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-8822553903/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc18r; exact hc18r
  have hs18 : (4535593789/10000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (2353964319/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs18r; exact hs18r
  have hr18 : (-327738391/2000000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-400976941/2500000000) := imul_px (-327738391/2000000000) (-400976941/2500000000) hp18 hc18 (by norm_num)
  have hi18 : (32982169/400000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (432801713/5000000000) := imul_nn (32982169/400000000) (432801713/5000000000) hp18 hs18 (by norm_num)
  have hS18 : (95292399/1250000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (8863849/62500000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (320029179/1000000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (15243623/39062500) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (2954301/16777216) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (2988481/16777216) := rpow_mid 19 (by norm_num) rp52 rp53 h1 h2
  have hx19r : (84184454853320781909/2048000000000000000) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (21056051194898015653/512000000000000000) := imul_nn (84184454853320781909/2048000000000000000) (21056051194898015653/512000000000000000) hT hL19 (by norm_num)
  have hx19 := ared 6 (893013/262144) (898219/262144) hx19r (by norm_num)
  have hd19 := dtrig _ (6997/2048) (2603/262144) (by norm_num) hx19
  have hc19r : (-9651448129/10000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9597063251/10000000000) := cos_encl2 _ (6997/2048) (isub (-9651448129/10000000000) (-9597063251/10000000000) (imul_py (-962449293/1000000000) (-192480369/200000000) pt146.1 hd19.1 (by norm_num)) (imul_nx (-26955199/10000000000) (26955199/10000000000) pt146.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19r : (-2810183147/10000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-261891349/1000000000) := sin_encl2 _ (6997/2048) (iadd (-2810183147/10000000000) (-261891349/1000000000) (imul_py (-2714615233/10000000000) (-678620351/2500000000) pt146.2 hd19.1 (by norm_num)) (imul_nx (-47783957/5000000000) (47783957/5000000000) pt146.1 hd19.2 (by norm_num)) (by norm_num))
  have hc19 : (-9651448129/10000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-9597063251/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc19r; exact hc19r
  have hs19 : (-2810183147/10000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-261891349/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs19r; exact hs19r
  have hr19 : (-107449179/625000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-1689947459/10000000000) := imul_px (-107449179/625000000) (-1689947459/10000000000) hp19 hc19 (by norm_num)
  have hi19 : (-500570473/10000000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-461164637/10000000000) := imul_px (-500570473/10000000000) (-461164637/10000000000) hp19 hs19 (by norm_num)
  have hS19 : (-119605959/1250000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (-271731619/10000000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (2699721317/10000000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (3441202851/10000000000) := SI_step 18 hI18 hi19 (by norm_num)
  have hL20 := logb20
  have hp20 : (2866257/16777216) ≤ (((20:ℕ)):ℝ)^(-σ) ∧ (((20:ℕ)):ℝ)^(-σ) ≤ (90625/524288) := rpow_mid 20 (by norm_num) rp55 rp56 h1 h2
  have hx20r : (85650981433155223959/2048000000000000000) ≤ t * Real.log (((20:ℕ)):ℝ) ∧ t * Real.log (((20:ℕ)):ℝ) ≤ (171382847637801530383/4096000000000000000) := imul_nn (85650981433155223959/2048000000000000000) (171382847637801530383/4096000000000000000) hT hL20 (by norm_num)
  have hx20 := ared 6 (2161239/524288) (2171817/524288) hx20r (by norm_num)
  have hd20 := dtrig _ (8463/2048) (5289/524288) (by norm_num) hx20
  have hc20r : (-5565159559/10000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2698061843/5000000000) := cos_encl2 _ (8463/2048) (isub (-5565159559/10000000000) (-2698061843/5000000000) (imul_py (-685097633/1250000000) (-5480502181/10000000000) pt149.1 hd20.1 (by norm_num)) (imul_nx (-16875699/2000000000) (16875699/2000000000) pt149.2 hd20.2 (by norm_num)) (by norm_num))
  have hs20r : (-1052445189/1250000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8308556029/10000000000) := sin_encl2 _ (8463/2048) (iadd (-1052445189/1250000000) (-8308556029/10000000000) (imul_py (-8364271573/10000000000) (-522740373/625000000) pt149.2 hd20.1 (by norm_num)) (imul_nx (-55289939/10000000000) (55289939/10000000000) pt149.1 hd20.2 (by norm_num)) (by norm_num))
  have hc20 : (-5565159559/10000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ≤ (-2698061843/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc20r; exact hc20r
  have hs20 : (-1052445189/1250000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ≤ (-8308556029/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs20r; exact hs20r
  have hr20 : (-961957141/10000000000) ≤ rr 20 σ t ∧ rr 20 σ t ≤ (-184377161/2000000000) := imul_px (-961957141/10000000000) (-184377161/2000000000) hp20 hc20 (by norm_num)
  have hi20 : (-727675211/5000000000) ≤ ii 20 σ t ∧ ii 20 σ t ≤ (-709726121/5000000000) := imul_px (-727675211/5000000000) (-709726121/5000000000) hp20 hs20 (by norm_num)
  have hS20 : (-1918804813/10000000000) ≤ SR 20 σ t ∧ SR 20 σ t ≤ (-74601089/625000000) := SR_step 19 hS19 hr20 (by norm_num)
  have hI20 : (248874179/2000000000) ≤ SI 20 σ t ∧ SI 20 σ t ≤ (2021750609/10000000000) := SI_step 19 hI19 hi20 (by norm_num)
  have hL21 := logb21
  have hp21 : (1392473/8388608) ≤ (((21:ℕ)):ℝ)^(-σ) ∧ (((21:ℕ)):ℝ)^(-σ) ≤ (2818269/16777216) := rpow_mid 21 (by norm_num) rp238 rp239 h1 h2
  have hx21r : (87045941016923454271/2048000000000000000) ≤ t * Real.log (((21:ℕ)):ℝ) ∧ t * Real.log (((21:ℕ)):ℝ) ≤ (1088588025873566393/25600000000000000) := imul_nn (87045941016923454271/2048000000000000000) (1088588025873566393/25600000000000000) hT hL21 (by norm_num)
  have hx21 := ared 6 (5037133/1048576) (5058483/1048576) hx21r (by norm_num)
  have hd21 := dtrig _ (9859/2048) (10675/1048576) (by norm_num) hx21
  have hc21r : (456340143/5000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1115292819/10000000000) := cos_encl2 _ (9859/2048) (isub (456340143/5000000000) (1115292819/10000000000) (imul_nn (506980139/5000000000) (1014012827/10000000000) pt152.1 hd21.1 (by norm_num)) (imul_nx (-12659999/1250000000) (12659999/1250000000) pt152.2 hd21.2 (by norm_num)) (by norm_num))
  have hs21r : (-1244847399/1250000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9937617389/10000000000) := sin_encl2 _ (9859/2048) (iadd (-1244847399/1250000000) (-9937617389/10000000000) (imul_py (-9948456061/10000000000) (-248698513/250000000) pt152.2 hd21.1 (by norm_num)) (imul_px (-10323131/10000000000) (10323131/10000000000) pt152.1 hd21.2 (by norm_num)) (by norm_num))
  have hc21 : (456340143/5000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ≤ (1115292819/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc21r; exact hc21r
  have hs21 : (-1244847399/1250000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ≤ (-9937617389/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs21r; exact hs21r
  have hr21 : (75750509/5000000000) ≤ rr 21 σ t ∧ rr 21 σ t ≤ (187349033/10000000000) := imul_nn (75750509/5000000000) (187349033/10000000000) hp21 hc21 (by norm_num)
  have hi21 : (-418223719/2500000000) ≤ ii 21 σ t ∧ ii 21 σ t ≤ (-412400481/2500000000) := imul_px (-418223719/2500000000) (-412400481/2500000000) hp21 hs21 (by norm_num)
  have hS21 : (-353460759/2000000000) ≤ SR 21 σ t ∧ SR 21 σ t ≤ (-1006268391/10000000000) := SR_step 20 hS20 hr21 (by norm_num)
  have hI21 : (-428523981/10000000000) ≤ SI 21 σ t ∧ SI 21 σ t ≤ (74429737/2000000000) := SI_step 20 hI20 hi21 (by norm_num)
  have e1 := imul_nx (412727269/10000000000) (182943557/2500000000) hM hS21 (by norm_num)
  have e2 := imul_px (-5985212019/10000000000) (1299453987/2500000000) hT hI21 (by norm_num)
  have e3 := icmul (1590760689/5000000000) (3934329693/10000000000) (((21:ℕ)):ℝ) (by positivity) hr21 (by norm_num)
  have hPR : (-597740843/2500000000) ≤ PRe 21 σ t ∧ PRe 21 σ t ≤ (9863919869/10000000000) := iadd (-597740843/2500000000) (9863919869/10000000000) (iadd (-22289939/40000000) (185299693/312500000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-1542750287/625000000) (-3511989693/2500000000) hT hS21 (by norm_num)
  have f2 := imul_nx (-30818563/2000000000) (177435711/10000000000) hM hI21 (by norm_num)
  have f3 := icmul (-8782698099/2500000000) (-8660410101/2500000000) (((21:ℕ)):ℝ) (by positivity) hi21 (by norm_num)
  have hPI : (9780200101/10000000000) ≤ PIm 21 σ t ∧ PIm 21 σ t ≤ (21236926439/10000000000) := isub (9780200101/10000000000) (21236926439/10000000000) (isub (-24861440303/10000000000) (-13893865957/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (75/128) ≤ σ ∧ σ ≤ (151/256) := ⟨h1, h2⟩
  have h2s : (11/64) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (23/128) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-77574209/10000000000) (-62139089/10000000000) hM hr21 (by norm_num)
  have u2 := imul_px (-5841347837/2500000000) (-23029183891/10000000000) hT hi21 (by norm_num)
  have hY := iadd (-23442965557/10000000000) (-1154566149/500000000) u1 u2 (by norm_num)
  have v1 := imul_nn (528755567/2500000000) (2616711629/10000000000) hT hr21 (by norm_num)
  have v2 := imul_nx (676594539/10000000000) (138536607/2000000000) hM hi21 (by norm_num)
  have hYI := isub (1422339233/10000000000) (194011709/1000000000) v1 v2 (by norm_num)
  have hm := imul_py (-1221160889/5000000000) (-2403259277/10000000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-19532246691/100000000) (-1951344683169/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (11997261047/5000000000) (1003881073/400000000) hT h2s (by norm_num)
  have g1 := imul_py (-36593475299/10000000000) (-7390767649/2500000000) hw hr21 (by norm_num)
  have g2 := imul_px (-2099234379/5000000000) (-3958140981/10000000000) hwi hi21 (by norm_num)
  have hZ := iadd (-40791944057/10000000000) (-33521211577/10000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (90879863/2500000000) (470190371/10000000000) hwi hr21 (by norm_num)
  have g4 := imul_nx (160947097187/5000000000) (163376977031/5000000000) hw hi21 (by norm_num)
  have hZI := isub (-32639043461/1000000000) (-321424004003/10000000000) g3 g4 (by norm_num)
  have hPR2 : (2248206331/2500000000) ≤ PRe2 21 σ t ∧ PRe2 21 σ t ≤ (1340773873/625000000) := PRe2_encl 21 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (3757470709/5000000000) ≤ PIm2 21 σ t ∧ PIm2 21 σ t ≤ (2406283093/1250000000) := PIm2_encl 21 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (2248206331/2500000000)^2 ≤ PRe2 21 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (3757470709/5000000000)^2 ≤ PIm2 21 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 21 σ t (75/128) (151/256) (57209/4096) (2818269/16777216) (2248206331/2500000000) (3757470709/5000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp21.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile7 (σ t : ℝ) (h1 : (151/256) ≤ σ) (h2 : σ ≤ (19/32)) (h3 : (28591/2048) ≤ t) (h4 : t ≤ (57209/4096)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (28591/2048) ≤ t ∧ t ≤ (57209/4096) := ⟨h3, h4⟩
  have hM : (-105/256) ≤ σ - 1 ∧ σ - 1 ≤ (-13/32) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (1389611/2097152) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5573517/8388608) := rpow_mid 2 (by norm_num) rp57 rp58 h1 h2
  have hx2r : (9908885519681384637/1024000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (19827128526352376153/2048000000000000000) := imul_nn (9908885519681384637/1024000000000000000) (19827128526352376153/2048000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (1778901/524288) (1781547/524288) hx2r (by norm_num)
  have hd2 := dtrig _ (3477/1024) (1323/524288) (by norm_num) hx2
  have hc2r : (-9685702449/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4836497091/5000000000) := cos_encl2 _ (3477/1024) (isub (-9685702449/10000000000) (-4836497091/5000000000) (imul_py (-387174549/400000000) (-4839666453/5000000000) pt95.1 hd2.1 (by norm_num)) (imul_nx (-1584681/2500000000) (1584681/2500000000) pt95.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-1268190059/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-796007/3200000) := sin_encl2 _ (3477/1024) (iadd (-1268190059/5000000000) (-796007/3200000) (imul_py (-627988749/2500000000) (-2511946997/10000000000) pt95.2 hd2.1 (by norm_num)) (imul_nx (-12212561/5000000000) (12212561/5000000000) pt95.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-9685702449/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-4836497091/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-1268190059/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-796007/3200000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-6435326011/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-801187701/1250000000) := imul_px (-6435326011/10000000000) (-801187701/1250000000) hp2 hc2 (by norm_num)
  have hi2 : (-1685209001/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-103017323/625000000) := imul_px (-1685209001/10000000000) (-103017323/625000000) hp2 hs2 (by norm_num)
  have hS2 : (3564673989/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (448812299/1250000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-1685209001/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-103017323/625000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (4369171/8388608) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (1096991/2097152) := rpow_mid 3 (by norm_num) rp59 rp60 h1 h2
  have hx3r : (15705211972641643099/1024000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (62850510422464763791/4096000000000000000) := imul_nn (15705211972641643099/1024000000000000000) (62850510422464763791/4096000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (726335/262144) (728257/262144) hx3r (by norm_num)
  have hd3 := dtrig _ (2841/1024) (961/262144) (by norm_num) hx3
  have hc3r : (-9346599049/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9320216203/10000000000) := cos_encl2 _ (2841/1024) (isub (-9346599049/10000000000) (-9320216203/10000000000) (imul_py (-1866687797/2000000000) (-9333376267/10000000000) pt98.1 hd3.1 (by norm_num)) (imul_px (-102813/78125000) (102813/78125000) pt98.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (3555595393/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (1812025437/5000000000) := sin_encl2 _ (2841/1024) (iadd (3555595393/10000000000) (1812025437/5000000000) (imul_nn (28045399/78125000) (717967039/2000000000) pt98.2 hd3.1 (by norm_num)) (imul_nx (-34215679/10000000000) (34215679/10000000000) pt98.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-9346599049/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-9320216203/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (3555595393/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (1812025437/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-2444537887/5000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-606799399/1250000000) := imul_px (-2444537887/5000000000) (-606799399/1250000000) hp3 hc3 (by norm_num)
  have hi3 : (1851916823/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (1895690533/10000000000) := imul_nn (1851916823/10000000000) (1895690533/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (-264880357/2000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-1579871/12500000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (83353911/5000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (49482673/2000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (7366253/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (462891/1048576) := rpow_mid 4 (by norm_num) rp61 rp62 h1 h2
  have hx4r : (19817771039376064089/1024000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (3965425705267935151/204800000000000000) := imul_nn (19817771039376064089/1024000000000000000) (3965425705267935151/204800000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (8253/16384) (8403/16384) hx4r (by norm_num)
  have hd4 := dtrig _ (1041/2048) (75/16384) (by norm_num) hx4
  have hc4r : (217833927/250000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (8758006737/10000000000) := cos_encl2 _ (1041/2048) (isub (217833927/250000000) (8758006737/10000000000) (imul_nn (545977259/625000000) (8735727673/10000000000) pt101.1 hd4.1 (by norm_num)) (imul_px (-2784883/1250000000) (2784883/1250000000) pt101.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (603361951/1250000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (2453462289/5000000000) := sin_encl2 _ (1041/2048) (iadd (603361951/1250000000) (2453462289/5000000000) (imul_nn (1216721149/2500000000) (486693559/1000000000) pt101.2 hd4.1 (by norm_num)) (imul_px (-9997247/2500000000) (9997247/2500000000) pt101.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (217833927/250000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (8758006737/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (603361951/1250000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (2453462289/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (382571177/1000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (193309903/500000000) := imul_nn (382571177/1000000000) (193309903/500000000) hp4 hc4 (by norm_num)
  have hi4 : (2119310751/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (2166148401/10000000000) := imul_nn (2119310751/10000000000) (2166148401/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (500261997/2000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (130115063/500000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (2286018573/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (1206780883/5000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (6452177/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3246437/8388608) := rpow_mid 5 (by norm_num) rp63 rp64 h1 h2
  have hx5r : (46015439354376677697/2048000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (9207433353249334291/409600000000000000) := imul_nn (46015439354376677697/2048000000000000000) (9207433353249334291/409600000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (1897143/524288) (1902921/524288) hx5r (by norm_num)
  have hd5 := dtrig _ (3711/1024) (2889/524288) (by norm_num) hx5
  have hc5r : (-888426247/1000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8832999397/10000000000) := cos_encl2 _ (3711/1024) (isub (-888426247/1000000000) (-8832999397/10000000000) (imul_py (-442934909/500000000) (-8858563687/10000000000) pt104.1 hd5.1 (by norm_num)) (imul_nx (-2556429/1000000000) (2556429/1000000000) pt104.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-37505227/80000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2295227117/5000000000) := sin_encl2 _ (3711/1024) (iadd (-37505227/80000000) (-2295227117/5000000000) (imul_py (-2319669511/5000000000) (-4639268587/10000000000) pt104.2 hd5.1 (by norm_num)) (imul_nx (-48814353/10000000000) (48814353/10000000000) pt104.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-888426247/1000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-8832999397/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-37505227/80000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-2295227117/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-3438257981/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-1698496209/5000000000) := imul_px (-3438257981/10000000000) (-1698496209/5000000000) hp5 hc5 (by norm_num)
  have hi5 : (-1814340899/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-353079119/2000000000) := imul_px (-1814340899/10000000000) (-353079119/2000000000) hp5 hs5 (by norm_num)
  have hS5 : (-234236999/2500000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-397345579/5000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (235838837/5000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (648166171/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (5790185/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (2915429/8388608) := rpow_mid 6 (by norm_num) rp65 rp66 h1 h2
  have hx6r : (51228194984672616511/2048000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (20500953495023742901/819200000000000000) := imul_nn (51228194984672616511/2048000000000000000) (20500953495023742901/819200000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (6463231/1048576) (6476033/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (3159/512) (6401/1048576) (by norm_num) hx6
  have hc6r : (992884103/1000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (2485706219/2500000000) := cos_encl2 _ (3159/512) (isub (992884103/1000000000) (2485706219/2500000000) (imul_nn (2483935097/2500000000) (4967962759/5000000000) pt107.1 hd6.1 (by norm_num)) (imul_nx (-3449679/5000000000) (3449679/5000000000) pt107.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-595433871/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-133692447/1250000000) := sin_encl2 _ (3159/512) (iadd (-595433871/5000000000) (-133692447/1250000000) (imul_py (-1130214189/10000000000) (-1130193129/10000000000) pt107.2 hd6.1 (by norm_num)) (imul_px (-60653553/10000000000) (60653553/10000000000) pt107.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (992884103/1000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (2485706219/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-595433871/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-133692447/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (85666517/250000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (3455591201/10000000000) := imul_nn (85666517/250000000) (3455591201/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (-413881583/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-23070097/625000000) := imul_px (-413881583/10000000000) (-23070097/625000000) hp6 hs6 (by norm_num)
  have hS6 : (622428171/2500000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (2660900043/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (57796091/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (279044619/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (1320939/4194304) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (5324077/16777216) := rpow_mid 7 (by norm_num) rp67 rp68 h1 h2
  have hx7r : (55635517071613749989/2048000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (27830893429339093659/1024000000000000000) := imul_nn (55635517071613749989/2048000000000000000) (27830893429339093659/1024000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (133237/65536) (134091/65536) hx7r (by norm_num)
  have hd7 := dtrig _ (4177/2048) (427/65536) (by norm_num) hx7
  have hc7r : (-2287940661/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4459531693/10000000000) := cos_encl2 _ (4177/2048) (isub (-2287940661/5000000000) (-4459531693/10000000000) (imul_py (-903550891/2000000000) (-14117683/31250000) pt110.1 hd7.1 (by norm_num)) (imul_px (-58126867/10000000000) (58126867/10000000000) pt110.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (8891692063/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (8950752313/10000000000) := sin_encl2 _ (4177/2048) (iadd (8891692063/10000000000) (8950752313/10000000000) (imul_nn (4460563753/5000000000) (892131687/1000000000) pt110.2 hd7.1 (by norm_num)) (imul_nx (-29435443/10000000000) (29435443/10000000000) pt110.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-2287940661/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-4459531693/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (8891692063/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (8950752313/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-145210889/1000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-702234427/5000000000) := imul_px (-145210889/1000000000) (-702234427/5000000000) hp7 hc7 (by norm_num)
  have hi7 : (2800317483/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (1420214609/5000000000) := imul_nn (2800317483/10000000000) (1420214609/5000000000) hp7 hs7 (by norm_num)
  have hS7 : (518801897/5000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (1256431189/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (1429056787/5000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (3119473837/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (4881013/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (4920827/16777216) := rpow_mid 8 (by norm_num) rp69 rp70 h1 h2
  have hx8r : (59453313118141458491/2048000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (118962771158012710943/4096000000000000000) := imul_nn (59453313118141458491/2048000000000000000) (118962771158012710943/4096000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (2042997/524288) (2050443/524288) hx8r (by norm_num)
  have hd8 := dtrig _ (7995/2048) (3723/524288) (by norm_num) hx8
  have hc8r : (-1820527723/2500000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-448991201/625000000) := cos_encl2 _ (7995/2048) (isub (-1820527723/2500000000) (-448991201/625000000) (imul_py (-7233076237/10000000000) (-7232893871/10000000000) pt113.1 hd8.1 (by norm_num)) (imul_nx (-9806931/2000000000) (9806931/2000000000) pt113.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-6956621957/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1370744571/2000000000) := sin_encl2 _ (7995/2048) (iadd (-6956621957/10000000000) (-1370744571/2000000000) (imul_py (-107894679/156250000) (-1726271339/2500000000) pt113.2 hd8.1 (by norm_num)) (imul_nx (-51362501/10000000000) (51362501/10000000000) pt113.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-1820527723/2500000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-448991201/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-6956621957/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-1370744571/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-66746041/312500000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-522501919/2500000000) := imul_px (-66746041/312500000) (-522501919/2500000000) hp8 hc8 (by norm_num)
  have hi8 : (-1020203029/5000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-1993960759/10000000000) := imul_px (-1020203029/5000000000) (-1993960759/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (-549134759/5000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-833576487/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (204426879/2500000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (562756539/5000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (142229/524288) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (4590565/16777216) := rpow_mid 9 (by norm_num) rp71 rp72 h1 h2
  have hx9r : (15705211972648276211/512000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (125701020844878783199/4096000000000000000) := imul_nn (15705211972648276211/512000000000000000) (125701020844878783199/4096000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (5810681/1048576) (5826055/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (2841/512) (7687/1048576) (by norm_num) hx9
  have hc9r : (7373292131/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (1867935431/2500000000) := cos_encl2 _ (2841/512) (isub (7373292131/10000000000) (1867935431/2500000000) (imul_nn (18556043/25000000) (1484523331/2000000000) pt116.1 hd9.1 (by norm_num)) (imul_nx (-49125069/10000000000) (49125069/10000000000) pt116.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-6755515971/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-830813383/1250000000) := sin_encl2 _ (2841/512) (iadd (-6755515971/10000000000) (-830813383/1250000000) (imul_py (-6701101551/10000000000) (-1675230371/2500000000) pt116.2 hd9.1 (by norm_num)) (imul_px (-2720721/500000000) (2720721/500000000) pt116.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (7373292131/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (1867935431/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-6755515971/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-830813383/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (2000228817/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (204441047/1000000000) := imul_nn (2000228817/10000000000) (204441047/1000000000) hp9 hc9 (by norm_num)
  have hi9 : (-1848437499/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-360613271/2000000000) := imul_px (-1848437499/10000000000) (-360613271/2000000000) hp9 hs9 (by norm_num)
  have hS9 : (901959299/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (1210833983/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-1030729983/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-677553277/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2137665/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (4313963/16777216) := rpow_mid 10 (by norm_num) rp73 rp74 h1 h2
  have hx10r : (6583321039376600801/204800000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (65864295292573704021/2048000000000000000) := imul_nn (6583321039376600801/204800000000000000) (65864295292573704021/2048000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (764613/1048576) (780603/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (1509/2048) (7995/1048576) (by norm_num) hx10
  have hc10r : (7354667019/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1491469427/2000000000) := cos_encl2 _ (1509/2048) (isub (7354667019/10000000000) (1491469427/2000000000) (imul_nn (3702949719/5000000000) (1851528679/2500000000) pt119.1 hd10.1 (by norm_num)) (imul_px (-51232419/10000000000) (51232419/10000000000) pt119.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (3331335487/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1693951001/2500000000) := sin_encl2 _ (1509/2048) (iadd (3331335487/5000000000) (1693951001/2500000000) (imul_nn (6719139831/10000000000) (6719335147/10000000000) pt119.2 hd10.1 (by norm_num)) (imul_px (-56468857/10000000000) (56468857/10000000000) pt119.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (7354667019/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (1491469427/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (3331335487/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (1693951001/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (1874186309/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (479381079/2500000000) := imul_nn (1874186309/10000000000) (479381079/2500000000) hp10 hc10 (by norm_num)
  have hi10 : (339569057/2000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (1742277609/10000000000) := imul_nn (339569057/2000000000) (1742277609/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (347018201/1250000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (3128358299/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (333557651/5000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (266181083/2500000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (2020053/8388608) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4078131/16777216) := rpow_mid 11 (by norm_num) rp75 rp76 h1 h2
  have hx11r : (34279111872275717747/1024000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (137181190661573036967/4096000000000000000) := imul_nn (34279111872275717747/1024000000000000000) (137181190661573036967/4096000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (539955/262144) (544205/262144) hx11r (by norm_num)
  have hd11 := dtrig _ (4235/2048) (2125/262144) (by norm_num) hx11
  have hc11r : (-604976979/1250000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-939430929/2000000000) := cos_encl2 _ (4235/2048) (isub (-604976979/1250000000) (-939430929/2000000000) (imul_py (-596070447/1250000000) (-4768406901/10000000000) pt122.1 hd11.1 (by norm_num)) (imul_px (-2226633/312500000) (2226633/312500000) pt122.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (8750868489/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1103558431/1250000000) := sin_encl2 _ (4235/2048) (iadd (8750868489/10000000000) (1103558431/1250000000) (imul_nn (8789523571/10000000000) (4394906183/5000000000) pt122.2 hd11.1 (by norm_num)) (imul_nx (-19327541/5000000000) (19327541/5000000000) pt122.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-604976979/1250000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-939430929/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (8750868489/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (1103558431/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-588220447/5000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-565558751/5000000000) := imul_px (-588220447/5000000000) (-565558751/5000000000) hp11 hc11 (by norm_num)
  have hi11 : (263411077/1250000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (1072992289/5000000000) := imul_nn (263411077/1250000000) (1072992289/5000000000) hp11 hs11 (by norm_num)
  have hS11 : (799852357/5000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (1997240797/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (1387201959/5000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (321070891/1000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (1918341/8388608) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (3874109/16777216) := rpow_mid 12 (by norm_num) rp77 rp78 h1 h2
  have hx12r : (71045966024061918233/2048000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (142159024527772779637/4096000000000000000) := imul_nn (71045966024061918233/2048000000000000000) (142159024527772779637/4096000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (429193/131072) (431351/131072) hx12r (by norm_num)
  have hd12 := dtrig _ (6723/2048) (1079/131072) (by norm_num) hx12
  have hc12r : (-991216661/1000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1236084187/1250000000) := cos_encl2 _ (6723/2048) (isub (-991216661/1000000000) (-1236084187/1250000000) (imul_py (-9900587789/10000000000) (-9900252317/10000000000) pt125.1 hd12.1 (by norm_num)) (imul_nx (-11578821/10000000000) (11578821/10000000000) pt125.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-1488045167/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-331247979/2500000000) := sin_encl2 _ (6723/2048) (iadd (-1488045167/10000000000) (-331247979/2500000000) (imul_py (-351635593/2500000000) (-1406494711/10000000000) pt125.2 hd12.1 (by norm_num)) (imul_nx (-16300559/2000000000) (16300559/2000000000) pt125.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-991216661/1000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-1236084187/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-1488045167/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-331247979/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-2288866871/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-2261382079/10000000000) := imul_px (-2288866871/10000000000) (-2261382079/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (-85902947/2500000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-303004541/10000000000) := imul_px (-85902947/2500000000) (-303004541/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (-689162157/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-132070641/5000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (243079213/1000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (2907704369/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (3658607/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (3695453/16777216) := rpow_mid 13 (by norm_num) rp79 rp80 h1 h2
  have hx13r : (73334467079155986009/2048000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (14673818779106815787/409600000000000000) := imul_nn (73334467079155986009/2048000000000000000) (14673818779106815787/409600000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (575657/131072) (577879/131072) hx13r (by norm_num)
  have hd13 := dtrig _ (2253/512) (1111/131072) (by norm_num) hx13
  have hc13r : (-3150281681/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1494415293/5000000000) := cos_encl2 _ (2253/512) (isub (-3150281681/10000000000) (-1494415293/5000000000) (imul_py (-306961127/1000000000) (-3069500997/10000000000) pt128.1 hd13.1 (by norm_num)) (imul_nx (-80670411/10000000000) (80670411/10000000000) pt128.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-2385809837/2500000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9490859823/10000000000) := sin_encl2 _ (2253/512) (iadd (-2385809837/2500000000) (-9490859823/10000000000) (imul_py (-2379305133/2500000000) (-9516878639/10000000000) pt128.2 hd13.1 (by norm_num)) (imul_nx (-25409/9765625) (25409/9765625) pt128.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-3150281681/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-1494415293/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-2385809837/2500000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-9490859823/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-34695023/500000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-325887099/5000000000) := imul_px (-34695023/500000000) (-325887099/5000000000) hp13 hc13 (by norm_num)
  have hi13 : (-1051026359/5000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-1034835761/5000000000) := imul_px (-1051026359/5000000000) (-1034835761/5000000000) hp13 hs13 (by norm_num)
  have hS13 : (-1383062617/10000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-22897887/250000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (82184853/2500000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (838032847/10000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (437639/2097152) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (3537397/16777216) := rpow_mid 14 (by norm_num) rp81 rp82 h1 h2
  have hx14r : (943166101387537789/25600000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (18872228846251304971/512000000000000000) := imul_nn (943166101387537789/25600000000000000) (18872228846251304971/512000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (5689799/1048576) (5708345/1048576) hx14r (by norm_num)
  have hd14 := dtrig _ (11131/2048) (9273/1048576) (by norm_num) hx14
  have hc14r : (1309461087/2000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (835027869/1250000000) := cos_encl2 _ (11131/2048) (isub (1309461087/2000000000) (835027869/1250000000) (imul_nn (6613634881/10000000000) (3306946753/5000000000) pt131.1 hd14.1 (by norm_num)) (imul_nx (-33164723/5000000000) (33164723/5000000000) pt131.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-7558916953/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-186041119/250000000) := sin_encl2 _ (11131/2048) (iadd (-7558916953/10000000000) (-186041119/250000000) (imul_py (-3750213751/5000000000) (-7500134211/10000000000) pt131.2 hd14.1 (by norm_num)) (imul_px (-58489451/10000000000) (58489451/10000000000) pt131.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (1309461087/2000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (835027869/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-7558916953/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-186041119/250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (1366308309/10000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (1408493557/10000000000) := imul_nn (1366308309/10000000000) (1408493557/10000000000) hp14 hc14 (by norm_num)
  have hi14 : (-31875241/200000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-388235327/2500000000) := imul_px (-31875241/200000000) (-388235327/2500000000) hp14 hs14 (by norm_num)
  have hS14 : (-4188577/2500000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (492578077/10000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-632511319/5000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (-714908461/10000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (3360589/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (849083/4194304) := rpow_mid 15 (by norm_num) rp83 rp84 h1 h2
  have hx15r : (77425863299686439161/2048000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (605175171698857331/16000000000000000) := imul_nn (77425863299686439161/2048000000000000000) (605175171698857331/16000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 6 (111279/1048576) (130385/1048576) hx15r (by norm_num)
  have hd15 := dtrig _ (59/512) (9553/1048576) (by norm_num) hx15
  have hc15r : (992279123/1000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1988830757/2000000000) := cos_encl2 _ (59/512) (isub (992279123/1000000000) (1988830757/2000000000) (imul_nn (4966633191/5000000000) (9933678633/10000000000) pt134.1 hd15.1 (by norm_num)) (imul_px (-654697/625000000) (654697/625000000) pt134.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (529623557/5000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (310073853/2500000000) := sin_encl2 _ (59/512) (iadd (529623557/5000000000) (310073853/2500000000) (imul_nn (287436851/2500000000) (574897561/5000000000) pt134.2 hd15.1 (by norm_num)) (imul_px (-9050029/1000000000) (9050029/1000000000) pt134.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (992279123/1000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (1988830757/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (529623557/5000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (310073853/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (19876017/100000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (80522651/400000000) := imul_nn (19876017/100000000) (80522651/400000000) hp15 hc15 (by norm_num)
  have hi15 : (53043577/2500000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (62770471/2500000000) := imul_nn (53043577/2500000000) (62770471/2500000000) hp15 hs15 (by norm_num)
  have hS15 : (61588981/312500000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (39150693/156250000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-105284833/1000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-463826577/10000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (404281/2097152) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (102171/524288) := rpow_mid 16 (by norm_num) rp85 rp86 h1 h2
  have hx16r : (39635542078765365811/1024000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (39654257052666708321/1024000000000000000) := imul_nn (39635542078765365811/1024000000000000000) (39654257052666708321/1024000000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (8253/8192) (8403/8192) hx16r (by norm_num)
  have hd16 := dtrig _ (1041/1024) (75/8192) (by norm_num) hx16
  have hc16r : (5184517507/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (42723497/80000000) := cos_encl2 _ (1041/1024) (isub (5184517507/10000000000) (42723497/80000000) (imul_nn (5262367039/10000000000) (5262587593/10000000000) pt137.1 hd16.1 (by norm_num)) (imul_px (-19462383/2500000000) (19462383/2500000000) pt137.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (4227353993/5000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (2137856303/2500000000) := sin_encl2 _ (1041/1024) (iadd (4227353993/5000000000) (2137856303/2500000000) (imul_nn (1700577683/2000000000) (8503244783/10000000000) pt137.2 hd16.1 (by norm_num)) (imul_px (-48180429/10000000000) (48180429/10000000000) pt137.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (5184517507/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (42723497/80000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (4227353993/5000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (2137856303/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (2498629/25000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (208144303/2000000000) := imul_nn (2498629/25000000) (208144303/2000000000) hp16 hc16 (by norm_num)
  have hi16 : (203733313/1250000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (1666465121/10000000000) := imul_nn (203733313/1250000000) (1666465121/10000000000) hp16 hs16 (by norm_num)
  have hS16 : (185643687/625000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (3546365867/10000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (288509087/5000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (75164909/625000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (3119899/16777216) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (49291/262144) := rpow_mid 17 (by norm_num) rp87 rp88 h1 h2
  have hx17r : (20251100679971099029/512000000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (162085302200163263199/4096000000000000000) := imul_nn (20251100679971099029/512000000000000000) (162085302200163263199/4096000000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (1943865/1048576) (1963719/1048576) hx17r (by norm_num)
  have hd17 := dtrig _ (477/256) (9927/1048576) (by norm_num) hx17
  have hc17r : (-1486987809/5000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-558509043/2000000000) := cos_encl2 _ (477/256) (isub (-1486987809/5000000000) (-558509043/2000000000) (imul_py (-2883325023/10000000000) (-288319581/1000000000) pt140.1 hd17.1 (by norm_num)) (imul_px (-18130119/2000000000) (18130119/2000000000) pt140.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (596723599/625000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (2400650071/2500000000) := sin_encl2 _ (477/256) (iadd (596723599/625000000) (2400650071/2500000000) (imul_nn (9574874383/10000000000) (1915060697/2000000000) pt140.2 hd17.1 (by norm_num)) (imul_nx (-27296799/10000000000) (27296799/10000000000) pt140.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (-1486987809/5000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-558509043/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (596723599/625000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (2400650071/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (-279598679/5000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-20772121/400000000) := imul_px (-279598679/5000000000) (-20772121/400000000) hp17 hc17 (by norm_num)
  have hi17 : (177547203/1000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (361115853/2000000000) := imul_nn (177547203/1000000000) (361115853/2000000000) hp17 hs17 (by norm_num)
  have hS17 : (1205550817/5000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (1513531421/5000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (588122551/2500000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (3008217809/10000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (3015793/16777216) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (3050041/16777216) := rpow_mid 18 (by norm_num) rp89 rp90 h1 h2
  have hx18r : (10329827366247793673/256000000000000000) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (8267763894876645277/204800000000000000) := imul_nn (10329827366247793673/256000000000000000) (8267763894876645277/204800000000000000) hT hL18 (by norm_num)
  have hx18 := ared 6 (43441/16384) (43759/16384) hx18r (by norm_num)
  have hd18 := dtrig _ (2725/1024) (159/16384) (by norm_num) hx18
  have hc18r : (-4456339097/5000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8822553903/10000000000) := cos_encl2 _ (2725/1024) (isub (-4456339097/5000000000) (-8822553903/10000000000) (imul_py (-221695621/250000000) (-8867407257/10000000000) pt143.1 hd18.1 (by norm_num)) (imul_px (-22426677/5000000000) (22426677/5000000000) pt143.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18r : (4535593789/10000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (2353964319/5000000000) := sin_encl2 _ (2725/1024) (iadd (4535593789/10000000000) (2353964319/5000000000) (imul_nn (577706549/1250000000) (924374007/2000000000) pt143.2 hd18.1 (by norm_num)) (imul_nx (-86058603/10000000000) (86058603/10000000000) pt143.1 hd18.2 (by norm_num)) (by norm_num))
  have hc18 : (-4456339097/5000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-8822553903/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc18r; exact hc18r
  have hs18 : (4535593789/10000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (2353964319/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs18r; exact hs18r
  have hr18 : (-324058937/2000000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-1585900563/10000000000) := imul_px (-324058937/2000000000) (-1585900563/10000000000) hp18 hc18 (by norm_num)
  have hi18 : (101912111/1250000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (855885469/10000000000) := imul_nn (101912111/1250000000) (855885469/10000000000) hp18 hs18 (by norm_num)
  have hS18 : (790806949/10000000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (1441162279/10000000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (791946773/2500000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (1932051639/5000000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (730129/4194304) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (1477153/8388608) := rpow_mid 19 (by norm_num) rp91 rp92 h1 h2
  have hx19r : (84184454853320781909/2048000000000000000) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (21056051194898015653/512000000000000000) := imul_nn (84184454853320781909/2048000000000000000) (21056051194898015653/512000000000000000) hT hL19 (by norm_num)
  have hx19 := ared 6 (893013/262144) (898219/262144) hx19r (by norm_num)
  have hd19 := dtrig _ (6997/2048) (2603/262144) (by norm_num) hx19
  have hc19r : (-9651448129/10000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9597063251/10000000000) := cos_encl2 _ (6997/2048) (isub (-9651448129/10000000000) (-9597063251/10000000000) (imul_py (-962449293/1000000000) (-192480369/200000000) pt146.1 hd19.1 (by norm_num)) (imul_nx (-26955199/10000000000) (26955199/10000000000) pt146.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19r : (-2810183147/10000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-261891349/1000000000) := sin_encl2 _ (6997/2048) (iadd (-2810183147/10000000000) (-261891349/1000000000) (imul_py (-2714615233/10000000000) (-678620351/2500000000) pt146.2 hd19.1 (by norm_num)) (imul_nx (-47783957/5000000000) (47783957/5000000000) pt146.1 hd19.2 (by norm_num)) (by norm_num))
  have hc19 : (-9651448129/10000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-9597063251/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc19r; exact hc19r
  have hs19 : (-2810183147/10000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-261891349/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs19r; exact hs19r
  have hr19 : (-1699526973/10000000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-1670621441/10000000000) := imul_px (-1699526973/10000000000) (-1670621441/10000000000) hp19 hc19 (by norm_num)
  have hi19 : (-247423081/5000000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-455890819/10000000000) := imul_px (-247423081/5000000000) (-455890819/10000000000) hp19 hs19 (by norm_num)
  have hS19 : (-113590003/1250000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (-114729581/5000000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (267294093/1000000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (3408212459/10000000000) := SI_step 18 hI18 hi19 (by norm_num)
  have hL20 := logb20
  have hp20 : (2832911/16777216) ≤ (((20:ℕ)):ℝ)^(-σ) ∧ (((20:ℕ)):ℝ)^(-σ) ≤ (1433131/8388608) := rpow_mid 20 (by norm_num) rp93 rp94 h1 h2
  have hx20r : (85650981433155223959/2048000000000000000) ≤ t * Real.log (((20:ℕ)):ℝ) ∧ t * Real.log (((20:ℕ)):ℝ) ≤ (171382847637801530383/4096000000000000000) := imul_nn (85650981433155223959/2048000000000000000) (171382847637801530383/4096000000000000000) hT hL20 (by norm_num)
  have hx20 := ared 6 (2161239/524288) (2171817/524288) hx20r (by norm_num)
  have hd20 := dtrig _ (8463/2048) (5289/524288) (by norm_num) hx20
  have hc20r : (-5565159559/10000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2698061843/5000000000) := cos_encl2 _ (8463/2048) (isub (-5565159559/10000000000) (-2698061843/5000000000) (imul_py (-685097633/1250000000) (-5480502181/10000000000) pt149.1 hd20.1 (by norm_num)) (imul_nx (-16875699/2000000000) (16875699/2000000000) pt149.2 hd20.2 (by norm_num)) (by norm_num))
  have hs20r : (-1052445189/1250000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8308556029/10000000000) := sin_encl2 _ (8463/2048) (iadd (-1052445189/1250000000) (-8308556029/10000000000) (imul_py (-8364271573/10000000000) (-522740373/625000000) pt149.2 hd20.1 (by norm_num)) (imul_nx (-55289939/10000000000) (55289939/10000000000) pt149.1 hd20.2 (by norm_num)) (by norm_num))
  have hc20 : (-5565159559/10000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ≤ (-2698061843/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc20r; exact hc20r
  have hs20 : (-1052445189/1250000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ≤ (-8308556029/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs20r; exact hs20r
  have hr20 : (-95076593/1000000000) ≤ rr 20 σ t ∧ rr 20 σ t ≤ (-911160597/10000000000) := imul_px (-95076593/1000000000) (-911160597/10000000000) hp20 hc20 (by norm_num)
  have hi20 : (-1438419177/10000000000) ≤ ii 20 σ t ∧ ii 20 σ t ≤ (-87683647/625000000) := imul_px (-1438419177/10000000000) (-87683647/625000000) hp20 hs20 (by norm_num)
  have hS20 : (-929742977/5000000000) ≤ SR 20 σ t ∧ SR 20 σ t ≤ (-1140619759/10000000000) := SR_step 19 hS19 hr20 (by norm_num)
  have hI20 : (1234521753/10000000000) ≤ SI 20 σ t ∧ SI 20 σ t ≤ (2005274107/10000000000) := SI_step 19 hI19 hi20 (by norm_num)
  have hL21 := logb21
  have hp21 : (2752021/16777216) ≤ (((21:ℕ)):ℝ)^(-σ) ∧ (((21:ℕ)):ℝ)^(-σ) ≤ (2784951/16777216) := rpow_mid 21 (by norm_num) rp240 rp241 h1 h2
  have hx21r : (87045941016923454271/2048000000000000000) ≤ t * Real.log (((21:ℕ)):ℝ) ∧ t * Real.log (((21:ℕ)):ℝ) ≤ (1088588025873566393/25600000000000000) := imul_nn (87045941016923454271/2048000000000000000) (1088588025873566393/25600000000000000) hT hL21 (by norm_num)
  have hx21 := ared 6 (5037133/1048576) (5058483/1048576) hx21r (by norm_num)
  have hd21 := dtrig _ (9859/2048) (10675/1048576) (by norm_num) hx21
  have hc21r : (456340143/5000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1115292819/10000000000) := cos_encl2 _ (9859/2048) (isub (456340143/5000000000) (1115292819/10000000000) (imul_nn (506980139/5000000000) (1014012827/10000000000) pt152.1 hd21.1 (by norm_num)) (imul_nx (-12659999/1250000000) (12659999/1250000000) pt152.2 hd21.2 (by norm_num)) (by norm_num))
  have hs21r : (-1244847399/1250000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9937617389/10000000000) := sin_encl2 _ (9859/2048) (iadd (-1244847399/1250000000) (-9937617389/10000000000) (imul_py (-9948456061/10000000000) (-248698513/250000000) pt152.2 hd21.1 (by norm_num)) (imul_px (-10323131/10000000000) (10323131/10000000000) pt152.1 hd21.2 (by norm_num)) (by norm_num))
  have hc21 : (456340143/5000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ≤ (1115292819/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc21r; exact hc21r
  have hs21 : (-1244847399/1250000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ≤ (-9937617389/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs21r; exact hs21r
  have hr21 : (149709899/10000000000) ≤ rr 21 σ t ∧ rr 21 σ t ≤ (46283541/2500000000) := imul_nn (149709899/10000000000) (46283541/2500000000) hp21 hc21 (by norm_num)
  have hi21 : (-1653117661/10000000000) ≤ ii 21 σ t ∧ ii 21 σ t ≤ (-1630099519/10000000000) := imul_px (-1653117661/10000000000) (-1630099519/10000000000) hp21 hs21 (by norm_num)
  have hS21 : (-341955211/2000000000) ≤ SR 21 σ t ∧ SR 21 σ t ≤ (-191097119/2000000000) := SR_step 20 hS20 hr21 (by norm_num)
  have hI21 : (-104648977/2500000000) ≤ SI 21 σ t ∧ SI 21 σ t ≤ (93793647/2500000000) := SI_step 20 hI20 hi21 (by norm_num)
  have e1 := imul_nx (194083011/5000000000) (87659417/1250000000) hM hS21 (by norm_num)
  have e2 := imul_px (-5846546217/10000000000) (5240078859/10000000000) hT hI21 (by norm_num)
  have e3 := icmul (3143907879/10000000000) (971954361/2500000000) (((21:ℕ)):ℝ) (by positivity) hr21 (by norm_num)
  have hPR : (-578618079/2500000000) ≤ PRe 21 σ t ∧ PRe 21 σ t ≤ (9829171639/10000000000) := iadd (-578618079/2500000000) (9829171639/10000000000) (iadd (-1091676039/2000000000) (1188270839/2000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-746266009/312500000) (-104211001/78125000) hT hS21 (by norm_num)
  have f2 := imul_nx (-153880203/10000000000) (670663/39062500) hM hI21 (by norm_num)
  have f3 := icmul (-34715470881/10000000000) (-34232089899/10000000000) (((21:ℕ)):ℝ) (by positivity) hi21 (by norm_num)
  have hPI : (10179887883/10000000000) ≤ PIm 21 σ t ∧ PIm 21 σ t ≤ (5382585739/2500000000) := isub (10179887883/10000000000) (5382585739/2500000000) (isub (-751631313/312500000) (-527405117/400000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (151/256) ≤ σ ∧ σ ≤ (19/32) := ⟨h1, h2⟩
  have h2s : (23/128) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (3/16) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-15186787/2000000000) (-30409823/5000000000) hM hr21 (by norm_num)
  have u2 := imul_px (-923566487/400000000) (-5689230389/2500000000) hT hi21 (by norm_num)
  have hY := iadd (-2316509611/1000000000) (-11408870601/5000000000) u1 u2 (by norm_num)
  have v1 := imul_nn (1045008721/5000000000) (1292888231/5000000000) hT hr21 (by norm_num)
  have v2 := imul_nx (662227929/10000000000) (678036541/10000000000) hM hi21 (by norm_num)
  have hYI := isub (1411980901/10000000000) (1923548533/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-487060547/2000000000) (-1198120117/5000000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-1953217650057/10000000000) (-975668832063/5000000000) hm hsq (by norm_num)
  have hwi := imul_nn (25085182189/10000000000) (5237640381/2000000000) hT h2s (by norm_num)
  have g1 := imul_py (-9040182919/2500000000) (-29213456461/10000000000) hw hr21 (by norm_num)
  have g2 := imul_px (-1082304477/2500000000) (-2044567171/5000000000) hwi hi21 (by norm_num)
  have hZ := iadd (-2530621849/625000000) (-33302590803/10000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (375550009/10000000000) (484833087/10000000000) hwi hr21 (by norm_num)
  have g4 := imul_nx (318087458769/10000000000) (322889859309/10000000000) hw hi21 (by norm_num)
  have hZI := isub (-3225143093/100000000) (-158801312841/5000000000) g3 g4 (by norm_num)
  have hPR2 : (8933723881/10000000000) ≤ PRe2 21 σ t ∧ PRe2 21 σ t ≤ (5319891639/2500000000) := PRe2_encl 21 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (496143433/625000000) ≤ PIm2 21 σ t ∧ PIm2 21 σ t ≤ (19564024627/10000000000) := PIm2_encl 21 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (8933723881/10000000000)^2 ≤ PRe2 21 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (496143433/625000000)^2 ≤ PIm2 21 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 21 σ t (151/256) (19/32) (57209/4096) (2784951/16777216) (8933723881/10000000000) (496143433/625000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp21.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile8 (σ t : ℝ) (h1 : (75/128) ≤ σ) (h2 : σ ≤ (151/256)) (h3 : (57209/4096) ≤ t) (h4 : t ≤ (14309/1024)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (57209/4096) ≤ t ∧ t ≤ (14309/1024) := ⟨h3, h4⟩
  have hM : (-53/128) ≤ σ - 1 ∧ σ - 1 ≤ (-105/256) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11147029/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11177257/16777216) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2r : (19827128526300315963/2048000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (4959121503322486853/512000000000000000) := imul_nn (19827128526300315963/2048000000000000000) (4959121503322486853/512000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (3563091/1048576) (3568045/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (1741/512) (2477/1048576) (by norm_num) hx2
  have hc2r : (-386921137/400000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2415227641/2500000000) := cos_encl2 _ (1741/512) (isub (-386921137/400000000) (-2415227641/2500000000) (imul_py (-9666982981/10000000000) (-1208369501/1250000000) pt203.1 hd2.1 (by norm_num)) (imul_nx (-1511361/2500000000) (1511361/2500000000) pt203.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-322752903/1250000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-634086099/2500000000) := sin_encl2 _ (1741/512) (iadd (-322752903/1250000000) (-634086099/2500000000) (imul_py (-2559187381/10000000000) (-2559180239/10000000000) pt203.2 hd2.1 (by norm_num)) (imul_nx (-22835843/10000000000) (22835843/10000000000) pt203.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-386921137/400000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-2415227641/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-322752903/1250000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-634086099/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-1288866099/2000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-6418851031/10000000000) := imul_px (-1288866099/2000000000) (-6418851031/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (-1720186303/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-168518451/1000000000) := imul_px (-1720186303/10000000000) (-168518451/1000000000) hp2 hs2 (by norm_num)
  have hS2 : (711133901/2000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (3581148969/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-1720186303/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-168518451/1000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (8775923/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4406835/8388608) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3r : (31425255211180293101/2048000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (15720043238564706691/1024000000000000000) := imul_nn (31425255211180293101/2048000000000000000) (15720043238564706691/1024000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (1456467/524288) (1460397/524288) hx3r (by norm_num)
  have hd3 := dtrig _ (5697/2048) (1965/524288) (by norm_num) hx3
  have hc3r : (-4686339533/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-934621749/1000000000) := cos_encl2 _ (5697/2048) (isub (-4686339533/5000000000) (-934621749/1000000000) (imul_py (-9359481147/10000000000) (-9359415409/10000000000) pt204.1 hd3.1 (by norm_num)) (imul_px (-13197919/10000000000) (13197919/10000000000) pt204.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (1743137931/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (1778229073/5000000000) := sin_encl2 _ (5697/2048) (iadd (1743137931/5000000000) (1778229073/5000000000) (imul_nn (3521354637/10000000000) (3521379371/10000000000) pt204.2 hd3.1 (by norm_num)) (imul_nx (-1403151/400000000) (1403151/400000000) pt204.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-4686339533/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-934621749/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (1743137931/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (1778229073/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-4923802633/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-24444367/50000000) := imul_px (-4923802633/10000000000) (-24444367/50000000) hp3 hc3 (by norm_num)
  have hi3 : (227952663/1250000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (934167161/5000000000) := imul_nn (227952663/1250000000) (934167161/5000000000) hp3 hs3 (by norm_num)
  have hS3 : (-171016641/1250000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-1307724431/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (103435001/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (45787453/2500000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (7406251/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (7446471/16777216) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4r : (39654257052627234111/2048000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (991824300663862051/51200000000000000) := imul_nn (39654257052627234111/2048000000000000000) (991824300663862051/51200000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (537785/1048576) (547655/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (265/512) (4935/1048576) (by norm_num) hx4
  have hc4r : (8666817807/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (8713486247/10000000000) := cos_encl2 _ (265/512) (isub (8666817807/10000000000) (8713486247/10000000000) (imul_nn (271565747/312500000) (173804003/200000000) pt205.1 hd4.1 (by norm_num)) (imul_px (-23286097/10000000000) (23286097/10000000000) pt205.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (39254521/80000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4988668741/10000000000) := sin_encl2 _ (265/512) (iadd (39254521/80000000) (4988668741/10000000000) (imul_nn (2473857267/5000000000) (1236942333/2500000000) pt205.2 hd4.1 (by norm_num)) (imul_px (-40899409/10000000000) (40899409/10000000000) pt205.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (8666817807/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (8713486247/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (39254521/80000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (4988668741/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (3825940373/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (773486169/2000000000) := imul_nn (3825940373/10000000000) (773486169/2000000000) hp4 hc4 (by norm_num)
  have hi4 : (108304931/500000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (110709599/500000000) := imul_nn (108304931/500000000) (110709599/500000000) hp4 hs4 (by norm_num)
  have hS4 : (491561449/2000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (1279853207/5000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (2269533621/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (74916931/312500000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (6492869/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3266911/8388608) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5r : (92074333532389050903/4096000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (2302944708903227191/102400000000000000) := imul_nn (92074333532389050903/4096000000000000000) (2302944708903227191/102400000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (1902845/524288) (1908483/524288) hx5r (by norm_num)
  have hd5 := dtrig _ (1861/512) (2819/524288) (by norm_num) hx5
  have hc5r : (-8833806461/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4391384477/5000000000) := cos_encl2 _ (1861/512) (isub (-8833806461/10000000000) (-4391384477/5000000000) (imul_py (-8808351371/10000000000) (-2202056011/2500000000) pt206.1 hd5.1 (by norm_num)) (imul_nx (-2545509/1000000000) (2545509/1000000000) pt206.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-4781592197/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1171700499/2500000000) := sin_encl2 _ (1861/512) (iadd (-4781592197/10000000000) (-1171700499/2500000000) (imul_py (-2367115657/5000000000) (-4734162879/10000000000) pt206.2 hd5.1 (by norm_num)) (imul_nx (-47360883/10000000000) (47360883/10000000000) pt206.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-8833806461/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-4391384477/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-4781592197/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-1171700499/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-1720145911/5000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-3398976819/10000000000) := imul_px (-1720145911/5000000000) (-3398976819/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (-1862172621/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-181381651/1000000000) := imul_px (-1862172621/10000000000) (-181381651/1000000000) hp5 hs5 (by norm_num)
  have hS5 : (-982484577/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-167854081/2000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (407361/10000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (291762641/5000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (5830853/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (5871811/16777216) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6r : (102504767475014365289/4096000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (5127657249039394801/204800000000000000) := imul_nn (102504767475014365289/4096000000000000000) (5127657249039394801/204800000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (3238013/524288) (3244419/524288) hx6r (by norm_num)
  have hd6 := dtrig _ (12661/2048) (3203/524288) (by norm_num) hx6
  have hc6r : (2485658131/2500000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9955144733/10000000000) := cos_encl2 _ (12661/2048) (isub (2485658131/2500000000) (9955144733/10000000000) (imul_nn (9948795797/10000000000) (497449073/500000000) pt207.1 hd6.1 (by norm_num)) (imul_nx (-6163273/10000000000) (6163273/10000000000) pt207.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-534812767/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-23701133/250000000) := sin_encl2 _ (12661/2048) (iadd (-534812767/5000000000) (-23701133/250000000) (imul_py (-1008844841/10000000000) (-1008826013/10000000000) pt207.2 hd6.1 (by norm_num)) (imul_px (-60780693/10000000000) (60780693/10000000000) pt207.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (2485658131/2500000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (9955144733/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-534812767/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-23701133/250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (691104277/2000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (3484173319/10000000000) := imul_nn (691104277/2000000000) (3484173319/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (-46794407/1250000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-82372321/2500000000) := imul_px (-46794407/1250000000) (-82372321/2500000000) hp6 hs6 (by norm_num)
  have hS6 : (309129601/1250000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (1322451457/5000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (2062859/625000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (127017999/5000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (665509/2097152) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (1341175/4194304) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7r : (111323573717251968211/4096000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (6961007080711305759/256000000000000000) := imul_nn (111323573717251968211/4096000000000000000) (6961007080711305759/256000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (1072585/524288) (1079351/524288) hx7r (by norm_num)
  have hd7 := dtrig _ (4203/2048) (3383/524288) (by norm_num) hx7
  have hc7r : (-1171959221/2500000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4573359231/10000000000) := cos_encl2 _ (4203/2048) (isub (-1171959221/2500000000) (-4573359231/10000000000) (imul_py (-2315323129/5000000000) (-4630549857/10000000000) pt208.1 hd7.1 (by norm_num)) (imul_px (-28595313/5000000000) (28595313/5000000000) pt208.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (2208295287/2500000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (1111640589/1250000000) := sin_encl2 _ (4203/2048) (iadd (2208295287/2500000000) (1111640589/1250000000) (imul_nn (8863060673/10000000000) (8863245187/10000000000) pt208.2 hd7.1 (by norm_num)) (imul_nx (-1195181/400000000) (1195181/400000000) pt208.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-1171959221/2500000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-4573359231/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (2208295287/2500000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (1111640589/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-374746897/2500000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-1451307167/10000000000) := imul_px (-374746897/2500000000) (-1451307167/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (560623317/2000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (710918697/2500000000) := imul_nn (560623317/2000000000) (710918697/2500000000) hp7 hs7 (by norm_num)
  have hS7 : (48702461/500000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (1193595747/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (2836122329/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (1548855393/5000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (2460411/8388608) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (4960961/16777216) := rpow_mid 8 (by norm_num) rp19 rp20 h1 h2
  have hx8r : (118962771157908247309/4096000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (29754729019909522643/1024000000000000000) := imul_nn (118962771157908247309/4096000000000000000) (29754729019909522643/1024000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (4100877/1048576) (4115699/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (1003/256) (7411/1048576) (by norm_num) hx8
  have hc8r : (-1436819589/2000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1771218371/2500000000) := cos_encl2 _ (1003/256) (isub (-1436819589/2000000000) (-1771218371/2500000000) (imul_py (-1783643703/2500000000) (-7134396617/10000000000) pt209.1 hd8.1 (by norm_num)) (imul_nx (-49523133/10000000000) (49523133/10000000000) pt209.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-7057410143/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1391277069/2000000000) := sin_encl2 _ (1003/256) (iadd (-7057410143/10000000000) (-1391277069/2000000000) (imul_py (-218968289/312500000) (-10948141/15625000) pt209.2 hd8.1 (by norm_num)) (imul_nx (-10084979/2000000000) (10084979/2000000000) pt209.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-1436819589/2000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-1771218371/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-7057410143/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-1391277069/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-132769457/625000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-41560413/200000000) := imul_px (-132769457/625000000) (-41560413/200000000) hp8 hc8 (by norm_num)
  have hi8 : (-417370039/2000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-408066917/2000000000) := imul_px (-417370039/2000000000) (-408066917/2000000000) hp8 hs8 (by norm_num)
  have hS8 : (-287565523/2500000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-884424903/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (374636067/5000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (1057376201/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (143455/524288) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (4630135/16777216) := rpow_mid 9 (by norm_num) rp22 rp23 h1 h2
  have hx9r : (31425255211193565589/1024000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (31440086477116721299/1024000000000000000) := imul_nn (31425255211193565589/1024000000000000000) (31440086477116721299/1024000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (5825367/1048576) (5841065/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (11393/2048) (7849/1048576) (by norm_num) hx9
  have hc9r : (18667947/25000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (7566126587/10000000000) := cos_encl2 _ (11393/2048) (isub (18667947/25000000) (7566126587/10000000000) (imul_nn (37582737/50000000) (7516757987/10000000000) pt210.1 hd9.1 (by norm_num)) (imul_nx (-246843/50000000) (246843/50000000) pt210.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-6651593707/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-817359651/1250000000) := sin_encl2 _ (11393/2048) (iadd (-6651593707/10000000000) (-817359651/1250000000) (imul_py (-1648831961/2500000000) (-6595143071/10000000000) pt210.2 hd9.1 (by norm_num)) (imul_px (-56265863/10000000000) (56265863/10000000000) pt210.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (18667947/25000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (7566126587/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-6651593707/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-817359651/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (2043159741/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (1044040547/5000000000) := imul_nn (2043159741/10000000000) (1044040547/5000000000) hp9 hc9 (by norm_num)
  have hi9 : (-458922637/2500000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-447289767/2500000000) := imul_px (-458922637/2500000000) (-447289767/2500000000) hp9 hs9 (by norm_num)
  have hS9 : (892897649/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (1203656191/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-543209207/5000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-731782867/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2156979/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (1088235/4194304) := rpow_mid 10 (by norm_num) rp25 rp26 h1 h2
  have hx10r : (13172859058504282999/409600000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (16473845047832283921/512000000000000000) := imul_nn (13172859058504282999/409600000000000000) (16473845047832283921/512000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (780505/1048576) (796455/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (385/512) (7975/1048576) (by norm_num) hx10
  have hc10r : (3625699631/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (7355512471/10000000000) := cos_encl2 _ (385/512) (isub (3625699631/5000000000) (7355512471/10000000000) (imul_nn (912918781/1250000000) (1460712297/2000000000) pt211.1 hd10.1 (by norm_num)) (imul_px (-25975493/5000000000) (25975493/5000000000) pt211.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (423432513/625000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (6886213011/10000000000) := sin_encl2 _ (385/512) (iadd (423432513/625000000) (6886213011/10000000000) (imul_nn (683046783/1000000000) (6830665389/10000000000) pt211.2 hd10.1 (by norm_num)) (imul_px (-27773811/5000000000) (27773811/5000000000) pt211.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (3625699631/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (7355512471/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (423432513/625000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (6886213011/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (1864566317/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (1908427743/10000000000) := imul_nn (1864566317/10000000000) (1908427743/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (108878021/625000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (446666361/2500000000) := imul_nn (108878021/625000000) (446666361/2500000000) hp10 hs10 (by norm_num)
  have hS10 : (1378731983/5000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (1556041967/5000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (327814961/5000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (1054882577/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (2039063/8388608) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (2058255/8388608) := rpow_mid 11 (by norm_num) rp28 rp29 h1 h2
  have hx11r : (68590595330734200853/2048000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (34311483458484654267/1024000000000000000) := imul_nn (68590595330734200853/2048000000000000000) (34311483458484654267/1024000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (1088197/524288) (1096507/524288) hx11r (by norm_num)
  have hd11 := dtrig _ (4267/2048) (4155/524288) (by norm_num) hx11
  have hc11r : (-4974377313/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4836102079/10000000000) := cos_encl2 _ (4267/2048) (isub (-4974377313/10000000000) (-4836102079/10000000000) (imul_py (-2452658359/5000000000) (-2452581337/5000000000) pt212.1 hd11.1 (by norm_num)) (imul_px (-13812119/2000000000) (13812119/2000000000) pt212.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (67774103/78125000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (8753108439/10000000000) := sin_encl2 _ (4267/2048) (iadd (67774103/78125000) (8753108439/10000000000) (imul_nn (544622499/625000000) (8714233639/10000000000) pt212.2 hd11.1 (by norm_num)) (imul_nx (-97187/25000000) (97187/25000000) pt212.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-4974377313/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-4836102079/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (67774103/78125000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (8753108439/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-1220528719/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-1175536729/10000000000) := imul_px (-1220528719/10000000000) (-1175536729/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (2108698513/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (536922491/2500000000) := imul_nn (2108698513/10000000000) (536922491/2500000000) hp11 hs11 (by norm_num)
  have hS11 : (1536935247/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (387309441/2000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (552865687/2000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (3202572541/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (484263/2097152) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (3911897/16777216) := rpow_mid 12 (by norm_num) rp31 rp32 h1 h2
  have hx12r : (142159024527668087167/4096000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (35556529251829269937/1024000000000000000) := imul_nn (142159024527668087167/4096000000000000000) (35556529251829269937/1024000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (3450237/1048576) (3467907/1048576) hx12r (by norm_num)
  have hd12 := dtrig _ (1689/512) (8835/1048576) (by norm_num) hx12
  have hc12r : (-9889833189/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9863095227/10000000000) := cos_encl2 _ (1689/512) (isub (-9889833189/10000000000) (-9863095227/10000000000) (imul_py (-9876639501/10000000000) (-1975257783/2000000000) pt213.1 hd12.1 (by norm_num)) (imul_nx (-1649211/1250000000) (1649211/1250000000) pt213.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-1649101559/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-741305261/5000000000) := sin_encl2 _ (1689/512) (iadd (-1649101559/10000000000) (-741305261/5000000000) (imul_py (-1565883833/10000000000) (-195728531/1250000000) pt213.2 hd12.1 (by norm_num)) (imul_nx (-41608863/5000000000) (41608863/5000000000) pt213.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-9889833189/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-9863095227/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-1649101559/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-741305261/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-2305985021/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-2277532617/10000000000) := imul_px (-2305985021/10000000000) (-2277532617/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (-76903289/2000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-85589101/2500000000) := imul_px (-76903289/2000000000) (-85589101/2500000000) hp12 hs12 (by norm_num)
  have hS12 : (-384524887/5000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-85246353/2500000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (237981199/1000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (2860216137/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (461931/2097152) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (3732665/16777216) := rpow_mid 13 (by norm_num) rp34 rp35 h1 h2
  have hx13r : (146738187790963408191/4096000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (3670186035592991087/102400000000000000) := imul_nn (146738187790963408191/4096000000000000000) (3670186035592991087/102400000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (4622985/1048576) (4641143/1048576) hx13r (by norm_num)
  have hd13 := dtrig _ (9047/2048) (9079/1048576) (by norm_num) hx13
  have hc13r : (-1494684637/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-282356803/1000000000) := cos_encl2 _ (9047/2048) (isub (-1494684637/5000000000) (-282356803/1000000000) (imul_py (-2906523127/10000000000) (-2906414177/10000000000) pt214.1 hd13.1 (by norm_num)) (imul_nx (-82846147/10000000000) (82846147/10000000000) pt214.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-2398363311/2500000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9542762851/10000000000) := sin_encl2 _ (9047/2048) (iadd (-2398363311/2500000000) (-9542762851/10000000000) (imul_py (-9568287377/10000000000) (-4783964359/5000000000) pt214.2 hd13.1 (by norm_num)) (imul_nx (-25165867/10000000000) (25165867/10000000000) pt214.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-1494684637/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-282356803/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-2398363311/2500000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-9542762851/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-332543673/5000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-124387131/2000000000) := imul_px (-332543673/5000000000) (-124387131/2000000000) hp13 hc13 (by norm_num)
  have hi13 : (-266798937/1250000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-525486229/2500000000) := imul_px (-266798937/1250000000) (-525486229/2500000000) hp13 hs13 (by norm_num)
  have hS13 : (-8963357/62500000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-962921067/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (122710247/5000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (758271221/10000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (221087/1048576) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (3574051/16777216) := rpow_mid 14 (by norm_num) rp37 rp38 h1 h2
  have hx14r : (1887222884623820411/51200000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (4720283916184689871/128000000000000000) := imul_nn (1887222884623820411/51200000000000000) (4720283916184689871/128000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (2854167/524288) (2863337/524288) hx14r (by norm_num)
  have hd14 := dtrig _ (11167/2048) (4585/524288) (by norm_num) hx14
  have hc14r : (1669971143/2500000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (3404637137/5000000000) := cos_encl2 _ (11167/2048) (isub (1669971143/2500000000) (3404637137/5000000000) (imul_nn (3372225233/5000000000) (337235419/500000000) pt215.1 hd14.1 (by norm_num)) (imul_nx (-32282947/5000000000) (32282947/5000000000) pt215.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-7441998671/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7323748789/10000000000) := sin_encl2 _ (11167/2048) (iadd (-7441998671/10000000000) (-7323748789/10000000000) (imul_py (-7383014891/10000000000) (-7382732569/10000000000) pt215.2 hd14.1 (by norm_num)) (imul_px (-2949189/500000000) (2949189/500000000) pt215.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (1669971143/2500000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (3404637137/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-7441998671/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-7323748789/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (1408420219/10000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (1450579973/10000000000) := imul_nn (1408420219/10000000000) (1450579973/10000000000) hp14 hc14 (by norm_num)
  have hi14 : (-1585369277/10000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-772087883/5000000000) := imul_px (-1585369277/10000000000) (-772087883/5000000000) hp14 hs14 (by norm_num)
  have hS14 : (-25716901/10000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (243829453/5000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-1339948783/10000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (-157180909/2000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (3396327/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (1716225/8388608) := rpow_mid 15 (by norm_num) rp40 rp41 h1 h2
  have hx15r : (154924843954802612639/4096000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (151365196592126231/4000000000000000) := imul_nn (154924843954802612639/4096000000000000000) (151365196592126231/4000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 6 (130371/1048576) (149181/1048576) hx15r (by norm_num)
  have hd15 := dtrig _ (273/2048) (9405/1048576) (by norm_num) hx15
  have hc15r : (1979793307/2000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (992320677/1000000000) := cos_encl2 _ (273/2048) (isub (1979793307/2000000000) (992320677/1000000000) (imul_nn (1982177463/2000000000) (991128599/1000000000) pt216.1 hd15.1 (by norm_num)) (imul_px (-596039/500000000) (596039/500000000) pt216.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (248022553/2000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1417960961/10000000000) := sin_encl2 _ (273/2048) (iadd (248022553/2000000000) (1417960961/10000000000) (imul_nn (332252533/2500000000) (664531797/5000000000) pt216.2 hd15.1 (by norm_num)) (imul_px (-88897367/10000000000) (88897367/10000000000) pt216.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (1979793307/2000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (992320677/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (248022553/2000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (1417960961/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (400783149/2000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (1015094253/5000000000) := imul_nn (400783149/2000000000) (1015094253/5000000000) hp15 hc15 (by norm_num)
  have hi15 : (251044539/10000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (290100581/10000000000) := imul_nn (251044539/10000000000) (290100581/10000000000) hp15 hs15 (by norm_num)
  have hS15 : (494549711/2500000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (629461853/2500000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-272226061/2500000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-123950991/2500000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (3269467/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (1652537/8388608) := rpow_mid 16 (by norm_num) rp43 rp44 h1 h2
  have hx16r : (79308514105280955989/2048000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (9918243006635458221/256000000000000000) := imul_nn (79308514105280955989/2048000000000000000) (9918243006635458221/256000000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (268777/262144) (273687/262144) hx16r (by norm_num)
  have hd16 := dtrig _ (2119/2048) (2455/262144) (by norm_num) hx16
  have hc16r : (5027379119/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (5188624991/10000000000) := cos_encl2 _ (2119/2048) (isub (5027379119/10000000000) (5188624991/10000000000) (imul_nn (5107890053/10000000000) (5108114057/10000000000) pt217.1 hd16.1 (by norm_num)) (imul_px (-40255467/5000000000) (40255467/5000000000) pt217.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (8548713083/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (2161191473/2500000000) := sin_encl2 _ (2119/2048) (iadd (8548713083/10000000000) (2161191473/2500000000) (imul_nn (8596550989/10000000000) (4298463993/5000000000) pt217.2 hd16.1 (by norm_num)) (imul_px (-23918953/5000000000) (23918953/5000000000) pt217.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (5027379119/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (5188624991/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (8548713083/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (2161191473/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (244928153/2500000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (102214751/1000000000) := imul_nn (244928153/2500000000) (102214751/1000000000) hp16 hc16 (by norm_num)
  have hi16 : (333186809/2000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (425749883/2500000000) := imul_nn (333186809/2000000000) (425749883/2500000000) hp16 hs16 (by norm_num)
  have hS16 : (92434733/312500000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (1769997461/5000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (577029801/10000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (75449723/625000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (3154619/16777216) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (3189731/16777216) := rpow_mid 17 (by norm_num) rp46 rp47 h1 h2
  have hx17r : (40521325550014571171/1024000000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (40540449740113201299/1024000000000000000) := imul_nn (40521325550014571171/1024000000000000000) (40540449740113201299/1024000000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (1963449/1048576) (1983047/1048576) hx17r (by norm_num)
  have hd17 := dtrig _ (1927/1024) (9799/1048576) (by norm_num) hx17
  have hc17r : (-787362921/2500000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-297138523/1000000000) := cos_encl2 _ (1927/1024) (isub (-787362921/2500000000) (-297138523/1000000000) (imul_py (-765121319/2500000000) (-1530175819/5000000000) pt218.1 hd17.1 (by norm_num)) (imul_px (-11120801/1250000000) (11120801/1250000000) pt218.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (9491143029/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (4774379767/5000000000) := sin_encl2 _ (1927/1024) (iadd (9491143029/10000000000) (4774379767/5000000000) (imul_nn (1189967929/1250000000) (9520159131/10000000000) pt218.2 hd17.1 (by norm_num)) (imul_nx (-28600403/10000000000) (28600403/10000000000) pt218.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (-787362921/2500000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-297138523/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (9491143029/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (4774379767/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (-14969563/250000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-558709401/10000000000) := imul_px (-14969563/250000000) (-558709401/10000000000) hp17 hc17 (by norm_num)
  have hi17 : (17846191/100000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (1815436739/10000000000) := imul_nn (17846191/100000000) (1815436739/10000000000) hp17 hs17 (by norm_num)
  have hS17 : (294891117/1250000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (2981285521/10000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (2361648901/10000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (3022632307/10000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (762509/4194304) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (24099/131072) := rpow_mid 18 (by norm_num) rp49 rp50 h1 h2
  have hx18r : (20669409737178483727/512000000000000000) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (2067916474187451577/51200000000000000) := imul_nn (20669409737178483727/512000000000000000) (2067916474187451577/51200000000000000) hT hL18 (by norm_num)
  have hx18 := ared 6 (1400091/524288) (1410277/524288) hx18r (by norm_num)
  have hd18 := dtrig _ (5489/2048) (5093/524288) (by norm_num) hx18
  have hc18r : (-4498737387/5000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8910554357/10000000000) := cos_encl2 _ (5489/2048) (isub (-4498737387/5000000000) (-8910554357/10000000000) (imul_py (-4477112903/5000000000) (-358152133/400000000) pt219.1 hd18.1 (by norm_num)) (imul_px (-5406121/1250000000) (5406121/1250000000) pt219.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18r : (4364979983/10000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (4539155013/10000000000) := sin_encl2 _ (5489/2048) (iadd (4364979983/10000000000) (4539155013/10000000000) (imul_nn (2225981233/5000000000) (445217253/1000000000) pt219.2 hd18.1 (by norm_num)) (imul_nx (-86982483/10000000000) (86982483/10000000000) pt219.1 hd18.2 (by norm_num)) (by norm_num))
  have hc18 : (-4498737387/5000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-8910554357/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc18r; exact hc18r
  have hs18 : (4364979983/10000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (4539155013/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs18r; exact hs18r
  have hr18 : (-10339267/62500000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-809952961/5000000000) := imul_px (-10339267/62500000) (-809952961/5000000000) hp18 hc18 (by norm_num)
  have hi18 : (49596079/625000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (26080393/312500000) := imul_nn (49596079/625000000) (26080393/312500000) hp18 hs18 (by norm_num)
  have hS18 : (88105777/1250000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (1361379599/10000000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (631037233/2000000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (3857204883/10000000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (2954301/16777216) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (2988481/16777216) := rpow_mid 19 (by norm_num) rp52 rp53 h1 h2
  have hx19r : (168448409559079032291/4096000000000000000) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (5266497169113176353/128000000000000000) := imul_nn (168448409559079032291/4096000000000000000) (5266497169113176353/128000000000000000) hT hL19 (by norm_num)
  have hx19 := ared 6 (1796047/524288) (1806385/524288) hx19r (by norm_num)
  have hd19 := dtrig _ (1759/512) (5169/524288) (by norm_num) hx19
  have hc19r : (-959962231/1000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-95420259/100000000) := cos_encl2 _ (1759/512) (isub (-959962231/1000000000) (-95420259/100000000) (imul_py (-4785528343/5000000000) (-2392647881/2500000000) pt220.1 hd19.1 (by norm_num)) (imul_nx (-3570703/1250000000) (3570703/1250000000) pt220.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19r : (-598350549/2000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1401444101/5000000000) := sin_encl2 _ (1759/512) (iadd (-598350549/2000000000) (-1401444101/5000000000) (imul_py (-1448695441/5000000000) (-579450013/2000000000) pt220.2 hd19.1 (by norm_num)) (imul_nx (-94361863/10000000000) (94361863/10000000000) pt220.1 hd19.2 (by norm_num)) (by norm_num))
  have hc19 : (-959962231/1000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-95420259/100000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc19r; exact hc19r
  have hs19 : (-598350549/2000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-1401444101/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs19r; exact hs19r
  have hr19 : (-427488817/2500000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-1680255929/10000000000) := imul_px (-427488817/2500000000) (-1680255929/10000000000) hp19 hc19 (by norm_num)
  have hi19 : (-66614123/1250000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-123390189/2500000000) := imul_px (-66614123/1250000000) (-123390189/2500000000) hp19 hs19 (by norm_num)
  have hS19 : (-251277263/2500000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (-31887633/1000000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (2622273181/10000000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (3363644127/10000000000) := SI_step 18 hI18 hi19 (by norm_num)
  have hL20 := logb20
  have hp20 : (2866257/16777216) ≤ (((20:ℕ)):ℝ)^(-σ) ∧ (((20:ℕ)):ℝ)^(-σ) ≤ (90625/524288) := rpow_mid 20 (by norm_num) rp55 rp56 h1 h2
  have hx20r : (171382847637696380241/4096000000000000000) ≤ t * Real.log (((20:ℕ)):ℝ) ∧ t * Real.log (((20:ℕ)):ℝ) ≤ (42865933102296878083/1024000000000000000) := imul_nn (171382847637696380241/4096000000000000000) (42865933102296878083/1024000000000000000) hT hL20 (by norm_num)
  have hx20 := ared 6 (1085905/262144) (1091119/262144) hx20r (by norm_num)
  have hd20 := dtrig _ (1063/256) (2607/262144) (by norm_num) hx20
  have hc20r : (-5396501609/10000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-5227726077/10000000000) := cos_encl2 _ (1063/256) (isub (-5396501609/10000000000) (-5227726077/10000000000) (imul_py (-5312245191/10000000000) (-1062396499/2000000000) pt221.1 hd20.1 (by norm_num)) (imul_nx (-42128209/5000000000) (42128209/5000000000) pt221.2 hd20.2 (by norm_num)) (by norm_num))
  have hs20r : (-341005627/400000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-168381241/200000000) := sin_encl2 _ (1063/256) (iadd (-341005627/400000000) (-168381241/200000000) (imul_py (-2118077711/2500000000) (-8471891881/10000000000) pt221.2 hd20.1 (by norm_num)) (imul_nx (-52829831/10000000000) (52829831/10000000000) pt221.1 hd20.2 (by norm_num)) (by norm_num))
  have hc20 : (-5396501609/10000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ≤ (-5227726077/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc20r; exact hc20r
  have hs20 : (-341005627/400000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ≤ (-168381241/200000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs20r; exact hs20r
  have hr20 : (-932804029/10000000000) ≤ rr 20 σ t ∧ rr 20 σ t ≤ (-446558191/5000000000) := imul_px (-932804029/10000000000) (-446558191/5000000000) hp20 hc20 (by norm_num)
  have hi20 : (-1473600147/10000000000) ≤ ii 20 σ t ∧ ii 20 σ t ≤ (-1438331337/10000000000) := imul_px (-1473600147/10000000000) (-1438331337/10000000000) hp20 hs20 (by norm_num)
  have hS20 : (-1937913081/10000000000) ≤ SR 20 σ t ∧ SR 20 σ t ≤ (-151499089/1250000000) := SR_step 19 hS19 hr20 (by norm_num)
  have hI20 : (574336517/5000000000) ≤ SI 20 σ t ∧ SI 20 σ t ≤ (192531279/1000000000) := SI_step 19 hI19 hi20 (by norm_num)
  have hL21 := logb21
  have hp21 : (1392473/8388608) ≤ (((21:ℕ)):ℝ)^(-σ) ∧ (((21:ℕ)):ℝ)^(-σ) ≤ (2818269/16777216) := rpow_mid 21 (by norm_num) rp238 rp239 h1 h2
  have hx21r : (174174084139665415529/4096000000000000000) ≤ t * Real.log (((21:ℕ)):ℝ) ∧ t * Real.log (((21:ℕ)):ℝ) ≤ (272275447258733093/6400000000000000) := imul_nn (174174084139665415529/4096000000000000000) (272275447258733093/6400000000000000) hT hL21 (by norm_num)
  have hx21 := ared 6 (5058177/1048576) (5079423/1048576) hx21r (by norm_num)
  have hd21 := dtrig _ (2475/512) (10623/1048576) (by norm_num) hx21
  have hc21r : (556168357/5000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1313520557/10000000000) := cos_encl2 _ (2475/512) (isub (556168357/5000000000) (1313520557/10000000000) (imul_nn (151612189/1250000000) (1212959759/10000000000) pt222.1 hd21.1 (by norm_num)) (imul_nx (-50280399/5000000000) (50280399/5000000000) pt222.2 hd21.2 (by norm_num)) (by norm_num))
  have hs21r : (-2484613049/2500000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1239170763/1250000000) := sin_encl2 _ (2475/512) (iadd (-2484613049/2500000000) (-1239170763/1250000000) (imul_py (-9926163843/10000000000) (-9925654457/10000000000) pt222.2 hd21.1 (by norm_num)) (imul_px (-12288353/10000000000) (12288353/10000000000) pt222.1 hd21.2 (by norm_num)) (by norm_num))
  have hc21 : (556168357/5000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ≤ (1313520557/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc21r; exact hc21r
  have hs21 : (-2484613049/2500000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ≤ (-1239170763/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs21r; exact hs21r
  have hr21 : (18464313/1000000000) ≤ rr 21 σ t ∧ rr 21 σ t ≤ (220647709/10000000000) := imul_nn (18464313/1000000000) (220647709/10000000000) hp21 hc21 (by norm_num)
  have hi21 : (-417370077/2500000000) ≤ ii 21 σ t ∧ ii 21 σ t ≤ (-822788157/5000000000) := imul_px (-417370077/2500000000) (-822788157/5000000000) hp21 hs21 (by norm_num)
  have hS21 : (-1753269951/10000000000) ≤ SR 21 σ t ∧ SR 21 σ t ≤ (-991345003/10000000000) := SR_step 20 hS20 hr21 (by norm_num)
  have hI21 : (-260403637/5000000000) ≤ SI 21 σ t ∧ SI 21 σ t ≤ (69934119/2500000000) := SI_step 20 hI20 hi21 (by norm_num)
  have hL22 := logb22
  have hp22 : (2709567/16777216) ≤ (((22:ℕ)):ℝ)^(-σ) ∧ (((22:ℕ)):ℝ)^(-σ) ≤ (2742487/16777216) := rpow_mid 22 (by norm_num) rp242 rp243 h1 h2
  have hx22r : (176835447714121951957/4096000000000000000) ≤ t * Real.log (((22:ℕ)):ℝ) ∧ t * Real.log (((22:ℕ)):ℝ) ≤ (44229726465116978817/1024000000000000000) := imul_nn (176835447714121951957/4096000000000000000) (44229726465116978817/1024000000000000000) hT hL22 (by norm_num)
  have hx22 := ared 6 (2869743/524288) (2880529/524288) hx22r (by norm_num)
  have hd22 := dtrig _ (11231/2048) (5393/524288) (by norm_num) hx22
  have hc22r : (1724497201/2500000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (7045836337/10000000000) := cos_encl2 _ (11231/2048) (isub (1724497201/2500000000) (7045836337/10000000000) (imul_nn (6971728143/10000000000) (3486048499/5000000000) pt223.1 hd22.1 (by norm_num)) (imul_nx (-73739339/10000000000) (73739339/10000000000) pt223.2 hd22.2 (by norm_num)) (by norm_num))
  have hs22r : (-7240389663/10000000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-709657581/1000000000) := sin_encl2 _ (11231/2048) (iadd (-7240389663/10000000000) (-709657581/1000000000) (imul_py (-1792168091/2500000000) (-7168293109/10000000000) pt223.2 hd22.1 (by norm_num)) (imul_px (-71717299/10000000000) (71717299/10000000000) pt223.1 hd22.2 (by norm_num)) (by norm_num))
  have hc22 : (1724497201/2500000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ≤ (7045836337/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc22r; exact hc22r
  have hs22 : (-7240389663/10000000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ≤ (-709657581/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs22r; exact hs22r
  have hr22 : (557022179/5000000000) ≤ rr 22 σ t ∧ rr 22 σ t ≤ (57587369/500000000) := imul_nn (557022179/5000000000) (57587369/500000000) hp22 hc22 (by norm_num)
  have hi22 : (-73971877/625000000) ≤ ii 22 σ t ∧ ii 22 σ t ≤ (-1146116711/10000000000) := imul_px (-73971877/625000000) (-1146116711/10000000000) hp22 hs22 (by norm_num)
  have hS22 : (-639225593/10000000000) ≤ SR 22 σ t ∧ SR 22 σ t ≤ (160402377/10000000000) := SR_step 21 hS21 hr22 (by norm_num)
  have hI22 : (-852178653/5000000000) ≤ SI 22 σ t ∧ SI 22 σ t ≤ (-173276047/2000000000) := SI_step 21 hI21 hi22 (by norm_num)
  have hL23 := logb23
  have hp23 : (1319723/8388608) ≤ (((23:ℕ)):ℝ)^(-σ) ∧ (((23:ℕ)):ℝ)^(-σ) ≤ (1335989/8388608) := rpow_mid 23 (by norm_num) rp244 rp245 h1 h2
  have hx23r : (89689244299518368527/2048000000000000000) ≤ t * Real.log (((23:ℕ)):ℝ) ∧ t * Real.log (((23:ℕ)):ℝ) ≤ (44865786735743042523/1024000000000000000) := imul_nn (89689244299518368527/2048000000000000000) (44865786735743042523/1024000000000000000) hT hL23 (by norm_num)
  have hx23 := ared 6 (798813/131072) (801571/131072) hx23r (by norm_num)
  have hd23 := dtrig _ (12503/2048) (1379/131072) (by norm_num) hx23
  have hc23r : (4911220259/5000000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (9860284683/10000000000) := cos_encl2 _ (12503/2048) (isub (4911220259/5000000000) (9860284683/10000000000) (imul_nn (9841090257/10000000000) (76887773/78125000) pt224.1 hd23.1 (by norm_num)) (imul_nx (-18649739/10000000000) (18649739/10000000000) pt224.2 hd23.2 (by norm_num)) (by norm_num))
  have hs23r : (-1876174479/10000000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-333797993/2000000000) := sin_encl2 _ (12503/2048) (iadd (-1876174479/10000000000) (-333797993/2000000000) (imul_py (-443157819/2500000000) (-110783323/625000000) pt224.2 hd23.1 (by norm_num)) (imul_px (-103543203/10000000000) (103543203/10000000000) pt224.1 hd23.2 (by norm_num)) (by norm_num))
  have hc23 : (4911220259/5000000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ≤ (9860284683/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc23r; exact hc23r
  have hs23 : (-1876174479/10000000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ≤ (-333797993/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs23r; exact hs23r
  have hr23 : (1545298179/10000000000) ≤ rr 23 σ t ∧ rr 23 σ t ≤ (1570371613/10000000000) := imul_nn (1545298179/10000000000) (1570371613/10000000000) hp23 hc23 (by norm_num)
  have hi23 : (-149401931/5000000000) ≤ ii 23 σ t ∧ ii 23 σ t ≤ (-26257091/1000000000) := imul_px (-149401931/5000000000) (-26257091/1000000000) hp23 hs23 (by norm_num)
  have hS23 : (453036293/5000000000) ≤ SR 23 σ t ∧ SR 23 σ t ≤ (173077399/1000000000) := SR_step 22 hS22 hr23 (by norm_num)
  have hI23 : (-125197573/625000000) ≤ SI 23 σ t ∧ SI 23 σ t ≤ (-225790229/2000000000) := SI_step 22 hI22 hi23 (by norm_num)
  have e1 := imul_py (-358324303/5000000000) (-185815667/5000000000) hM hS23 (by norm_num)
  have e2 := imul_px (-13995719313/5000000000) (-7884053473/5000000000) hT hI23 (by norm_num)
  have e3 := icmul (35541858117/10000000000) (36118547099/10000000000) (((23:ℕ)):ℝ) (by positivity) hr23 (by norm_num)
  have hPR : (1366754177/2000000000) ≤ PRe 23 σ t ∧ PRe 23 σ t ≤ (19978808819/10000000000) := iadd (1366754177/2000000000) (19978808819/10000000000) (iadd (-448563863/156250000) (-403493457/250000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (12655152971/10000000000) (12092600109/5000000000) hT hS23 (by norm_num)
  have f2 := imul_nx (14470199/312500000) (414716961/5000000000) hM hI23 (by norm_num)
  have f3 := icmul (-3436244413/5000000000) (-603913093/1000000000) (((23:ℕ)):ℝ) (by positivity) hi23 (by norm_num)
  have hPI : (17864849979/10000000000) ≤ PIm 23 σ t ∧ PIm 23 σ t ≤ (7648660669/2500000000) := isub (17864849979/10000000000) (7648660669/2500000000) (isub (11825719049/10000000000) (474443077/200000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (75/128) ≤ σ ∧ σ ≤ (151/256) := ⟨h1, h2⟩
  have h2s : (11/64) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (23/128) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-650231997/10000000000) (-316906853/5000000000) hM hr23 (by norm_num)
  have u2 := imul_px (-4175375451/10000000000) (-3667338669/10000000000) hT hi23 (by norm_num)
  have hY := iadd (-603200931/1250000000) (-34409219/80000000) u1 u2 (by norm_num)
  have v1 := imul_nn (21583243047/10000000000) (219437963/100000000) hT hr23 (by norm_num)
  have v2 := imul_nx (107695099/10000000000) (4948939/400000000) hM hi23 (by norm_num)
  have hYI := isub (5364879893/2500000000) (21836101201/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-1221160889/5000000000) (-2403259277/10000000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-488766615391/2500000000) (-976592803299/5000000000) hm hsq (by norm_num)
  have hwi := imul_nn (4801170349/2000000000) (1255443573/500000000) hT h2s (by norm_num)
  have g1 := imul_py (-307018087277/10000000000) (-18864088507/625000000) hw hr23 (by norm_num)
  have g2 := imul_px (-750262777/10000000000) (-630323833/10000000000) hwi hi23 (by norm_num)
  have hZ := iadd (-153884175027/5000000000) (-60491147989/2000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (1854809949/5000000000) (1971512949/5000000000) hwi hr23 (by norm_num)
  have g4 := imul_nx (12821243053/2500000000) (58418140919/10000000000) hw hi23 (by norm_num)
  have hZI := isub (-54708521021/10000000000) (-23670973157/5000000000) g3 g4 (by norm_num)
  have hPR2 : (3934622177/5000000000) ≤ PRe2 23 σ t ∧ PRe2 23 σ t ≤ (21295758413/10000000000) := PRe2_encl 23 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (3374290049/5000000000) ≤ PIm2 23 σ t ∧ PIm2 23 σ t ≤ (196933541/100000000) := PIm2_encl 23 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (3934622177/5000000000)^2 ≤ PRe2 23 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (3374290049/5000000000)^2 ≤ PIm2 23 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 23 σ t (75/128) (151/256) (14309/1024) (1335989/8388608) (3934622177/5000000000) (3374290049/5000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp23.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile9 (σ t : ℝ) (h1 : (151/256) ≤ σ) (h2 : σ ≤ (19/32)) (h3 : (57209/4096) ≤ t) (h4 : t ≤ (14309/1024)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (57209/4096) ≤ t ∧ t ≤ (14309/1024) := ⟨h3, h4⟩
  have hM : (-105/256) ≤ σ - 1 ∧ σ - 1 ≤ (-13/32) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (1389611/2097152) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5573517/8388608) := rpow_mid 2 (by norm_num) rp57 rp58 h1 h2
  have hx2r : (19827128526300315963/2048000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (4959121503322486853/512000000000000000) := imul_nn (19827128526300315963/2048000000000000000) (4959121503322486853/512000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (3563091/1048576) (3568045/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (1741/512) (2477/1048576) (by norm_num) hx2
  have hc2r : (-386921137/400000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2415227641/2500000000) := cos_encl2 _ (1741/512) (isub (-386921137/400000000) (-2415227641/2500000000) (imul_py (-9666982981/10000000000) (-1208369501/1250000000) pt203.1 hd2.1 (by norm_num)) (imul_nx (-1511361/2500000000) (1511361/2500000000) pt203.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-322752903/1250000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-634086099/2500000000) := sin_encl2 _ (1741/512) (iadd (-322752903/1250000000) (-634086099/2500000000) (imul_py (-2559187381/10000000000) (-2559180239/10000000000) pt203.2 hd2.1 (by norm_num)) (imul_nx (-22835843/10000000000) (22835843/10000000000) pt203.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-386921137/400000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-2415227641/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-322752903/1250000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-634086099/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-16067263/25000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-25005839/39062500) := imul_px (-16067263/25000000) (-25005839/39062500) hp2 hc2 (by norm_num)
  have hi2 : (-857767483/5000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-1680627857/10000000000) := imul_px (-857767483/5000000000) (-1680627857/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (8932737/25000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (14056661/39062500) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-857767483/5000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-1680627857/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (4369171/8388608) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (1096991/2097152) := rpow_mid 3 (by norm_num) rp59 rp60 h1 h2
  have hx3r : (31425255211180293101/2048000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (15720043238564706691/1024000000000000000) := imul_nn (31425255211180293101/2048000000000000000) (15720043238564706691/1024000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (1456467/524288) (1460397/524288) hx3r (by norm_num)
  have hd3 := dtrig _ (5697/2048) (1965/524288) (by norm_num) hx3
  have hc3r : (-4686339533/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-934621749/1000000000) := cos_encl2 _ (5697/2048) (isub (-4686339533/5000000000) (-934621749/1000000000) (imul_py (-9359481147/10000000000) (-9359415409/10000000000) pt204.1 hd3.1 (by norm_num)) (imul_px (-13197919/10000000000) (13197919/10000000000) pt204.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (1743137931/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (1778229073/5000000000) := sin_encl2 _ (5697/2048) (iadd (1743137931/5000000000) (1778229073/5000000000) (imul_nn (3521354637/10000000000) (3521379371/10000000000) pt204.2 hd3.1 (by norm_num)) (imul_nx (-1403151/400000000) (1403151/400000000) pt204.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-4686339533/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-934621749/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (1743137931/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (1778229073/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-1225679467/2500000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-1216984463/2500000000) := imul_px (-1225679467/2500000000) (-1216984463/2500000000) hp3 hc3 (by norm_num)
  have hi3 : (907906019/5000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (1860333719/10000000000) := imul_nn (907906019/5000000000) (1860333719/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (-332405767/2500000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-317358159/2500000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (6267317/625000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (89852931/5000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (7366253/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (462891/1048576) := rpow_mid 4 (by norm_num) rp61 rp62 h1 h2
  have hx4r : (39654257052627234111/2048000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (991824300663862051/51200000000000000) := imul_nn (39654257052627234111/2048000000000000000) (991824300663862051/51200000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (537785/1048576) (547655/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (265/512) (4935/1048576) (by norm_num) hx4
  have hc4r : (8666817807/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (8713486247/10000000000) := cos_encl2 _ (265/512) (isub (8666817807/10000000000) (8713486247/10000000000) (imul_nn (271565747/312500000) (173804003/200000000) pt205.1 hd4.1 (by norm_num)) (imul_px (-23286097/10000000000) (23286097/10000000000) pt205.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (39254521/80000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4988668741/10000000000) := sin_encl2 _ (265/512) (iadd (39254521/80000000) (4988668741/10000000000) (imul_nn (2473857267/5000000000) (1236942333/2500000000) pt205.2 hd4.1 (by norm_num)) (imul_px (-40899409/10000000000) (40899409/10000000000) pt205.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (8666817807/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (8713486247/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (39254521/80000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (4988668741/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (1902639051/5000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (961636153/2500000000) := imul_nn (1902639051/5000000000) (961636153/2500000000) hp4 hc4 (by norm_num)
  have hi4 : (1077200223/5000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (2202234137/10000000000) := imul_nn (1077200223/5000000000) (2202234137/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (1237827517/5000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (322138997/1250000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (1127338759/5000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (2381939999/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (6452177/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3246437/8388608) := rpow_mid 5 (by norm_num) rp63 rp64 h1 h2
  have hx5r : (92074333532389050903/4096000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (2302944708903227191/102400000000000000) := imul_nn (92074333532389050903/4096000000000000000) (2302944708903227191/102400000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (1902845/524288) (1908483/524288) hx5r (by norm_num)
  have hd5 := dtrig _ (1861/512) (2819/524288) (by norm_num) hx5
  have hc5r : (-8833806461/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4391384477/5000000000) := cos_encl2 _ (1861/512) (isub (-8833806461/10000000000) (-4391384477/5000000000) (imul_py (-8808351371/10000000000) (-2202056011/2500000000) pt206.1 hd5.1 (by norm_num)) (imul_nx (-2545509/1000000000) (2545509/1000000000) pt206.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-4781592197/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1171700499/2500000000) := sin_encl2 _ (1861/512) (iadd (-4781592197/10000000000) (-1171700499/2500000000) (imul_py (-2367115657/5000000000) (-4734162879/10000000000) pt206.2 hd5.1 (by norm_num)) (imul_nx (-47360883/10000000000) (47360883/10000000000) pt206.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-8833806461/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-4391384477/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-4781592197/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-1171700499/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-3418731231/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-422209351/1250000000) := imul_px (-3418731231/10000000000) (-422209351/1250000000) hp5 hc5 (by norm_num)
  have hi5 : (-231312779/1250000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-180244899/1000000000) := imul_px (-231312779/1250000000) (-180244899/1000000000) hp5 hs5 (by norm_num)
  have hS5 : (-943076197/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-50035177/625000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (202087643/5000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (579491009/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (5790185/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (2915429/8388608) := rpow_mid 6 (by norm_num) rp65 rp66 h1 h2
  have hx6r : (102504767475014365289/4096000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (5127657249039394801/204800000000000000) := imul_nn (102504767475014365289/4096000000000000000) (5127657249039394801/204800000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (3238013/524288) (3244419/524288) hx6r (by norm_num)
  have hd6 := dtrig _ (12661/2048) (3203/524288) (by norm_num) hx6
  have hc6r : (2485658131/2500000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9955144733/10000000000) := cos_encl2 _ (12661/2048) (isub (2485658131/2500000000) (9955144733/10000000000) (imul_nn (9948795797/10000000000) (497449073/500000000) pt207.1 hd6.1 (by norm_num)) (imul_nx (-6163273/10000000000) (6163273/10000000000) pt207.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-534812767/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-23701133/250000000) := sin_encl2 _ (12661/2048) (iadd (-534812767/5000000000) (-23701133/250000000) (imul_py (-1008844841/10000000000) (-1008826013/10000000000) pt207.2 hd6.1 (by norm_num)) (imul_px (-60780693/10000000000) (60780693/10000000000) pt207.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (2485658131/2500000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (9955144733/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-534812767/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-23701133/250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (3431420427/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (86496823/250000000) := imul_nn (3431420427/10000000000) (86496823/250000000) hp6 hc6 (by norm_num)
  have hi6 : (-371744311/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-327191221/10000000000) := imul_px (-371744311/10000000000) (-327191221/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (248834423/1000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (332413761/1250000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (1297239/400000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (63074947/2500000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (1320939/4194304) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (5324077/16777216) := rpow_mid 7 (by norm_num) rp67 rp68 h1 h2
  have hx7r : (111323573717251968211/4096000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (6961007080711305759/256000000000000000) := imul_nn (111323573717251968211/4096000000000000000) (6961007080711305759/256000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (1072585/524288) (1079351/524288) hx7r (by norm_num)
  have hd7 := dtrig _ (4203/2048) (3383/524288) (by norm_num) hx7
  have hc7r : (-1171959221/2500000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4573359231/10000000000) := cos_encl2 _ (4203/2048) (isub (-1171959221/2500000000) (-4573359231/10000000000) (imul_py (-2315323129/5000000000) (-4630549857/10000000000) pt208.1 hd7.1 (by norm_num)) (imul_px (-28595313/5000000000) (28595313/5000000000) pt208.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (2208295287/2500000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (1111640589/1250000000) := sin_encl2 _ (4203/2048) (iadd (2208295287/2500000000) (1111640589/1250000000) (imul_nn (8863060673/10000000000) (8863245187/10000000000) pt208.2 hd7.1 (by norm_num)) (imul_nx (-1195181/400000000) (1195181/400000000) pt208.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-1171959221/2500000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-4573359231/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (2208295287/2500000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (1111640589/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-1487636837/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-1440317289/10000000000) := imul_px (-1487636837/10000000000) (-1440317289/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (1390945133/5000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (705535423/2500000000) := imul_nn (1390945133/5000000000) (705535423/2500000000) hp7 hs7 (by norm_num)
  have hS7 : (1000707393/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (1218992799/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (2814321241/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (76861037/250000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (4881013/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (4920827/16777216) := rpow_mid 8 (by norm_num) rp69 rp70 h1 h2
  have hx8r : (118962771157908247309/4096000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (29754729019909522643/1024000000000000000) := imul_nn (118962771157908247309/4096000000000000000) (29754729019909522643/1024000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (4100877/1048576) (4115699/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (1003/256) (7411/1048576) (by norm_num) hx8
  have hc8r : (-1436819589/2000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1771218371/2500000000) := cos_encl2 _ (1003/256) (isub (-1436819589/2000000000) (-1771218371/2500000000) (imul_py (-1783643703/2500000000) (-7134396617/10000000000) pt209.1 hd8.1 (by norm_num)) (imul_nx (-49523133/10000000000) (49523133/10000000000) pt209.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-7057410143/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1391277069/2000000000) := sin_encl2 _ (1003/256) (iadd (-7057410143/10000000000) (-1391277069/2000000000) (imul_py (-218968289/312500000) (-10948141/15625000) pt209.2 hd8.1 (by norm_num)) (imul_nx (-10084979/2000000000) (10084979/2000000000) pt209.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-1436819589/2000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-1771218371/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-7057410143/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-1391277069/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-526781427/2500000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-2061209653/10000000000) := imul_px (-526781427/2500000000) (-2061209653/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (-2069967651/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-126489279/625000000) := imul_px (-2069967651/10000000000) (-126489279/625000000) hp8 hs8 (by norm_num)
  have hS8 : (-221283663/2000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-421108427/5000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (74435359/1000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (131326627/1250000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (142229/524288) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (4590565/16777216) := rpow_mid 9 (by norm_num) rp71 rp72 h1 h2
  have hx9r : (31425255211193565589/1024000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (31440086477116721299/1024000000000000000) := imul_nn (31425255211193565589/1024000000000000000) (31440086477116721299/1024000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (5825367/1048576) (5841065/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (11393/2048) (7849/1048576) (by norm_num) hx9
  have hc9r : (18667947/25000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (7566126587/10000000000) := cos_encl2 _ (11393/2048) (isub (18667947/25000000) (7566126587/10000000000) (imul_nn (37582737/50000000) (7516757987/10000000000) pt210.1 hd9.1 (by norm_num)) (imul_nx (-246843/50000000) (246843/50000000) pt210.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-6651593707/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-817359651/1250000000) := sin_encl2 _ (11393/2048) (iadd (-6651593707/10000000000) (-817359651/1250000000) (imul_py (-1648831961/2500000000) (-6595143071/10000000000) pt210.2 hd9.1 (by norm_num)) (imul_px (-56265863/10000000000) (56265863/10000000000) pt210.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (18667947/25000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (7566126587/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-6651593707/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-817359651/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (101284921/500000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (1035117981/5000000000) := imul_nn (101284921/500000000) (1035117981/5000000000) hp9 hc9 (by norm_num)
  have hi9 : (-1820002393/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-110866781/625000000) := imul_px (-1820002393/10000000000) (-110866781/625000000) hp9 hs9 (by norm_num)
  have hS9 : (183856021/2000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (307004777/2500000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-1075648803/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-18081387/250000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2137665/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (4313963/16777216) := rpow_mid 10 (by norm_num) rp73 rp74 h1 h2
  have hx10r : (13172859058504282999/409600000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (16473845047832283921/512000000000000000) := imul_nn (13172859058504282999/409600000000000000) (16473845047832283921/512000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (780505/1048576) (796455/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (385/512) (7975/1048576) (by norm_num) hx10
  have hc10r : (3625699631/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (7355512471/10000000000) := cos_encl2 _ (385/512) (isub (3625699631/5000000000) (7355512471/10000000000) (imul_nn (912918781/1250000000) (1460712297/2000000000) pt211.1 hd10.1 (by norm_num)) (imul_px (-25975493/5000000000) (25975493/5000000000) pt211.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (423432513/625000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (6886213011/10000000000) := sin_encl2 _ (385/512) (iadd (423432513/625000000) (6886213011/10000000000) (imul_nn (683046783/1000000000) (6830665389/10000000000) pt211.2 hd10.1 (by norm_num)) (imul_px (-27773811/5000000000) (27773811/5000000000) pt211.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (3625699631/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (7355512471/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (423432513/625000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (6886213011/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (461967659/2500000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (1891339341/10000000000) := imul_nn (461967659/2500000000) (1891339341/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (215806213/1250000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (1770667323/10000000000) := imul_nn (215806213/1250000000) (1770667323/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (2767150741/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (3119358449/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (650800901/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (1047411843/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (2020053/8388608) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4078131/16777216) := rpow_mid 11 (by norm_num) rp75 rp76 h1 h2
  have hx11r : (68590595330734200853/2048000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (34311483458484654267/1024000000000000000) := imul_nn (68590595330734200853/2048000000000000000) (34311483458484654267/1024000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (1088197/524288) (1096507/524288) hx11r (by norm_num)
  have hd11 := dtrig _ (4267/2048) (4155/524288) (by norm_num) hx11
  have hc11r : (-4974377313/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4836102079/10000000000) := cos_encl2 _ (4267/2048) (isub (-4974377313/10000000000) (-4836102079/10000000000) (imul_py (-2452658359/5000000000) (-2452581337/5000000000) pt212.1 hd11.1 (by norm_num)) (imul_px (-13812119/2000000000) (13812119/2000000000) pt212.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (67774103/78125000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (8753108439/10000000000) := sin_encl2 _ (4267/2048) (iadd (67774103/78125000) (8753108439/10000000000) (imul_nn (544622499/625000000) (8714233639/10000000000) pt212.2 hd11.1 (by norm_num)) (imul_nx (-97187/25000000) (97187/25000000) pt212.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-4974377313/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-4836102079/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (67774103/78125000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (8753108439/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-2418299/20000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-582288653/5000000000) := imul_px (-2418299/20000000) (-582288653/5000000000) hp11 hc11 (by norm_num)
  have hi11 : (2089039307/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (425533329/2000000000) := imul_nn (2089039307/10000000000) (425533329/2000000000) hp11 hs11 (by norm_num)
  have hS11 : (1558001241/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (1954781143/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (171240013/625000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (396884811/1250000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (1918341/8388608) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (3874109/16777216) := rpow_mid 12 (by norm_num) rp77 rp78 h1 h2
  have hx12r : (142159024527668087167/4096000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (35556529251829269937/1024000000000000000) := imul_nn (142159024527668087167/4096000000000000000) (35556529251829269937/1024000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (3450237/1048576) (3467907/1048576) hx12r (by norm_num)
  have hd12 := dtrig _ (1689/512) (8835/1048576) (by norm_num) hx12
  have hc12r : (-9889833189/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9863095227/10000000000) := cos_encl2 _ (1689/512) (isub (-9889833189/10000000000) (-9863095227/10000000000) (imul_py (-9876639501/10000000000) (-1975257783/2000000000) pt213.1 hd12.1 (by norm_num)) (imul_nx (-1649211/1250000000) (1649211/1250000000) pt213.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-1649101559/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-741305261/5000000000) := sin_encl2 _ (1689/512) (iadd (-1649101559/10000000000) (-741305261/5000000000) (imul_py (-1565883833/10000000000) (-195728531/1250000000) pt213.2 hd12.1 (by norm_num)) (imul_nx (-41608863/5000000000) (41608863/5000000000) pt213.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-9889833189/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-9863095227/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-1649101559/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-741305261/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-2283709751/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-35242699/156250000) := imul_px (-2283709751/10000000000) (-35242699/156250000) hp12 hc12 (by norm_num)
  have hi12 : (-380802107/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-67809881/2000000000) := imul_px (-380802107/10000000000) (-67809881/2000000000) hp12 hs12 (by norm_num)
  have hS12 : (-72570851/1000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-300751593/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (2359038101/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (2836029083/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (3658607/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (3695453/16777216) := rpow_mid 13 (by norm_num) rp79 rp80 h1 h2
  have hx13r : (146738187790963408191/4096000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (3670186035592991087/102400000000000000) := imul_nn (146738187790963408191/4096000000000000000) (3670186035592991087/102400000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (4622985/1048576) (4641143/1048576) hx13r (by norm_num)
  have hd13 := dtrig _ (9047/2048) (9079/1048576) (by norm_num) hx13
  have hc13r : (-1494684637/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-282356803/1000000000) := cos_encl2 _ (9047/2048) (isub (-1494684637/5000000000) (-282356803/1000000000) (imul_py (-2906523127/10000000000) (-2906414177/10000000000) pt214.1 hd13.1 (by norm_num)) (imul_nx (-82846147/10000000000) (82846147/10000000000) pt214.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-2398363311/2500000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9542762851/10000000000) := sin_encl2 _ (9047/2048) (iadd (-2398363311/2500000000) (-9542762851/10000000000) (imul_py (-9568287377/10000000000) (-4783964359/5000000000) pt214.2 hd13.1 (by norm_num)) (imul_nx (-25165867/10000000000) (25165867/10000000000) pt214.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-1494684637/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-282356803/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-2398363311/2500000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-9542762851/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-658456901/10000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-615735397/10000000000) := imul_px (-658456901/10000000000) (-615735397/10000000000) hp13 hc13 (by norm_num)
  have hi13 : (-105655657/500000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-1040495007/5000000000) := imul_px (-105655657/500000000) (-1040495007/5000000000) hp13 hs13 (by norm_num)
  have hS13 : (-1384165411/10000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-91648699/1000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (245924961/10000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (755039069/10000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (437639/2097152) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (3537397/16777216) := rpow_mid 14 (by norm_num) rp81 rp82 h1 h2
  have hx14r : (1887222884623820411/51200000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (4720283916184689871/128000000000000000) := imul_nn (1887222884623820411/51200000000000000) (4720283916184689871/128000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (2854167/524288) (2863337/524288) hx14r (by norm_num)
  have hd14 := dtrig _ (11167/2048) (4585/524288) (by norm_num) hx14
  have hc14r : (1669971143/2500000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (3404637137/5000000000) := cos_encl2 _ (11167/2048) (isub (1669971143/2500000000) (3404637137/5000000000) (imul_nn (3372225233/5000000000) (337235419/500000000) pt215.1 hd14.1 (by norm_num)) (imul_nx (-32282947/5000000000) (32282947/5000000000) pt215.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-7441998671/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7323748789/10000000000) := sin_encl2 _ (11167/2048) (iadd (-7441998671/10000000000) (-7323748789/10000000000) (imul_py (-7383014891/10000000000) (-7382732569/10000000000) pt215.2 hd14.1 (by norm_num)) (imul_px (-2949189/500000000) (2949189/500000000) pt215.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (1669971143/2500000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (3404637137/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-7441998671/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-7323748789/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (1393975259/10000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (71785171/500000000) := imul_nn (1393975259/10000000000) (71785171/500000000) hp14 hc14 (by norm_num)
  have hi14 : (-78455519/500000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-764169239/5000000000) := imul_px (-78455519/500000000) (-764169239/5000000000) hp14 hs14 (by norm_num)
  have hS14 : (1226231/1250000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (51921643/1000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-1323185419/10000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (-773299409/10000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (3360589/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (849083/4194304) := rpow_mid 15 (by norm_num) rp83 rp84 h1 h2
  have hx15r : (154924843954802612639/4096000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (151365196592126231/4000000000000000) := imul_nn (154924843954802612639/4096000000000000000) (151365196592126231/4000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 6 (130371/1048576) (149181/1048576) hx15r (by norm_num)
  have hd15 := dtrig _ (273/2048) (9405/1048576) (by norm_num) hx15
  have hc15r : (1979793307/2000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (992320677/1000000000) := cos_encl2 _ (273/2048) (isub (1979793307/2000000000) (992320677/1000000000) (imul_nn (1982177463/2000000000) (991128599/1000000000) pt216.1 hd15.1 (by norm_num)) (imul_px (-596039/500000000) (596039/500000000) pt216.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (248022553/2000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1417960961/10000000000) := sin_encl2 _ (273/2048) (iadd (248022553/2000000000) (1417960961/10000000000) (imul_nn (332252533/2500000000) (664531797/5000000000) pt216.2 hd15.1 (by norm_num)) (imul_px (-88897367/10000000000) (88897367/10000000000) pt216.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (1979793307/2000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (992320677/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (248022553/2000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (1417960961/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (991414727/5000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (2008825821/10000000000) := imul_nn (991414727/5000000000) (2008825821/10000000000) hp15 hc15 (by norm_num)
  have hi15 : (7762591/312500000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (143523997/5000000000) := imul_nn (7762591/312500000) (143523997/5000000000) hp15 hs15 (by norm_num)
  have hS15 : (996319651/5000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (2528042251/10000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-1074782507/10000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-97250283/2000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (404281/2097152) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (102171/524288) := rpow_mid 16 (by norm_num) rp85 rp86 h1 h2
  have hx16r : (79308514105280955989/2048000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (9918243006635458221/256000000000000000) := imul_nn (79308514105280955989/2048000000000000000) (9918243006635458221/256000000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (268777/262144) (273687/262144) hx16r (by norm_num)
  have hd16 := dtrig _ (2119/2048) (2455/262144) (by norm_num) hx16
  have hc16r : (5027379119/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (5188624991/10000000000) := cos_encl2 _ (2119/2048) (isub (5027379119/10000000000) (5188624991/10000000000) (imul_nn (5107890053/10000000000) (5108114057/10000000000) pt217.1 hd16.1 (by norm_num)) (imul_px (-40255467/5000000000) (40255467/5000000000) pt217.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (8548713083/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (2161191473/2500000000) := sin_encl2 _ (2119/2048) (iadd (8548713083/10000000000) (2161191473/2500000000) (imul_nn (8596550989/10000000000) (4298463993/5000000000) pt217.2 hd16.1 (by norm_num)) (imul_px (-23918953/5000000000) (23918953/5000000000) pt217.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (5027379119/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (5188624991/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (8548713083/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (2161191473/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (484579529/5000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (1011137017/10000000000) := imul_nn (484579529/5000000000) (1011137017/10000000000) hp16 hc16 (by norm_num)
  have hi16 : (32959769/200000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (1684654953/10000000000) := imul_nn (32959769/200000000) (1684654953/10000000000) hp16 hs16 (by norm_num)
  have hS16 : (74044959/250000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (884794817/2500000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (573205943/10000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (599201769/5000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (3119899/16777216) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (49291/262144) := rpow_mid 17 (by norm_num) rp87 rp88 h1 h2
  have hx17r : (40521325550014571171/1024000000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (40540449740113201299/1024000000000000000) := imul_nn (40521325550014571171/1024000000000000000) (40540449740113201299/1024000000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (1963449/1048576) (1983047/1048576) hx17r (by norm_num)
  have hd17 := dtrig _ (1927/1024) (9799/1048576) (by norm_num) hx17
  have hc17r : (-787362921/2500000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-297138523/1000000000) := cos_encl2 _ (1927/1024) (isub (-787362921/2500000000) (-297138523/1000000000) (imul_py (-765121319/2500000000) (-1530175819/5000000000) pt218.1 hd17.1 (by norm_num)) (imul_px (-11120801/1250000000) (11120801/1250000000) pt218.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (9491143029/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (4774379767/5000000000) := sin_encl2 _ (1927/1024) (iadd (9491143029/10000000000) (4774379767/5000000000) (imul_nn (1189967929/1250000000) (9520159131/10000000000) pt218.2 hd17.1 (by norm_num)) (imul_nx (-28600403/10000000000) (28600403/10000000000) pt218.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (-787362921/2500000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-297138523/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (9491143029/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (4774379767/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (-296096083/5000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-276280099/5000000000) := imul_px (-296096083/5000000000) (-276280099/5000000000) hp17 hc17 (by norm_num)
  have hi17 : (1764977433/10000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (71818223/400000000) := imul_nn (1764977433/10000000000) (71818223/400000000) hp17 hs17 (by norm_num)
  have hS17 : (1184803097/5000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (298661907/1000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (146136461/625000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (2993859113/10000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (3015793/16777216) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (3050041/16777216) := rpow_mid 18 (by norm_num) rp89 rp90 h1 h2
  have hx18r : (20669409737178483727/512000000000000000) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (2067916474187451577/51200000000000000) := imul_nn (20669409737178483727/512000000000000000) (2067916474187451577/51200000000000000) hT hL18 (by norm_num)
  have hx18 := ared 6 (1400091/524288) (1410277/524288) hx18r (by norm_num)
  have hd18 := dtrig _ (5489/2048) (5093/524288) (by norm_num) hx18
  have hc18r : (-4498737387/5000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8910554357/10000000000) := cos_encl2 _ (5489/2048) (isub (-4498737387/5000000000) (-8910554357/10000000000) (imul_py (-4477112903/5000000000) (-358152133/400000000) pt219.1 hd18.1 (by norm_num)) (imul_px (-5406121/1250000000) (5406121/1250000000) pt219.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18r : (4364979983/10000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (4539155013/10000000000) := sin_encl2 _ (5489/2048) (iadd (4364979983/10000000000) (4539155013/10000000000) (imul_nn (2225981233/5000000000) (445217253/1000000000) pt219.2 hd18.1 (by norm_num)) (imul_nx (-86982483/10000000000) (86982483/10000000000) pt219.1 hd18.2 (by norm_num)) (by norm_num))
  have hc18 : (-4498737387/5000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-8910554357/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc18r; exact hc18r
  have hs18 : (4364979983/10000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (4539155013/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs18r; exact hs18r
  have hr18 : (-102231901/625000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-400429777/2500000000) := imul_px (-102231901/625000000) (-400429777/2500000000) hp18 hc18 (by norm_num)
  have hi18 : (784628157/10000000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (206300749/2500000000) := imul_nn (784628157/10000000000) (206300749/2500000000) hp18 hs18 (by norm_num)
  have hS18 : (366947889/5000000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (692449981/5000000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (3122811533/10000000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (3819062109/10000000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (730129/4194304) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (1477153/8388608) := rpow_mid 19 (by norm_num) rp91 rp92 h1 h2
  have hx19r : (168448409559079032291/4096000000000000000) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (5266497169113176353/128000000000000000) := imul_nn (168448409559079032291/4096000000000000000) (5266497169113176353/128000000000000000) hT hL19 (by norm_num)
  have hx19 := ared 6 (1796047/524288) (1806385/524288) hx19r (by norm_num)
  have hd19 := dtrig _ (1759/512) (5169/524288) (by norm_num) hx19
  have hc19r : (-959962231/1000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-95420259/100000000) := cos_encl2 _ (1759/512) (isub (-959962231/1000000000) (-95420259/100000000) (imul_py (-4785528343/5000000000) (-2392647881/2500000000) pt220.1 hd19.1 (by norm_num)) (imul_nx (-3570703/1250000000) (3570703/1250000000) pt220.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19r : (-598350549/2000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1401444101/5000000000) := sin_encl2 _ (1759/512) (iadd (-598350549/2000000000) (-1401444101/5000000000) (imul_py (-1448695441/5000000000) (-579450013/2000000000) pt220.2 hd19.1 (by norm_num)) (imul_nx (-94361863/10000000000) (94361863/10000000000) pt220.1 hd19.2 (by norm_num)) (by norm_num))
  have hc19 : (-959962231/1000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-95420259/100000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc19r; exact hc19r
  have hs19 : (-598350549/2000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-1401444101/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs19r; exact hs19r
  have hr19 : (-845200473/5000000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-830520371/5000000000) := imul_px (-845200473/5000000000) (-830520371/5000000000) hp19 hc19 (by norm_num)
  have hi19 : (-526818817/10000000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-24395823/500000000) := imul_px (-526818817/10000000000) (-24395823/500000000) hp19 hs19 (by norm_num)
  have hS19 : (-59781573/625000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (-13807039/500000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (648998179/2500000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (3331145649/10000000000) := SI_step 18 hI18 hi19 (by norm_num)
  have hL20 := logb20
  have hp20 : (2832911/16777216) ≤ (((20:ℕ)):ℝ)^(-σ) ∧ (((20:ℕ)):ℝ)^(-σ) ≤ (1433131/8388608) := rpow_mid 20 (by norm_num) rp93 rp94 h1 h2
  have hx20r : (171382847637696380241/4096000000000000000) ≤ t * Real.log (((20:ℕ)):ℝ) ∧ t * Real.log (((20:ℕ)):ℝ) ≤ (42865933102296878083/1024000000000000000) := imul_nn (171382847637696380241/4096000000000000000) (42865933102296878083/1024000000000000000) hT hL20 (by norm_num)
  have hx20 := ared 6 (1085905/262144) (1091119/262144) hx20r (by norm_num)
  have hd20 := dtrig _ (1063/256) (2607/262144) (by norm_num) hx20
  have hc20r : (-5396501609/10000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-5227726077/10000000000) := cos_encl2 _ (1063/256) (isub (-5396501609/10000000000) (-5227726077/10000000000) (imul_py (-5312245191/10000000000) (-1062396499/2000000000) pt221.1 hd20.1 (by norm_num)) (imul_nx (-42128209/5000000000) (42128209/5000000000) pt221.2 hd20.2 (by norm_num)) (by norm_num))
  have hs20r : (-341005627/400000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-168381241/200000000) := sin_encl2 _ (1063/256) (iadd (-341005627/400000000) (-168381241/200000000) (imul_py (-2118077711/2500000000) (-8471891881/10000000000) pt221.2 hd20.1 (by norm_num)) (imul_nx (-52829831/10000000000) (52829831/10000000000) pt221.1 hd20.2 (by norm_num)) (by norm_num))
  have hc20 : (-5396501609/10000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ≤ (-5227726077/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc20r; exact hc20r
  have hs20 : (-341005627/400000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ≤ (-168381241/200000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs20r; exact hs20r
  have hr20 : (-46097599/500000000) ≤ rr 20 σ t ∧ rr 20 σ t ≤ (-882725877/10000000000) := imul_px (-46097599/500000000) (-882725877/10000000000) hp20 hc20 (by norm_num)
  have hi20 : (-364114147/2500000000) ≤ ii 20 σ t ∧ ii 20 σ t ≤ (-88849863/625000000) := imul_px (-364114147/2500000000) (-88849863/625000000) hp20 hs20 (by norm_num)
  have hS20 : (-469614287/2500000000) ≤ SR 20 σ t ∧ SR 20 σ t ≤ (-1158866657/10000000000) := SR_step 19 hS19 hr20 (by norm_num)
  have hI20 : (4451313/39062500) ≤ SI 20 σ t ∧ SI 20 σ t ≤ (1909547841/10000000000) := SI_step 19 hI19 hi20 (by norm_num)
  have hL21 := logb21
  have hp21 : (2752021/16777216) ≤ (((21:ℕ)):ℝ)^(-σ) ∧ (((21:ℕ)):ℝ)^(-σ) ≤ (2784951/16777216) := rpow_mid 21 (by norm_num) rp240 rp241 h1 h2
  have hx21r : (174174084139665415529/4096000000000000000) ≤ t * Real.log (((21:ℕ)):ℝ) ∧ t * Real.log (((21:ℕ)):ℝ) ≤ (272275447258733093/6400000000000000) := imul_nn (174174084139665415529/4096000000000000000) (272275447258733093/6400000000000000) hT hL21 (by norm_num)
  have hx21 := ared 6 (5058177/1048576) (5079423/1048576) hx21r (by norm_num)
  have hd21 := dtrig _ (2475/512) (10623/1048576) (by norm_num) hx21
  have hc21r : (556168357/5000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1313520557/10000000000) := cos_encl2 _ (2475/512) (isub (556168357/5000000000) (1313520557/10000000000) (imul_nn (151612189/1250000000) (1212959759/10000000000) pt222.1 hd21.1 (by norm_num)) (imul_nx (-50280399/5000000000) (50280399/5000000000) pt222.2 hd21.2 (by norm_num)) (by norm_num))
  have hs21r : (-2484613049/2500000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1239170763/1250000000) := sin_encl2 _ (2475/512) (iadd (-2484613049/2500000000) (-1239170763/1250000000) (imul_py (-9926163843/10000000000) (-9925654457/10000000000) pt222.2 hd21.1 (by norm_num)) (imul_px (-12288353/10000000000) (12288353/10000000000) pt222.1 hd21.2 (by norm_num)) (by norm_num))
  have hc21 : (556168357/5000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ≤ (1313520557/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc21r; exact hc21r
  have hs21 : (-2484613049/2500000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ≤ (-1239170763/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs21r; exact hs21r
  have hr21 : (45615047/2500000000) ≤ rr 21 σ t ∧ rr 21 σ t ≤ (218039179/10000000000) := imul_nn (45615047/2500000000) (218039179/10000000000) hp21 hc21 (by norm_num)
  have hi21 : (-1649743461/10000000000) ≤ ii 21 σ t ∧ ii 21 σ t ≤ (-1626121503/10000000000) := imul_px (-1649743461/10000000000) (-1626121503/10000000000) hp21 hs21 (by norm_num)
  have hS21 : (-10599981/62500000) ≤ SR 21 σ t ∧ SR 21 σ t ≤ (-470413739/5000000000) := SR_step 20 hS20 hr21 (by norm_num)
  have hI21 : (-510207333/10000000000) ≤ SI 21 σ t ∧ SI 21 σ t ≤ (141713169/5000000000) := SI_step 20 hI20 hi21 (by norm_num)
  have hL22 := logb22
  have hp22 : (2677047/16777216) ≤ (((22:ℕ)):ℝ)^(-σ) ∧ (((22:ℕ)):ℝ)^(-σ) ≤ (677393/4194304) := rpow_mid 22 (by norm_num) rp246 rp247 h1 h2
  have hx22r : (176835447714121951957/4096000000000000000) ≤ t * Real.log (((22:ℕ)):ℝ) ∧ t * Real.log (((22:ℕ)):ℝ) ≤ (44229726465116978817/1024000000000000000) := imul_nn (176835447714121951957/4096000000000000000) (44229726465116978817/1024000000000000000) hT hL22 (by norm_num)
  have hx22 := ared 6 (2869743/524288) (2880529/524288) hx22r (by norm_num)
  have hd22 := dtrig _ (11231/2048) (5393/524288) (by norm_num) hx22
  have hc22r : (1724497201/2500000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (7045836337/10000000000) := cos_encl2 _ (11231/2048) (isub (1724497201/2500000000) (7045836337/10000000000) (imul_nn (6971728143/10000000000) (3486048499/5000000000) pt223.1 hd22.1 (by norm_num)) (imul_nx (-73739339/10000000000) (73739339/10000000000) pt223.2 hd22.2 (by norm_num)) (by norm_num))
  have hs22r : (-7240389663/10000000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-709657581/1000000000) := sin_encl2 _ (11231/2048) (iadd (-7240389663/10000000000) (-709657581/1000000000) (imul_py (-1792168091/2500000000) (-7168293109/10000000000) pt223.2 hd22.1 (by norm_num)) (imul_px (-71717299/10000000000) (71717299/10000000000) pt223.1 hd22.2 (by norm_num)) (by norm_num))
  have hc22 : (1724497201/2500000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ≤ (7045836337/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc22r; exact hc22r
  have hs22 : (-7240389663/10000000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ≤ (-709657581/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs22r; exact hs22r
  have hr22 : (1100673689/10000000000) ≤ rr 22 σ t ∧ rr 22 σ t ≤ (568962123/5000000000) := imul_nn (1100673689/10000000000) (568962123/5000000000) hp22 hc22 (by norm_num)
  have hi22 : (-1169345207/10000000000) ≤ ii 22 σ t ∧ ii 22 σ t ≤ (-141545139/1250000000) := imul_px (-1169345207/10000000000) (-141545139/1250000000) hp22 hs22 (by norm_num)
  have hS22 : (-595323271/10000000000) ≤ SR 22 σ t ∧ SR 22 σ t ≤ (3079637/156250000) := SR_step 21 hS21 hr22 (by norm_num)
  have hI22 : (-83977627/500000000) ≤ SI 22 σ t ∧ SI 22 σ t ≤ (-424467387/5000000000) := SI_step 21 hI21 hi22 (by norm_num)
  have e1 := imul_nx (-10105059/1250000000) (244175561/10000000000) hM hS22 (by norm_num)
  have e2 := imul_px (-5867362621/2500000000) (-1482138351/1250000000) hT hI22 (by norm_num)
  have e3 := icmul (12107410579/5000000000) (6258583353/2500000000) (((22:ℕ)):ℝ) (by positivity) hr22 (by norm_num)
  have hPR : (332265101/5000000000) ≤ PRe 22 σ t ∧ PRe 22 σ t ≤ (2684280433/2000000000) := iadd (332265101/5000000000) (2684280433/2000000000) (iadd (-5887572739/2500000000) (-11612931247/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-4159414397/5000000000) (550831573/2000000000) hT hS22 (by norm_num)
  have f2 := imul_nx (344879751/10000000000) (172219743/2500000000) hM hI22 (by norm_num)
  have f3 := icmul (-12862797277/5000000000) (-1556996529/625000000) (((22:ℕ)):ℝ) (by positivity) hi22 (by norm_num)
  have hPI : (7952118349/5000000000) ≤ PIm 22 σ t ∧ PIm 22 σ t ≤ (7033718167/2500000000) := isub (7952118349/5000000000) (7033718167/2500000000) (isub (-4503853883/5000000000) (1204639057/5000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (151/256) ≤ σ ∧ σ ≤ (19/32) := ⟨h1, h2⟩
  have h2s : (23/128) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (3/16) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-233363371/5000000000) (-223574343/5000000000) hM hr22 (by norm_num)
  have u2 := imul_px (-8170000277/5000000000) (-3163146819/2000000000) hT hi22 (by norm_num)
  have hY := iadd (-131302557/78125000) (-16262882781/10000000000) u1 u2 (by norm_num)
  have v1 := imul_nn (15373154559/10000000000) (15900935583/10000000000) hT hr22 (by norm_num)
  have v2 := imul_nx (460021701/10000000000) (239807123/5000000000) hM hi22 (by norm_num)
  have hYI := isub (14893540313/10000000000) (7720456941/5000000000) v1 v2 (by norm_num)
  have hm := imul_py (-487060547/2000000000) (-1198120117/5000000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-1955059442521/10000000000) (-390635717511/2000000000) hm hsq (by norm_num)
  have hwi := imul_nn (3137128353/1250000000) (6550140381/2500000000) hT h2s (by norm_num)
  have g1 := imul_py (-111235477101/5000000000) (-214981228123/10000000000) hw hr22 (by norm_num)
  have g2 := imul_px (-382968763/1250000000) (-71047243/250000000) hwi hi22 (by norm_num)
  have hZ := iadd (-112767352153/5000000000) (-217823117843/10000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (2762363709/10000000000) (1490712711/5000000000) hwi hr22 (by norm_num)
  have g4 := imul_nx (221170347733/10000000000) (57153484713/2500000000) hw hi22 (by norm_num)
  have hZI := isub (-225851575143/10000000000) (-218188922311/10000000000) g3 g4 (by norm_num)
  have hPR2 : (7941673469/10000000000) ≤ PRe2 22 σ t ∧ PRe2 22 σ t ≤ (10499839123/5000000000) := PRe2_encl 22 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (3664140683/5000000000) ≤ PIm2 22 σ t ∧ PIm2 22 σ t ≤ (9930814661/5000000000) := PIm2_encl 22 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (7941673469/10000000000)^2 ≤ PRe2 22 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (3664140683/5000000000)^2 ≤ PIm2 22 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 22 σ t (151/256) (19/32) (14309/1024) (677393/4194304) (7941673469/10000000000) (3664140683/5000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp22.2 hdR hdI (by norm_num)

end RB2_H_c80
end EM

#print axioms EM.RB2_H_c80.tile0
#print axioms EM.RB2_H_c80.tile1
#print axioms EM.RB2_H_c80.tile2
#print axioms EM.RB2_H_c80.tile3
#print axioms EM.RB2_H_c80.tile4
#print axioms EM.RB2_H_c80.tile5
#print axioms EM.RB2_H_c80.tile6
#print axioms EM.RB2_H_c80.tile7
#print axioms EM.RB2_H_c80.tile8
#print axioms EM.RB2_H_c80.tile9
