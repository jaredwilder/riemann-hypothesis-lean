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
namespace RB2_H_c82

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

theorem pt0 : ((-9658179309/10000000000) ≤ Real.cos (6971/2048) ∧ Real.cos (6971/2048) ≤ (-2414544827/2500000000)) ∧ ((-1296106907/5000000000) ≤ Real.sin (6971/2048) ∧ Real.sin (6971/2048) ≤ (-2592213813/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp1 : (11237943/16777216) ≤ (((2:ℕ)):ℝ)^(-((37/64):ℝ)) :=
  rpow_lo 2 (by norm_num) (37/64) 148 256 (11237943/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp2 : (((2:ℕ)):ℝ)^(-((147/256):ℝ)) ≤ (11268417/16777216) :=
  rpow_hi 2 (by norm_num) (147/256) 147 256 (11268417/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt3 : ((-9378259711/10000000000) ≤ Real.cos (1427/512) ∧ Real.cos (1427/512) ≤ (-937825971/1000000000)) ∧ ((433882271/1250000000) ≤ Real.sin (1427/512) ∧ Real.sin (1427/512) ≤ (3471058169/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp4 : (8889637/16777216) ≤ (((3:ℕ)):ℝ)^(-((37/64):ℝ)) :=
  rpow_lo 3 (by norm_num) (37/64) 148 256 (8889637/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp5 : (((3:ℕ)):ℝ)^(-((147/256):ℝ)) ≤ (4463937/8388608) :=
  rpow_hi 3 (by norm_num) (147/256) 147 256 (4463937/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt6 : ((346246989/400000000) ≤ Real.cos (537/1024) ∧ Real.cos (537/1024) ≤ (4328087363/5000000000)) ∧ ((5007058929/10000000000) ≤ Real.sin (537/1024) ∧ Real.sin (537/1024) ≤ (500705893/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp7 : (7527553/16777216) ≤ (((4:ℕ)):ℝ)^(-((37/64):ℝ)) :=
  rpow_lo 4 (by norm_num) (37/64) 148 256 (7527553/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp8 : (((4:ℕ)):ℝ)^(-((147/256):ℝ)) ≤ (473027/1048576) :=
  rpow_hi 4 (by norm_num) (147/256) 147 256 (473027/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt9 : ((-8771096757/10000000000) ≤ Real.cos (1865/512) ∧ Real.cos (1865/512) ≤ (-2192774189/2500000000)) ∧ ((-2401450691/5000000000) ≤ Real.sin (1865/512) ∧ Real.sin (1865/512) ≤ (-4802901381/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp10 : (6616491/16777216) ≤ (((5:ℕ)):ℝ)^(-((37/64):ℝ)) :=
  rpow_lo 5 (by norm_num) (37/64) 148 256 (6616491/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp11 : (((5:ℕ)):ℝ)^(-((147/256):ℝ)) ≤ (416139/1048576) :=
  rpow_hi 5 (by norm_num) (147/256) 147 256 (416139/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt12 : ((248936597/250000000) ≤ Real.cos (12679/2048) ∧ Real.cos (12679/2048) ≤ (9957463881/10000000000)) ∧ ((-460682391/5000000000) ≤ Real.sin (12679/2048) ∧ Real.sin (12679/2048) ≤ (-921364781/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp13 : (2977289/8388608) ≤ (((6:ℕ)):ℝ)^(-((37/64):ℝ)) :=
  rpow_lo 6 (by norm_num) (37/64) 148 256 (2977289/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp14 : (((6:ℕ)):ℝ)^(-((147/256):ℝ)) ≤ (2998203/8388608) :=
  rpow_hi 6 (by norm_num) (147/256) 147 256 (2998203/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt15 : ((-2358489603/5000000000) ≤ Real.cos (4223/2048) ∧ Real.cos (4223/2048) ≤ (-943395841/2000000000)) ∧ ((8817602121/10000000000) ≤ Real.sin (4223/2048) ∧ Real.sin (4223/2048) ≤ (4408801061/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp16 : (5446875/16777216) ≤ (((7:ℕ)):ℝ)^(-((37/64):ℝ)) :=
  rpow_lo 7 (by norm_num) (37/64) 148 256 (5446875/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp17 : (((7:ℕ)):ℝ)^(-((147/256):ℝ)) ≤ (686055/2097152) :=
  rpow_hi 7 (by norm_num) (147/256) 147 256 (686055/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt18 : ((-7062352031/10000000000) ≤ Real.cos (8045/2048) ∧ Real.cos (8045/2048) ≤ (-706235203/1000000000)) ∧ ((-110621451/156250000) ≤ Real.sin (8045/2048) ∧ Real.sin (8045/2048) ≤ (-7079772863/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp19 : (157569/524288) ≤ (((8:ℕ)):ℝ)^(-((37/64):ℝ)) :=
  rpow_lo 8 (by norm_num) (37/64) 148 256 (157569/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp20 : (((8:ℕ)):ℝ)^(-((147/256):ℝ)) ≤ (5083337/16777216) :=
  rpow_hi 8 (by norm_num) (147/256) 147 256 (5083337/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt21 : ((3795175519/5000000000) ≤ Real.cos (1427/256) ∧ Real.cos (1427/256) ≤ (7590351039/10000000000)) ∧ ((-1302099399/2000000000) ≤ Real.sin (1427/256) ∧ Real.sin (1427/256) ≤ (-3255248497/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp22 : (588787/2097152) ≤ (((9:ℕ)):ℝ)^(-((37/64):ℝ)) :=
  rpow_lo 9 (by norm_num) (37/64) 148 256 (588787/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp23 : (((9:ℕ)):ℝ)^(-((147/256):ℝ)) ≤ (4750903/16777216) :=
  rpow_hi 9 (by norm_num) (147/256) 147 256 (4750903/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt24 : ((903298869/1250000000) ≤ Real.cos (1563/2048) ∧ Real.cos (1563/2048) ≤ (7226390953/10000000000)) ∧ ((3456127667/5000000000) ≤ Real.sin (1563/2048) ∧ Real.sin (1563/2048) ≤ (1382451067/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp25 : (1107987/4194304) ≤ (((10:ℕ)):ℝ)^(-((37/64):ℝ)) :=
  rpow_lo 10 (by norm_num) (37/64) 148 256 (1107987/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp26 : (((10:ℕ)):ℝ)^(-((147/256):ℝ)) ≤ (1117999/4194304) :=
  rpow_hi 10 (by norm_num) (147/256) 147 256 (1117999/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt27 : ((-312943593/625000000) ≤ Real.cos (4291/2048) ∧ Real.cos (4291/2048) ≤ (-5007097487/10000000000)) ∧ ((8656152421/10000000000) ≤ Real.sin (4291/2048) ∧ Real.sin (4291/2048) ≤ (4328076211/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp28 : (1048587/4194304) ≤ (((11:ℕ)):ℝ)^(-((37/64):ℝ)) :=
  rpow_lo 11 (by norm_num) (37/64) 148 256 (1048587/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp29 : (((11:ℕ)):ℝ)^(-((147/256):ℝ)) ≤ (4233825/16777216) :=
  rpow_hi 11 (by norm_num) (147/256) 147 256 (4233825/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt30 : ((-9855964747/10000000000) ≤ Real.cos (3391/1024) ∧ Real.cos (3391/1024) ≤ (-4927982373/5000000000)) ∧ ((-211392663/1250000000) ≤ Real.sin (3391/1024) ∧ Real.sin (3391/1024) ≤ (-1691141303/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp31 : (3988577/16777216) ≤ (((12:ℕ)):ℝ)^(-((37/64):ℝ)) :=
  rpow_lo 12 (by norm_num) (37/64) 148 256 (3988577/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp32 : (((12:ℕ)):ℝ)^(-((147/256):ℝ)) ≤ (2013743/8388608) :=
  rpow_hi 12 (by norm_num) (147/256) 147 256 (2013743/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt33 : ((-2784819771/10000000000) ≤ Real.cos (9073/2048) ∧ Real.cos (9073/2048) ≤ (-278481977/1000000000)) ∧ ((-192088291/200000000) ≤ Real.sin (9073/2048) ∧ Real.sin (9073/2048) ≤ (-9604414549/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp34 : (952053/4194304) ≤ (((13:ℕ)):ℝ)^(-((37/64):ℝ)) :=
  rpow_lo 13 (by norm_num) (37/64) 148 256 (952053/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp35 : (((13:ℕ)):ℝ)^(-((147/256):ℝ)) ≤ (961641/4194304) :=
  rpow_hi 13 (by norm_num) (147/256) 147 256 (961641/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt36 : ((6841454097/10000000000) ≤ Real.cos (5597/1024) ∧ Real.cos (5597/1024) ≤ (3420727049/5000000000)) ∧ ((-7293456371/10000000000) ≤ Real.sin (5597/1024) ∧ Real.sin (5597/1024) ≤ (-729345637/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp37 : (912125/4194304) ≤ (((14:ℕ)):ℝ)^(-((37/64):ℝ)) :=
  rpow_lo 14 (by norm_num) (37/64) 148 256 (912125/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp38 : (((14:ℕ)):ℝ)^(-((147/256):ℝ)) ≤ (3686311/16777216) :=
  rpow_hi 14 (by norm_num) (147/256) 147 256 (3686311/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt39 : ((2473225837/2500000000) ≤ Real.cos (75/512) ∧ Real.cos (75/512) ≤ (9892903349/10000000000)) ∧ ((729805339/5000000000) ≤ Real.sin (75/512) ∧ Real.sin (75/512) ≤ (1459610679/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp40 : (1752919/8388608) ≤ (((15:ℕ)):ℝ)^(-((37/64):ℝ)) :=
  rpow_lo 15 (by norm_num) (37/64) 148 256 (1752919/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp41 : (((15:ℕ)):ℝ)^(-((147/256):ℝ)) ≤ (1771563/8388608) :=
  rpow_hi 15 (by norm_num) (147/256) 147 256 (1771563/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt42 : ((199434887/400000000) ≤ Real.cos (537/512) ∧ Real.cos (537/512) ≤ (311617011/625000000)) ∧ ((866839539/1000000000) ≤ Real.sin (537/512) ∧ Real.sin (537/512) ≤ (8668395391/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp43 : (3377441/16777216) ≤ (((16:ℕ)):ℝ)^(-((37/64):ℝ)) :=
  rpow_lo 16 (by norm_num) (37/64) 148 256 (3377441/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp44 : (((16:ℕ)):ℝ)^(-((147/256):ℝ)) ≤ (3414223/16777216) :=
  rpow_hi 16 (by norm_num) (147/256) 147 256 (3414223/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt45 : ((-399372611/1250000000) ≤ Real.cos (3883/2048) ∧ Real.cos (3883/2048) ≤ (-3194980887/10000000000)) ∧ ((9475869201/10000000000) ≤ Real.sin (3883/2048) ∧ Real.sin (3883/2048) ≤ (4737934601/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp46 : (815279/4194304) ≤ (((17:ℕ)):ℝ)^(-((37/64):ℝ)) :=
  rpow_lo 17 (by norm_num) (37/64) 148 256 (815279/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp47 : (((17:ℕ)):ℝ)^(-((147/256):ℝ)) ≤ (3297413/16777216) :=
  rpow_hi 17 (by norm_num) (147/256) 147 256 (3297413/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt48 : ((-9018480177/10000000000) ≤ Real.cos (5519/2048) ∧ Real.cos (5519/2048) ≤ (-563655011/625000000)) ∧ ((864106829/2000000000) ≤ Real.sin (5519/2048) ∧ Real.sin (5519/2048) ≤ (2160267073/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp49 : (3155115/16777216) ≤ (((18:ℕ)):ℝ)^(-((37/64):ℝ)) :=
  rpow_lo 18 (by norm_num) (37/64) 148 256 (3155115/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp50 : (((18:ℕ)):ℝ)^(-((147/256):ℝ)) ≤ (99717/524288) :=
  rpow_hi 18 (by norm_num) (147/256) 147 256 (99717/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt51 : ((-952758911/1000000000) ≤ Real.cos (3533/1024) ∧ Real.cos (3533/1024) ≤ (-9527589109/10000000000)) ∧ ((-3037276043/10000000000) ≤ Real.sin (3533/1024) ∧ Real.sin (3533/1024) ≤ (-1518638021/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp52 : (3058019/16777216) ≤ (((19:ℕ)):ℝ)^(-((37/64):ℝ)) :=
  rpow_lo 19 (by norm_num) (37/64) 148 256 (3058019/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp53 : (((19:ℕ)):ℝ)^(-((147/256):ℝ)) ≤ (3093399/16777216) :=
  rpow_hi 19 (by norm_num) (147/256) 147 256 (3093399/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt54 : ((-2593786791/5000000000) ≤ Real.cos (4267/1024) ∧ Real.cos (4267/1024) ≤ (-5187573581/10000000000)) ∧ ((-8549215189/10000000000) ≤ Real.sin (4267/1024) ∧ Real.sin (4267/1024) ≤ (-2137303797/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp55 : (742167/4194304) ≤ (((20:ℕ)):ℝ)^(-((37/64):ℝ)) :=
  rpow_lo 20 (by norm_num) (37/64) 148 256 (742167/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp56 : (((20:ℕ)):ℝ)^(-((147/256):ℝ)) ≤ (93863/524288) :=
  rpow_hi 20 (by norm_num) (147/256) 147 256 (93863/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt57 : ((170383077/1250000000) ≤ Real.cos (9931/2048) ∧ Real.cos (9931/2048) ≤ (1363064617/10000000000)) ∧ ((-1238333399/1250000000) ≤ Real.sin (9931/2048) ∧ Real.sin (9931/2048) ≤ (-9906667191/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp58 : (2886101/16777216) ≤ (((21:ℕ)):ℝ)^(-((37/64):ℝ)) :=
  rpow_lo 21 (by norm_num) (37/64) 148 256 (2886101/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp59 : (((21:ℕ)):ℝ)^(-((147/256):ℝ)) ≤ (1460317/8388608) :=
  rpow_hi 21 (by norm_num) (147/256) 147 256 (1460317/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt60 : ((-2412955471/2500000000) ≤ Real.cos (109/32) ∧ Real.cos (109/32) ≤ (-9651821883/10000000000)) ∧ ((-653946401/2500000000) ≤ Real.sin (109/32) ∧ Real.sin (109/32) ≤ (-2615785603/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt61 : ((-75120551/80000000) ≤ Real.cos (5715/2048) ∧ Real.cos (5715/2048) ≤ (-4695034437/5000000000)) ∧ ((859745839/2500000000) ≤ Real.sin (5715/2048) ∧ Real.sin (5715/2048) ≤ (3438983357/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt62 : ((1726817507/2000000000) ≤ Real.cos (1083/2048) ∧ Real.cos (1083/2048) ≤ (539630471/625000000)) ∧ ((5045050289/10000000000) ≤ Real.sin (1083/2048) ∧ Real.sin (1083/2048) ≤ (504505029/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt63 : ((-8745173531/10000000000) ≤ Real.cos (7471/2048) ∧ Real.cos (7471/2048) ≤ (-874517353/1000000000)) ∧ ((-242497113/500000000) ≤ Real.sin (7471/2048) ∧ Real.sin (7471/2048) ≤ (-4849942259/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt64 : ((9962691541/10000000000) ≤ Real.cos (12691/2048) ∧ Real.cos (12691/2048) ≤ (4981345771/5000000000)) ∧ ((-172600957/2000000000) ≤ Real.sin (12691/2048) ∧ Real.sin (12691/2048) ≤ (-53937799/625000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt65 : ((-1193213727/2500000000) ≤ Real.cos (1059/512) ∧ Real.cos (1059/512) ≤ (-4772854907/10000000000)) ∧ ((8787482917/10000000000) ≤ Real.sin (1059/512) ∧ Real.sin (1059/512) ≤ (4393741459/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt66 : ((-7013790511/10000000000) ≤ Real.cos (8059/2048) ∧ Real.cos (8059/2048) ≤ (-701379051/1000000000)) ∧ ((-7127884867/10000000000) ≤ Real.sin (8059/2048) ∧ Real.sin (8059/2048) ≤ (-3563942433/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt67 : ((238682229/312500000) ≤ Real.cos (11431/2048) ∧ Real.cos (11431/2048) ≤ (7637831329/10000000000)) ∧ ((-1613682369/2500000000) ≤ Real.sin (11431/2048) ∧ Real.sin (11431/2048) ≤ (-258189179/400000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt68 : ((448260561/625000000) ≤ Real.cos (1579/2048) ∧ Real.cos (1579/2048) ≤ (7172168977/10000000000)) ∧ ((3484249997/5000000000) ≤ Real.sin (1579/2048) ∧ Real.sin (1579/2048) ≤ (1393699999/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt69 : ((-5074570187/10000000000) ≤ Real.cos (4307/2048) ∧ Real.cos (4307/2048) ≤ (-2537285093/5000000000)) ∧ ((8616770707/10000000000) ≤ Real.sin (4307/2048) ∧ Real.sin (4307/2048) ≤ (2154192677/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt70 : ((-4921226031/5000000000) ≤ Real.cos (3399/1024) ∧ Real.cos (3399/1024) ≤ (-9842452061/10000000000)) ∧ ((-442022159/2500000000) ≤ Real.sin (3399/1024) ∧ Real.sin (3399/1024) ≤ (-353617727/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt71 : ((-1352500301/5000000000) ≤ Real.cos (4545/1024) ∧ Real.cos (4545/1024) ≤ (-2705000601/10000000000)) ∧ ((-481359979/500000000) ≤ Real.sin (4545/1024) ∧ Real.sin (4545/1024) ≤ (-9627199579/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt72 : ((6901759091/10000000000) ≤ Real.cos (11211/2048) ∧ Real.cos (11211/2048) ≤ (1725439773/2500000000)) ∧ ((-361820817/500000000) ≤ Real.sin (11211/2048) ∧ Real.sin (11211/2048) ≤ (-7236416339/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt73 : ((9878936499/10000000000) ≤ Real.cos (319/2048) ∧ Real.cos (319/2048) ≤ (19757873/20000000)) ∧ ((1551326413/10000000000) ≤ Real.sin (319/2048) ∧ Real.sin (319/2048) ≤ (775663207/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt74 : ((981898703/2000000000) ≤ Real.cos (1083/1024) ∧ Real.cos (1083/1024) ≤ (1227373379/2500000000)) ∧ ((2177970291/2500000000) ≤ Real.sin (1083/1024) ∧ Real.sin (1083/1024) ≤ (1742376233/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt75 : ((-328275303/1000000000) ≤ Real.cos (1951/1024) ∧ Real.cos (1951/1024) ≤ (-3282753029/10000000000)) ∧ ((9445820903/10000000000) ≤ Real.sin (1951/1024) ∧ Real.sin (1951/1024) ≤ (1180727613/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt76 : ((-9058174579/10000000000) ≤ Real.cos (2769/1024) ∧ Real.cos (2769/1024) ≤ (-4529087289/5000000000)) ∧ ((4236681873/10000000000) ≤ Real.sin (2769/1024) ∧ Real.sin (2769/1024) ≤ (2118340937/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt77 : ((-1187184297/1250000000) ≤ Real.cos (3543/1024) ∧ Real.cos (3543/1024) ≤ (-15195959/16000000)) ∧ ((-3130172599/10000000000) ≤ Real.sin (3543/1024) ∧ Real.sin (3543/1024) ≤ (-1565086299/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt78 : ((-2551919559/5000000000) ≤ Real.cos (4277/1024) ∧ Real.cos (4277/1024) ≤ (-5103839117/10000000000)) ∧ ((-8599466627/10000000000) ≤ Real.sin (4277/1024) ∧ Real.sin (4277/1024) ≤ (-4299733313/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt79 : ((9123393/62500000) ≤ Real.cos (9951/2048) ∧ Real.cos (9951/2048) ≤ (1459742881/10000000000)) ∧ ((-9892883843/10000000000) ≤ Real.sin (9951/2048) ∧ Real.sin (9951/2048) ≤ (-4946441921/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt80 : ((-4823347261/5000000000) ≤ Real.cos (1745/512) ∧ Real.cos (1745/512) ≤ (-9646694521/10000000000)) ∧ ((-1317315909/5000000000) ≤ Real.sin (1745/512) ∧ Real.sin (1745/512) ≤ (-2634631817/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp81 : (2817103/4194304) ≤ (((2:ℕ)):ℝ)^(-((147/256):ℝ)) :=
  rpow_lo 2 (by norm_num) (147/256) 147 256 (2817103/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp82 : (((2:ℕ)):ℝ)^(-((73/128):ℝ)) ≤ (11298969/16777216) :=
  rpow_hi 2 (by norm_num) (73/128) 146 256 (11298969/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt83 : ((-9403430729/10000000000) ≤ Real.cos (5723/2048) ∧ Real.cos (5723/2048) ≤ (-1175428841/1250000000)) ∧ ((425284657/1250000000) ≤ Real.sin (5723/2048) ∧ Real.sin (5723/2048) ≤ (3402277257/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp84 : (8927869/16777216) ≤ (((3:ℕ)):ℝ)^(-((147/256):ℝ)) :=
  rpow_lo 3 (by norm_num) (147/256) 147 256 (8927869/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp85 : (((3:ℕ)):ℝ)^(-((73/128):ℝ)) ≤ (4483135/8388608) :=
  rpow_hi 3 (by norm_num) (73/128) 146 256 (4483135/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt86 : ((1722366721/2000000000) ≤ Real.cos (273/512) ∧ Real.cos (273/512) ≤ (4305916803/5000000000)) ∧ ((5082944219/10000000000) ≤ Real.sin (273/512) ∧ Real.sin (273/512) ≤ (254147211/500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp87 : (7568427/16777216) ≤ (((4:ℕ)):ℝ)^(-((147/256):ℝ)) :=
  rpow_lo 4 (by norm_num) (147/256) 147 256 (7568427/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp88 : (((4:ℕ)):ℝ)^(-((73/128):ℝ)) ≤ (951191/2097152) :=
  rpow_hi 4 (by norm_num) (73/128) 146 256 (951191/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt89 : ((-8718998019/10000000000) ≤ Real.cos (3741/1024) ∧ Real.cos (3741/1024) ≤ (-4359499009/5000000000)) ∧ ((-195873729/400000000) ≤ Real.sin (3741/1024) ∧ Real.sin (3741/1024) ≤ (-612105403/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp90 : (6658219/16777216) ≤ (((5:ℕ)):ℝ)^(-((147/256):ℝ)) :=
  rpow_lo 5 (by norm_num) (147/256) 147 256 (6658219/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp91 : (((5:ℕ)):ℝ)^(-((73/128):ℝ)) ≤ (6700215/16777216) :=
  rpow_hi 5 (by norm_num) (73/128) 146 256 (6700215/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt92 : ((249189429/250000000) ≤ Real.cos (12703/2048) ∧ Real.cos (12703/2048) ≤ (9967577161/10000000000)) ∧ ((-402307579/5000000000) ≤ Real.sin (12703/2048) ∧ Real.sin (12703/2048) ≤ (-804615157/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp93 : (5996401/16777216) ≤ (((6:ℕ)):ℝ)^(-((147/256):ℝ)) :=
  rpow_lo 6 (by norm_num) (147/256) 147 256 (5996401/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp94 : (((6:ℕ)):ℝ)^(-((73/128):ℝ)) ≤ (6038523/16777216) :=
  rpow_hi 6 (by norm_num) (73/128) 146 256 (6038523/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt95 : ((-4828538299/10000000000) ≤ Real.cos (4249/2048) ∧ Real.cos (4249/2048) ≤ (-2414269149/5000000000)) ∧ ((8757009643/10000000000) ≤ Real.sin (4249/2048) ∧ Real.sin (4249/2048) ≤ (2189252411/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp96 : (5488435/16777216) ≤ (((7:ℕ)):ℝ)^(-((147/256):ℝ)) :=
  rpow_lo 7 (by norm_num) (147/256) 147 256 (5488435/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp97 : (((7:ℕ)):ℝ)^(-((73/128):ℝ)) ≤ (2765159/8388608) :=
  rpow_hi 7 (by norm_num) (73/128) 146 256 (2765159/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt98 : ((-6964901239/10000000000) ≤ Real.cos (8073/2048) ∧ Real.cos (8073/2048) ≤ (-3482450619/5000000000)) ∧ ((-1435132757/2000000000) ≤ Real.sin (8073/2048) ∧ Real.sin (8073/2048) ≤ (-896957973/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp99 : (1270833/4194304) ≤ (((8:ℕ)):ℝ)^(-((147/256):ℝ)) :=
  rpow_lo 8 (by norm_num) (147/256) 147 256 (1270833/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp100 : (((8:ℕ)):ℝ)^(-((73/128):ℝ)) ≤ (1281199/4194304) :=
  rpow_hi 8 (by norm_num) (73/128) 146 256 (1281199/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt101 : ((3840888327/5000000000) ≤ Real.cos (11445/2048) ∧ Real.cos (11445/2048) ≤ (1536355331/2000000000)) ∧ ((-6402367331/10000000000) ≤ Real.sin (11445/2048) ∧ Real.sin (11445/2048) ≤ (-640236733/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp102 : (2375449/8388608) ≤ (((9:ℕ)):ℝ)^(-((147/256):ℝ)) :=
  rpow_lo 9 (by norm_num) (147/256) 147 256 (2375449/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp103 : (((9:ℕ)):ℝ)^(-((73/128):ℝ)) ≤ (4791855/16777216) :=
  rpow_hi 9 (by norm_num) (73/128) 146 256 (4791855/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt104 : ((3560469121/5000000000) ≤ Real.cos (797/1024) ∧ Real.cos (797/1024) ≤ (7120938243/10000000000)) ∧ ((140416863/200000000) ≤ Real.sin (797/1024) ∧ Real.sin (797/1024) ≤ (7020843151/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp105 : (4471991/16777216) ≤ (((10:ℕ)):ℝ)^(-((147/256):ℝ)) :=
  rpow_lo 10 (by norm_num) (147/256) 147 256 (4471991/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp106 : (((10:ℕ)):ℝ)^(-((73/128):ℝ)) ≤ (282025/1048576) :=
  rpow_hi 10 (by norm_num) (73/128) 146 256 (282025/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt107 : ((-5145920469/10000000000) ≤ Real.cos (1081/512) ∧ Real.cos (1081/512) ≤ (-1286480117/2500000000)) ∧ ((4287175717/5000000000) ≤ Real.sin (1081/512) ∧ Real.sin (1081/512) ≤ (1714870287/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp108 : (1058455/4194304) ≤ (((11:ℕ)):ℝ)^(-((147/256):ℝ)) :=
  rpow_lo 11 (by norm_num) (147/256) 147 256 (1058455/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp109 : (((11:ℕ)):ℝ)^(-((73/128):ℝ)) ≤ (4273669/16777216) :=
  rpow_hi 11 (by norm_num) (73/128) 146 256 (4273669/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt110 : ((-2456859157/2500000000) ≤ Real.cos (6815/2048) ∧ Real.cos (6815/2048) ≤ (-9827436627/10000000000)) ∧ ((-924863413/5000000000) ≤ Real.sin (6815/2048) ∧ Real.sin (6815/2048) ≤ (-73989073/400000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp111 : (4027481/16777216) ≤ (((12:ℕ)):ℝ)^(-((147/256):ℝ)) :=
  rpow_lo 12 (by norm_num) (147/256) 147 256 (4027481/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp112 : (((12:ℕ)):ℝ)^(-((73/128):ℝ)) ≤ (2033385/8388608) :=
  rpow_hi 12 (by norm_num) (73/128) 146 256 (2033385/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt113 : ((-2624995051/10000000000) ≤ Real.cos (9107/2048) ∧ Real.cos (9107/2048) ≤ (-52499901/200000000)) ∧ ((-9649321271/10000000000) ≤ Real.sin (9107/2048) ∧ Real.sin (9107/2048) ≤ (-964932127/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp114 : (3846559/16777216) ≤ (((13:ℕ)):ℝ)^(-((147/256):ℝ)) :=
  rpow_lo 13 (by norm_num) (147/256) 147 256 (3846559/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp115 : (((13:ℕ)):ℝ)^(-((73/128):ℝ)) ≤ (1942649/8388608) :=
  rpow_hi 13 (by norm_num) (73/128) 146 256 (1942649/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt116 : ((6965093017/10000000000) ≤ Real.cos (11229/2048) ∧ Real.cos (11229/2048) ≤ (3482546509/5000000000)) ∧ ((-7175477633/10000000000) ≤ Real.sin (11229/2048) ∧ Real.sin (11229/2048) ≤ (-56058419/78125000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp117 : (1843153/8388608) ≤ (((14:ℕ)):ℝ)^(-((147/256):ℝ)) :=
  rpow_lo 14 (by norm_num) (147/256) 147 256 (1843153/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp118 : (((14:ℕ)):ℝ)^(-((73/128):ℝ)) ≤ (3724509/16777216) :=
  rpow_hi 14 (by norm_num) (73/128) 146 256 (3724509/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt119 : ((986492041/1000000000) ≤ Real.cos (337/2048) ∧ Real.cos (337/2048) ≤ (9864920411/10000000000)) ∧ ((25595187/156250000) ≤ Real.sin (337/2048) ∧ Real.sin (337/2048) ≤ (1638091969/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp120 : (3543121/16777216) ≤ (((15:ℕ)):ℝ)^(-((147/256):ℝ)) :=
  rpow_lo 15 (by norm_num) (147/256) 147 256 (3543121/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp121 : (((15:ℕ)):ℝ)^(-((73/128):ℝ)) ≤ (3580805/16777216) :=
  rpow_hi 15 (by norm_num) (73/128) 146 256 (3580805/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt122 : ((2414230141/5000000000) ≤ Real.cos (2185/2048) ∧ Real.cos (2185/2048) ≤ (4828460283/10000000000)) ∧ ((437852633/500000000) ≤ Real.sin (2185/2048) ∧ Real.sin (2185/2048) ≤ (8757052661/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp123 : (1707109/8388608) ≤ (((16:ℕ)):ℝ)^(-((147/256):ℝ)) :=
  rpow_lo 16 (by norm_num) (147/256) 147 256 (1707109/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp124 : (((16:ℕ)):ℝ)^(-((73/128):ℝ)) ≤ (1725701/8388608) :=
  rpow_hi 16 (by norm_num) (73/128) 146 256 (1725701/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt125 : ((-3370242629/10000000000) ≤ Real.cos (3921/2048) ∧ Real.cos (3921/2048) ≤ (-842560657/2500000000)) ∧ ((4707479809/5000000000) ≤ Real.sin (3921/2048) ∧ Real.sin (3921/2048) ≤ (9414959619/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp126 : (25761/131072) ≤ (((17:ℕ)):ℝ)^(-((147/256):ℝ)) :=
  rpow_lo 17 (by norm_num) (147/256) 147 256 (25761/131072) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp127 : (((17:ℕ)):ℝ)^(-((73/128):ℝ)) ≤ (3334109/16777216) :=
  rpow_hi 17 (by norm_num) (73/128) 146 256 (3334109/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt128 : ((-2274778961/2500000000) ≤ Real.cos (2779/1024) ∧ Real.cos (2779/1024) ≤ (-9099115843/10000000000)) ∧ ((1037005631/2500000000) ≤ Real.sin (2779/1024) ∧ Real.sin (2779/1024) ≤ (165920901/400000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp129 : (3190939/16777216) ≤ (((18:ℕ)):ℝ)^(-((147/256):ℝ)) :=
  rpow_lo 18 (by norm_num) (147/256) 147 256 (3190939/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp130 : (((18:ℕ)):ℝ)^(-((73/128):ℝ)) ≤ (403397/2097152) :=
  rpow_hi 18 (by norm_num) (73/128) 146 256 (403397/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt131 : ((-4733226949/5000000000) ≤ Real.cos (3553/1024) ∧ Real.cos (3553/1024) ≤ (-9466453897/10000000000)) ∧ ((-3222770641/10000000000) ≤ Real.sin (3553/1024) ∧ Real.sin (3553/1024) ≤ (-40284633/125000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp132 : (1546697/8388608) ≤ (((19:ℕ)):ℝ)^(-((147/256):ℝ)) :=
  rpow_lo 19 (by norm_num) (147/256) 147 256 (1546697/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp133 : (((19:ℕ)):ℝ)^(-((73/128):ℝ)) ≤ (97787/524288) :=
  rpow_hi 19 (by norm_num) (73/128) 146 256 (97787/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt134 : ((-2507697113/5000000000) ≤ Real.cos (8575/2048) ∧ Real.cos (8575/2048) ≤ (-200615769/400000000)) ∧ ((-8651347917/10000000000) ≤ Real.sin (8575/2048) ∧ Real.sin (8575/2048) ≤ (-2162836979/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp135 : (3003611/16777216) ≤ (((20:ℕ)):ℝ)^(-((147/256):ℝ)) :=
  rpow_lo 20 (by norm_num) (147/256) 147 256 (3003611/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp136 : (((20:ℕ)):ℝ)^(-((73/128):ℝ)) ≤ (3038971/16777216) :=
  rpow_hi 20 (by norm_num) (73/128) 146 256 (3038971/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt137 : ((780552533/5000000000) ≤ Real.cos (2493/512) ∧ Real.cos (2493/512) ≤ (1561105067/10000000000)) ∧ ((-4938697981/5000000000) ≤ Real.sin (2493/512) ∧ Real.sin (2493/512) ≤ (-9877395961/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp138 : (2920629/16777216) ≤ (((21:ℕ)):ℝ)^(-((147/256):ℝ)) :=
  rpow_lo 21 (by norm_num) (147/256) 147 256 (2920629/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp139 : (((21:ℕ)):ℝ)^(-((73/128):ℝ)) ≤ (369447/2097152) :=
  rpow_hi 21 (by norm_num) (73/128) 146 256 (369447/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt140 : ((7223138189/10000000000) ≤ Real.cos (1413/256) ∧ Real.cos (1413/256) ≤ (722313819/1000000000)) ∧ ((-3457827161/5000000000) ≤ Real.sin (1413/256) ∧ Real.sin (1413/256) ≤ (-6915654321/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp141 : (710911/4194304) ≤ (((22:ℕ)):ℝ)^(-((147/256):ℝ)) :=
  rpow_lo 22 (by norm_num) (147/256) 147 256 (710911/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp142 : (((22:ℕ)):ℝ)^(-((73/128):ℝ)) ≤ (2878193/16777216) :=
  rpow_hi 22 (by norm_num) (73/128) 146 256 (2878193/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt143 : ((-2410058393/2500000000) ≤ Real.cos (6985/2048) ∧ Real.cos (6985/2048) ≤ (-9640233571/10000000000)) ∧ ((-2658175443/10000000000) ≤ Real.sin (6985/2048) ∧ Real.sin (6985/2048) ≤ (-1329087721/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt144 : ((-588437791/625000000) ≤ Real.cos (2865/1024) ∧ Real.cos (2865/1024) ≤ (-1883000931/2000000000)) ∧ ((842529203/2500000000) ≤ Real.sin (2865/1024) ∧ Real.sin (2865/1024) ≤ (3370116813/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt145 : ((429345599/500000000) ≤ Real.cos (551/1024) ∧ Real.cos (551/1024) ≤ (8586911981/10000000000)) ∧ ((1281233357/2500000000) ≤ Real.sin (551/1024) ∧ Real.sin (551/1024) ≤ (5124933429/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt146 : ((-271642843/312500000) ≤ Real.cos (7493/2048) ∧ Real.cos (7493/2048) ≤ (-347702839/400000000)) ∧ ((-2471801461/5000000000) ≤ Real.sin (7493/2048) ∧ Real.sin (7493/2048) ≤ (-4943602921/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt147 : ((9972120571/10000000000) ≤ Real.cos (12715/2048) ∧ Real.cos (12715/2048) ≤ (2493030143/2500000000)) ∧ ((-186549477/2500000000) ≤ Real.sin (12715/2048) ∧ Real.sin (12715/2048) ≤ (-746197907/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt148 : ((-976805427/2000000000) ≤ Real.cos (2131/1024) ∧ Real.cos (2131/1024) ≤ (-2442013567/5000000000)) ∧ ((8726183527/10000000000) ≤ Real.sin (2131/1024) ∧ Real.sin (2131/1024) ≤ (1090772941/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt149 : ((-6915686497/10000000000) ≤ Real.cos (8087/2048) ∧ Real.cos (8087/2048) ≤ (-216115203/312500000)) ∧ ((-902888423/1250000000) ≤ Real.sin (8087/2048) ∧ Real.sin (8087/2048) ≤ (-7223107383/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt150 : ((7728462533/10000000000) ≤ Real.cos (2865/512) ∧ Real.cos (2865/512) ≤ (3864231267/5000000000)) ∧ ((-6345933097/10000000000) ≤ Real.sin (2865/512) ∧ Real.sin (2865/512) ≤ (-793241637/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt151 : ((141317423/200000000) ≤ Real.cos (805/1024) ∧ Real.cos (805/1024) ≤ (7065871151/10000000000)) ∧ ((442266291/625000000) ≤ Real.sin (805/1024) ∧ Real.sin (805/1024) ≤ (7076260657/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt152 : ((-1303187467/2500000000) ≤ Real.cos (1085/512) ∧ Real.cos (1085/512) ≤ (-5212749867/10000000000)) ∧ ((8533887673/10000000000) ≤ Real.sin (1085/512) ∧ Real.sin (1085/512) ≤ (4266943837/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt153 : ((-9811744059/10000000000) ≤ Real.cos (427/128) ∧ Real.cos (427/128) ≤ (-4905872029/5000000000)) ∧ ((-965618783/5000000000) ≤ Real.sin (427/128) ∧ Real.sin (427/128) ≤ (-386247513/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt154 : ((-2540086269/10000000000) ≤ Real.cos (9125/2048) ∧ Real.cos (9125/2048) ≤ (-635021567/2500000000)) ∧ ((-9672019529/10000000000) ≤ Real.sin (9125/2048) ∧ Real.sin (9125/2048) ≤ (-1209002441/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt155 : ((702788891/1000000000) ≤ Real.cos (11247/2048) ∧ Real.cos (11247/2048) ≤ (7027888911/10000000000)) ∧ ((-7113984641/10000000000) ≤ Real.sin (11247/2048) ∧ Real.sin (11247/2048) ≤ (-11115601/15625000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt156 : ((2462535571/2500000000) ≤ Real.cos (355/2048) ∧ Real.cos (355/2048) ≤ (1970028457/2000000000)) ∧ ((215591373/1250000000) ≤ Real.sin (355/2048) ∧ Real.sin (355/2048) ≤ (344946197/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt157 : ((4747011471/10000000000) ≤ Real.cos (551/512) ∧ Real.cos (551/512) ≤ (296688217/625000000)) ∧ ((176029409/200000000) ≤ Real.sin (551/512) ∧ Real.sin (551/512) ≤ (8801470451/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt158 : ((-3457442157/10000000000) ≤ Real.cos (985/512) ∧ Real.cos (985/512) ≤ (-864360539/2500000000)) ∧ ((4691644001/5000000000) ≤ Real.sin (985/512) ∧ Real.sin (985/512) ≤ (9383288003/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt159 : ((-9137206349/10000000000) ≤ Real.cos (5577/2048) ∧ Real.cos (5577/2048) ≤ (-2284301587/2500000000)) ∧ ((2031714801/5000000000) ≤ Real.sin (5577/2048) ∧ Real.sin (5577/2048) ≤ (4063429603/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt160 : ((-9434530637/10000000000) ≤ Real.cos (3563/1024) ∧ Real.cos (3563/1024) ≤ (-2358632659/2500000000)) ∧ ((-1657530669/5000000000) ≤ Real.sin (3563/1024) ∧ Real.sin (3563/1024) ≤ (-3315061337/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt161 : ((-2465335299/5000000000) ≤ Real.cos (8595/2048) ∧ Real.cos (8595/2048) ≤ (-4930670597/10000000000)) ∧ ((-543744567/625000000) ≤ Real.sin (8595/2048) ∧ Real.sin (8595/2048) ≤ (-8699913071/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt162 : ((1657488039/10000000000) ≤ Real.cos (1249/256) ∧ Real.cos (1249/256) ≤ (41437201/250000000)) ∧ ((-197233601/200000000) ≤ Real.sin (1249/256) ∧ Real.sin (1249/256) ≤ (-9861680049/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt163 : ((7293669691/10000000000) ≤ Real.cos (11325/2048) ∧ Real.cos (11325/2048) ≤ (1823417423/2500000000)) ∧ ((-1710306669/2500000000) ≤ Real.sin (11325/2048) ∧ Real.sin (11325/2048) ≤ (-273649067/400000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt164 : ((4956622823/5000000000) ≤ Real.cos (6299/1024) ∧ Real.cos (6299/1024) ≤ (9913245647/10000000000)) ∧ ((-82147941/625000000) ≤ Real.sin (6299/1024) ∧ Real.sin (6299/1024) ≤ (-262873411/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp165 : (1385989/8388608) ≤ (((23:ℕ)):ℝ)^(-((147/256):ℝ)) :=
  rpow_lo 23 (by norm_num) (147/256) 147 256 (1385989/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp166 : (((23:ℕ)):ℝ)^(-((73/128):ℝ)) ≤ (21923/131072) :=
  rpow_hi 23 (by norm_num) (73/128) 146 256 (21923/131072) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp167 : (2809515/16777216) ≤ (((22:ℕ)):ℝ)^(-((37/64):ℝ)) :=
  rpow_lo 22 (by norm_num) (37/64) 148 256 (2809515/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp168 : (((22:ℕ)):ℝ)^(-((147/256):ℝ)) ≤ (2843649/16777216) :=
  rpow_hi 22 (by norm_num) (147/256) 147 256 (2843649/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt169 : ((-4816857581/5000000000) ≤ Real.cos (3495/1024) ∧ Real.cos (3495/1024) ≤ (-9633715161/10000000000)) ∧ ((-335212903/1250000000) ≤ Real.sin (3495/1024) ∧ Real.sin (3495/1024) ≤ (-2681703223/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp170 : (11329599/16777216) ≤ (((2:ℕ)):ℝ)^(-((145/256):ℝ)) :=
  rpow_lo 2 (by norm_num) (145/256) 145 256 (11329599/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp171 : (((2:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (11360321/16777216) :=
  rpow_hi 2 (by norm_num) (9/16) 144 256 (11360321/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt172 : ((-9428097311/10000000000) ≤ Real.cos (2869/1024) ∧ Real.cos (2869/1024) ≤ (-942809731/1000000000)) ∧ ((416664229/1250000000) ≤ Real.sin (2869/1024) ∧ Real.sin (2869/1024) ≤ (3333313833/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp173 : (4502413/8388608) ≤ (((3:ℕ)):ℝ)^(-((145/256):ℝ)) :=
  rpow_lo 3 (by norm_num) (145/256) 145 256 (4502413/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp174 : (((3:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (4521779/8388608) :=
  rpow_hi 3 (by norm_num) (9/16) 144 256 (4521779/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt175 : ((8564307457/10000000000) ≤ Real.cos (1111/2048) ∧ Real.cos (1111/2048) ≤ (4282153729/5000000000)) ∧ ((5162619273/10000000000) ≤ Real.sin (1111/2048) ∧ Real.sin (1111/2048) ≤ (2581309637/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp176 : (3825421/8388608) ≤ (((4:ℕ)):ℝ)^(-((145/256):ℝ)) :=
  rpow_lo 4 (by norm_num) (145/256) 145 256 (3825421/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp177 : (((4:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (3846195/8388608) :=
  rpow_hi 4 (by norm_num) (9/16) 144 256 (3846195/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt178 : ((-2166473291/2500000000) ≤ Real.cos (469/128) ∧ Real.cos (469/128) ≤ (-8665893163/10000000000)) ∧ ((-4990220003/10000000000) ≤ Real.sin (469/128) ∧ Real.sin (469/128) ≤ (-2495110001/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp179 : (3371233/8388608) ≤ (((5:ℕ)):ℝ)^(-((145/256):ℝ)) :=
  rpow_lo 5 (by norm_num) (145/256) 145 256 (3371233/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp180 : (((5:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (6784993/16777216) :=
  rpow_hi 5 (by norm_num) (9/16) 144 256 (6784993/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt181 : ((9976321617/10000000000) ≤ Real.cos (12727/2048) ∧ Real.cos (12727/2048) ≤ (4988160809/5000000000)) ∧ ((-687755039/10000000000) ≤ Real.sin (12727/2048) ∧ Real.sin (12727/2048) ≤ (-343877519/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp182 : (3040465/8388608) ≤ (((6:ℕ)):ℝ)^(-((145/256):ℝ)) :=
  rpow_lo 6 (by norm_num) (145/256) 145 256 (3040465/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp183 : (((6:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (6123645/16777216) :=
  rpow_hi 6 (by norm_num) (9/16) 144 256 (6123645/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt184 : ((-2469659591/5000000000) ≤ Real.cos (4275/2048) ∧ Real.cos (4275/2048) ≤ (-4939319181/10000000000)) ∧ ((8695005809/10000000000) ≤ Real.sin (4275/2048) ∧ Real.sin (4275/2048) ≤ (869500581/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp185 : (2786255/8388608) ≤ (((7:ℕ)):ℝ)^(-((145/256):ℝ)) :=
  rpow_lo 7 (by norm_num) (145/256) 145 256 (2786255/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp186 : (((7:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (5615035/16777216) :=
  rpow_hi 7 (by norm_num) (9/16) 144 256 (5615035/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt187 : ((-6866148587/10000000000) ≤ Real.cos (8101/2048) ∧ Real.cos (8101/2048) ≤ (-3433074293/5000000000)) ∧ ((-7270213449/10000000000) ≤ Real.sin (8101/2048) ∧ Real.sin (8101/2048) ≤ (-908776681/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp188 : (1291647/4194304) ≤ (((8:ℕ)):ℝ)^(-((145/256):ℝ)) :=
  rpow_lo 8 (by norm_num) (145/256) 145 256 (1291647/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp189 : (((8:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (1302183/4194304) :=
  rpow_hi 8 (by norm_num) (9/16) 144 256 (1302183/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt190 : ((7774733827/10000000000) ≤ Real.cos (11475/2048) ∧ Real.cos (11475/2048) ≤ (1943683457/2500000000)) ∧ ((-6289158443/10000000000) ≤ Real.sin (11475/2048) ∧ Real.sin (11475/2048) ≤ (-3144579221/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp191 : (4833155/16777216) ≤ (((9:ℕ)):ℝ)^(-((145/256):ℝ)) :=
  rpow_lo 9 (by norm_num) (145/256) 145 256 (4833155/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp192 : (((9:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (4874821/16777216) :=
  rpow_hi 9 (by norm_num) (9/16) 144 256 (4874821/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt193 : ((3505186397/5000000000) ≤ Real.cos (813/1024) ∧ Real.cos (813/1024) ≤ (1402074559/2000000000)) ∧ ((891405783/1250000000) ≤ Real.sin (813/1024) ∧ Real.sin (813/1024) ≤ (1426249253/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp194 : (4553165/16777216) ≤ (((10:ℕ)):ℝ)^(-((145/256):ℝ)) :=
  rpow_lo 10 (by norm_num) (145/256) 145 256 (4553165/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp195 : (((10:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (1148577/4194304) :=
  rpow_hi 10 (by norm_num) (9/16) 144 256 (1148577/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt196 : ((-1319815277/2500000000) ≤ Real.cos (1089/512) ∧ Real.cos (1089/512) ≤ (-5279261107/10000000000)) ∧ ((4246451523/5000000000) ≤ Real.sin (1089/512) ∧ Real.sin (1089/512) ≤ (8492903047/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp197 : (4313883/16777216) ≤ (((11:ℕ)):ℝ)^(-((145/256):ℝ)) :=
  rpow_lo 11 (by norm_num) (145/256) 145 256 (4313883/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp198 : (((11:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (4354485/16777216) :=
  rpow_hi 11 (by norm_num) (9/16) 144 256 (4354485/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt199 : ((-1959075087/2000000000) ≤ Real.cos (6849/2048) ∧ Real.cos (6849/2048) ≤ (-4897687717/5000000000)) ∧ ((-1006307619/5000000000) ≤ Real.sin (6849/2048) ∧ Real.sin (6849/2048) ≤ (-2012615237/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp200 : (64163/262144) ≤ (((12:ℕ)):ℝ)^(-((145/256):ℝ)) :=
  rpow_lo 12 (by norm_num) (145/256) 145 256 (64163/262144) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp201 : (((12:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (4146491/16777216) :=
  rpow_hi 12 (by norm_num) (9/16) 144 256 (4146491/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt202 : ((-2459714363/10000000000) ≤ Real.cos (4571/1024) ∧ Real.cos (4571/1024) ≤ (-1229857181/5000000000)) ∧ ((-9692770773/10000000000) ≤ Real.sin (4571/1024) ∧ Real.sin (4571/1024) ≤ (-2423192693/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp203 : (3924417/16777216) ≤ (((13:ℕ)):ℝ)^(-((145/256):ℝ)) :=
  rpow_lo 13 (by norm_num) (145/256) 145 256 (3924417/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp204 : (((13:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (990985/4194304) :=
  rpow_hi 13 (by norm_num) (9/16) 144 256 (990985/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt205 : ((7090141919/10000000000) ≤ Real.cos (11265/2048) ∧ Real.cos (11265/2048) ≤ (44313387/62500000)) ∧ ((-3525971057/5000000000) ≤ Real.sin (11265/2048) ∧ Real.sin (11265/2048) ≤ (-7051942113/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp206 : (1881549/8388608) ≤ (((14:ℕ)):ℝ)^(-((145/256):ℝ)) :=
  rpow_lo 14 (by norm_num) (145/256) 145 256 (1881549/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp207 : (((14:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (3802097/16777216) :=
  rpow_hi 14 (by norm_num) (9/16) 144 256 (3802097/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt208 : ((9834603263/10000000000) ≤ Real.cos (373/2048) ∧ Real.cos (373/2048) ≤ (38416419/39062500)) ∧ ((1811236771/10000000000) ≤ Real.sin (373/2048) ∧ Real.sin (373/2048) ≤ (452809193/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp209 : (56545/262144) ≤ (((15:ℕ)):ℝ)^(-((145/256):ℝ)) :=
  rpow_lo 15 (by norm_num) (145/256) 145 256 (56545/262144) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp210 : (((15:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (1828685/8388608) :=
  rpow_hi 15 (by norm_num) (9/16) 144 256 (1828685/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt211 : ((2334736223/5000000000) ≤ Real.cos (1111/1024) ∧ Real.cos (1111/1024) ≤ (4669472447/10000000000)) ∧ ((8842851749/10000000000) ≤ Real.sin (1111/1024) ∧ Real.sin (1111/1024) ≤ (35371407/40000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp212 : (872245/4194304) ≤ (((16:ℕ)):ℝ)^(-((145/256):ℝ)) :=
  rpow_lo 16 (by norm_num) (145/256) 145 256 (872245/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp213 : (((16:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (1763489/8388608) :=
  rpow_hi 16 (by norm_num) (9/16) 144 256 (1763489/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt214 : ((-886086027/2500000000) ≤ Real.cos (3959/2048) ∧ Real.cos (3959/2048) ≤ (-3544344107/10000000000)) ∧ ((467540439/500000000) ≤ Real.sin (3959/2048) ∧ Real.sin (3959/2048) ≤ (9350808781/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp215 : (3371209/16777216) ≤ (((17:ℕ)):ℝ)^(-((145/256):ℝ)) :=
  rpow_lo 17 (by norm_num) (145/256) 145 256 (3371209/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp216 : (((17:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (3408731/16777216) :=
  rpow_hi 17 (by norm_num) (9/16) 144 256 (3408731/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt217 : ((-2294112989/2500000000) ≤ Real.cos (5597/2048) ∧ Real.cos (5597/2048) ≤ (-1835290391/2000000000)) ∧ ((993501683/2500000000) ≤ Real.sin (5597/2048) ∧ Real.sin (5597/2048) ≤ (3974006733/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp218 : (1631907/8388608) ≤ (((18:ℕ)):ℝ)^(-((145/256):ℝ)) :=
  rpow_lo 18 (by norm_num) (145/256) 145 256 (1631907/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp219 : (((18:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (1650439/8388608) :=
  rpow_hi 18 (by norm_num) (9/16) 144 256 (1650439/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt220 : ((-2350426909/2500000000) ≤ Real.cos (3573/1024) ∧ Real.cos (3573/1024) ≤ (-1880341527/2000000000)) ∧ ((-212939743/625000000) ≤ Real.sin (3573/1024) ∧ Real.sin (3573/1024) ≤ (-3407035887/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp221 : (1582689/8388608) ≤ (((19:ℕ)):ℝ)^(-((145/256):ℝ)) :=
  rpow_lo 19 (by norm_num) (145/256) 145 256 (1582689/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp222 : (((19:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (200125/1048576) :=
  rpow_hi 19 (by norm_num) (9/16) 144 256 (200125/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt223 : ((-4845476749/10000000000) ≤ Real.cos (8615/2048) ∧ Real.cos (8615/2048) ≤ (-1211369187/2500000000)) ∧ ((-4373824273/5000000000) ≤ Real.sin (8615/2048) ∧ Real.sin (8615/2048) ≤ (-1749529709/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp224 : (3074737/16777216) ≤ (((20:ℕ)):ℝ)^(-((145/256):ℝ)) :=
  rpow_lo 20 (by norm_num) (145/256) 145 256 (3074737/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp225 : (((20:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (3110935/16777216) :=
  rpow_hi 20 (by norm_num) (9/16) 144 256 (3110935/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt226 : ((879259937/5000000000) ≤ Real.cos (10013/2048) ∧ Real.cos (10013/2048) ≤ (14068159/80000000)) ∧ ((-1230520773/1250000000) ≤ Real.sin (10013/2048) ∧ Real.sin (10013/2048) ≤ (-9844166183/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp227 : (1495465/8388608) ≤ (((21:ℕ)):ℝ)^(-((145/256):ℝ)) :=
  rpow_lo 21 (by norm_num) (145/256) 145 256 (1495465/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp228 : (((21:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (1513359/8388608) :=
  rpow_hi 21 (by norm_num) (9/16) 144 256 (1513359/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt229 : ((1840858581/2500000000) ≤ Real.cos (5673/1024) ∧ Real.cos (5673/1024) ≤ (294537373/400000000)) ∧ ((-6766079733/10000000000) ≤ Real.sin (5673/1024) ∧ Real.sin (5673/1024) ≤ (-1691519933/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp230 : (2913151/16777216) ≤ (((22:ℕ)):ℝ)^(-((145/256):ℝ)) :=
  rpow_lo 22 (by norm_num) (145/256) 145 256 (2913151/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp231 : (((22:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (2948543/16777216) :=
  rpow_hi 22 (by norm_num) (9/16) 144 256 (2948543/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt232 : ((9926201659/10000000000) ≤ Real.cos (12619/2048) ∧ Real.cos (12619/2048) ≤ (496310083/500000000)) ∧ ((-1212650249/10000000000) ≤ Real.sin (12619/2048) ∧ Real.sin (12619/2048) ≤ (-151581281/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp233 : (177545/1048576) ≤ (((23:ℕ)):ℝ)^(-((145/256):ℝ)) :=
  rpow_lo 23 (by norm_num) (145/256) 145 256 (177545/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp234 : (((23:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (718933/4194304) :=
  rpow_hi 23 (by norm_num) (9/16) 144 256 (718933/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt235 : ((8899171577/10000000000) ≤ Real.cos (485/1024) ∧ Real.cos (485/1024) ≤ (4449585789/5000000000)) ∧ ((2280610951/5000000000) ≤ Real.sin (485/1024) ∧ Real.sin (485/1024) ≤ (4561221903/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp236 : (693265/4194304) ≤ (((24:ℕ)):ℝ)^(-((145/256):ℝ)) :=
  rpow_lo 24 (by norm_num) (145/256) 145 256 (693265/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp237 : (((24:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (2807705/16777216) :=
  rpow_hi 24 (by norm_num) (9/16) 144 256 (2807705/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt238 : ((501969497/1000000000) ≤ Real.cos (535/512) ∧ Real.cos (535/512) ≤ (5019694971/10000000000)) ∧ ((4324426621/5000000000) ≤ Real.sin (535/512) ∧ Real.sin (535/512) ≤ (8648853243/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp239 : (2709677/16777216) ≤ (((25:ℕ)):ℝ)^(-((145/256):ℝ)) :=
  rpow_lo 25 (by norm_num) (145/256) 145 256 (2709677/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp240 : (((25:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (85749/524288) :=
  rpow_hi 25 (by norm_num) (9/16) 144 256 (85749/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt241 : ((-9628459089/10000000000) ≤ Real.cos (3497/1024) ∧ Real.cos (3497/1024) ≤ (-601778693/625000000)) ∧ ((-2700513947/10000000000) ≤ Real.sin (3497/1024) ∧ Real.sin (3497/1024) ≤ (-1350256973/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt242 : ((-9439435379/10000000000) ≤ Real.cos (5745/2048) ∧ Real.cos (5745/2048) ≤ (-4719717689/5000000000)) ∧ ((1650534741/5000000000) ≤ Real.sin (5745/2048) ∧ Real.sin (5745/2048) ≤ (3301069483/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt243 : ((8538997361/10000000000) ≤ Real.cos (1121/2048) ∧ Real.cos (1121/2048) ≤ (4269498681/5000000000)) ∧ ((325273467/625000000) ≤ Real.sin (1121/2048) ∧ Real.sin (1121/2048) ≤ (5204375473/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt244 : ((-4319482677/5000000000) ≤ Real.cos (7515/2048) ∧ Real.cos (7515/2048) ≤ (-8638965353/10000000000)) ∧ ((-5036693123/10000000000) ≤ Real.sin (7515/2048) ∧ Real.sin (7515/2048) ≤ (-2518346561/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt245 : ((4990090077/5000000000) ≤ Real.cos (12739/2048) ∧ Real.cos (12739/2048) ≤ (1996036031/2000000000)) ∧ ((-314644279/5000000000) ≤ Real.sin (12739/2048) ∧ Real.sin (12739/2048) ≤ (-629288557/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt246 : ((-499441221/1000000000) ≤ Real.cos (67/32) ∧ Real.cos (67/32) ≤ (-4994412209/10000000000)) ∧ ((8663477747/10000000000) ≤ Real.sin (67/32) ∧ Real.sin (67/32) ≤ (2165869437/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt247 : ((-3408144911/5000000000) ≤ Real.cos (8115/2048) ∧ Real.cos (8115/2048) ≤ (-6816289821/10000000000)) ∧ ((-3658489889/5000000000) ≤ Real.sin (8115/2048) ∧ Real.sin (8115/2048) ≤ (-7316979777/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt248 : ((3910294027/5000000000) ≤ Real.cos (5745/1024) ∧ Real.cos (5745/1024) ≤ (1564117611/2000000000)) ∧ ((-6232046413/10000000000) ≤ Real.sin (5745/1024) ∧ Real.sin (5745/1024) ≤ (-1558011603/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt249 : ((6957954421/10000000000) ≤ Real.cos (1641/2048) ∧ Real.cos (1641/2048) ≤ (3478977211/5000000000)) ∧ ((1436480007/2000000000) ≤ Real.sin (1641/2048) ∧ Real.sin (1641/2048) ≤ (1795600009/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt250 : ((-334090633/625000000) ≤ Real.cos (1093/512) ∧ Real.cos (1093/512) ≤ (-5345450127/10000000000)) ∧ ((8451400057/10000000000) ≤ Real.sin (1093/512) ∧ Real.sin (1093/512) ≤ (4225700029/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt251 : ((-9779353109/10000000000) ≤ Real.cos (6865/2048) ∧ Real.cos (6865/2048) ≤ (-2444838277/2500000000)) ∧ ((-208907941/1000000000) ≤ Real.sin (6865/2048) ∧ Real.sin (6865/2048) ≤ (-2089079409/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt252 : ((-2379172977/10000000000) ≤ Real.cos (9159/2048) ∧ Real.cos (9159/2048) ≤ (-148698311/625000000)) ∧ ((-9712854161/10000000000) ≤ Real.sin (9159/2048) ∧ Real.sin (9159/2048) ≤ (-121410677/125000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt253 : ((3575923617/5000000000) ≤ Real.cos (11283/2048) ∧ Real.cos (11283/2048) ≤ (1430369447/2000000000)) ∧ ((-1747338711/2500000000) ≤ Real.sin (11283/2048) ∧ Real.sin (11283/2048) ≤ (-6989354843/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt254 : ((4908688407/5000000000) ≤ Real.cos (49/256) ∧ Real.cos (49/256) ≤ (1963475363/2000000000)) ∧ ((59449891/312500000) ≤ Real.sin (49/256) ∧ Real.sin (49/256) ≤ (1902396513/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt255 : ((9174469/20000000) ≤ Real.cos (2241/2048) ∧ Real.cos (2241/2048) ≤ (4587234501/10000000000)) ∧ ((8885790883/10000000000) ≤ Real.sin (2241/2048) ∧ Real.sin (2241/2048) ≤ (2221447721/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt256 : ((-3630941003/10000000000) ≤ Real.cos (1989/1024) ∧ Real.cos (1989/1024) ≤ (-1815470501/5000000000)) ∧ ((2329381187/2500000000) ≤ Real.sin (1989/1024) ∧ Real.sin (1989/1024) ≤ (9317524749/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt257 : ((-575807797/625000000) ≤ Real.cos (351/128) ∧ Real.cos (351/128) ≤ (-9212924751/10000000000)) ∧ ((972175959/2500000000) ≤ Real.sin (351/128) ∧ Real.sin (351/128) ≤ (3888703837/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt258 : ((-9369695251/10000000000) ≤ Real.cos (7165/2048) ∧ Real.cos (7165/2048) ≤ (-37478781/40000000)) ∧ ((-873527723/2500000000) ≤ Real.sin (7165/2048) ∧ Real.sin (7165/2048) ≤ (-3494110891/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt259 : ((-4759820803/10000000000) ≤ Real.cos (8635/2048) ∧ Real.cos (8635/2048) ≤ (-2379910401/5000000000)) ∧ ((-4397274893/5000000000) ≤ Real.sin (8635/2048) ∧ Real.sin (8635/2048) ≤ (-1758909957/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt260 : ((1854568929/10000000000) ≤ Real.cos (10033/2048) ∧ Real.cos (10033/2048) ≤ (185456893/1000000000)) ∧ ((-9826524009/10000000000) ≤ Real.sin (10033/2048) ∧ Real.sin (10033/2048) ≤ (-1228315501/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt261 : ((3714578579/5000000000) ≤ Real.cos (5683/1024) ∧ Real.cos (5683/1024) ≤ (7429157159/10000000000)) ∧ ((-1673462427/2500000000) ≤ Real.sin (5683/1024) ∧ Real.sin (5683/1024) ≤ (-6693849707/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt262 : ((4969057007/5000000000) ≤ Real.cos (395/64) ∧ Real.cos (395/64) ≤ (1987622803/2000000000)) ∧ ((-1110805941/10000000000) ≤ Real.sin (395/64) ∧ Real.sin (395/64) ≤ (-55540297/500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt263 : ((1769932313/2000000000) ≤ Real.cos (31/64) ∧ Real.cos (31/64) ≤ (4424830783/5000000000)) ∧ ((931310693/2000000000) ≤ Real.sin (31/64) ∧ Real.sin (31/64) ≤ (2328276733/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt264 : ((4926499533/10000000000) ≤ Real.cos (1081/1024) ∧ Real.cos (1081/1024) ≤ (2463249767/5000000000)) ∧ ((8702275699/10000000000) ≤ Real.sin (1081/1024) ∧ Real.sin (1081/1024) ≤ (87022757/100000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt265 : ((-166007383/5000000000) ≤ Real.cos (3285/2048) ∧ Real.cos (3285/2048) ≤ (-66402953/2000000000)) ∧ ((9994486789/10000000000) ≤ Real.sin (3285/2048) ∧ Real.sin (3285/2048) ≤ (999448679/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp266 : (1325073/8388608) ≤ (((26:ℕ)):ℝ)^(-((145/256):ℝ)) :=
  rpow_lo 26 (by norm_num) (145/256) 145 256 (1325073/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp267 : (((26:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (1342047/8388608) :=
  rpow_hi 26 (by norm_num) (9/16) 144 256 (1342047/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp268 : (2824741/4194304) ≤ (((2:ℕ)):ℝ)^(-((73/128):ℝ)) :=
  rpow_lo 2 (by norm_num) (73/128) 146 256 (2824741/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp269 : (((2:ℕ)):ℝ)^(-((145/256):ℝ)) ≤ (2832401/4194304) :=
  rpow_hi 2 (by norm_num) (145/256) 145 256 (2832401/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp270 : (8966265/16777216) ≤ (((3:ℕ)):ℝ)^(-((73/128):ℝ)) :=
  rpow_lo 3 (by norm_num) (73/128) 146 256 (8966265/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp271 : (((3:ℕ)):ℝ)^(-((145/256):ℝ)) ≤ (9004831/16777216) :=
  rpow_hi 3 (by norm_num) (145/256) 145 256 (9004831/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp272 : (7609523/16777216) ≤ (((4:ℕ)):ℝ)^(-((73/128):ℝ)) :=
  rpow_lo 4 (by norm_num) (73/128) 146 256 (7609523/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp273 : (((4:ℕ)):ℝ)^(-((145/256):ℝ)) ≤ (7650847/16777216) :=
  rpow_hi 4 (by norm_num) (145/256) 145 256 (7650847/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp274 : (3350105/8388608) ≤ (((5:ℕ)):ℝ)^(-((73/128):ℝ)) :=
  rpow_lo 5 (by norm_num) (73/128) 146 256 (3350105/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp275 : (((5:ℕ)):ℝ)^(-((145/256):ℝ)) ≤ (6742471/16777216) :=
  rpow_hi 5 (by norm_num) (145/256) 145 256 (6742471/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp276 : (3019259/8388608) ≤ (((6:ℕ)):ℝ)^(-((73/128):ℝ)) :=
  rpow_lo 6 (by norm_num) (73/128) 146 256 (3019259/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp277 : (((6:ℕ)):ℝ)^(-((145/256):ℝ)) ≤ (6080935/16777216) :=
  rpow_hi 6 (by norm_num) (145/256) 145 256 (6080935/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp278 : (5530313/16777216) ≤ (((7:ℕ)):ℝ)^(-((73/128):ℝ)) :=
  rpow_lo 7 (by norm_num) (73/128) 146 256 (5530313/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp279 : (((7:ℕ)):ℝ)^(-((145/256):ℝ)) ≤ (5572515/16777216) :=
  rpow_hi 7 (by norm_num) (145/256) 145 256 (5572515/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp280 : (5124791/16777216) ≤ (((8:ℕ)):ℝ)^(-((73/128):ℝ)) :=
  rpow_lo 8 (by norm_num) (73/128) 146 256 (5124791/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp281 : (((8:ℕ)):ℝ)^(-((145/256):ℝ)) ≤ (5166593/16777216) :=
  rpow_hi 8 (by norm_num) (145/256) 145 256 (5166593/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp282 : (2395925/8388608) ≤ (((9:ℕ)):ℝ)^(-((73/128):ℝ)) :=
  rpow_lo 9 (by norm_num) (73/128) 146 256 (2395925/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp283 : (((9:ℕ)):ℝ)^(-((145/256):ℝ)) ≤ (604145/2097152) :=
  rpow_hi 9 (by norm_num) (145/256) 145 256 (604145/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp284 : (4512395/16777216) ≤ (((10:ℕ)):ℝ)^(-((73/128):ℝ)) :=
  rpow_lo 10 (by norm_num) (73/128) 146 256 (4512395/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp285 : (((10:ℕ)):ℝ)^(-((145/256):ℝ)) ≤ (2276585/8388608) :=
  rpow_hi 10 (by norm_num) (145/256) 145 256 (2276585/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp286 : (8347/32768) ≤ (((11:ℕ)):ℝ)^(-((73/128):ℝ)) :=
  rpow_lo 11 (by norm_num) (73/128) 146 256 (8347/32768) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp287 : (((11:ℕ)):ℝ)^(-((145/256):ℝ)) ≤ (134809/524288) :=
  rpow_hi 11 (by norm_num) (145/256) 145 256 (134809/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp288 : (4066765/16777216) ≤ (((12:ℕ)):ℝ)^(-((73/128):ℝ)) :=
  rpow_lo 12 (by norm_num) (73/128) 146 256 (4066765/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp289 : (((12:ℕ)):ℝ)^(-((145/256):ℝ)) ≤ (4106437/16777216) :=
  rpow_hi 12 (by norm_num) (145/256) 145 256 (4106437/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp290 : (3885293/16777216) ≤ (((13:ℕ)):ℝ)^(-((73/128):ℝ)) :=
  rpow_lo 13 (by norm_num) (73/128) 146 256 (3885293/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp291 : (((13:ℕ)):ℝ)^(-((145/256):ℝ)) ≤ (1962211/8388608) :=
  rpow_hi 13 (by norm_num) (145/256) 145 256 (1962211/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp292 : (465563/2097152) ≤ (((14:ℕ)):ℝ)^(-((73/128):ℝ)) :=
  rpow_lo 14 (by norm_num) (73/128) 146 256 (465563/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp293 : (((14:ℕ)):ℝ)^(-((145/256):ℝ)) ≤ (3763103/16777216) :=
  rpow_hi 14 (by norm_num) (145/256) 145 256 (3763103/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp294 : (27975/131072) ≤ (((15:ℕ)):ℝ)^(-((73/128):ℝ)) :=
  rpow_lo 15 (by norm_num) (73/128) 146 256 (27975/131072) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp295 : (((15:ℕ)):ℝ)^(-((145/256):ℝ)) ≤ (3618885/16777216) :=
  rpow_hi 15 (by norm_num) (145/256) 145 256 (3618885/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp296 : (3451397/16777216) ≤ (((16:ℕ)):ℝ)^(-((73/128):ℝ)) :=
  rpow_lo 16 (by norm_num) (73/128) 146 256 (3451397/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp297 : (((16:ℕ)):ℝ)^(-((145/256):ℝ)) ≤ (3488985/16777216) :=
  rpow_hi 16 (by norm_num) (145/256) 145 256 (3488985/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp298 : (416763/2097152) ≤ (((17:ℕ)):ℝ)^(-((73/128):ℝ)) :=
  rpow_lo 17 (by norm_num) (73/128) 146 256 (416763/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp299 : (((17:ℕ)):ℝ)^(-((145/256):ℝ)) ≤ (1685607/8388608) :=
  rpow_hi 17 (by norm_num) (145/256) 145 256 (1685607/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp300 : (3227171/16777216) ≤ (((18:ℕ)):ℝ)^(-((73/128):ℝ)) :=
  rpow_lo 18 (by norm_num) (73/128) 146 256 (3227171/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp301 : (((18:ℕ)):ℝ)^(-((145/256):ℝ)) ≤ (3263819/16777216) :=
  rpow_hi 18 (by norm_num) (145/256) 145 256 (3263819/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp302 : (3129179/16777216) ≤ (((19:ℕ)):ℝ)^(-((73/128):ℝ)) :=
  rpow_lo 19 (by norm_num) (73/128) 146 256 (3129179/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp303 : (((19:ℕ)):ℝ)^(-((145/256):ℝ)) ≤ (3165383/16777216) :=
  rpow_hi 19 (by norm_num) (145/256) 145 256 (3165383/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp304 : (1519483/8388608) ≤ (((20:ℕ)):ℝ)^(-((73/128):ℝ)) :=
  rpow_lo 20 (by norm_num) (73/128) 146 256 (1519483/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp305 : (((20:ℕ)):ℝ)^(-((145/256):ℝ)) ≤ (1537371/8388608) :=
  rpow_hi 20 (by norm_num) (145/256) 145 256 (1537371/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp306 : (2955571/16777216) ≤ (((21:ℕ)):ℝ)^(-((73/128):ℝ)) :=
  rpow_lo 21 (by norm_num) (73/128) 146 256 (2955571/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp307 : (((21:ℕ)):ℝ)^(-((145/256):ℝ)) ≤ (2990935/16777216) :=
  rpow_hi 21 (by norm_num) (145/256) 145 256 (2990935/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp308 : (719547/4194304) ≤ (((22:ℕ)):ℝ)^(-((73/128):ℝ)) :=
  rpow_lo 22 (by norm_num) (73/128) 146 256 (719547/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp309 : (((22:ℕ)):ℝ)^(-((145/256):ℝ)) ≤ (728289/4194304) :=
  rpow_hi 22 (by norm_num) (145/256) 145 256 (728289/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp310 : (2806139/16777216) ≤ (((23:ℕ)):ℝ)^(-((73/128):ℝ)) :=
  rpow_lo 23 (by norm_num) (73/128) 146 256 (2806139/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp311 : (((23:ℕ)):ℝ)^(-((145/256):ℝ)) ≤ (2840725/16777216) :=
  rpow_hi 23 (by norm_num) (145/256) 145 256 (2840725/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp312 : (2738847/16777216) ≤ (((24:ℕ)):ℝ)^(-((73/128):ℝ)) :=
  rpow_lo 24 (by norm_num) (73/128) 146 256 (2738847/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp313 : (((24:ℕ)):ℝ)^(-((145/256):ℝ)) ≤ (2773065/16777216) :=
  rpow_hi 24 (by norm_num) (145/256) 145 256 (2773065/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp314 : (668955/4194304) ≤ (((25:ℕ)):ℝ)^(-((73/128):ℝ)) :=
  rpow_lo 25 (by norm_num) (73/128) 146 256 (668955/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp315 : (((25:ℕ)):ℝ)^(-((145/256):ℝ)) ≤ (1354841/8388608) :=
  rpow_hi 25 (by norm_num) (145/256) 145 256 (1354841/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile0 (σ t : ℝ) (h1 : (147/256) ≤ σ) (h2 : σ ≤ (37/64)) (h3 : (14309/1024) ≤ t) (h4 : t ≤ (114499/8192)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (14309/1024) ≤ t ∧ t ≤ (114499/8192) := ⟨h3, h4⟩
  have hM : (-109/256) ≤ σ - 1 ∧ σ - 1 ≤ (-27/64) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11237943/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11268417/16777216) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2r : (4959121503309465663/512000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (39682329513517466083/4096000000000000000) := imul_nn (4959121503309465663/512000000000000000) (39682329513517466083/4096000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (1783941/524288) (1785211/524288) hx2r (by norm_num)
  have hd2 := dtrig _ (6971/2048) (635/524288) (by norm_num) hx2
  have hc2r : (-37739527/39062500) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9655032621/10000000000) := cos_encl2 _ (6971/2048) (isub (-37739527/39062500) (-9655032621/10000000000) (imul_py (-9658179309/10000000000) (-150908941/156250000) pt0.1 hd2.1 (by norm_num)) (imul_nx (-3139603/10000000000) (3139603/10000000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-2603911477/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-322564281/1250000000) := sin_encl2 _ (6971/2048) (iadd (-2603911477/10000000000) (-322564281/1250000000) (imul_py (-1296106907/5000000000) (-2592211911/10000000000) pt0.2 hd2.1 (by norm_num)) (imul_nx (-11697663/10000000000) (11697663/10000000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-37739527/39062500) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-9655032621/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-2603911477/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-322564281/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-259560991/400000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-6467265263/10000000000) := imul_px (-259560991/400000000) (-6467265263/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (-437229281/2500000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-1728515149/10000000000) := imul_px (-437229281/2500000000) (-1728515149/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (140439009/400000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (3532734737/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-437229281/2500000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-1728515149/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (8889637/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4463937/8388608) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3r : (7860021619269325001/512000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (125790008440311716501/8192000000000000000) := imul_nn (7860021619269325001/512000000000000000) (125790008440311716501/8192000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (182533/65536) (182779/65536) hx3r (by norm_num)
  have hd3 := dtrig _ (1427/512) (123/65536) (by norm_num) hx3
  have hc3r : (-9384774301/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4685864301/5000000000) := cos_encl2 _ (1427/512) (isub (-9384774301/10000000000) (-4685864301/5000000000) (imul_py (-9378259711/10000000000) (-1172280399/1250000000) pt3.1 hd3.1 (by norm_num)) (imul_px (-651459/1000000000) (651459/1000000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (863362661/2500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (3488659579/10000000000) := sin_encl2 _ (1427/512) (iadd (863362661/2500000000) (3488659579/10000000000) (imul_nn (1735526027/5000000000) (3471058169/10000000000) pt3.2 hd3.1 (by norm_num)) (imul_nx (-1760141/1000000000) (1760141/1000000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-9384774301/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-4685864301/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (863362661/2500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (3488659579/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-1248509921/2500000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-620717297/1250000000) := imul_px (-1248509921/2500000000) (-620717297/1250000000) hp3 hc3 (by norm_num)
  have hi3 : (914928991/5000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (464116233/2500000000) := imul_nn (914928991/5000000000) (464116233/2500000000) hp3 hs3 (by norm_num)
  have hS3 : (-1483064459/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-1433003639/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (40470429/5000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (127949783/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (7527553/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (473027/1048576) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4r : (9918243006625585011/512000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (7936465902698409461/409600000000000000) := imul_nn (9918243006625585011/512000000000000000) (7936465902698409461/409600000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (547367/1048576) (552409/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (537/1024) (2521/1048576) (by norm_num) hx4
  have hc4r : (8644111671/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4334106381/5000000000) := cos_encl2 _ (537/1024) (isub (8644111671/10000000000) (4334106381/5000000000) (imul_nn (8656149707/10000000000) (4328087363/5000000000) pt6.1 hd4.1 (by norm_num)) (imul_px (-3009509/2500000000) (3009509/2500000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (4986233169/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (2513935109/5000000000) := sin_encl2 _ (537/1024) (iadd (4986233169/10000000000) (2513935109/5000000000) (imul_nn (5007044457/10000000000) (500705893/1000000000) pt6.2 hd4.1 (by norm_num)) (imul_px (-2601411/1250000000) (2601411/1250000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (8644111671/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (4334106381/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (4986233169/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (2513935109/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (3878415151/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (3910349539/10000000000) := imul_nn (3878415151/10000000000) (3910349539/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (1789767/8000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (1134070571/5000000000) := imul_nn (1789767/8000000) (1134070571/5000000000) hp4 hs4 (by norm_num)
  have hS4 : (598837673/2500000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (24773459/100000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (289768701/1250000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (95843637/400000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (6616491/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (416139/1048576) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5r : (23029447089006186603/1024000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (18427903153589392001/819200000000000000) := imul_nn (23029447089006186603/1024000000000000000) (18427903153589392001/819200000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3816511/1048576) (3822529/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (1865/512) (3009/1048576) (by norm_num) hx5
  have hc5r : (-1098109899/1250000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8757278207/10000000000) := cos_encl2 _ (1865/512) (isub (-1098109899/1250000000) (-8757278207/10000000000) (imul_py (-8771096757/10000000000) (-4385530321/5000000000) pt9.1 hd5.1 (by norm_num)) (imul_nx (-2756487/2000000000) (2756487/2000000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-193122839/400000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1194428003/2500000000) := sin_encl2 _ (1865/512) (iadd (-193122839/400000000) (-1194428003/2500000000) (imul_py (-2401450691/5000000000) (-960576321/2000000000) pt9.2 hd5.1 (by norm_num)) (imul_nx (-25169593/10000000000) (25169593/10000000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-1098109899/1250000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-8757278207/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-193122839/400000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-1194428003/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-871594153/2500000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-690727859/2000000000) := imul_px (-871594153/2500000000) (-690727859/2000000000) hp5 hc5 (by norm_num)
  have hi5 : (-479018361/2500000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-376840693/2000000000) := imul_px (-479018361/2500000000) (-376840693/2000000000) hp5 hs5 (by norm_num)
  have hS5 : (-213091/1953125) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-195258679/2000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (100519041/2500000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (25594373/500000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (2977289/8388608) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (2998203/8388608) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6r : (25638286245170874389/1024000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (41030933493448994711/1638400000000000000) := imul_nn (25638286245170874389/1024000000000000000) (41030933493448994711/1638400000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (3244205/524288) (3247443/524288) hx6r (by norm_num)
  have hd6 := dtrig _ (12679/2048) (1619/524288) (by norm_num) hx6
  have hc6r : (9954571231/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4980154527/5000000000) := cos_encl2 _ (12679/2048) (isub (9954571231/10000000000) (4980154527/5000000000) (imul_nn (2489354101/2500000000) (9957463881/10000000000) pt12.1 hd6.1 (by norm_num)) (imul_nx (-2845173/10000000000) (2845173/10000000000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-190422681/2000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-178122353/2000000000) := sin_encl2 _ (12679/2048) (iadd (-190422681/2000000000) (-178122353/2000000000) (imul_py (-460682391/5000000000) (-230340097/2500000000) pt12.2 hd6.1 (by norm_num)) (imul_px (-30748623/10000000000) (30748623/10000000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (9954571231/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (4980154527/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-190422681/2000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-178122353/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (3533081463/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (355995041/1000000000) := imul_nn (3533081463/10000000000) (355995041/1000000000) hp6 hc6 (by norm_num)
  have hi6 : (-340298327/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-158048189/5000000000) := imul_px (-340298327/10000000000) (-158048189/5000000000) hp6 hs6 (by norm_num)
  have hS6 : (2442055543/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (516731403/2000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (61777837/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (97895541/5000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (5446875/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (686055/2097152) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7r : (27844028322819109111/1024000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (55701191539196575449/2048000000000000000) := imul_nn (27844028322819109111/1024000000000000000) (55701191539196575449/2048000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (539673/262144) (541415/262144) hx7r (by norm_num)
  have hd7 := dtrig _ (4223/2048) (871/262144) (by norm_num) hx7
  have hc7r : (-4746276583/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4687655791/10000000000) := cos_encl2 _ (4223/2048) (isub (-4746276583/10000000000) (-4687655791/10000000000) (imul_py (-2358489603/5000000000) (-294809573/625000000) pt15.1 hd7.1 (by norm_num)) (imul_px (-29297377/10000000000) (29297377/10000000000) pt15.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (8801880807/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (2208318691/2500000000) := sin_encl2 _ (4223/2048) (iadd (8801880807/10000000000) (2208318691/2500000000) (imul_nn (8817553449/10000000000) (4408801061/5000000000) pt15.2 hd7.1 (by norm_num)) (imul_nx (-7836321/5000000000) (7836321/5000000000) pt15.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-4746276583/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-4687655791/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (8801880807/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (2208318691/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-1552680389/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-1521889873/10000000000) := imul_px (-1552680389/10000000000) (-1521889873/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (178600641/625000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (2889686737/10000000000) := imul_nn (178600641/625000000) (2889686737/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (444687577/5000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (530883571/5000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (2919388093/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (3085477819/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (157569/524288) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (5083337/16777216) := rpow_mid 8 (by norm_num) rp19 rp20 h1 h2
  have hx8r : (29754729019883394409/1024000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (238093977080901560773/8192000000000000000) := imul_nn (29754729019883394409/1024000000000000000) (238093977080901560773/8192000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (2057625/524288) (2061415/524288) hx8r (by norm_num)
  have hd8 := dtrig _ (8045/2048) (1895/524288) (by norm_num) hx8
  have hc8r : (-221498167/312500000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1407343317/2000000000) := cos_encl2 _ (8045/2048) (isub (-221498167/312500000) (-1407343317/2000000000) (imul_py (-7062352031/10000000000) (-3531152949/5000000000) pt18.1 hd8.1 (by norm_num)) (imul_nx (-25589313/10000000000) (25589313/10000000000) pt18.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-7105299211/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-705420027/1000000000) := sin_encl2 _ (8045/2048) (iadd (-7105299211/10000000000) (-705420027/1000000000) (imul_py (-110621451/156250000) (-7079726617/10000000000) pt18.2 hd8.1 (by norm_num)) (imul_nx (-25526347/10000000000) (25526347/10000000000) pt18.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-221498167/312500000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-1407343317/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-7105299211/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-705420027/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-429515773/2000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-2114807883/10000000000) := imul_px (-429515773/2000000000) (-2114807883/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (-1076419067/5000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-530015603/2500000000) := imul_px (-1076419067/5000000000) (-530015603/2500000000) hp8 hs8 (by norm_num)
  have hS8 : (-1258203711/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-1053040741/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (766549959/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (965415407/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (588787/2097152) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (4750903/16777216) := rpow_mid 9 (by norm_num) rp22 rp23 h1 h2
  have hx9r : (7860021619272644689/256000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (251580016880521872389/8192000000000000000) := imul_nn (7860021619272644689/256000000000000000) (251580016880521872389/8192000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (182533/32768) (182779/32768) hx9r (by norm_num)
  have hd9 := dtrig _ (1427/256) (123/32768) (by norm_num) hx9
  have hc9r : (3782929679/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (1522957849/2000000000) := cos_encl2 _ (1427/256) (isub (3782929679/5000000000) (1522957849/2000000000) (imul_nn (1897574391/2500000000) (7590351039/10000000000) pt21.1 hd9.1 (by norm_num)) (imul_nx (-12219103/5000000000) (12219103/5000000000) pt21.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-6538988609/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6481959513/10000000000) := sin_encl2 _ (1427/256) (iadd (-6538988609/10000000000) (-6481959513/10000000000) (imul_py (-1302099399/2000000000) (-6510451127/10000000000) pt21.2 hd9.1 (by norm_num)) (imul_px (-14245807/5000000000) (14245807/5000000000) pt21.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (3782929679/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (1522957849/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-6538988609/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-6481959513/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (2124156777/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (2156324689/10000000000) := imul_nn (2124156777/10000000000) (2156324689/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (-1851683891/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-227480739/1250000000) := imul_px (-1851683891/10000000000) (-227480739/1250000000) hp9 hs9 (by norm_num)
  have hS9 : (432976533/5000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (275820987/2500000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-271283483/2500000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-170886101/2000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (1107987/4194304) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (1117999/4194304) := rpow_mid 10 (by norm_num) rp25 rp26 h1 h2
  have hx10r : (3294769009563841099/102400000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (131821845281413703031/4096000000000000000) := imul_nn (3294769009563841099/102400000000000000) (131821845281413703031/4096000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (796099/1048576) (804413/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (1563/2048) (4157/1048576) (by norm_num) hx10
  have hc10r : (1799732763/2500000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1450758813/2000000000) := cos_encl2 _ (1563/2048) (isub (1799732763/2500000000) (1450758813/2000000000) (imul_nn (1806583541/2500000000) (7226390953/10000000000) pt24.1 hd10.1 (by norm_num)) (imul_px (-3425389/1250000000) (3425389/1250000000) pt24.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (860444067/1250000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (3470451907/5000000000) := sin_encl2 _ (1563/2048) (iadd (860444067/1250000000) (3470451907/5000000000) (imul_nn (1382440203/2000000000) (1382451067/2000000000) pt24.2 hd10.1 (by norm_num)) (imul_px (-28648479/10000000000) (28648479/10000000000) pt24.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (1799732763/2500000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (1450758813/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (860444067/1250000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (3470451907/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (950851681/5000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (1933511379/10000000000) := imul_nn (950851681/5000000000) (1933511379/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (363678299/2000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (1850109941/10000000000) := imul_nn (363678299/2000000000) (1850109941/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (691914107/2500000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (3036795327/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (733257563/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (248919859/2500000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1048587/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4233825/16777216) := rpow_mid 11 (by norm_num) rp28 rp29 h1 h2
  have hx11r : (17155741729229241553/512000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (274556610840242814237/8192000000000000000) := imul_nn (17155741729229241553/512000000000000000) (274556610840242814237/8192000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (2192717/1048576) (2201267/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (4291/2048) (4275/1048576) (by norm_num) hx11
  have hc11r : (-157574633/312500000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2485882553/5000000000) := cos_encl2 _ (4291/2048) (isub (-157574633/312500000) (-2485882553/5000000000) (imul_py (-312943593/625000000) (-2503527937/5000000000) pt27.1 hd11.1 (by norm_num)) (imul_px (-2205673/625000000) (2205673/625000000) pt27.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (2158916689/2500000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (8676566147/10000000000) := sin_encl2 _ (4291/2048) (iadd (2158916689/2500000000) (8676566147/10000000000) (imul_nn (8656080481/10000000000) (4328076211/5000000000) pt27.2 hd11.1 (by norm_num)) (imul_nx (-816549/400000000) (816549/400000000) pt27.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-157574633/312500000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-2485882553/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (2158916689/2500000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (8676566147/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-318118773/2500000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-248590863/2000000000) := imul_px (-318118773/2500000000) (-248590863/2000000000) hp11 hc11 (by norm_num)
  have hi11 : (269867417/1250000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (1094790181/5000000000) := imul_nn (269867417/1250000000) (1094790181/5000000000) hp11 hs11 (by norm_num)
  have hS11 : (186897667/1250000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (448460253/2500000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (2892196899/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (1592629899/5000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (3988577/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (2013743/8388608) := rpow_mid 12 (by norm_num) rp31 rp32 h1 h2
  have hx12r : (35556529251803084467/1024000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (284519326494178459607/8192000000000000000) := imul_nn (35556529251803084467/1024000000000000000) (284519326494178459607/8192000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (3467895/1048576) (3476873/1048576) hx12r (by norm_num)
  have hd12 := dtrig _ (3391/1024) (4489/1048576) (by norm_num) hx12
  have hc12r : (-4931602299/5000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4924317289/5000000000) := cos_encl2 _ (3391/1024) (isub (-4931602299/5000000000) (-4924317289/5000000000) (imul_py (-9855964747/10000000000) (-9855874429/10000000000) pt30.1 hd12.1 (by norm_num)) (imul_nx (-7239851/10000000000) (7239851/10000000000) pt30.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-1733335123/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-824465993/5000000000) := sin_encl2 _ (3391/1024) (iadd (-1733335123/10000000000) (-824465993/5000000000) (imul_py (-211392663/1250000000) (-338225161/2000000000) pt30.2 hd12.1 (by norm_num)) (imul_nx (-42193819/10000000000) (42193819/10000000000) pt30.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-4931602299/5000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-4924317289/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-1733335123/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-824465993/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-18497891/78125000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-1170695941/5000000000) := imul_px (-18497891/78125000) (-1170695941/5000000000) hp12 hc12 (by norm_num)
  have hi12 : (-416099009/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-196006661/5000000000) := imul_px (-416099009/10000000000) (-196006661/5000000000) hp12 hs12 (by norm_num)
  have hS12 : (-109068589/1250000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-54755087/1000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (247609789/1000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (698311619/2500000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (952053/4194304) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (961641/4194304) := rpow_mid 13 (by norm_num) rp34 rp35 h1 h2
  have hx13r : (36701860355903711091/1024000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (29368413648009077257/819200000000000000) := imul_nn (36701860355903711091/1024000000000000000) (29368413648009077257/819200000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (2320357/524288) (2325019/524288) hx13r (by norm_num)
  have hd13 := dtrig _ (9073/2048) (2331/524288) (by norm_num) hx13
  have hc13r : (-2827521283/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2742090733/10000000000) := cos_encl2 _ (9073/2048) (isub (-2827521283/10000000000) (-2742090733/10000000000) (imul_py (-2784819771/10000000000) (-556958449/2000000000) pt33.1 hd13.1 (by norm_num)) (imul_nx (-5337689/1250000000) (5337689/1250000000) pt33.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-4808397971/5000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-959193823/1000000000) := sin_encl2 _ (9073/2048) (iadd (-4808397971/5000000000) (-959193823/1000000000) (imul_py (-192088291/200000000) (-4802159811/5000000000) pt33.2 hd13.1 (by norm_num)) (imul_nx (-773837/625000000) (773837/625000000) pt33.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-2827521283/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-2742090733/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-4808397971/5000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-959193823/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-162068629/2500000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-622419287/10000000000) := imul_px (-162068629/2500000000) (-622419287/10000000000) hp13 hc13 (by norm_num)
  have hi13 : (-1102436217/5000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-2177246467/10000000000) := imul_px (-1102436217/5000000000) (-2177246467/10000000000) hp13 hs13 (by norm_num)
  have hS13 : (-380205807/2500000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-1169970157/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (16951591/625000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (616000009/10000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (912125/4194304) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (3686311/16777216) := rpow_mid 14 (by norm_num) rp37 rp38 h1 h2
  have hx14r : (472028391618141311/12800000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (37771178147964973481/1024000000000000000) := imul_nn (472028391618141311/12800000000000000) (37771178147964973481/1024000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (5726575/1048576) (5736081/1048576) hx14r (by norm_num)
  have hd14 := dtrig _ (5597/1024) (4753/1048576) (by norm_num) hx14
  have hc14r : (6808323931/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (343725699/500000000) := cos_encl2 _ (5597/1024) (isub (6808323931/10000000000) (343725699/500000000) (imul_nn (6841383813/10000000000) (3420727049/5000000000) pt36.1 hd14.1 (by norm_num)) (imul_nx (-16529941/5000000000) (16529941/5000000000) pt36.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-7324467411/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3631185201/5000000000) := sin_encl2 _ (5597/1024) (iadd (-7324467411/10000000000) (-3631185201/5000000000) (imul_py (-7293456371/10000000000) (-3646690721/5000000000) pt36.2 hd14.1 (by norm_num)) (imul_px (-193819/62500000) (193819/62500000) pt36.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (6808323931/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (343725699/500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-7324467411/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-3631185201/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (2961179/20000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (755238429/5000000000) := imul_nn (2961179/20000000) (755238429/5000000000) hp14 hc14 (by norm_num)
  have hi14 : (-201167649/1250000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-98708117/625000000) := imul_px (-201167649/1250000000) (-98708117/625000000) hp14 hs14 (by norm_num)
  have hS14 : (-157163/39062500) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (340506701/10000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-167264467/1250000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (-963329863/10000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (1752919/8388608) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (1771563/8388608) := rpow_mid 15 (by norm_num) rp40 rp41 h1 h2
  have hx15r : (38749490327558086739/1024000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (1211207187406657441/32000000000000000) := imul_nn (38749490327558086739/1024000000000000000) (1211207187406657441/32000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 6 (74369/524288) (79231/524288) hx15r (by norm_num)
  have hd15 := dtrig _ (75/512) (2431/524288) (by norm_num) hx15
  have hc15r : (9886029129/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (9899671221/10000000000) := cos_encl2 _ (75/512) (isub (9886029129/10000000000) (9899671221/10000000000) (imul_nn (9892797001/10000000000) (9892903349/10000000000) pt39.1 hd15.1 (by norm_num)) (imul_px (-26437/39062500) (26437/39062500) pt39.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (1413723923/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1505481743/10000000000) := sin_encl2 _ (75/512) (iadd (1413723923/10000000000) (1505481743/10000000000) (imul_nn (1459594987/10000000000) (1459610679/10000000000) pt39.2 hd15.1 (by norm_num)) (imul_px (-5733883/1250000000) (5733883/1250000000) pt39.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (9886029129/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (9899671221/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (1413723923/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (1505481743/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (2065826451/10000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (522669889/2500000000) := imul_nn (2065826451/10000000000) (522669889/2500000000) hp15 hc15 (by norm_num)
  have hi15 : (295417729/10000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (158968911/5000000000) := imul_nn (295417729/10000000000) (158968911/5000000000) hp15 hs15 (by norm_num)
  have hS15 : (2025592723/10000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (2431186257/10000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-1042698007/10000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-645392041/10000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (3377441/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (3414223/16777216) := rpow_mid 16 (by norm_num) rp43 rp44 h1 h2
  have hx16r : (19836486013257795089/512000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (79364659026958790331/2048000000000000000) := imul_nn (19836486013257795089/512000000000000000) (79364659026958790331/2048000000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (1094735/1048576) (1104817/1048576) hx16r (by norm_num)
  have hd16 := dtrig _ (537/512) (5041/1048576) (by norm_num) hx16
  have hc16r : (4944141487/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (5027545247/10000000000) := cos_encl2 _ (537/512) (isub (4944141487/10000000000) (5027545247/10000000000) (imul_nn (2492907279/5000000000) (311617011/625000000) pt42.1 hd16.1 (by norm_num)) (imul_px (-41673071/10000000000) (41673071/10000000000) pt42.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (345773031/400000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (4346182417/5000000000) := sin_encl2 _ (537/512) (iadd (345773031/400000000) (4346182417/5000000000) (imul_nn (4334147609/5000000000) (8668395391/10000000000) pt42.2 hd16.1 (by norm_num)) (imul_px (-23969443/10000000000) (23969443/10000000000) pt42.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (4944141487/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (5027545247/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (345773031/400000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (4346182417/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (15551733/156250000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (511561651/5000000000) := imul_nn (15551733/156250000) (511561651/5000000000) hp16 hc16 (by norm_num)
  have hi16 : (108762459/625000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (884463547/5000000000) := imul_nn (108762459/625000000) (884463547/5000000000) hp16 hs16 (by norm_num)
  have hS16 : (604180727/2000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (3454309559/10000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (697501337/10000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (1123535053/10000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (815279/4194304) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (3297413/16777216) := rpow_mid 17 (by norm_num) rp46 rp47 h1 h2
  have hx17r : (10135112435021736071/256000000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (324400094681195152389/8192000000000000000) := imul_nn (10135112435021736071/256000000000000000) (324400094681195152389/8192000000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (247879/131072) (249145/131072) hx17r (by norm_num)
  have hd17 := dtrig _ (3883/2048) (633/131072) (by norm_num) hx17
  have hc17r : (-648148743/2000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3149180801/10000000000) := cos_encl2 _ (3883/2048) (isub (-648148743/2000000000) (-3149180801/10000000000) (imul_py (-399372611/1250000000) (-798735907/2500000000) pt45.1 hd17.1 (by norm_num)) (imul_px (-45762827/10000000000) (45762827/10000000000) pt45.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (4730164417/5000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1898259813/2000000000) := sin_encl2 _ (3883/2048) (iadd (4730164417/5000000000) (1898259813/2000000000) (imul_nn (9475758697/10000000000) (4737934601/5000000000) pt45.2 hd17.1 (by norm_num)) (imul_nx (-15429863/10000000000) (15429863/10000000000) pt45.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (-648148743/2000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-3149180801/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (4730164417/5000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (1898259813/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (-318469717/5000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-612130397/10000000000) := imul_px (-318469717/5000000000) (-612130397/10000000000) hp17 hc17 (by norm_num)
  have hi17 : (459719147/2500000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (1865430649/10000000000) := imul_nn (459719147/2500000000) (1865430649/10000000000) hp17 hs17 (by norm_num)
  have hS17 : (2383964201/10000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (1421089581/5000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (101455117/400000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (1494482851/5000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (3155115/16777216) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (99717/524288) := rpow_mid 18 (by norm_num) rp49 rp50 h1 h2
  have hx18r : (5169791185465345027/128000000000000000) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (16547233795372773647/409600000000000000) := imul_nn (5169791185465345027/128000000000000000) (16547233795372773647/409600000000000000) hT hL18 (by norm_num)
  have hx18 := ared 6 (2820541/1048576) (2830915/1048576) hx18r (by norm_num)
  have hd18 := dtrig _ (5519/2048) (5187/1048576) (by norm_num) hx18
  have hc18r : (-9039852601/10000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8996997411/10000000000) := cos_encl2 _ (5519/2048) (isub (-9039852601/10000000000) (-8996997411/10000000000) (imul_py (-9018480177/10000000000) (-1803673967/2000000000) pt48.1 hd18.1 (by norm_num)) (imul_px (-2671553/1250000000) (2671553/1250000000) pt48.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18r : (267241843/625000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (4365145941/10000000000) := sin_encl2 _ (5519/2048) (iadd (267241843/625000000) (4365145941/10000000000) (imul_nn (4320481283/10000000000) (2160267073/5000000000) pt48.2 hd18.1 (by norm_num)) (imul_nx (-8922359/2000000000) (8922359/2000000000) pt48.1 hd18.2 (by norm_num)) (by norm_num))
  have hc18 : (-9039852601/10000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-8996997411/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc18r; exact hc18r
  have hs18 : (267241843/625000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (4365145941/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs18r; exact hs18r
  have hr18 : (-859667761/5000000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-1691970913/10000000000) := imul_px (-859667761/5000000000) (-1691970913/10000000000) hp18 hc18 (by norm_num)
  have hi18 : (160823583/2000000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (415114649/5000000000) := imul_nn (160823583/2000000000) (415114649/5000000000) hp18 hs18 (by norm_num)
  have hS18 : (664628679/10000000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (1150208249/10000000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (20878099/62500000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (763839/2000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (3058019/16777216) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (3093399/16777216) := rpow_mid 19 (by norm_num) rp52 rp53 h1 h2
  have hx19r : (42131977352879125191/1024000000000000000) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (42141914834460100583/1024000000000000000) := imul_nn (42131977352879125191/1024000000000000000) (42141914834460100583/1024000000000000000) hT hL19 (by norm_num)
  have hx19 := ared 6 (1806319/524288) (1811473/524288) hx19r (by norm_num)
  have hd19 := dtrig _ (3533/1024) (2577/524288) (by norm_num) hx19
  have hc19r : (-9542518043/10000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2378136271/2500000000) := cos_encl2 _ (3533/1024) (isub (-9542518043/10000000000) (-2378136271/2500000000) (imul_py (-952758911/1000000000) (-9527474017/10000000000) pt51.1 hd19.1 (by norm_num)) (imul_nx (-14928933/10000000000) (14928933/10000000000) pt51.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19r : (-1542053203/5000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2990408989/10000000000) := sin_encl2 _ (3533/1024) (iadd (-1542053203/5000000000) (-2990408989/10000000000) (imul_py (-3037276043/10000000000) (-379654919/1250000000) pt51.2 hd19.1 (by norm_num)) (imul_nx (-46830363/10000000000) (46830363/10000000000) pt51.1 hd19.2 (by norm_num)) (by norm_num))
  have hc19 : (-9542518043/10000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-2378136271/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc19r; exact hc19r
  have hs19 : (-1542053203/5000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-2990408989/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs19r; exact hs19r
  have hr19 : (-1759458529/10000000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-1733871913/10000000000) := imul_px (-1759458529/10000000000) (-1733871913/10000000000) hp19 hc19 (by norm_num)
  have hi19 : (-113730093/2000000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-272534117/5000000000) := imul_px (-113730093/2000000000) (-272534117/5000000000) hp19 hs19 (by norm_num)
  have hS19 : (-21896597/200000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (-36478979/625000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (22174763/80000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (1637063383/5000000000) := SI_step 18 hI18 hi19 (by norm_num)
  have hL20 := logb20
  have hp20 : (742167/4194304) ≤ (((20:ℕ)):ℝ)^(-σ) ∧ (((20:ℕ)):ℝ)^(-σ) ≤ (93863/524288) := rpow_mid 20 (by norm_num) rp55 rp56 h1 h2
  have hx20r : (42865933102270578141/1024000000000000000) ≤ t * Real.log (((20:ℕ)):ℝ) ∧ t * Real.log (((20:ℕ)):ℝ) ≤ (343008349589761006613/8192000000000000000) := imul_nn (42865933102270578141/1024000000000000000) (343008349589761006613/8192000000000000000) hT hL20 (by norm_num)
  have hx20 := ared 6 (2182061/524288) (2187347/524288) hx20r (by norm_num)
  have hd20 := dtrig _ (4267/1024) (2643/524288) (by norm_num) hx20
  have hc20r : (-5230671223/10000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-643051253/1250000000) := cos_encl2 _ (4267/1024) (isub (-5230671223/10000000000) (-643051253/1250000000) (imul_py (-2593786791/5000000000) (-1037501533/2000000000) pt54.1 hd20.1 (by norm_num)) (imul_nx (-43097641/10000000000) (43097641/10000000000) pt54.2 hd20.2 (by norm_num)) (by norm_num))
  have hs20r : (-8575366383/10000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8522955363/10000000000) := sin_encl2 _ (4267/1024) (iadd (-8575366383/10000000000) (-8522955363/10000000000) (imul_py (-8549215189/10000000000) (-8549106557/10000000000) pt54.2 hd20.1 (by norm_num)) (imul_nx (-13075597/5000000000) (13075597/5000000000) pt54.1 hd20.2 (by norm_num)) (by norm_num))
  have hc20 : (-5230671223/10000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ≤ (-643051253/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc20r; exact hc20r
  have hs20 : (-8575366383/10000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ≤ (-8522955363/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs20r; exact hs20r
  have hr20 : (-93644427/1000000000) ≤ rr 20 σ t ∧ rr 20 σ t ≤ (-455142421/5000000000) := imul_px (-93644427/1000000000) (-455142421/5000000000) hp20 hc20 (by norm_num)
  have hi20 : (-767621627/5000000000) ≤ ii 20 σ t ∧ ii 20 σ t ≤ (-754053141/5000000000) := imul_px (-767621627/5000000000) (-754053141/5000000000) hp20 hs20 (by norm_num)
  have hS20 : (-50781853/250000000) ≤ SR 20 σ t ∧ SR 20 σ t ≤ (-746974253/5000000000) := SR_step 19 hS19 hr20 (by norm_num)
  have hI20 : (1236602121/10000000000) ≤ SI 20 σ t ∧ SI 20 σ t ≤ (441505121/2500000000) := SI_step 19 hI19 hi20 (by norm_num)
  have hL21 := logb21
  have hp21 : (2886101/16777216) ≤ (((21:ℕ)):ℝ)^(-σ) ∧ (((21:ℕ)):ℝ)^(-σ) ≤ (1460317/8388608) := rpow_mid 21 (by norm_num) rp58 rp59 h1 h2
  have hx21r : (43564071561370980629/1024000000000000000) ≤ t * Real.log (((21:ℕ)):ℝ) ∧ t * Real.log (((21:ℕ)):ℝ) ≤ (2178717341231230723/51200000000000000) := imul_nn (43564071561370980629/1024000000000000000) (2178717341231230723/51200000000000000) hT hL21 (by norm_num)
  have hx21 := ared 6 (5079221/1048576) (5090123/1048576) hx21r (by norm_num)
  have hd21 := dtrig _ (9931/2048) (5451/1048576) (by norm_num) hx21
  have hc21r : (1311546599/10000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (176820527/1250000000) := cos_encl2 _ (9931/2048) (isub (1311546599/10000000000) (176820527/1250000000) (imul_nn (681523099/5000000000) (1363064617/10000000000) pt57.1 hd21.1 (by norm_num)) (imul_nx (-51499599/10000000000) (51499599/10000000000) pt57.2 hd21.2 (by norm_num)) (by norm_num))
  have hs21r : (-1982750611/2000000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2474861867/2500000000) := sin_encl2 _ (9931/2048) (iadd (-1982750611/2000000000) (-2474861867/2500000000) (imul_py (-1238333399/1250000000) (-9906533331/10000000000) pt57.2 hd21.1 (by norm_num)) (imul_px (-7085863/10000000000) (7085863/10000000000) pt57.1 hd21.2 (by norm_num)) (by norm_num))
  have hc21 : (1311546599/10000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ≤ (176820527/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc21r; exact hc21r
  have hs21 : (-1982750611/2000000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ≤ (-2474861867/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs21r; exact hs21r
  have hr21 : (56404709/2500000000) ≤ rr 21 σ t ∧ rr 21 σ t ≤ (246252081/10000000000) := imul_nn (56404709/2500000000) (246252081/10000000000) hp21 hc21 (by norm_num)
  have hi21 : (-431454841/2500000000) ≤ ii 21 σ t ∧ ii 21 σ t ≤ (-1702952697/10000000000) := imul_px (-431454841/2500000000) (-1702952697/10000000000) hp21 hs21 (by norm_num)
  have hS21 : (-451413821/2500000000) ≤ SR 21 σ t ∧ SR 21 σ t ≤ (-49907857/400000000) := SR_step 20 hS20 hr21 (by norm_num)
  have hI21 : (-489217243/10000000000) ≤ SI 21 σ t ∧ SI 21 σ t ≤ (63067787/10000000000) := SI_step 20 hI20 hi21 (by norm_num)
  have e1 := imul_nx (526371929/10000000000) (192203541/2500000000) hM hS21 (by norm_num)
  have e2 := imul_px (-683775453/1000000000) (881493963/10000000000) hT hI21 (by norm_num)
  have e3 := icmul (1184498889/2500000000) (5171293701/10000000000) (((21:ℕ)):ℝ) (by positivity) hr21 (by norm_num)
  have hPR : (-314677409/2000000000) ≤ PRe 21 σ t ∧ PRe 21 σ t ≤ (1705400457/2500000000) := iadd (-314677409/2000000000) (1705400457/2500000000) (iadd (-6311382601/10000000000) (1650308127/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-25237515181/10000000000) (-2179356463/1250000000) hT hS21 (by norm_num)
  have f2 := imul_nx (-13426541/5000000000) (20829953/1000000000) hM hI21 (by norm_num)
  have f3 := icmul (-9060551661/2500000000) (-35762006637/10000000000) (((21:ℕ)):ℝ) (by positivity) hi21 (by norm_num)
  have hPI : (5158095963/5000000000) ≤ PIm 21 σ t ∧ PIm 21 σ t ≤ (9417104011/5000000000) := isub (5158095963/5000000000) (9417104011/5000000000) (isub (-25445814711/10000000000) (-8703999311/5000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (147/256) ≤ σ ∧ σ ≤ (37/64) := ⟨h1, h2⟩
  have h2s : (19/128) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (5/32) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-104849519/10000000000) (-47591473/5000000000) hM hr21 (by norm_num)
  have u2 := imul_px (-24121654219/10000000000) (-5949108921/2500000000) hT hi21 (by norm_num)
  have hY := iadd (-12113251869/5000000000) (-2389161863/1000000000) u1 u2 (by norm_num)
  have v1 := imul_nn (3152714769/10000000000) (1720923891/5000000000) hT hr21 (by norm_num)
  have v2 := imul_nx (718433169/10000000000) (734821527/10000000000) hM hi21 (by norm_num)
  have hYI := isub (1208946621/5000000000) (2723414613/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-615386963/2500000000) (-2422485351/10000000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-1956006909759/10000000000) (-122190414071/625000000) hm hsq (by norm_num)
  have hwi := imul_nn (10371055603/5000000000) (21838951111/10000000000) hT h2s (by norm_num)
  have g1 := imul_py (-24083538599/5000000000) (-11027383597/2500000000) hw hr21 (by norm_num)
  have g2 := imul_px (-471126059/1250000000) (-3532283421/10000000000) hwi hi21 (by norm_num)
  have hZ := iadd (-5193608567/1000000000) (-47641817809/10000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (233990549/5000000000) (134447179/2500000000) hwi hr21 (by norm_num)
  have g4 := imul_nx (332935192303/10000000000) (168785730049/5000000000) hw hi21 (by norm_num)
  have hZI := isub (-337103479/10000000) (-332397403587/10000000000) g3 g4 (by norm_num)
  have hPR2 : (10166326691/10000000000) ≤ PRe2 21 σ t ∧ PRe2 21 σ t ≤ (3749159773/2000000000) := PRe2_encl 21 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (19041931/25000000) ≤ PIm2 21 σ t ∧ PIm2 21 σ t ≤ (8153112043/5000000000) := PIm2_encl 21 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (10166326691/10000000000)^2 ≤ PRe2 21 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (19041931/25000000)^2 ≤ PIm2 21 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 21 σ t (147/256) (37/64) (114499/8192) (1460317/8388608) (10166326691/10000000000) (19041931/25000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp21.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile1 (σ t : ℝ) (h1 : (147/256) ≤ σ) (h2 : σ ≤ (37/64)) (h3 : (114499/8192) ≤ t) (h4 : t ≤ (57263/4096)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (114499/8192) ≤ t ∧ t ≤ (57263/4096) := ⟨h3, h4⟩
  have hM : (-109/256) ≤ σ - 1 ∧ σ - 1 ≤ (-27/64) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11237943/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11268417/16777216) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2r : (39682329513413271993/4096000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (19845843500227518671/2048000000000000000) := imul_nn (39682329513413271993/4096000000000000000) (19845843500227518671/2048000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (1785139/524288) (1786573/524288) hx2r (by norm_num)
  have hd2 := dtrig _ (109/32) (717/524288) (by norm_num) hx2
  have hc2r : (-603462447/625000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9648235589/10000000000) := cos_encl2 _ (109/32) (isub (-603462447/625000000) (-9648235589/10000000000) (imul_py (-2412955471/2500000000) (-9651812857/10000000000) pt60.1 hd2.1 (by norm_num)) (imul_nx (-894317/2500000000) (894317/2500000000) pt60.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-2628985137/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2602583623/10000000000) := sin_encl2 _ (109/32) (iadd (-2628985137/10000000000) (-2602583623/10000000000) (imul_py (-653946401/2500000000) (-653945789/2500000000) pt60.2 hd2.1 (by norm_num)) (imul_nx (-13199533/10000000000) (13199533/10000000000) pt60.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-603462447/625000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-9648235589/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-2628985137/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-2602583623/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-101328887/156250000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-6462712383/10000000000) := imul_px (-101328887/156250000) (-6462712383/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (-220719731/1250000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-871648979/5000000000) := imul_px (-220719731/1250000000) (-871648979/5000000000) hp2 hs2 (by norm_num)
  have hS2 : (54921113/156250000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (3537287617/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-220719731/1250000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-871648979/5000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (8889637/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4463937/8388608) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3r : (62895004220051606911/4096000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (62909835486052889737/4096000000000000000) := imul_nn (62895004220051606911/4096000000000000000) (62909835486052889737/4096000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (1462017/524288) (1464063/524288) hx3r (by norm_num)
  have hd3 := dtrig _ (5715/2048) (1023/524288) (by norm_num) hx3
  have hc3r : (-9396779081/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1172917599/1250000000) := cos_encl2 _ (5715/2048) (isub (-9396779081/10000000000) (-1172917599/1250000000) (imul_py (-75120551/80000000) (-4695025499/5000000000) pt61.1 hd3.1 (by norm_num)) (imul_px (-3355103/5000000000) (3355103/5000000000) pt61.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (171032737/500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (1728652713/5000000000) := sin_encl2 _ (5715/2048) (iadd (171032737/500000000) (1728652713/5000000000) (imul_nn (3438976809/10000000000) (3438983357/10000000000) pt61.2 hd3.1 (by norm_num)) (imul_nx (-18322069/10000000000) (18322069/10000000000) pt61.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-9396779081/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-1172917599/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (171032737/500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (1728652713/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-250021397/500000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-4971891253/10000000000) := imul_px (-250021397/500000000) (-4971891253/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (113280039/625000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (919890023/5000000000) := imul_nn (113280039/625000000) (919890023/5000000000) hp3 hs3 (by norm_num)
  have hS3 : (-371369177/2500000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-358650909/2500000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (5840347/1250000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (12060261/1250000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (7527553/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (473027/1048576) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4r : (79364659026879786021/4096000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (3969168700042961257/204800000000000000) := imul_nn (79364659026879786021/4096000000000000000) (3969168700042961257/204800000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (138009/262144) (139239/262144) hx4r (by norm_num)
  have hd4 := dtrig _ (1083/2048) (615/262144) (by norm_num) hx4
  have hc4r : (862222789/1000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (432296171/500000000) := cos_encl2 _ (1083/2048) (isub (862222789/1000000000) (432296171/500000000) (imul_nn (4317031887/5000000000) (539630471/625000000) pt62.1 hd4.1 (by norm_num)) (imul_px (-2958971/2500000000) (2958971/2500000000) pt62.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (10049561/20000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (1013061239/2000000000) := sin_encl2 _ (1083/2048) (iadd (10049561/20000000) (1013061239/2000000000) (imul_nn (1009007281/2000000000) (504505029/1000000000) pt62.2 hd4.1 (by norm_num)) (imul_px (-4051181/2000000000) (4051181/2000000000) pt62.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (862222789/1000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (432296171/500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (10049561/20000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (1013061239/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (9671491/25000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (243768407/625000000) := imul_nn (9671491/25000000) (243768407/625000000) hp4 hc4 (by norm_num)
  have hi4 : (281813007/1250000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (71407157/312500000) := imul_nn (281813007/1250000000) (71407157/312500000) hp4 hs4 (by norm_num)
  have hS4 : (595779923/2500000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (616422719/2500000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (143826677/625000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (297688889/1250000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (6616491/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (416139/1048576) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5r : (184279031535685188333/8192000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (9216124317976483237/409600000000000000) := imul_nn (184279031535685188333/8192000000000000000) (9216124317976483237/409600000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3822213/1048576) (3828091/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (7471/2048) (2939/1048576) (by norm_num) hx5
  have hc5r : (-4379383593/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2182886381/2500000000) := cos_encl2 _ (7471/2048) (isub (-4379383593/5000000000) (-2182886381/2500000000) (imul_py (-8745173531/10000000000) (-8745139179/10000000000) pt63.1 hd5.1 (by norm_num)) (imul_nx (-2718731/2000000000) (2718731/2000000000) pt63.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-243722683/500000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-150794119/312500000) := sin_encl2 _ (7471/2048) (iadd (-243722683/500000000) (-150794119/312500000) (imul_py (-242497113/500000000) (-606240401/1250000000) pt63.2 hd5.1 (by norm_num)) (imul_nx (-122557/50000000) (122557/50000000) pt63.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-4379383593/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-2182886381/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-243722683/500000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-150794119/312500000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-3476013773/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-860872751/2500000000) := imul_px (-3476013773/10000000000) (-860872751/2500000000) hp5 hc5 (by norm_num)
  have hi5 : (-1934480927/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-380603001/2000000000) := imul_px (-1934480927/10000000000) (-380603001/2000000000) hp5 hs5 (by norm_num)
  have hS5 : (-1092894081/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-15278127/156250000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (73349181/2000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (478496107/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (2977289/8388608) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (2998203/8388608) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6r : (205154667467036127379/8192000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (20520304497291415507/819200000000000000) := imul_nn (205154667467036127379/8192000000000000000) (20520304497291415507/819200000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (6494603/1048576) (6500981/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (12691/2048) (3189/1048576) (by norm_num) hx6
  have hc6r : (4980010419/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9965316171/10000000000) := cos_encl2 _ (12691/2048) (isub (4980010419/5000000000) (9965316171/10000000000) (imul_nn (9962645467/10000000000) (4981345771/5000000000) pt64.1 hd6.1 (by norm_num)) (imul_nx (-2624629/10000000000) (2624629/10000000000) pt64.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-446651997/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-832701583/10000000000) := sin_encl2 _ (12691/2048) (iadd (-446651997/5000000000) (-832701583/10000000000) (imul_py (-172600957/2000000000) (-107875099/1250000000) pt64.2 hd6.1 (by norm_num)) (imul_px (-30299209/10000000000) (30299209/10000000000) pt64.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (4980010419/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (9965316171/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-446651997/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-832701583/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (88375391/250000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (1780870011/5000000000) := imul_nn (88375391/250000000) (1780870011/5000000000) hp6 hc6 (by norm_num)
  have hi6 : (-319279041/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-295542867/10000000000) := imul_px (-319279041/10000000000) (-295542867/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (2442121559/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (1291969947/5000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (2966679/625000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (4573831/250000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (5446875/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (686055/2097152) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7r : (222804766156577341121/8192000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (27857163216351352413/1024000000000000000) := imul_nn (222804766156577341121/8192000000000000000) (27857163216351352413/1024000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (2165417/1048576) (2172247/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (1059/512) (3415/1048576) (by norm_num) hx7
  have hc7r : (-4801473963/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4744210539/10000000000) := cos_encl2 _ (1059/512) (isub (-4801473963/10000000000) (-4744210539/10000000000) (imul_py (-1193213727/2500000000) (-2386414797/5000000000) pt65.1 hd7.1 (by norm_num)) (imul_px (-5723811/2000000000) (5723811/2000000000) pt65.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (8771892089/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (4401513571/5000000000) := sin_encl2 _ (1059/512) (iadd (8771892089/10000000000) (4401513571/5000000000) (imul_nn (8787436313/10000000000) (4393741459/5000000000) pt65.2 hd7.1 (by norm_num)) (imul_nx (-485757/312500000) (485757/312500000) pt65.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-4801473963/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-4744210539/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (8771892089/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (4401513571/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-1570737467/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-385062721/2500000000) := imul_px (-1570737467/10000000000) (-385062721/2500000000) hp7 hc7 (by norm_num)
  have hi7 : (711968537/2500000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (575958327/2000000000) := imul_nn (711968537/2500000000) (575958327/2000000000) hp7 hs7 (by norm_num)
  have hS7 : (217846023/2500000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (104368901/1000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (723835253/2500000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (24501959/80000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (157569/524288) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (5083337/16777216) := rpow_mid 8 (by norm_num) rp19 rp20 h1 h2
  have hx8r : (238093977080692485599/8192000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (119075061001263470201/4096000000000000000) := imul_nn (238093977080692485599/8192000000000000000) (119075061001263470201/4096000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (1030609/262144) (1032495/262144) hx8r (by norm_num)
  have hd8 := dtrig _ (8059/2048) (943/262144) (by norm_num) hx8
  have hc8r : (-7039431363/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6988104277/10000000000) := cos_encl2 _ (8059/2048) (isub (-7039431363/10000000000) (-6988104277/10000000000) (imul_py (-7013790511/10000000000) (-7013745129/10000000000) pt66.1 hd8.1 (by norm_num)) (imul_nx (-6410213/2500000000) (6410213/2500000000) pt66.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-1788278823/2500000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3551304161/5000000000) := sin_encl2 _ (8059/2048) (iadd (-1788278823/2500000000) (-3551304161/5000000000) (imul_py (-7127884867/10000000000) (-7127838747/10000000000) pt66.2 hd8.1 (by norm_num)) (imul_nx (-1009217/400000000) (1009217/400000000) pt66.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-7039431363/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-6988104277/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-1788278823/2500000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-3551304161/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-1066440401/5000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-525049497/2500000000) := imul_px (-1066440401/5000000000) (-525049497/2500000000) hp8 hc8 (by norm_num)
  have hi8 : (-8466117/39062500) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-2134610921/10000000000) := imul_px (-8466117/39062500) (-2134610921/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (-126149671/1000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-528254489/5000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (36400753/500000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (464066977/5000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (588787/2097152) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (4750903/16777216) := rpow_mid 9 (by norm_num) rp22 rp23 h1 h2
  have hx9r : (62895004220078170679/2048000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (125819670972054987193/4096000000000000000) := imul_nn (62895004220078170679/2048000000000000000) (125819670972054987193/4096000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (5848649/1048576) (5856695/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (11431/2048) (4023/1048576) (by norm_num) hx9
  have hc9r : (7613010693/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (30650383/40000000) := cos_encl2 _ (11431/2048) (isub (7613010693/10000000000) (30650383/40000000) (imul_nn (3818887557/5000000000) (7637831329/10000000000) pt67.1 hd9.1 (by norm_num)) (imul_nx (-24764421/10000000000) (24764421/10000000000) pt67.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-6484033023/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3212689211/5000000000) := sin_encl2 _ (11431/2048) (iadd (-6484033023/10000000000) (-3212689211/5000000000) (imul_py (-1613682369/2500000000) (-6454681969/10000000000) pt67.2 hd9.1 (by norm_num)) (imul_px (-29303547/10000000000) (29303547/10000000000) pt67.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (7613010693/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (30650383/40000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-6484033023/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-3212689211/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (1068697387/5000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (2169862339/10000000000) := imul_nn (1068697387/5000000000) (2169862339/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (-367224359/2000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-1803960459/10000000000) := imul_px (-367224359/2000000000) (-1803960459/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (54743629/625000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (1113353361/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-221621347/2000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-175165301/2000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (1107987/4194304) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (1117999/4194304) := rpow_mid 10 (by norm_num) rp25 rp26 h1 h2
  have hx10r : (26364369056261810189/819200000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (65926465090084567347/2048000000000000000) := imul_nn (26364369056261810189/819200000000000000) (65926465090084567347/2048000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (402201/524288) (406247/524288) hx10r (by norm_num)
  have hd10 := dtrig _ (1579/2048) (2023/524288) (by norm_num) hx10
  have hc10r : (1786306791/2500000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (7199057397/10000000000) := cos_encl2 _ (1579/2048) (isub (1786306791/2500000000) (7199057397/10000000000) (imul_nn (56032153/78125000) (7172168977/10000000000) pt68.1 hd10.1 (by norm_num)) (imul_px (-1344421/500000000) (1344421/500000000) pt68.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (1735193457/2500000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1399234857/2000000000) := sin_encl2 _ (1579/2048) (iadd (1735193457/2500000000) (1399234857/2000000000) (imul_nn (3484224059/5000000000) (1393699999/2000000000) pt68.2 hd10.1 (by norm_num)) (imul_px (-2767429/1000000000) (2767429/1000000000) pt68.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (1786306791/2500000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (7199057397/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (1735193457/2500000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (1399234857/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (1887516691/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (959460613/5000000000) := imul_nn (1887516691/10000000000) (959460613/5000000000) hp10 hc10 (by norm_num)
  have hi10 : (91675367/500000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (1864842381/10000000000) := imul_nn (91675367/500000000) (1864842381/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (552682951/2000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (3032274587/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (145080121/2000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (247253969/2500000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1048587/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4233825/16777216) := rpow_mid 11 (by norm_num) rp28 rp29 h1 h2
  have hx11r : (137278305420016697783/4096000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (137310677006304197169/4096000000000000000) := imul_nn (137278305420016697783/4096000000000000000) (137310677006304197169/4096000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (1100407/524288) (1104777/524288) hx11r (by norm_num)
  have hd11 := dtrig _ (4307/2048) (2185/524288) (by norm_num) hx11
  have hc11r : (-5110481069/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1007723047/2000000000) := cos_encl2 _ (4307/2048) (isub (-5110481069/10000000000) (-1007723047/2000000000) (imul_py (-5074570187/10000000000) (-5074526117/10000000000) pt69.1 hd11.1 (by norm_num)) (imul_px (-17955441/5000000000) (17955441/5000000000) pt69.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (2148886829/2500000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (2159479817/2500000000) := sin_encl2 _ (4307/2048) (iadd (2148886829/2500000000) (2159479817/2500000000) (imul_nn (2154173969/2500000000) (2154192677/2500000000) pt69.2 hd11.1 (by norm_num)) (imul_nx (-264357/125000000) (264357/125000000) pt69.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-5110481069/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-1007723047/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (2148886829/2500000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (2159479817/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-1289658697/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-1259667023/10000000000) := imul_px (-1289658697/10000000000) (-1259667023/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (2148909371/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (544956901/2500000000) := imul_nn (2148909371/10000000000) (544956901/2500000000) hp11 hs11 (by norm_num)
  have hS11 : (736878029/5000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (443151891/2500000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (359288747/1250000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (79221087/250000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (3988577/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (2013743/8388608) := rpow_mid 12 (by norm_num) rp31 rp32 h1 h2
  have hx12r : (284519326493968926437/8192000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (142293209486861379859/4096000000000000000) := imul_nn (284519326493968926437/8192000000000000000) (142293209486861379859/4096000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (1738035/524288) (1742541/524288) hx12r (by norm_num)
  have hd12 := dtrig _ (3399/1024) (2253/524288) (by norm_num) hx12
  have hc12r : (-9850049993/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2458690813/2500000000) := cos_encl2 _ (3399/1024) (isub (-9850049993/10000000000) (-2458690813/2500000000) (imul_py (-4921226031/5000000000) (-9842361183/10000000000) pt70.1 hd12.1 (by norm_num)) (imul_nx (-7597931/10000000000) (7597931/10000000000) pt70.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-1810384177/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-13482631/78125000) := sin_encl2 _ (3399/1024) (iadd (-1810384177/10000000000) (-13482631/78125000) (imul_py (-442022159/2500000000) (-1768072309/10000000000) pt70.2 hd12.1 (by norm_num)) (imul_nx (-42295541/10000000000) (42295541/10000000000) pt70.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-9850049993/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-2458690813/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-1810384177/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-13482631/78125000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-1182286097/5000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-467618829/2000000000) := imul_px (-1182286097/5000000000) (-467618829/2000000000) hp12 hc12 (by norm_num)
  have hi12 : (-108648791/2500000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-16411289/400000000) := imul_px (-108648791/2500000000) (-16411289/400000000) hp12 hs12 (by norm_num)
  have hS12 : (-111352017/1250000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-565486581/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (609928703/2500000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (551712251/2000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (952053/4194304) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (961641/4194304) := rpow_mid 13 (by norm_num) rp34 rp35 h1 h2
  have hx13r : (293684136479881124901/8192000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (14687669505637112909/409600000000000000) := imul_nn (293684136479881124901/8192000000000000000) (14687669505637112909/409600000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (4649579/1048576) (4658581/1048576) hx13r (by norm_num)
  have hd13 := dtrig _ (4545/1024) (4501/1048576) (by norm_num) hx13
  have hc13r : (-1373162621/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-16647819/62500000) := cos_encl2 _ (4545/1024) (isub (-1373162621/5000000000) (-16647819/62500000) (imul_py (-1352500301/5000000000) (-8453049/31250000) pt71.1 hd13.1 (by norm_num)) (imul_nx (-258279/62500000) (258279/62500000) pt71.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-9638810763/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9615499703/10000000000) := sin_encl2 _ (4545/1024) (iadd (-9638810763/10000000000) (-9615499703/10000000000) (imul_py (-481359979/500000000) (-4813555443/5000000000) pt71.2 hd13.1 (by norm_num)) (imul_nx (-11611183/10000000000) (11611183/10000000000) pt71.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-1373162621/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-16647819/62500000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-9638810763/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-9615499703/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-12593169/200000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-604614487/10000000000) := imul_px (-12593169/200000000) (-604614487/10000000000) hp13 hc13 (by norm_num)
  have hi13 : (-13811999/62500000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-1091297309/5000000000) := imul_px (-13811999/62500000) (-1091297309/5000000000) hp13 hs13 (by norm_num)
  have hS13 : (-760237293/5000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-292525267/2500000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (57448743/2500000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (575966637/10000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (912125/4194304) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (3686311/16777216) := rpow_mid 14 (by norm_num) rp37 rp38 h1 h2
  have hx14r : (3777117814793875321/102400000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (18890042483226213997/512000000000000000) := imul_nn (3777117814793875321/102400000000000000) (18890042483226213997/512000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (1433809/262144) (1436207/262144) hx14r (by norm_num)
  have hd14 := dtrig _ (11211/2048) (1199/262144) (by norm_num) hx14
  have hc14r : (3434294409/5000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (6934857173/10000000000) := cos_encl2 _ (11211/2048) (isub (3434294409/5000000000) (6934857173/10000000000) (imul_nn (6901686899/10000000000) (1725439773/2500000000) pt72.1 hd14.1 (by norm_num)) (imul_nx (-33098081/10000000000) (33098081/10000000000) pt72.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-3633991879/5000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1801193307/2500000000) := sin_encl2 _ (11211/2048) (iadd (-3633991879/5000000000) (-1801193307/2500000000) (imul_py (-361820817/500000000) (-3618170323/5000000000) pt72.2 hd14.1 (by norm_num)) (imul_px (-15783709/5000000000) (15783709/5000000000) pt72.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (3434294409/5000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (6934857173/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-3633991879/5000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-1801193307/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (1493695157/10000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (76186777/500000000) := imul_nn (1493695157/10000000000) (76186777/500000000) hp14 hc14 (by norm_num)
  have hi14 : (-1596930533/10000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-391701089/2500000000) := imul_px (-1596930533/10000000000) (-391701089/2500000000) hp14 hs14 (by norm_num)
  have hS14 : (-26779429/10000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (44204309/1250000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-1367135561/10000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (-990837719/10000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (1752919/8388608) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (1771563/8388608) := rpow_mid 15 (by norm_num) rp40 rp41 h1 h2
  have hx15r : (310069039975894428229/8192000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (605746401038152517/16000000000000000) := imul_nn (310069039975894428229/8192000000000000000) (605746401038152517/16000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 6 (9903/65536) (10513/65536) hx15r (by norm_num)
  have hd15 := dtrig _ (319/2048) (305/65536) (by norm_num) hx15
  have hc15r : (2467902437/2500000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (4943078133/5000000000) := cos_encl2 _ (319/2048) (isub (2467902437/2500000000) (4943078133/5000000000) (imul_nn (4939414757/5000000000) (19757873/20000000) pt73.1 hd15.1 (by norm_num)) (imul_px (-3609883/5000000000) (3609883/5000000000) pt73.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (752666863/5000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (15973023/100000000) := sin_encl2 _ (319/2048) (iadd (752666863/5000000000) (15973023/100000000) (imul_nn (387827403/2500000000) (775663207/5000000000) pt73.2 hd15.1 (by norm_num)) (imul_px (-22987943/5000000000) (22987943/5000000000) pt73.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (2467902437/2500000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (4943078133/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (752666863/5000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (15973023/100000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (515703329/2500000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (2087825377/10000000000) := imul_nn (515703329/2500000000) (2087825377/10000000000) hp15 hc15 (by norm_num)
  have hi15 : (3145609/100000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (337329109/10000000000) := imul_nn (3145609/100000000) (337329109/10000000000) hp15 hs15 (by norm_num)
  have hS15 : (2036033887/10000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (2441459849/10000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-1052574661/10000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-65350861/1000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (3377441/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (3414223/16777216) := rpow_mid 16 (by norm_num) rp43 rp44 h1 h2
  have hx16r : (158729318053812585079/4096000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (39691687000416957447/1024000000000000000) := imul_nn (158729318053812585079/4096000000000000000) (39691687000416957447/1024000000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (138009/131072) (139239/131072) hx16r (by norm_num)
  have hd16 := dtrig _ (1083/1024) (615/131072) (by norm_num) hx16
  have hc16r : (4868562649/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (4950370339/10000000000) := cos_encl2 _ (1083/1024) (isub (4868562649/10000000000) (4950370339/10000000000) (imul_nn (306839967/625000000) (1227373379/2500000000) pt74.1 hd16.1 (by norm_num)) (imul_px (-40876823/10000000000) (40876823/10000000000) pt74.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (434437477/500000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (873491689/1000000000) := sin_encl2 _ (1083/1024) (iadd (434437477/500000000) (873491689/1000000000) (imul_nn (1742357053/2000000000) (1742376233/2000000000) pt74.2 hd16.1 (by norm_num)) (imul_px (-921429/400000000) (921429/400000000) pt74.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (4868562649/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (4950370339/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (434437477/500000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (873491689/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (61256003/625000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (503708967/5000000000) := imul_nn (61256003/625000000) (503708967/5000000000) hp16 hc16 (by norm_num)
  have hi16 : (218642793/1250000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (1777586589/10000000000) := imul_nn (218642793/1250000000) (1777586589/10000000000) hp16 hs16 (by norm_num)
  have hS16 : (603225987/2000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (3448877783/10000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (696567683/10000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (1124077979/10000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (815279/4194304) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (3297413/16777216) := rpow_mid 17 (by norm_num) rp46 rp47 h1 h2
  have hx17r : (81100023670246261681/2048000000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (162238295720742347193/4096000000000000000) := imul_nn (81100023670246261681/2048000000000000000) (162238295720742347193/4096000000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (1992823/1048576) (2002825/1048576) hx17r (by norm_num)
  have hd17 := dtrig _ (1951/1024) (5001/1048576) (by norm_num) hx17
  have hc17r : (-3327803223/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6475331/20000000) := cos_encl2 _ (1951/1024) (isub (-3327803223/10000000000) (-6475331/20000000) (imul_py (-328275303/1000000000) (-3282715693/10000000000) pt75.1 hd17.1 (by norm_num)) (imul_px (-45050193/10000000000) (45050193/10000000000) pt75.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (2357514239/2500000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (9461477421/10000000000) := sin_encl2 _ (1951/1024) (iadd (2357514239/2500000000) (9461477421/10000000000) (imul_nn (9445713473/10000000000) (1180727613/1250000000) pt75.2 hd17.1 (by norm_num)) (imul_nx (-15656517/10000000000) (15656517/10000000000) pt75.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (-3327803223/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-6475331/20000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (2357514239/2500000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (9461477421/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (-20439069/312500000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-314664923/5000000000) := imul_px (-20439069/312500000) (-314664923/5000000000) hp17 hc17 (by norm_num)
  have hi17 : (1832992411/10000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (1859569469/10000000000) := imul_nn (1832992411/10000000000) (1859569469/10000000000) hp17 hs17 (by norm_num)
  have hS17 : (2362079727/10000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (2819547937/10000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (1264780047/5000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (372955931/1250000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (3155115/16777216) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (99717/524288) := rpow_mid 18 (by norm_num) rp49 rp50 h1 h2
  have hx18r : (41368084488405656597/1024000000000000000) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (8275567898622967339/204800000000000000) := imul_nn (41368084488405656597/1024000000000000000) (8275567898622967339/204800000000000000) hT hL18 (by norm_num)
  have hx18 := ared 6 (707595/262144) (710133/262144) hx18r (by norm_num)
  have hd18 := dtrig _ (2769/1024) (1269/262144) (by norm_num) hx18
  have hc18r : (-2269670931/2500000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9037559299/10000000000) := cos_encl2 _ (2769/1024) (isub (-2269670931/2500000000) (-9037559299/10000000000) (imul_py (-9058174579/10000000000) (-2264517111/2500000000) pt76.1 hd18.1 (by norm_num)) (imul_px (-4101829/2000000000) (4101829/2000000000) pt76.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18r : (52409787/125000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (2140265573/5000000000) := sin_encl2 _ (2769/1024) (iadd (52409787/125000000) (2140265573/5000000000) (imul_nn (529579029/1250000000) (2118340937/5000000000) pt76.2 hd18.1 (by norm_num)) (imul_nx (-5481159/1250000000) (5481159/1250000000) pt76.1 hd18.2 (by norm_num)) (by norm_num))
  have hc18 : (-2269670931/2500000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-9037559299/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc18r; exact hc18r
  have hs18 : (52409787/125000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (2140265573/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs18r; exact hs18r
  have hr18 : (-1726721011/10000000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-849799481/5000000000) := imul_px (-1726721011/10000000000) (-849799481/5000000000) hp18 hc18 (by norm_num)
  have hi18 : (788492703/10000000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (40706799/500000000) := imul_nn (788492703/10000000000) (40706799/500000000) hp18 hs18 (by norm_num)
  have hS18 : (158839679/2500000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (44797959/400000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (3318052797/10000000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (949445857/2500000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (3058019/16777216) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (3093399/16777216) := rpow_mid 19 (by norm_num) rp52 rp53 h1 h2
  have hx19r : (337135318675470470001/8192000000000000000) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (21075926158007395171/512000000000000000) := imul_nn (337135318675470470001/8192000000000000000) (21075926158007395171/512000000000000000) hT hL19 (by norm_num)
  have hx19 := ared 6 (905733/262144) (908283/262144) hx19r (by norm_num)
  have hd19 := dtrig _ (3543/1024) (1275/262144) (by norm_num) hx19
  have hc19r : (-9512698719/10000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-296316803/312500000) := cos_encl2 _ (3543/1024) (isub (-9512698719/10000000000) (-296316803/312500000) (imul_py (-1187184297/1250000000) (-9497362039/10000000000) pt77.1 hd19.1 (by norm_num)) (imul_nx (-15224343/10000000000) (15224343/10000000000) pt77.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19r : (-794091459/2500000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3083942337/10000000000) := sin_encl2 _ (3543/1024) (iadd (-794091459/2500000000) (-3083942337/10000000000) (imul_py (-3130172599/10000000000) (-1565067787/5000000000) pt77.2 hd19.1 (by norm_num)) (imul_nx (-46193237/10000000000) (46193237/10000000000) pt77.1 hd19.2 (by norm_num)) (by norm_num))
  have hc19 : (-9512698719/10000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-296316803/312500000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc19r; exact hc19r
  have hs19 : (-794091459/2500000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-3083942337/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs19r; exact hs19r
  have hr19 : (-876980207/5000000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-1728329493/10000000000) := imul_px (-876980207/5000000000) (-1728329493/10000000000) hp19 hc19 (by norm_num)
  have hi19 : (-292830673/5000000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-562116757/10000000000) := imul_px (-292830673/5000000000) (-562116757/10000000000) hp19 hs19 (by norm_num)
  have hS19 : (-559300849/5000000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (-304190259/5000000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (2732391451/10000000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (3235666671/10000000000) := SI_step 18 hI18 hi19 (by norm_num)
  have hL20 := logb20
  have hp20 : (742167/4194304) ≤ (((20:ℕ)):ℝ)^(-σ) ∧ (((20:ℕ)):ℝ)^(-σ) ≤ (93863/524288) := rpow_mid 20 (by norm_num) rp55 rp56 h1 h2
  have hx20r : (343008349589550557451/8192000000000000000) ≤ t * Real.log (((20:ℕ)):ℝ) ∧ t * Real.log (((20:ℕ)):ℝ) ≤ (171544617180573494281/4096000000000000000) := imul_nn (343008349589550557451/8192000000000000000) (171544617180573494281/4096000000000000000) hT hL20 (by norm_num)
  have hx20 := ared 6 (4374249/1048576) (4385047/1048576) hx20r (by norm_num)
  have hd20 := dtrig _ (4277/1024) (5399/1048576) (by norm_num) hx20
  have hc20r : (-2574058403/5000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2529746887/5000000000) := cos_encl2 _ (4277/1024) (isub (-2574058403/5000000000) (-2529746887/5000000000) (imul_py (-2551919559/5000000000) (-2551885731/5000000000) pt78.1 hd20.1 (by norm_num)) (imul_nx (-5534711/1250000000) (5534711/1250000000) pt78.2 hd20.2 (by norm_num)) (by norm_num))
  have hs20r : (-4312872861/5000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-428653677/500000000) := sin_encl2 _ (4277/1024) (iadd (-4312872861/5000000000) (-428653677/500000000) (imul_py (-8599466627/10000000000) (-1719870527/2000000000) pt78.2 hd20.1 (by norm_num)) (imul_nx (-5255819/2000000000) (5255819/2000000000) pt78.1 hd20.2 (by norm_num)) (by norm_num))
  have hc20 : (-2574058403/5000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ≤ (-2529746887/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc20r; exact hc20r
  have hs20 : (-4312872861/5000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ≤ (-428653677/500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs20r; exact hs20r
  have hr20 : (-921664597/10000000000) ≤ rr 20 σ t ∧ rr 20 σ t ≤ (-895259217/10000000000) := imul_px (-921664597/10000000000) (-895259217/10000000000) hp20 hc20 (by norm_num)
  have hi20 : (-19303283/125000000) ≤ ii 20 σ t ∧ ii 20 σ t ≤ (-1516974513/10000000000) := imul_px (-19303283/125000000) (-1516974513/10000000000) hp20 hs20 (by norm_num)
  have hS20 : (-408053259/2000000000) ≤ SR 20 σ t ∧ SR 20 σ t ≤ (-300727947/2000000000) := SR_step 19 hS19 hr20 (by norm_num)
  have hI20 : (1188128811/10000000000) ≤ SI 20 σ t ∧ SI 20 σ t ≤ (859346079/5000000000) := SI_step 19 hI19 hi20 (by norm_num)
  have hL21 := logb21
  have hp21 : (2886101/16777216) ≤ (((21:ℕ)):ℝ)^(-σ) ∧ (((21:ℕ)):ℝ)^(-σ) ≤ (1460317/8388608) := rpow_mid 21 (by norm_num) rp58 rp59 h1 h2
  have hx21r : (348594774596786352019/8192000000000000000) ≤ t * Real.log (((21:ℕ)):ℝ) ∧ t * Real.log (((21:ℕ)):ℝ) ≤ (1089615552196298351/25600000000000000) := imul_nn (348594774596786352019/8192000000000000000) (1089615552196298351/25600000000000000) hT hL21 (by norm_num)
  have hx21 := ared 6 (2544773/524288) (2550139/524288) hx21r (by norm_num)
  have hd21 := dtrig _ (9951/2048) (2683/524288) (by norm_num) hx21
  have hc21r : (8806861/62500000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1510368887/10000000000) := cos_encl2 _ (9951/2048) (isub (8806861/62500000) (1510368887/10000000000) (imul_nn (729861883/5000000000) (1459742881/10000000000) pt79.1 hd21.1 (by norm_num)) (imul_nx (-25313003/5000000000) (25313003/5000000000) pt79.2 hd21.2 (by norm_num)) (by norm_num))
  have hs21r : (-2475088489/2500000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9885284191/10000000000) := sin_encl2 _ (9951/2048) (iadd (-2475088489/2500000000) (-9885284191/10000000000) (imul_py (-9892883843/10000000000) (-77287143/78125000) pt79.2 hd21.1 (by norm_num)) (imul_px (-7470113/10000000000) (7470113/10000000000) pt79.1 hd21.2 (by norm_num)) (by norm_num))
  have hc21 : (8806861/62500000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ≤ (1510368887/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc21r; exact hc21r
  have hs21 : (-2475088489/2500000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ≤ (-9885284191/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs21r; exact hs21r
  have hr21 : (242400077/10000000000) ≤ rr 21 σ t ∧ rr 21 σ t ≤ (262930079/10000000000) := imul_nn (242400077/10000000000) (262930079/10000000000) hp21 hc21 (by norm_num)
  have hi21 : (-430871701/2500000000) ≤ ii 21 σ t ∧ ii 21 σ t ≤ (-1700516259/10000000000) := imul_px (-430871701/2500000000) (-1700516259/10000000000) hp21 hs21 (by norm_num)
  have hS21 : (-898933109/5000000000) ≤ SR 21 σ t ∧ SR 21 σ t ≤ (-155088707/1250000000) := SR_step 20 hS20 hr21 (by norm_num)
  have hI21 : (-535357993/10000000000) ≤ SI 21 σ t ∧ SI 21 σ t ≤ (18175899/10000000000) := SI_step 20 hI20 hi21 (by norm_num)
  have e1 := imul_nx (261712193/5000000000) (382748863/5000000000) hM hS21 (by norm_num)
  have e2 := imul_px (-7484424989/10000000000) (254103151/10000000000) hT hI21 (by norm_num)
  have e3 := icmul (5090401617/10000000000) (5521531659/10000000000) (((21:ℕ)):ℝ) (by positivity) hr21 (by norm_num)
  have hPR : (-935299493/5000000000) ≤ PRe 21 σ t ∧ PRe 21 σ t ≤ (817641567/1250000000) := iadd (-935299493/5000000000) (817641567/1250000000) (iadd (-6961000603/10000000000) (1019600877/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-12567286773/5000000000) (-4335327603/2500000000) hT hS21 (by norm_num)
  have f2 := imul_nx (-7738957/10000000000) (56986349/2500000000) hM hI21 (by norm_num)
  have f3 := icmul (-9048305721/2500000000) (-35710841439/10000000000) (((21:ℕ)):ℝ) (by positivity) hi21 (by norm_num)
  have hPI : (10348322497/10000000000) ≤ PIm 21 σ t ∧ PIm 21 σ t ≤ (18859651429/10000000000) := isub (10348322497/10000000000) (18859651429/10000000000) (isub (-12681259471/5000000000) (-3466714291/2000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (147/256) ≤ σ ∧ σ ≤ (37/64) := ⟨h1, h2⟩
  have h2s : (19/128) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (5/32) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-55975349/5000000000) (-25565633/2500000000) hM hr21 (by norm_num)
  have u2 := imul_px (-3011841579/1250000000) (-23767994523/10000000000) hT hi21 (by norm_num)
  have hY := iadd (-2420668333/1000000000) (-4774051411/2000000000) u1 u2 (by norm_num)
  have v1 := imul_nn (677601719/2000000000) (3675821561/10000000000) hT hr21 (by norm_num)
  have v2 := imul_nx (44837831/625000000) (366914183/5000000000) hM hi21 (by norm_num)
  have hYI := isub (2654180229/10000000000) (591683253/2000000000) v1 v2 (by norm_num)
  have hm := imul_py (-615386963/2500000000) (-2422485351/10000000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-978464174569/5000000000) (-1955967847257/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (4149400711/2000000000) (21844100953/10000000000) hT h2s (by norm_num)
  have g1 := imul_py (-401980723/78125000) (-23706337839/5000000000) hw hr21 (by norm_num)
  have g2 := imul_px (-1882400987/5000000000) (-3528061687/10000000000) hwi hi21 (by norm_num)
  have hZ := iadd (-27609167259/5000000000) (-10188147473/2000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (20116301/400000000) (574347119/10000000000) hwi hr21 (by norm_num)
  have g4 := imul_nx (166307756317/5000000000) (84318504653/2500000000) hw hi21 (by norm_num)
  have hZI := isub (-336771111087/10000000000) (-66408233103/2000000000) g3 g4 (by norm_num)
  have hPR2 : (1969081833/2000000000) ≤ PRe2 21 σ t ∧ PRe2 21 σ t ≤ (9221164209/5000000000) := PRe2_encl 21 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (3766360533/5000000000) ≤ PIm2 21 σ t ∧ PIm2 21 σ t ≤ (16214937643/10000000000) := PIm2_encl 21 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (1969081833/2000000000)^2 ≤ PRe2 21 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (3766360533/5000000000)^2 ≤ PIm2 21 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 21 σ t (147/256) (37/64) (57263/4096) (1460317/8388608) (1969081833/2000000000) (3766360533/5000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp21.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile2 (σ t : ℝ) (h1 : (73/128) ≤ σ) (h2 : σ ≤ (147/256)) (h3 : (57263/4096) ≤ t) (h4 : t ≤ (114553/8192)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (57263/4096) ≤ t ∧ t ≤ (114553/8192) := ⟨h3, h4⟩
  have hM : (-55/128) ≤ σ - 1 ∧ σ - 1 ≤ (-109/256) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2817103/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11298969/16777216) := rpow_mid 2 (by norm_num) rp81 rp82 h1 h2
  have hx2r : (19845843500175409341/2048000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (39701044487392608601/4096000000000000000) := imul_nn (19845843500175409341/2048000000000000000) (39701044487392608601/4096000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (111639/32768) (111721/32768) hx2r (by norm_num)
  have hd2 := dtrig _ (1745/512) (41/32768) (by norm_num) hx2
  have hc2r : (-2412497757/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9643390463/10000000000) := cos_encl2 _ (1745/512) (isub (-2412497757/2500000000) (-9643390463/10000000000) (imul_py (-4823347261/5000000000) (-9646686969/10000000000) pt80.1 hd2.1 (by norm_num)) (imul_nx (-1648253/5000000000) (1648253/5000000000) pt80.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-1323350981/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-262255961/1000000000) := sin_encl2 _ (1745/512) (iadd (-1323350981/5000000000) (-262255961/1000000000) (imul_py (-1317315909/5000000000) (-1317314877/5000000000) pt80.2 hd2.1 (by norm_num)) (imul_nx (-47149/39062500) (47149/39062500) pt80.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-2412497757/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-9643390463/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-1323350981/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-262255961/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-812373679/1250000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-6476980257/10000000000) := imul_px (-812373679/1250000000) (-6476980257/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (-891238553/5000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-22018017/125000000) := imul_px (-891238553/5000000000) (-22018017/125000000) hp2 hs2 (by norm_num)
  have hS2 : (437626321/1250000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (3523019743/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-891238553/5000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-22018017/125000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (8927869/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4483135/8388608) := rpow_mid 3 (by norm_num) rp84 rp85 h1 h2
  have hx3r : (31454917742974306907/2048000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (125849333503899842447/8192000000000000000) := imul_nn (31454917742974306907/2048000000000000000) (125849333503899842447/8192000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (2928121/1048576) (2932231/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (5723/2048) (2055/1048576) (by norm_num) hx3
  have hc3r : (-1882019703/2000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9396744883/10000000000) := cos_encl2 _ (5723/2048) (isub (-1882019703/2000000000) (-9396744883/10000000000) (imul_py (-9403430729/10000000000) (-9403412669/10000000000) pt83.1 hd3.1 (by norm_num)) (imul_px (-3333893/5000000000) (3333893/5000000000) pt83.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (3383841871/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (855176527/2500000000) := sin_encl2 _ (5723/2048) (iadd (3383841871/10000000000) (855176527/2500000000) (imul_nn (1701135361/5000000000) (3402277257/10000000000) pt83.2 hd3.1 (by norm_num)) (imul_nx (-18428851/10000000000) (18428851/10000000000) pt83.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-1882019703/2000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-9396744883/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (3383841871/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (855176527/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-628631443/1250000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-5000406941/10000000000) := imul_px (-628631443/1250000000) (-5000406941/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (900342969/5000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (28564571/156250000) := imul_nn (900342969/5000000000) (28564571/156250000) hp3 hs3 (by norm_num)
  have hS3 : (-95502561/625000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-738693599/5000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (284513/156250000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (4168199/625000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (7568427/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (951191/2097152) := rpow_mid 4 (by norm_num) rp87 rp88 h1 h2
  have hx4r : (39691687000377445977/2048000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (7940208897473435567/409600000000000000) := imul_nn (39691687000377445977/2048000000000000000) (7940208897473435567/409600000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (556461/1048576) (561747/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (273/512) (2643/1048576) (by norm_num) hx4
  have hc4r : (13758391/16000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (8624645479/10000000000) := cos_encl2 _ (273/512) (isub (13758391/16000000) (8624645479/10000000000) (imul_nn (1076475781/1250000000) (4305916803/5000000000) pt86.1 hd4.1 (by norm_num)) (imul_px (-12811873/10000000000) (12811873/10000000000) pt86.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (2530610709/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (2552325437/5000000000) := sin_encl2 _ (273/512) (iadd (2530610709/5000000000) (2552325437/5000000000) (imul_nn (635366009/1250000000) (254147211/500000000) pt86.2 hd4.1 (by norm_num)) (imul_px (-10853327/5000000000) (10853327/5000000000) pt86.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (13758391/16000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (8624645479/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (2530610709/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (2552325437/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (3879121613/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (1955910959/5000000000) := imul_nn (3879121613/10000000000) (1955910959/5000000000) hp4 hc4 (by norm_num)
  have hi4 : (142699051/625000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (1157640927/5000000000) := imul_nn (142699051/625000000) (1157640927/5000000000) hp4 hs4 (by norm_num)
  have hS4 : (2351080637/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (15215217/62500000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (143837103/625000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (1190986519/5000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (6658219/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (6700215/16777216) := rpow_mid 5 (by norm_num) rp90 rp91 h1 h2
  have hx5r : (92161243179660441921/4096000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (18436594118316540947/819200000000000000) := imul_nn (92161243179660441921/4096000000000000000) (18436594118316540947/819200000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3827915/1048576) (3833653/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (3741/1024) (2869/1048576) (by norm_num) hx5
  have hc5r : (-8732396231/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8705567169/10000000000) := cos_encl2 _ (3741/1024) (isub (-8732396231/10000000000) (-8705567169/10000000000) (imul_py (-8718998019/10000000000) (-8718965381/10000000000) pt89.1 hd5.1 (by norm_num)) (imul_nx (-3349553/2500000000) (3349553/2500000000) pt89.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-4920699203/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1218242229/2500000000) := sin_encl2 _ (3741/1024) (iadd (-4920699203/10000000000) (-1218242229/2500000000) (imul_py (-195873729/400000000) (-2448412447/5000000000) pt89.2 hd5.1 (by norm_num)) (imul_nx (-11927989/5000000000) (11927989/5000000000) pt89.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-8732396231/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-8705567169/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-4920699203/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-1218242229/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-3487404121/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-1727449081/5000000000) := imul_px (-3487404121/10000000000) (-1727449081/5000000000) hp5 hc5 (by norm_num)
  have hi5 : (-1965149797/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-483472559/2500000000) := imul_px (-1965149797/10000000000) (-483472559/2500000000) hp5 hs5 (by norm_num)
  have hS5 : (-284080871/2500000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-510231721/5000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (336243851/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (224041401/5000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (5996401/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6038523/16777216) := rpow_mid 6 (by norm_num) rp93 rp94 h1 h2
  have hx6r : (102601522486352629823/4096000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (41050284495716667317/1638400000000000000) := imul_nn (102601522486352629823/4096000000000000000) (41050284495716667317/1638400000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (6500795/1048576) (6507077/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (12703/2048) (3141/1048576) (by norm_num) hx6
  have hc6r : (4982561111/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9969987379/10000000000) := cos_encl2 _ (12703/2048) (isub (4982561111/5000000000) (9969987379/10000000000) (imul_nn (249188311/250000000) (9967577161/10000000000) pt92.1 hd6.1 (by norm_num)) (imul_nx (-1205109/5000000000) (1205109/5000000000) pt92.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-417236473/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-774753759/10000000000) := sin_encl2 _ (12703/2048) (iadd (-417236473/5000000000) (-774753759/10000000000) (imul_py (-402307579/5000000000) (-804611547/10000000000) pt92.2 hd6.1 (by norm_num)) (imul_px (-7464447/2500000000) (7464447/2500000000) pt92.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (4982561111/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (9969987379/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-417236473/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-774753759/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (3561667731/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (3588437921/10000000000) := imul_nn (3561667731/10000000000) (3588437921/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (-37543357/1250000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-276907337/10000000000) := imul_px (-37543357/1250000000) (-276907337/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (2425344247/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (2567974479/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (7179399/2000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (34235093/2000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (5488435/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (2765159/8388608) := rpow_mid 7 (by norm_num) rp96 rp97 h1 h2
  have hx7r : (111428652865300904677/4096000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (55727461326208834203/2048000000000000000) := imul_nn (111428652865300904677/4096000000000000000) (55727461326208834203/2048000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (2172099/1048576) (2178877/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (4249/2048) (3389/1048576) (by norm_num) hx7
  have hc7r : (-2428420487/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4800210403/10000000000) := cos_encl2 _ (4249/2048) (isub (-2428420487/5000000000) (-4800210403/10000000000) (imul_py (-4828538299/10000000000) (-2414256539/5000000000) pt95.1 hd7.1 (by norm_num)) (imul_px (-1132107/400000000) (1132107/400000000) pt95.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (4370679029/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (8772615491/10000000000) := sin_encl2 _ (4249/2048) (iadd (4370679029/5000000000) (8772615491/10000000000) (imul_nn (1751392781/2000000000) (2189252411/2500000000) pt95.2 hd7.1 (by norm_num)) (imul_nx (-15605847/10000000000) (15605847/10000000000) pt95.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-2428420487/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-4800210403/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (4370679029/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (8772615491/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-3126901/19531250) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-1570322679/10000000000) := imul_px (-3126901/19531250) (-1570322679/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (142980741/500000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (2891740403/10000000000) := imul_nn (142980741/500000000) (2891740403/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (164874187/2000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (4988259/50000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (579102363/2000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (765728967/2500000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (1270833/4194304) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (1281199/4194304) := rpow_mid 8 (by norm_num) rp99 rp100 h1 h2
  have hx8r : (119075061001158907963/4096000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (238206266924152320031/8192000000000000000) := imul_nn (119075061001158907963/4096000000000000000) (238206266924152320031/8192000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (4129623/1048576) (4137129/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (8073/2048) (3753/1048576) (by norm_num) hx8
  have hc8r : (-6990583943/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3469586961/5000000000) := cos_encl2 _ (8073/2048) (isub (-6990583943/10000000000) (-3469586961/5000000000) (imul_py (-6964901239/10000000000) (-3482428313/5000000000) pt98.1 hd8.1 (by norm_num)) (imul_nx (-1605169/625000000) (1605169/625000000) pt98.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-360029607/500000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1787672367/2500000000) := sin_encl2 _ (8073/2048) (iadd (-360029607/500000000) (-1787672367/2500000000) (imul_py (-1435132757/2000000000) (-7175617823/10000000000) pt98.2 hd8.1 (by norm_num)) (imul_nx (-4985671/2000000000) (4985671/2000000000) pt98.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-6990583943/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-3469586961/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-360029607/500000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-1787672367/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-266919409/1250000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-2102501681/10000000000) := imul_px (-266919409/1250000000) (-2102501681/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (-2199504721/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-1083294409/5000000000) := imul_px (-2199504721/10000000000) (-1083294409/5000000000) hp8 hs8 (by norm_num)
  have hS8 : (-1310984337/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-1104849881/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (348003547/5000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (17926541/200000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (2375449/8388608) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (4791855/16777216) := rpow_mid 9 (by norm_num) rp102 rp103 h1 h2
  have hx9r : (31454917742987591923/1024000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (251698667007698076383/8192000000000000000) := imul_nn (31454917742987591923/1024000000000000000) (251698667007698076383/8192000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (2927917/524288) (2931923/524288) hx9r (by norm_num)
  have hd9 := dtrig _ (11445/2048) (2003/524288) (by norm_num) hx9
  have hc9r : (1531452173/2000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (7706236383/10000000000) := cos_encl2 _ (11445/2048) (isub (1531452173/2000000000) (7706236383/10000000000) (imul_nn (7681720593/10000000000) (1536355331/2000000000) pt101.1 hd9.1 (by norm_num)) (imul_nx (-1528733/625000000) (1528733/625000000) pt101.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-6431714939/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3186486499/5000000000) := sin_encl2 _ (11445/2048) (iadd (-6431714939/10000000000) (-3186486499/5000000000) (imul_py (-6402367331/10000000000) (-3201160303/5000000000) pt101.2 hd9.1 (by norm_num)) (imul_px (-3668451/1250000000) (3668451/1250000000) pt101.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (1531452173/2000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (7706236383/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-6431714939/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-3186486499/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (433669869/2000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (2201030693/10000000000) := imul_nn (433669869/2000000000) (2201030693/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (-1837005937/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-1804670373/10000000000) := imul_px (-1837005937/10000000000) (-1804670373/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (53585313/625000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (274045203/2500000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-1140998843/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-908343323/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (4471991/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (282025/1048576) := rpow_mid 10 (by norm_num) rp105 rp106 h1 h2
  have hx10r : (13185293018006445793/409600000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (131884015078924566357/4096000000000000000) := imul_nn (13185293018006445793/409600000000000000) (131884015078924566357/4096000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (811927/1048576) (820329/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (797/1024) (4201/1048576) (by norm_num) hx10
  have hc10r : (1418550577/2000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (142981329/200000000) := cos_encl2 _ (797/1024) (isub (1418550577/2000000000) (142981329/200000000) (imul_nn (1780220273/2500000000) (7120938243/10000000000) pt104.1 hd10.1 (by norm_num)) (imul_px (-28128207/10000000000) (28128207/10000000000) pt104.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (6992257577/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (7049372377/10000000000) := sin_encl2 _ (797/1024) (iadd (6992257577/10000000000) (7049372377/10000000000) (imul_nn (7020786803/10000000000) (7020843151/10000000000) pt104.2 hd10.1 (by norm_num)) (imul_px (-14264613/5000000000) (14264613/5000000000) pt104.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (1418550577/2000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (142981329/200000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (6992257577/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (7049372377/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (1890583459/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (961406453/5000000000) := imul_nn (1890583459/10000000000) (961406453/5000000000) hp10 hc10 (by norm_num)
  have hi10 : (186379629/1000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (1895999189/10000000000) := imul_nn (186379629/1000000000) (1895999189/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (2747948467/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (1509496859/5000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (722797447/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (493827933/5000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1058455/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4273669/16777216) := rpow_mid 11 (by norm_num) rp108 rp109 h1 h2
  have hx11r : (68655338503099731571/2048000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (274686097184973974439/8192000000000000000) := imul_nn (68655338503099731571/2048000000000000000) (274686097184973974439/8192000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (2209543/1048576) (2218233/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (1081/512) (4345/1048576) (by norm_num) hx11
  have hc11r : (-5181450137/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-5110346621/10000000000) := cos_encl2 _ (1081/512) (isub (-5181450137/10000000000) (-5110346621/10000000000) (imul_py (-5145920469/10000000000) (-5145876289/10000000000) pt107.1 hd11.1 (by norm_num)) (imul_px (-8882417/2500000000) (8882417/2500000000) pt107.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (8552954593/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (8595674663/10000000000) := sin_encl2 _ (1081/512) (iadd (8552954593/10000000000) (8595674663/10000000000) (imul_nn (8574277821/10000000000) (1714870287/2000000000) pt107.2 hd11.1 (by norm_num)) (imul_nx (-5330807/2500000000) (5330807/2500000000) pt107.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-5181450137/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-5110346621/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (8552954593/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (8595674663/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-659936751/5000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-322405811/2500000000) := imul_px (-659936751/5000000000) (-322405811/2500000000) hp11 hc11 (by norm_num)
  have hi11 : (2158383739/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (21895807/100000000) := imul_nn (2158383739/10000000000) (21895807/100000000) hp11 hs11 (by norm_num)
  have hS11 : (285614993/2000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (864685237/5000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (1440590593/5000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (1588618283/5000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (4027481/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (2033385/8388608) := rpow_mid 12 (by norm_num) rp111 rp112 h1 h2
  have hx12r : (142293209486756588569/4096000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (284653511453267059829/8192000000000000000) := imul_nn (142293209486756588569/4096000000000000000) (284653511453267059829/8192000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (1742445/524288) (1746835/524288) hx12r (by norm_num)
  have hd12 := dtrig _ (6815/2048) (2195/524288) (by norm_num) hx12
  have hc12r : (-9835180751/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1227450797/1250000000) := cos_encl2 _ (6815/2048) (isub (-9835180751/10000000000) (-1227450797/1250000000) (imul_py (-2456859157/2500000000) (-9827350499/10000000000) pt110.1 hd12.1 (by norm_num)) (imul_nx (-7744123/10000000000) (7744123/10000000000) pt110.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-189087067/1000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-180856677/1000000000) := sin_encl2 _ (6815/2048) (iadd (-189087067/1000000000) (-180856677/1000000000) (imul_py (-924863413/5000000000) (-924855307/5000000000) pt110.2 hd12.1 (by norm_num)) (imul_nx (-10285961/2500000000) (10285961/2500000000) pt110.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-9835180751/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-1227450797/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-189087067/1000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-180856677/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-1192015947/5000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-589315267/2500000000) := imul_px (-1192015947/5000000000) (-589315267/2500000000) hp12 hc12 (by norm_num)
  have hi12 : (-45834399/1000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-434158343/10000000000) := imul_px (-45834399/1000000000) (-434158343/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (-955956929/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-313945297/5000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (605709299/2500000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (2743078223/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (3846559/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (1942649/8388608) := rpow_mid 13 (by norm_num) rp114 rp115 h1 h2
  have hx13r : (146876695056266280537/4096000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (29382264374539374379/819200000000000000) := imul_nn (146876695056266280537/4096000000000000000) (29382264374539374379/819200000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (4658249/1048576) (4667319/1048576) hx13r (by norm_num)
  have hd13 := dtrig _ (9107/2048) (4535/1048576) (by norm_num) hx13
  have hc13r : (-2666727527/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2583238023/10000000000) := cos_encl2 _ (9107/2048) (isub (-2666727527/10000000000) (-2583238023/10000000000) (imul_py (-2624995051/10000000000) (-2624970499/10000000000) pt113.1 hd13.1 (by norm_num)) (imul_nx (-10433119/2500000000) (10433119/2500000000) pt113.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-9660674147/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9637878149/10000000000) := sin_encl2 _ (9107/2048) (iadd (-9660674147/10000000000) (-9637878149/10000000000) (imul_py (-9649321271/10000000000) (-385969241/400000000) pt113.2 hd13.1 (by norm_num)) (imul_nx (-2838219/2500000000) (2838219/2500000000) pt113.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-2666727527/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-2583238023/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-9660674147/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-9637878149/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-30878279/500000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-59226617/1000000000) := imul_px (-30878279/500000000) (-59226617/1000000000) hp13 hc13 (by norm_num)
  have hi13 : (-1118618189/5000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-2209703143/10000000000) := imul_px (-1118618189/5000000000) (-2209703143/10000000000) hp13 hs13 (by norm_num)
  have hS13 : (-1573522509/10000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-305039191/2500000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (92800409/5000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (13334377/250000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (1843153/8388608) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (3724509/16777216) := rpow_mid 14 (by norm_num) rp117 rp118 h1 h2
  have hx14r : (1889004248321310077/51200000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (37788991784939882507/1024000000000000000) := imul_nn (1889004248321310077/51200000000000000) (37788991784939882507/1024000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (1436137/262144) (1438487/262144) hx14r (by norm_num)
  have hd14 := dtrig _ (11229/2048) (1175/262144) (by norm_num) hx14
  have hc14r : (3466430313/5000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (3498627721/5000000000) := cos_encl2 _ (11229/2048) (isub (3466430313/5000000000) (3498627721/5000000000) (imul_nn (139300461/200000000) (3482546509/5000000000) pt116.1 hd14.1 (by norm_num)) (imul_nx (-4020303/1250000000) (4020303/1250000000) pt116.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-225209283/312500000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-446511633/625000000) := sin_encl2 _ (11229/2048) (iadd (-225209283/312500000) (-446511633/625000000) (imul_py (-7175477633/10000000000) (-7175405551/10000000000) pt116.2 hd14.1 (by norm_num)) (imul_px (-31219423/10000000000) (31219423/10000000000) pt116.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (3466430313/5000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (3498627721/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-225209283/312500000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-446511633/625000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (1523294789/10000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (310675393/2000000000) := imul_nn (1523294789/10000000000) (310675393/2000000000) hp14 hc14 (by norm_num)
  have hi14 : (-99992037/625000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-196215929/1250000000) := imul_px (-99992037/625000000) (-196215929/1250000000) hp14 hs14 (by norm_num)
  have hS14 : (-1255693/250000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (333220201/10000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-707135887/5000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (-32386011/312500000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (3543121/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (3580805/16777216) := rpow_mid 15 (by norm_num) rp120 rp121 h1 h2
  have hx15r : (155071078665662081273/4096000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (1211778416745952627/32000000000000000) := imul_nn (155071078665662081273/4096000000000000000) (1211778416745952627/32000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 6 (167807/1048576) (177281/1048576) hx15r (by norm_num)
  have hd15 := dtrig _ (337/2048) (4737/1048576) (by norm_num) hx15
  have hc15r : (394296783/400000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (4936160291/5000000000) := cos_encl2 _ (337/2048) (isub (394296783/400000000) (4936160291/5000000000) (imul_nn (4932409873/5000000000) (9864920411/10000000000) pt119.1 hd15.1 (by norm_num)) (imul_px (-7400171/10000000000) (7400171/10000000000) pt119.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (1593509929/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (420664323/2500000000) := sin_encl2 _ (337/2048) (iadd (1593509929/10000000000) (420664323/2500000000) (imul_nn (409518813/2500000000) (1638091969/10000000000) pt119.2 hd15.1 (by norm_num)) (imul_px (-44565323/10000000000) (44565323/10000000000) pt119.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (394296783/400000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (4936160291/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (1593509929/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (420664323/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (2081753629/10000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (2107075149/10000000000) := imul_nn (2081753629/10000000000) (2107075149/10000000000) hp15 hc15 (by norm_num)
  have hi15 : (168263867/5000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (179566969/5000000000) := imul_nn (168263867/5000000000) (179566969/5000000000) hp15 hs15 (by norm_num)
  have hS15 : (2031525909/10000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (48805907/200000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-26943601/250000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-338609207/5000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (1707109/8388608) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (1725701/8388608) := rpow_mid 16 (by norm_num) rp123 rp124 h1 h2
  have hx16r : (79383374000781404723/2048000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (79402088974709039457/2048000000000000000) := imul_nn (79383374000781404723/2048000000000000000) (79402088974709039457/2048000000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (1113899/1048576) (1123541/1048576) hx16r (by norm_num)
  have hd16 := dtrig _ (2185/2048) (4821/1048576) (by norm_num) hx16
  have hc16r : (4788147263/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1217180567/2500000000) := cos_encl2 _ (2185/2048) (isub (4788147263/10000000000) (1217180567/2500000000) (imul_nn (150887789/312500000) (4828460283/10000000000) pt122.1 hd16.1 (by norm_num)) (imul_px (-8052397/2000000000) (8052397/2000000000) pt122.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (4367380233/5000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (8779252299/10000000000) := sin_encl2 _ (2185/2048) (iadd (4367380233/5000000000) (8779252299/10000000000) (imul_nn (1094620013/1250000000) (8757052661/10000000000) pt122.2 hd16.1 (by norm_num)) (imul_px (-11099819/5000000000) (11099819/5000000000) pt122.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (4788147263/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (1217180567/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (4367380233/5000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (8779252299/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (487201767/5000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (20031831/200000000) := imul_nn (487201767/5000000000) (20031831/200000000) hp16 hc16 (by norm_num)
  have hi16 : (222194019/1250000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (903032093/5000000000) := imul_nn (222194019/1250000000) (903032093/5000000000) hp16 hs16 (by norm_num)
  have hS16 : (3005929443/10000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (34418869/100000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (43738007/625000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (282211443/2500000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (25761/131072) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (3334109/16777216) := rpow_mid 17 (by norm_num) rp126 rp127 h1 h2
  have hx17r : (40559573930159317397/1024000000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (324553088201774236383/8192000000000000000) := imul_nn (40559573930159317397/1024000000000000000) (324553088201774236383/8192000000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (2002615/1048576) (2012489/1048576) hx17r (by norm_num)
  have hd17 := dtrig _ (3921/2048) (4937/1048576) (by norm_num) hx17
  have hc17r : (-3414570991/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-332587691/1000000000) := cos_encl2 _ (3921/2048) (isub (-3414570991/10000000000) (-332587691/1000000000) (imul_py (-3370242629/10000000000) (-421275659/1250000000) pt125.1 hd17.1 (by norm_num)) (imul_px (-22164181/5000000000) (22164181/5000000000) pt125.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (9398987181/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (94308277/100000000) := sin_encl2 _ (3921/2048) (iadd (9398987181/10000000000) (94308277/100000000) (imul_nn (4707427631/5000000000) (9414959619/10000000000) pt125.2 hd17.1 (by norm_num)) (imul_nx (-15868081/10000000000) (15868081/10000000000) pt125.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (-3414570991/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-332587691/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (9398987181/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (94308277/100000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (-678572171/10000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-81708827/1250000000) := imul_px (-678572171/10000000000) (-81708827/1250000000) hp17 hc17 (by norm_num)
  have hi17 : (369456953/2000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (117135821/625000000) := imul_nn (369456953/2000000000) (117135821/625000000) hp17 hs17 (by norm_num)
  have hS17 : (290919659/1250000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (697054071/2500000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (2547092877/10000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (750754727/2500000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (3190939/16777216) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (403397/2097152) := rpow_mid 18 (by norm_num) rp129 rp130 h1 h2
  have hx18r : (20688919746544276489/512000000000000000) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (16555037799119095709/409600000000000000) := imul_nn (20688919746544276489/512000000000000000) (16555037799119095709/409600000000000000) hT hL18 (by norm_num)
  have hx18 := ared 6 (2840519/1048576) (2850873/1048576) hx18r (by norm_num)
  have hd18 := dtrig _ (2779/1024) (5177/1048576) (by norm_num) hx18
  have hc18r : (-1823919069/2000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9078525443/10000000000) := cos_encl2 _ (2779/1024) (isub (-1823919069/2000000000) (-9078525443/10000000000) (imul_py (-2274778961/2500000000) (-568687809/625000000) pt128.1 hd18.1 (by norm_num)) (imul_px (-20479501/10000000000) (20479501/10000000000) pt128.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18r : (1025762017/2500000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (167717857/400000000) := sin_encl2 _ (2779/1024) (iadd (1025762017/2500000000) (167717857/400000000) (imul_nn (32406031/78125000) (165920901/400000000) pt128.2 hd18.1 (by norm_num)) (imul_nx (-449239/100000000) (449239/100000000) pt128.1 hd18.2 (by norm_num)) (by norm_num))
  have hc18 : (-1823919069/2000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-9078525443/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc18r; exact hc18r
  have hs18 : (1025762017/2500000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (167717857/400000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs18r; exact hs18r
  have hr18 : (-1754196837/10000000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-8633441/50000000) := imul_px (-1754196837/10000000000) (-8633441/50000000) hp18 hc18 (by norm_num)
  have hi18 : (780378347/10000000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (161306573/2000000000) := imul_nn (780378347/10000000000) (161306573/2000000000) hp18 hs18 (by norm_num)
  have hS18 : (114632087/2000000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (265382021/2500000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (415933903/1250000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (3809551773/10000000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (1546697/8388608) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (97787/524288) := rpow_mid 19 (by norm_num) rp132 rp133 h1 h2
  have hx19r : (168607409263953969237/4096000000000000000) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (42161789797569480101/1024000000000000000) := imul_nn (168607409263953969237/4096000000000000000) (42161789797569480101/1024000000000000000) hT hL19 (by norm_num)
  have hx19 := ared 6 (908277/262144) (910859/262144) hx19r (by norm_num)
  have hd19 := dtrig _ (3553/1024) (1291/262144) (by norm_num) hx19
  have hc19r : (-2370581329/2500000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4725233841/5000000000) := cos_encl2 _ (3553/1024) (isub (-2370581329/2500000000) (-4725233841/5000000000) (imul_py (-4733226949/5000000000) (-94663391/100000000) pt131.1 hd19.1 (by norm_num)) (imul_nx (-7935709/5000000000) (7935709/5000000000) pt131.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19r : (-3269390789/10000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-317611141/1000000000) := sin_encl2 _ (3553/1024) (iadd (-3269390789/10000000000) (-317611141/1000000000) (imul_py (-3222770641/10000000000) (-1611365779/5000000000) pt131.2 hd19.1 (by norm_num)) (imul_nx (-11655037/2500000000) (11655037/2500000000) pt131.1 hd19.2 (by norm_num)) (by norm_num))
  have hc19 : (-2370581329/2500000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-4725233841/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc19r; exact hc19r
  have hs19 : (-3269390789/10000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-317611141/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs19r; exact hs19r
  have hr19 : (-1768585483/10000000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-871241689/5000000000) := imul_px (-1768585483/10000000000) (-871241689/5000000000) hp19 hc19 (by norm_num)
  have hi19 : (-60978683/1000000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-585613487/10000000000) := imul_px (-60978683/1000000000) (-585613487/10000000000) hp19 hs19 (by norm_num)
  have hS19 : (-149428131/1250000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (-340477647/5000000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (1358842197/5000000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (1611969143/5000000000) := SI_step 18 hI18 hi19 (by norm_num)
  have hL20 := logb20
  have hp20 : (3003611/16777216) ≤ (((20:ℕ)):ℝ)^(-σ) ∧ (((20:ℕ)):ℝ)^(-σ) ≤ (3038971/16777216) := rpow_mid 20 (by norm_num) rp135 rp136 h1 h2
  have hx20r : (171544617180468244887/4096000000000000000) ≤ t * Real.log (((20:ℕ)):ℝ) ∧ t * Real.log (((20:ℕ)):ℝ) ≤ (343170119132532970511/8192000000000000000) := imul_nn (171544617180468244887/4096000000000000000) (343170119132532970511/8192000000000000000) hT hL20 (by norm_num)
  have hx20 := ared 6 (4385033/1048576) (4395767/1048576) hx20r (by norm_num)
  have hd20 := dtrig _ (8575/2048) (5367/1048576) (by norm_num) hx20
  have hc20r : (-5059675027/10000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-310690483/625000000) := cos_encl2 _ (8575/2048) (isub (-5059675027/10000000000) (-310690483/625000000) (imul_py (-2507697113/5000000000) (-5015328529/10000000000) pt134.1 hd20.1 (by norm_num)) (imul_nx (-44280801/10000000000) (44280801/10000000000) pt134.2 hd20.2 (by norm_num)) (by norm_num))
  have hs20r : (-8677018561/10000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8625563949/10000000000) := sin_encl2 _ (8575/2048) (iadd (-8677018561/10000000000) (-8625563949/10000000000) (imul_py (-8651347917/10000000000) (-8651234593/10000000000) pt134.2 hd20.1 (by norm_num)) (imul_nx (-6417661/2500000000) (6417661/2500000000) pt134.1 hd20.2 (by norm_num)) (by norm_num))
  have hc20 : (-5059675027/10000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ≤ (-310690483/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc20r; exact hc20r
  have hs20 : (-8677018561/10000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ≤ (-8625563949/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs20r; exact hs20r
  have hr20 : (-458246639/5000000000) ≤ rr 20 σ t ∧ rr 20 σ t ≤ (-222490633/2500000000) := imul_px (-458246639/5000000000) (-222490633/2500000000) hp20 hc20 (by norm_num)
  have hi20 : (-1571727263/10000000000) ≤ ii 20 σ t ∧ ii 20 σ t ≤ (-772113763/5000000000) := imul_px (-1571727263/10000000000) (-772113763/5000000000) hp20 hs20 (by norm_num)
  have hS20 : (-1055959163/5000000000) ≤ SR 20 σ t ∧ SR 20 σ t ≤ (-785458913/5000000000) := SR_step 19 hS19 hr20 (by norm_num)
  have hI20 : (1145957131/10000000000) ≤ SI 20 σ t ∧ SI 20 σ t ≤ (41992769/250000000) := SI_step 19 hI19 hi20 (by norm_num)
  have hL21 := logb21
  have hp21 : (2920629/16777216) ≤ (((21:ℕ)):ℝ)^(-σ) ∧ (((21:ℕ)):ℝ)^(-σ) ≤ (369447/2097152) := rpow_mid 21 (by norm_num) rp138 rp139 h1 h2
  have hx21r : (174338488351302429503/4096000000000000000) ≤ t * Real.log (((21:ℕ)):ℝ) ∧ t * Real.log (((21:ℕ)):ℝ) ≤ (2179744867553962681/51200000000000000) := imul_nn (174338488351302429503/4096000000000000000) (2179744867553962681/51200000000000000) hT hL21 (by norm_num)
  have hx21 := ared 6 (637533/131072) (638883/131072) hx21r (by norm_num)
  have hd21 := dtrig _ (2493/512) (675/131072) (by norm_num) hx21
  have hc21r : (1510217343/10000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1611972089/10000000000) := cos_encl2 _ (2493/512) (isub (1510217343/10000000000) (1611972089/10000000000) (imul_nn (312216873/2000000000) (1561105067/10000000000) pt137.1 hd21.1 (by norm_num)) (imul_nx (-25433511/5000000000) (25433511/5000000000) pt137.2 hd21.2 (by norm_num)) (by norm_num))
  have hs21r : (-4942717703/5000000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4934612769/5000000000) := sin_encl2 _ (2493/512) (iadd (-4942717703/5000000000) (-4934612769/5000000000) (imul_py (-4938697981/5000000000) (-4938632491/5000000000) pt137.2 hd21.1 (by norm_num)) (imul_px (-2009861/2500000000) (2009861/2500000000) pt137.1 hd21.2 (by norm_num)) (by norm_num))
  have hc21 : (1510217343/10000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ≤ (1611972089/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc21r; exact hc21r
  have hs21 : (-4942717703/5000000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ≤ (-4934612769/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs21r; exact hs21r
  have hr21 : (262903247/10000000000) ≤ rr 21 σ t ∧ rr 21 σ t ≤ (17748423/625000000) := imul_nn (262903247/10000000000) (17748423/625000000) hp21 hc21 (by norm_num)
  have hi21 : (-217684773/1250000000) ≤ ii 21 σ t ∧ ii 21 σ t ≤ (-859032461/5000000000) := imul_px (-217684773/1250000000) (-859032461/5000000000) hp21 hs21 (by norm_num)
  have hS21 : (-1849015079/10000000000) ≤ SR 21 σ t ∧ SR 21 σ t ≤ (-643471529/5000000000) := SR_step 20 hS20 hr21 (by norm_num)
  have hI21 : (-595521053/10000000000) ≤ SI 21 σ t ∧ SI 21 σ t ≤ (-19177081/5000000000) := SI_step 20 hI20 hi21 (by norm_num)
  have hL22 := logb22
  have hp22 : (710911/4194304) ≤ (((22:ℕ)):ℝ)^(-σ) ∧ (((22:ℕ)):ℝ)^(-σ) ≤ (2878193/16777216) := rpow_mid 22 (by norm_num) rp141 rp142 h1 h2
  have hx22r : (177002364006603250099/4096000000000000000) ≤ t * Real.log (((22:ℕ)):ℝ) ∧ t * Real.log (((22:ℕ)):ℝ) ≤ (354088186159657926789/8192000000000000000) := imul_nn (177002364006603250099/4096000000000000000) (354088186159657926789/8192000000000000000) hT hL22 (by norm_num)
  have hx22 := ared 6 (722777/131072) (724135/131072) hx22r (by norm_num)
  have hd22 := dtrig _ (1413/256) (679/131072) (by norm_num) hx22
  have hc22r : (449200981/625000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (3629481881/5000000000) := cos_encl2 _ (1413/256) (isub (449200981/625000000) (3629481881/5000000000) (imul_nn (1805760317/2500000000) (722313819/1000000000) pt140.1 hd22.1 (by norm_num)) (imul_nx (-8956393/2500000000) (8956393/2500000000) pt140.2 hd22.2 (by norm_num)) (by norm_num))
  have hs22r : (-6953072771/10000000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6878143077/10000000000) := sin_encl2 _ (1413/256) (iadd (-6953072771/10000000000) (-6878143077/10000000000) (imul_py (-3457827161/5000000000) (-3457780763/5000000000) pt140.2 hd22.1 (by norm_num)) (imul_px (-37418449/10000000000) (37418449/10000000000) pt140.1 hd22.2 (by norm_num)) (by norm_num))
  have hc22 : (449200981/625000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ≤ (3629481881/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc22r; exact hc22r
  have hs22 : (-6953072771/10000000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ≤ (-6878143077/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs22r; exact hs22r
  have hr22 : (1218192743/10000000000) ≤ rr 22 σ t ∧ rr 22 σ t ≤ (311325471/2500000000) := imul_nn (1218192743/10000000000) (311325471/2500000000) hp22 hc22 (by norm_num)
  have hi22 : (-596412581/5000000000) ≤ ii 22 σ t ∧ ii 22 σ t ≤ (-291451667/2500000000) := imul_px (-596412581/5000000000) (-291451667/2500000000) hp22 hs22 (by norm_num)
  have hS22 : (-9856599/156250000) ≤ SR 22 σ t ∧ SR 22 σ t ≤ (-20820587/5000000000) := SR_step 21 hS21 hr22 (by norm_num)
  have hI22 : (-357669243/2000000000) ≤ SI 22 σ t ∧ SI 22 σ t ≤ (-120416083/1000000000) := SI_step 21 hI21 hi22 (by norm_num)
  have e1 := imul_nx (17730031/10000000000) (271056473/10000000000) hM hS22 (by norm_num)
  have e2 := imul_px (-25007375973/10000000000) (-16834438869/10000000000) hT hI22 (by norm_num)
  have e3 := icmul (13400120173/5000000000) (3424580181/1250000000) (((22:ℕ)):ℝ) (by positivity) hr22 (by norm_num)
  have hPR : (452648601/2500000000) ≤ PRe 22 σ t ∧ PRe 22 σ t ≤ (2708314763/2500000000) := iadd (452648601/2500000000) (2708314763/2500000000) (iadd (-12494822971/5000000000) (-4140845599/2500000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-8821117073/10000000000) (-116430593/2000000000) hT hS22 (by norm_num)
  have f2 := imul_nx (512709103/10000000000) (153686003/2000000000) hM hI22 (by norm_num)
  have f3 := icmul (-6560538391/2500000000) (-3205968337/1250000000) (((22:ℕ)):ℝ) (by positivity) hi22 (by norm_num)
  have hPI : (2007274951/1250000000) ≤ PIm 22 σ t ∧ PIm 22 σ t ≤ (3143411437/1250000000) := isub (2007274951/1250000000) (3143411437/1250000000) (isub (-599346693/625000000) (-273715517/2500000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (73/128) ≤ σ ∧ σ ≤ (147/256) := ⟨h1, h2⟩
  have h2s : (9/64) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (19/128) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-267545327/5000000000) (-129670907/2500000000) hM hr22 (by norm_num)
  have u2 := imul_px (-4169973779/2500000000) (-16298239069/10000000000) hT hi22 (by norm_num)
  have hY := iadd (-1721498577/1000000000) (-16816922697/10000000000) u1 u2 (by norm_num)
  have v1 := imul_nn (4257652041/2500000000) (8706852217/5000000000) hT hr22 (by norm_num)
  have v2 := imul_nx (24818931/500000000) (256271031/5000000000) hM hi22 (by norm_num)
  have hYI := isub (8259033051/5000000000) (8458662907/5000000000) v1 v2 (by norm_num)
  have hm := imul_py (-154209137/625000000) (-2428283691/10000000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-1957855804117/10000000000) (-122305942811/625000000) hm hsq (by norm_num)
  have hwi := imul_nn (2457461357/1250000000) (10378394127/5000000000) hT h2s (by norm_num)
  have g1 := imul_py (-243812152147/10000000000) (-238387539133/10000000000) hw hr22 (by norm_num)
  have g2 := imul_px (-618980483/2500000000) (-2291939869/10000000000) hwi hi22 (by norm_num)
  have hZ := iadd (-246288074079/10000000000) (-120339739501/5000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (2394929273/10000000000) (80776461/312500000) hwi hr22 (by norm_num)
  have g4 := imul_nx (28517016733/1250000000) (14596122917/625000000) hw hi22 (by norm_num)
  have hZI := isub (-231143037399/10000000000) (-28193910889/1250000000) g3 g4 (by norm_num)
  have hPR2 : (464307319/500000000) ≤ PRe2 22 σ t ∧ PRe2 22 σ t ≤ (4632271811/2500000000) := PRe2_encl 22 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (1680998723/2500000000) ≤ PIm2 22 σ t ∧ PIm2 22 σ t ≤ (16033897509/10000000000) := PIm2_encl 22 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (464307319/500000000)^2 ≤ PRe2 22 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (1680998723/2500000000)^2 ≤ PIm2 22 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 22 σ t (73/128) (147/256) (114553/8192) (2878193/16777216) (464307319/500000000) (1680998723/2500000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp22.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile3 (σ t : ℝ) (h1 : (73/128) ≤ σ) (h2 : σ ≤ (147/256)) (h3 : (114553/8192) ≤ t) (h4 : t ≤ (28645/2048)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (114553/8192) ≤ t ∧ t ≤ (28645/2048) := ⟨h3, h4⟩
  have hM : (-55/128) ≤ σ - 1 ∧ σ - 1 ≤ (-109/256) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2817103/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11298969/16777216) := rpow_mid 2 (by norm_num) rp81 rp82 h1 h2
  have hx2r : (39701044487288365371/4096000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (1985520098716508993/204800000000000000) := imul_nn (39701044487288365371/4096000000000000000) (1985520098716508993/204800000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (3575069/1048576) (3577571/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (6985/2048) (1251/1048576) (by norm_num) hx2
  have hc2r : (-96434049/100000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4818527691/5000000000) := cos_encl2 _ (6985/2048) (isub (-96434049/100000000) (-4818527691/5000000000) (imul_py (-2410058393/2500000000) (-964022671/1000000000) pt143.1 hd2.1 (by norm_num)) (imul_nx (-3097/9765625) (3097/9765625) pt143.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-2669676691/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1323336151/5000000000) := sin_encl2 _ (6985/2048) (iadd (-2669676691/10000000000) (-1323336151/5000000000) (imul_py (-2658175443/10000000000) (-53163471/200000000) pt143.2 hd2.1 (by norm_num)) (imul_nx (-179707/156250000) (179707/156250000) pt143.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-96434049/100000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-4818527691/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-2669676691/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-1323336151/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-3247276933/5000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-3236362651/5000000000) := imul_px (-3247276933/5000000000) (-3236362651/5000000000) hp2 hc2 (by norm_num)
  have hi2 : (-1797949921/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-888818321/5000000000) := imul_px (-1797949921/10000000000) (-888818321/5000000000) hp2 hs2 (by norm_num)
  have hS2 : (1752723067/5000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (1763637349/5000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-1797949921/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-888818321/5000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (8927869/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4483135/8388608) := rpow_mid 3 (by norm_num) rp84 rp85 h1 h2
  have hx3r : (62924666751845620717/4096000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (6293949801784695271/409600000000000000) := imul_nn (62924666751845620717/4096000000000000000) (6293949801784695271/409600000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (366475/131072) (366965/131072) hx3r (by norm_num)
  have hd3 := dtrig _ (2865/1024) (245/131072) (by norm_num) hx3
  have hc3r : (-2355326021/2500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9408688779/10000000000) := cos_encl2 _ (2865/1024) (isub (-2355326021/2500000000) (-9408688779/10000000000) (imul_py (-588437791/625000000) (-9414988207/10000000000) pt144.1 hd3.1 (by norm_num)) (imul_px (-1574857/2500000000) (1574857/2500000000) pt144.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (3352512381/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (846928839/2500000000) := sin_encl2 _ (2865/1024) (iadd (3352512381/10000000000) (846928839/2500000000) (imul_nn (842527731/2500000000) (3370116813/10000000000) pt144.2 hd3.1 (by norm_num)) (imul_nx (-17598543/10000000000) (17598543/10000000000) pt144.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-2355326021/2500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-9408688779/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (3352512381/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (846928839/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-5035040151/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-1001352559/2000000000) := imul_px (-5035040151/10000000000) (-1001352559/2000000000) hp3 hc3 (by norm_num)
  have hi3 : (892007093/5000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (452625313/2500000000) := imul_nn (892007093/5000000000) (452625313/2500000000) hp3 hs3 (by norm_num)
  have hS3 : (-1529594017/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-1479488097/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (-2787147/2000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (3286461/1000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (7568427/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (951191/2097152) := rpow_mid 4 (by norm_num) rp87 rp88 h1 h2
  have hx4r : (79402088974629997887/4096000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (397104019743047431/20480000000000000) := imul_nn (79402088974629997887/4096000000000000000) (397104019743047431/20480000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (140435/262144) (141677/262144) hx4r (by norm_num)
  have hd4 := dtrig _ (551/1024) (621/262144) (by norm_num) hx4
  have hc4r : (8574747291/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (343962103/400000000) := cos_encl2 _ (551/1024) (isub (8574747291/10000000000) (343962103/400000000) (imul_nn (1717377577/2000000000) (8586911981/10000000000) pt145.1 hd4.1 (by norm_num)) (imul_px (-6070297/5000000000) (6070297/5000000000) pt145.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (5104577279/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (5145275197/10000000000) := sin_encl2 _ (551/1024) (iadd (5104577279/10000000000) (5145275197/10000000000) (imul_nn (5124919047/10000000000) (5124933429/10000000000) pt145.2 hd4.1 (by norm_num)) (imul_px (-2542721/1250000000) (2542721/1250000000) pt145.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (8574747291/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (343962103/400000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (5104577279/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (5145275197/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (967045857/2500000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (1950106959/5000000000) := imul_nn (967045857/2500000000) (1950106959/5000000000) hp4 hc4 (by norm_num)
  have hi4 : (1151371613/5000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (72928361/312500000) := imul_nn (1151371613/5000000000) (72928361/312500000) hp4 hs4 (by norm_num)
  have hS4 : (2338589411/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (2420725821/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (2288807491/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (1183286081/5000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (6658219/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (6700215/16777216) := rpow_mid 5 (by norm_num) rp90 rp91 h1 h2
  have hx5r : (184365941182956579351/8192000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (922046980034005771/40960000000000000) := imul_nn (184365941182956579351/8192000000000000000) (922046980034005771/40960000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3833617/1048576) (3839215/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (7493/2048) (2799/1048576) (by norm_num) hx5
  have hc5r : (-4352883553/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2169835969/2500000000) := cos_encl2 _ (7493/2048) (isub (-4352883553/5000000000) (-2169835969/2500000000) (imul_py (-271642843/312500000) (-4346270003/5000000000) pt146.1 hd5.1 (by norm_num)) (imul_nx (-1319613/1000000000) (1319613/1000000000) pt146.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-4966806301/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4920381929/10000000000) := sin_encl2 _ (7493/2048) (iadd (-4966806301/10000000000) (-4920381929/10000000000) (imul_py (-2471801461/5000000000) (-1235896327/2500000000) pt146.2 hd5.1 (by norm_num)) (imul_nx (-23203379/10000000000) (23203379/10000000000) pt146.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-4352883553/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-2169835969/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-4966806301/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-4920381929/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-3476769409/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-1722245583/5000000000) := imul_px (-3476769409/10000000000) (-1722245583/5000000000) hp5 hc5 (by norm_num)
  have hi5 : (-1983563309/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-976353301/5000000000) := imul_px (-1983563309/10000000000) (-976353301/5000000000) hp5 hs5 (by norm_num)
  have hS5 : (-569089999/5000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-204753069/2000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (152622091/5000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (10346639/250000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (5996401/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6038523/16777216) := rpow_mid 6 (by norm_num) rp93 rp94 h1 h2
  have hx6r : (205251422478374391913/8192000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (2052997999842525181/81920000000000000) := imul_nn (205251422478374391913/8192000000000000000) (2052997999842525181/81920000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (6506973/1048576) (6513187/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (12715/2048) (3107/1048576) (by norm_num) hx6
  have hc6r : (62311661/62500000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4987165803/5000000000) := cos_encl2 _ (12715/2048) (isub (62311661/62500000) (4987165803/5000000000) (imul_nn (4986038397/5000000000) (2493030143/2500000000) pt147.1 hd6.1 (by norm_num)) (imul_nx (-1105517/5000000000) (1105517/5000000000) pt147.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-775745961/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-358323289/5000000000) := sin_encl2 _ (12715/2048) (iadd (-775745961/10000000000) (-358323289/5000000000) (imul_py (-186549477/2500000000) (-746194631/10000000000) pt147.2 hd6.1 (by norm_num)) (imul_px (-29548053/10000000000) (29548053/10000000000) pt147.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (62311661/62500000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (4987165803/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-775745961/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-358323289/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (712672627/2000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (3590001513/10000000000) := imul_nn (712672627/2000000000) (3590001513/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (-69802401/2500000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-51227811/2000000000) := imul_px (-69802401/2500000000) (-51227811/2000000000) hp6 hs6 (by norm_num)
  have hS6 : (2425183137/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (320779521/1250000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (13017289/5000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (31545301/2000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (5488435/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (2765159/8388608) := rpow_mid 7 (by norm_num) rp96 rp97 h1 h2
  have hx7r : (222909845304626277587/8192000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (2787029810985748179/102400000000000000) := imul_nn (222909845304626277587/8192000000000000000) (2787029810985748179/102400000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (1089343/524288) (1092801/524288) hx7r (by norm_num)
  have hd7 := dtrig _ (2131/1024) (1729/524288) (by norm_num) hx7
  have hc7r : (-2456402197/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1213805829/2500000000) := cos_encl2 _ (2131/1024) (isub (-2456402197/5000000000) (-1213805829/2500000000) (imul_py (-976805427/2000000000) (-195360023/400000000) pt148.1 hd7.1 (by norm_num)) (imul_px (-28777259/10000000000) (28777259/10000000000) pt148.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (8710029503/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (8742290101/10000000000) := sin_encl2 _ (2131/1024) (iadd (8710029503/10000000000) (8742290101/10000000000) (imul_nn (2181534019/2500000000) (1090772941/1250000000) pt148.2 hd7.1 (by norm_num)) (imul_nx (-16106573/10000000000) (16106573/10000000000) pt148.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-2456402197/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-1213805829/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (8710029503/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (8742290101/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-809710341/5000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-317663879/2000000000) := imul_px (-809710341/5000000000) (-317663879/2000000000) hp7 hc7 (by norm_num)
  have hi7 : (569873223/2000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (576348833/2000000000) := imul_nn (569873223/2000000000) (576348833/2000000000) hp7 hs7 (by norm_num)
  have hS7 : (161152491/2000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (977916773/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (2875400693/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (303947067/1000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (1270833/4194304) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (1281199/4194304) := rpow_mid 8 (by norm_num) rp99 rp100 h1 h2
  have hx8r : (238206266923943146253/8192000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (11913120592288884983/409600000000000000) := imul_nn (238206266923943146253/8192000000000000000) (11913120592288884983/409600000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (4136809/1048576) (4144279/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (8087/2048) (3735/1048576) (by norm_num) hx8
  have hc8r : (-1388283003/2000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3444957053/5000000000) := cos_encl2 _ (8087/2048) (isub (-1388283003/2000000000) (-3444957053/5000000000) (imul_py (-6915686497/10000000000) (-27014229/39062500) pt149.1 hd8.1 (by norm_num)) (imul_nx (-12864259/5000000000) (12864259/5000000000) pt149.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-7247740877/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7198428067/10000000000) := sin_encl2 _ (8087/2048) (iadd (-7247740877/10000000000) (-7198428067/10000000000) (imul_py (-902888423/1250000000) (-180576539/250000000) pt149.2 hd8.1 (by norm_num)) (imul_nx (-24633493/10000000000) (24633493/10000000000) pt149.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-1388283003/2000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-3444957053/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-7247740877/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-7198428067/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-42406721/200000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-52189411/250000000) := imul_px (-42406721/200000000) (-52189411/250000000) hp8 hc8 (by norm_num)
  have hi8 : (-553476713/2500000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-1090526573/5000000000) := imul_px (-553476713/2500000000) (-1090526573/5000000000) hp8 hs8 (by norm_num)
  have hS8 : (-262914719/2000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-1109659667/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (661493841/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (214604381/2500000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (2375449/8388608) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (4791855/16777216) := rpow_mid 9 (by norm_num) rp102 rp103 h1 h2
  have hx9r : (62924666751872197013/2048000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (12587899603564308919/409600000000000000) := imul_nn (62924666751872197013/2048000000000000000) (12587899603564308919/409600000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (366475/65536) (366965/65536) hx9r (by norm_num)
  have hd9 := dtrig _ (2865/512) (245/65536) (by norm_num) hx9
  have hc9r : (7704684869/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (484511637/625000000) := cos_encl2 _ (2865/512) (isub (7704684869/10000000000) (484511637/625000000) (imul_nn (7728408527/10000000000) (3864231267/5000000000) pt150.1 hd9.1 (by norm_num)) (imul_nx (-11861829/5000000000) (11861829/5000000000) pt150.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-6374825207/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6316996641/10000000000) := sin_encl2 _ (2865/512) (iadd (-6374825207/10000000000) (-6316996641/10000000000) (imul_py (-6345933097/10000000000) (-6345888751/10000000000) pt150.2 hd9.1 (by norm_num)) (imul_px (-2889211/1000000000) (2889211/1000000000) pt150.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (7704684869/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (484511637/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-6374825207/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-6316996641/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (436355733/2000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (2214154731/10000000000) := imul_nn (436355733/2000000000) (2214154731/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (-1820757273/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-447204809/2500000000) := imul_px (-1820757273/10000000000) (-447204809/2500000000) hp9 hs9 (by norm_num)
  have hS9 : (86720507/1000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (138061883/1250000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-144907929/1250000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-58150107/625000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (4471991/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (282025/1048576) := rpow_mid 10 (by norm_num) rp105 rp106 h1 h2
  have hx10r : (26376803015763972983/819200000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (6595754998883999901/204800000000000000) := imul_nn (26376803015763972983/819200000000000000) (6595754998883999901/204800000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (820317/1048576) (828323/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (805/1024) (4003/1048576) (by norm_num) hx10
  have hc10r : (7038805623/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (7092885189/10000000000) := cos_encl2 _ (805/1024) (isub (7038805623/10000000000) (7092885189/10000000000) (imul_nn (7065819661/10000000000) (7065871151/10000000000) pt151.1 hd10.1 (by norm_num)) (imul_px (-13507019/5000000000) (13507019/5000000000) pt151.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (7049234717/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (887904379/1250000000) := sin_encl2 _ (805/1024) (iadd (7049234717/10000000000) (887904379/1250000000) (imul_nn (1769052273/2500000000) (7076260657/10000000000) pt151.2 hd10.1 (by norm_num)) (imul_px (-43159/16000000) (43159/16000000) pt151.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (7038805623/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (7092885189/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (7049234717/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (887904379/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (1876203739/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (953851197/5000000000) := imul_nn (1876203739/10000000000) (953851197/5000000000) hp10 hc10 (by norm_num)
  have hi10 : (1878983629/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (238810761/1250000000) := imul_nn (1878983629/10000000000) (238810761/1250000000) hp10 hs10 (by norm_num)
  have hS10 : (2743408809/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (1506098729/5000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (719720197/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (122510547/1250000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1058455/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4273669/16777216) := rpow_mid 11 (by norm_num) rp108 rp109 h1 h2
  have hx11r : (137343048592382228501/4096000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (13737542017866977727/409600000000000000) := imul_nn (137343048592382228501/4096000000000000000) (13737542017866977727/409600000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (1108915/524288) (1113165/524288) hx11r (by norm_num)
  have hd11 := dtrig _ (1085/512) (2125/524288) (by norm_num) hx11
  have hc11r : (-327958669/625000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2589059107/5000000000) := cos_encl2 _ (1085/512) (isub (-327958669/625000000) (-2589059107/5000000000) (imul_py (-1303187467/2500000000) (-104254141/200000000) pt152.1 hd11.1 (by norm_num)) (imul_px (-8647209/2500000000) (8647209/2500000000) pt152.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (266021553/312500000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (4277507777/5000000000) := sin_encl2 _ (1085/512) (iadd (266021553/312500000) (4277507777/5000000000) (imul_nn (1066727197/1250000000) (4266943837/5000000000) pt152.2 hd11.1 (by norm_num)) (imul_nx (-528197/250000000) (528197/250000000) pt152.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-327958669/625000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-2589059107/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (266021553/312500000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (4277507777/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-1336657331/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-1306725767/10000000000) := imul_px (-1336657331/10000000000) (-1306725767/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (1074111339/5000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (68100737/312500000) := imul_nn (1074111339/5000000000) (68100737/312500000) hp11 hs11 (by norm_num)
  have hS11 : (703375739/5000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (1705471691/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (22943543/80000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (78982699/250000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (4027481/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (2033385/8388608) := rpow_mid 12 (by norm_num) rp111 rp112 h1 h2
  have hx12r : (284653511453057427839/8192000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (14236030196640567997/409600000000000000) := imul_nn (284653511453057427839/8192000000000000000) (14236030196640567997/409600000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (3493659/1048576) (3502309/1048576) hx12r (by norm_num)
  have hd12 := dtrig _ (427/128) (4325/1048576) (by norm_num) hx12
  have hc12r : (-4909854861/5000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9803694933/10000000000) := cos_encl2 _ (427/128) (isub (-4909854861/5000000000) (-9803694933/10000000000) (imul_py (-9811744059/10000000000) (-2452915149/2500000000) pt153.1 hd12.1 (by norm_num)) (imul_nx (-7965663/10000000000) (7965663/10000000000) pt153.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-492926873/2500000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1890751211/10000000000) := sin_encl2 _ (427/128) (iadd (-492926873/2500000000) (-1890751211/10000000000) (imul_py (-965618783/5000000000) (-1931221137/10000000000) pt153.2 hd12.1 (by norm_num)) (imul_nx (-20234963/5000000000) (20234963/5000000000) pt153.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-4909854861/5000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-9803694933/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-492926873/2500000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-1890751211/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-2380281741/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-2353441421/10000000000) := imul_px (-2380281741/10000000000) (-2353441421/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (-95587741/2000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-226943629/5000000000) := imul_px (-95587741/2000000000) (-226943629/5000000000) hp12 hs12 (by norm_num)
  have hS12 : (-973530263/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-64796973/1000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (239000417/1000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (1352710351/5000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (3846559/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (1942649/8388608) := rpow_mid 13 (by norm_num) rp114 rp115 h1 h2
  have hx13r : (293822643745183997247/8192000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (1469459486890226147/40960000000000000) := imul_nn (293822643745183997247/8192000000000000000) (1469459486890226147/40960000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (1166827/262144) (1169173/262144) hx13r (by norm_num)
  have hd13 := dtrig _ (9125/2048) (1173/262144) (by norm_num) hx13
  have hc13r : (-1291682537/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2496782033/10000000000) := cos_encl2 _ (9125/2048) (isub (-1291682537/5000000000) (-2496782033/10000000000) (imul_py (-2540086269/10000000000) (-1270030419/5000000000) pt154.1 hd13.1 (by norm_num)) (imul_nx (-8655761/2000000000) (8655761/2000000000) pt154.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-9683385501/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9660556727/10000000000) := sin_encl2 _ (9125/2048) (iadd (-9683385501/10000000000) (-9660556727/10000000000) (imul_py (-9672019529/10000000000) (-9671922699/10000000000) pt154.2 hd13.1 (by norm_num)) (imul_nx (-2841493/2500000000) (2841493/2500000000) pt154.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-1291682537/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-2496782033/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-9683385501/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-9660556727/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-598260353/10000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-143111041/2500000000) := imul_px (-598260353/10000000000) (-143111041/2500000000) hp13 hc13 (by norm_num)
  have hi13 : (-1121247957/5000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-553725681/2500000000) := imul_px (-1121247957/5000000000) (-553725681/2500000000) hp13 hs13 (by norm_num)
  have hS13 : (-196473827/1250000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-610206947/5000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (4609633/312500000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (245258989/5000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (1843153/8388608) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (3724509/16777216) := rpow_mid 14 (by norm_num) rp117 rp118 h1 h2
  have hx14r : (3778899178491364987/102400000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (1889894930171366851/51200000000000000) := imul_nn (3778899178491364987/102400000000000000) (1889894930171366851/51200000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (5753859/1048576) (5763069/1048576) hx14r (by norm_num)
  have hd14 := dtrig _ (11247/2048) (4605/1048576) (by norm_num) hx14
  have hc14r : (3498289431/5000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (3529565593/5000000000) := cos_encl2 _ (11247/2048) (isub (3498289431/5000000000) (3529565593/5000000000) (imul_nn (7027821137/10000000000) (7027888911/10000000000) pt155.1 hd14.1 (by norm_num)) (imul_nx (-1249691/400000000) (1249691/400000000) pt155.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-1786212203/2500000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3541525933/5000000000) := sin_encl2 _ (11247/2048) (iadd (-1786212203/2500000000) (-3541525933/5000000000) (imul_py (-7113984641/10000000000) (-7113916037/10000000000) pt155.2 hd14.1 (by norm_num)) (imul_px (-30864171/10000000000) (30864171/10000000000) pt155.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (3498289431/5000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (3529565593/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-1786212203/2500000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-3541525933/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (1537295021/10000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (1567113259/10000000000) := imul_nn (1537295021/10000000000) (1567113259/10000000000) hp14 hc14 (by norm_num)
  have hi14 : (-396535601/2500000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-1556294953/10000000000) := imul_px (-396535601/2500000000) (-1556294953/10000000000) hp14 hs14 (by norm_num)
  have hS14 : (-6899119/2000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (69339873/2000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-359658537/2500000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (-42631079/400000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (3543121/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (3580805/16777216) := rpow_mid 15 (by norm_num) rp120 rp121 h1 h2
  have hx15r : (310215274686753896863/8192000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (60603201570780011/1600000000000000) := imul_nn (310215274686753896863/8192000000000000000) (60603201570780011/1600000000000000) hT hL15 (by norm_num)
  have hx15 := ared 6 (176981/1048576) (186539/1048576) hx15r (by norm_num)
  have hd15 := dtrig _ (355/2048) (4779/1048576) (by norm_num) hx15
  have hc15r : (984217933/1000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1232250367/1250000000) := cos_encl2 _ (355/2048) (isub (984217933/1000000000) (1232250367/1250000000) (imul_nn (9850039981/10000000000) (1970028457/2000000000) pt156.1 hd15.1 (by norm_num)) (imul_px (-7860651/10000000000) (7860651/10000000000) pt156.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (26247187/156250000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (221203011/1250000000) := sin_encl2 _ (355/2048) (iadd (26247187/156250000) (221203011/1250000000) (imul_nn (1724713071/10000000000) (344946197/2000000000) pt156.2 hd15.1 (by norm_num)) (imul_px (-44893103/10000000000) (44893103/10000000000) pt156.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (984217933/1000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (1232250367/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (26247187/156250000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (221203011/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (259816887/1250000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (2104019297/10000000000) := imul_nn (259816887/1250000000) (2104019297/10000000000) hp15 hc15 (by norm_num)
  have hi15 : (177377623/5000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (1475373/39062500) := imul_nn (177377623/5000000000) (1475373/39062500) hp15 hs15 (by norm_num)
  have hS15 : (2044039501/10000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (1225359331/5000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-541939451/5000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-688081487/10000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (1707109/8388608) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (1725701/8388608) := rpow_mid 16 (by norm_num) rp123 rp124 h1 h2
  have hx16r : (158804177949313033813/4096000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (3971040197429208201/102400000000000000) := imul_nn (158804177949313033813/4096000000000000000) (3971040197429208201/102400000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (1123481/1048576) (1133415/1048576) hx16r (by norm_num)
  have hd16 := dtrig _ (551/512) (4967/1048576) (by norm_num) hx16
  have hc16r : (1176316631/2500000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (4788703161/10000000000) := cos_encl2 _ (551/512) (isub (1176316631/2500000000) (4788703161/10000000000) (imul_nn (4746958213/10000000000) (296688217/625000000) pt157.1 hd16.1 (by norm_num)) (imul_px (-41691689/10000000000) (41691689/10000000000) pt157.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (548680349/625000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (2205989143/2500000000) := sin_encl2 _ (551/512) (iadd (548680349/625000000) (2205989143/2500000000) (imul_nn (1760274341/2000000000) (8801470451/10000000000) pt157.2 hd16.1 (by norm_num)) (imul_px (-22486121/10000000000) (22486121/10000000000) pt157.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (1176316631/2500000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (4788703161/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (548680349/625000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (2205989143/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (478768517/5000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (246282513/2500000000) := imul_nn (478768517/5000000000) (246282513/2500000000) hp16 hc16 (by norm_num)
  have hi16 : (1786531757/10000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (181526073/1000000000) := imul_nn (1786531757/10000000000) (181526073/1000000000) hp16 hs16 (by norm_num)
  have hS16 : (600315307/2000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (1717924357/5000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (140530571/2000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (1127179243/10000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (25761/131072) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (3334109/16777216) := rpow_mid 17 (by norm_num) rp126 rp127 h1 h2
  have hx17r : (81138272050391007907/2048000000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (16231479248103188919/409600000000000000) := imul_nn (81138272050391007907/2048000000000000000) (16231479248103188919/409600000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (503087/262144) (505553/262144) hx17r (by norm_num)
  have hd17 := dtrig _ (985/512) (1233/262144) (by norm_num) hx17
  have hc17r : (-3501576657/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3413269411/10000000000) := cos_encl2 _ (985/512) (isub (-3501576657/10000000000) (-3413269411/10000000000) (imul_py (-3457442157/10000000000) (-3457403911/10000000000) pt158.1 hd17.1 (by norm_num)) (imul_px (-88269/20000000) (88269/20000000) pt158.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (9366922053/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (4699775079/5000000000) := sin_encl2 _ (985/512) (iadd (9366922053/10000000000) (4699775079/5000000000) (imul_nn (586449013/625000000) (9383288003/10000000000) pt158.2 hd17.1 (by norm_num)) (imul_nx (-3252431/2000000000) (3252431/2000000000) pt158.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (-3501576657/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-3413269411/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (9366922053/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (4699775079/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (-347931333/5000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-670846811/10000000000) := imul_px (-347931333/5000000000) (-670846811/10000000000) hp17 hc17 (by norm_num)
  have hi17 : (920491329/5000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (9339787/50000000) := imul_nn (920491329/5000000000) (9339787/50000000) hp17 hs17 (by norm_num)
  have hS17 : (2305713869/10000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (2765001903/10000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (2543635513/10000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (2995136643/10000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (3190939/16777216) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (403397/2097152) := rpow_mid 18 (by norm_num) rp129 rp130 h1 h2
  have hx18r : (41387594497771449359/1024000000000000000) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (827946990049612837/20480000000000000) := imul_nn (41387594497771449359/1024000000000000000) (827946990049612837/20480000000000000) hT hL18 (by norm_num)
  have hx18 := ared 6 (2850337/1048576) (2860511/1048576) hx18r (by norm_num)
  have hd18 := dtrig _ (5577/2048) (5087/1048576) (by norm_num) hx18
  have hc18r : (-9156919433/10000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9117385739/10000000000) := cos_encl2 _ (5577/2048) (isub (-9156919433/10000000000) (-9117385739/10000000000) (imul_py (-9137206349/10000000000) (-9137098823/10000000000) pt159.1 hd18.1 (by norm_num)) (imul_px (-4928271/2500000000) (4928271/2500000000) pt159.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18r : (4019054077/10000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (410775731/1000000000) := sin_encl2 _ (5577/2048) (iadd (4019054077/10000000000) (410775731/1000000000) (imul_nn (507922723/1250000000) (4063429603/10000000000) pt159.2 hd18.1 (by norm_num)) (imul_nx (-44327707/10000000000) (44327707/10000000000) pt159.1 hd18.2 (by norm_num)) (by norm_num))
  have hc18 : (-9156919433/10000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-9117385739/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc18r; exact hc18r
  have hs18 : (4019054077/10000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (410775731/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs18r; exact hs18r
  have hr18 : (-17613763/100000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-69363169/400000000) := imul_px (-17613763/100000000) (-69363169/400000000) hp18 hc18 (by norm_num)
  have hi18 : (95550391/1250000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (39507317/500000000) := imul_nn (95550391/1250000000) (39507317/500000000) hp18 hs18 (by norm_num)
  have hS18 : (544337569/10000000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (515461339/5000000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (3308038641/10000000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (3785282983/10000000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (1546697/8388608) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (97787/524288) := rpow_mid 19 (by norm_num) rp132 rp133 h1 h2
  have hx19r : (337294318380345406947/8192000000000000000) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (2108586363956208493/51200000000000000) := imul_nn (337294318380345406947/8192000000000000000) (2108586363956208493/51200000000000000) hT hL19 (by norm_num)
  have hx19 := ared 6 (910821/262144) (913435/262144) hx19r (by norm_num)
  have hd19 := dtrig _ (3563/1024) (1307/262144) (by norm_num) hx19
  have hc19r : (-9451058901/10000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2354471277/2500000000) := cos_encl2 _ (3563/1024) (isub (-9451058901/10000000000) (-2354471277/2500000000) (imul_py (-9434530637/10000000000) (-2358603343/2500000000) pt160.1 hd19.1 (by norm_num)) (imul_nx (-2066033/1250000000) (2066033/1250000000) pt160.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19r : (-3362100109/10000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1633990681/5000000000) := sin_encl2 _ (3563/1024) (iadd (-3362100109/10000000000) (-1633990681/5000000000) (imul_py (-1657530669/5000000000) (-3315020133/10000000000) pt160.2 hd19.1 (by norm_num)) (imul_nx (-47038771/10000000000) (47038771/10000000000) pt160.1 hd19.2 (by norm_num)) (by norm_num))
  have hc19 : (-9451058901/10000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-2354471277/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc19r; exact hc19r
  have hs19 : (-3362100109/10000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-1633990681/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs19r; exact hs19r
  have hr19 : (-881376931/5000000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-868237891/5000000000) := imul_px (-881376931/5000000000) (-868237891/5000000000) hp19 hc19 (by norm_num)
  have hi19 : (-627078407/10000000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-602552529/10000000000) := imul_px (-627078407/10000000000) (-602552529/10000000000) hp19 hs19 (by norm_num)
  have hS19 : (-1218416293/10000000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (-44097069/625000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (1340480117/5000000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (1591365227/5000000000) := SI_step 18 hI18 hi19 (by norm_num)
  have hL20 := logb20
  have hp20 : (3003611/16777216) ≤ (((20:ℕ)):ℝ)^(-σ) ∧ (((20:ℕ)):ℝ)^(-σ) ≤ (3038971/16777216) := rpow_mid 20 (by norm_num) rp135 rp136 h1 h2
  have hx20r : (343170119132322422097/8192000000000000000) ≤ t * Real.log (((20:ℕ)):ℝ) ∧ t * Real.log (((20:ℕ)):ℝ) ≤ (17162550195195947623/409600000000000000) := imul_nn (343170119132322422097/8192000000000000000) (17162550195195947623/409600000000000000) hT hL20 (by norm_num)
  have hx20 := ared 6 (2197693/524288) (2202947/524288) hx20r (by norm_num)
  have hd20 := dtrig _ (8595/2048) (2627/524288) (by norm_num) hx20
  have hc20r : (-198970497/400000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2443508437/5000000000) := cos_encl2 _ (8595/2048) (isub (-198970497/400000000) (-2443508437/5000000000) (imul_py (-2465335299/5000000000) (-4930608701/10000000000) pt161.1 hd20.1 (by norm_num)) (imul_nx (-43591827/10000000000) (43591827/10000000000) pt161.2 hd20.2 (by norm_num)) (by norm_num))
  have hs20r : (-1744923743/2000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8675098217/10000000000) := sin_encl2 _ (8595/2048) (iadd (-1744923743/2000000000) (-8675098217/10000000000) (imul_py (-543744567/625000000) (-434990193/500000000) pt161.2 hd20.1 (by norm_num)) (imul_nx (-24705643/10000000000) (24705643/10000000000) pt161.1 hd20.2 (by norm_num)) (by norm_num))
  have hc20 : (-198970497/400000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ≤ (-2443508437/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc20r; exact hc20r
  have hs20 : (-1744923743/2000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ≤ (-8675098217/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs20r; exact hs20r
  have hr20 : (-450510957/5000000000) ≤ rr 20 σ t ∧ rr 20 σ t ≤ (-437459279/5000000000) := imul_px (-450510957/5000000000) (-437459279/5000000000) hp20 hc20 (by norm_num)
  have hi20 : (-790174701/5000000000) ≤ ii 20 σ t ∧ ii 20 σ t ≤ (-388273901/2500000000) := imul_px (-790174701/5000000000) (-388273901/2500000000) hp20 hs20 (by norm_num)
  have hS20 : (-2119438207/10000000000) ≤ SR 20 σ t ∧ SR 20 σ t ≤ (-790235831/5000000000) := SR_step 19 hS19 hr20 (by norm_num)
  have hI20 : (68788177/625000000) ≤ SI 20 σ t ∧ SI 20 σ t ≤ (32592697/200000000) := SI_step 19 hI19 hi20 (by norm_num)
  have hL21 := logb21
  have hp21 : (2920629/16777216) ≤ (((21:ℕ)):ℝ)^(-σ) ∧ (((21:ℕ)):ℝ)^(-σ) ≤ (369447/2097152) := rpow_mid 21 (by norm_num) rp138 rp139 h1 h2
  have hx21r : (348759178808423365993/8192000000000000000) ≤ t * Real.log (((21:ℕ)):ℝ) ∧ t * Real.log (((21:ℕ)):ℝ) ≤ (109012931535766433/2560000000000000) := imul_nn (348759178808423365993/8192000000000000000) (109012931535766433/2560000000000000) hT hL21 (by norm_num)
  have hx21 := ared 6 (2555243/524288) (2560661/524288) hx21r (by norm_num)
  have hd21 := dtrig _ (1249/256) (2709/524288) (by norm_num) hx21
  have hc21r : (803255269/5000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (341688683/2000000000) := cos_encl2 _ (1249/256) (isub (803255269/5000000000) (341688683/2000000000) (imul_nn (1657465913/10000000000) (41437201/250000000) pt162.1 hd21.1 (by norm_num)) (imul_nx (-407643/80000000) (407643/80000000) pt162.2 hd21.2 (by norm_num)) (by norm_num))
  have hs21r : (-616890269/625000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9852984151/10000000000) := sin_encl2 _ (1249/256) (iadd (-616890269/625000000) (-9852984151/10000000000) (imul_py (-197233601/200000000) (-1972309681/2000000000) pt162.2 hd21.1 (by norm_num)) (imul_px (-4282127/5000000000) (4282127/5000000000) pt162.1 hd21.2 (by norm_num)) (by norm_num))
  have hc21 : (803255269/5000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ≤ (341688683/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc21r; exact hc21r
  have hs21 : (-616890269/625000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ≤ (-9852984151/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs21r; exact hs21r
  have hr21 : (13983313/500000000) ≤ rr 21 σ t ∧ rr 21 σ t ≤ (150484871/5000000000) := imul_nn (13983313/500000000) (150484871/5000000000) hp21 hc21 (by norm_num)
  have hi21 : (-1738802027/10000000000) ≤ ii 21 σ t ∧ ii 21 σ t ≤ (-428809393/2500000000) := imul_px (-1738802027/10000000000) (-428809393/2500000000) hp21 hs21 (by norm_num)
  have hS21 : (-1839771947/10000000000) ≤ SR 21 σ t ∧ SR 21 σ t ≤ (-7996887/62500000) := SR_step 20 hS20 hr21 (by norm_num)
  have hI21 : (-127638239/2000000000) ≤ SI 21 σ t ∧ SI 21 σ t ≤ (-42801361/5000000000) := SI_step 20 hI20 hi21 (by norm_num)
  have hL22 := logb22
  have hp22 : (710911/4194304) ≤ (((22:ℕ)):ℝ)^(-σ) ∧ (((22:ℕ)):ℝ)^(-σ) ≤ (2878193/16777216) := rpow_mid 22 (by norm_num) rp141 rp142 h1 h2
  have hx22r : (354088186159447149269/8192000000000000000) ≤ t * Real.log (((22:ℕ)):ℝ) ∧ t * Real.log (((22:ℕ)):ℝ) ≤ (17708582215294931277/409600000000000000) := imul_nn (354088186159447149269/8192000000000000000) (17708582215294931277/409600000000000000) hT hL22 (by norm_num)
  have hx22 := ared 6 (5792899/1048576) (5803901/1048576) hx22r (by norm_num)
  have hd22 := dtrig _ (11325/2048) (5501/1048576) (by norm_num) hx22
  have hc22r : (1451535827/2000000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (7329559879/10000000000) := cos_encl2 _ (11325/2048) (isub (1451535827/2000000000) (7329559879/10000000000) (imul_nn (3646784661/5000000000) (1823417423/2500000000) pt163.1 hd22.1 (by norm_num)) (imul_nx (-35890187/10000000000) (35890187/10000000000) pt163.2 hd22.2 (by norm_num)) (by norm_num))
  have hs22r : (-1719872613/2500000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1700717189/2500000000) := sin_encl2 _ (11325/2048) (iadd (-1719872613/2500000000) (-1700717189/2500000000) (imul_py (-1710306669/2500000000) (-1710283133/2500000000) pt163.2 hd22.1 (by norm_num)) (imul_px (-1195743/312500000) (1195743/312500000) pt163.1 hd22.2 (by norm_num)) (by norm_num))
  have hc22 : (1451535827/2000000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ≤ (7329559879/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc22r; exact hc22r
  have hs22 : (-1719872613/2500000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ≤ (-1700717189/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs22r; exact hs22r
  have hr22 : (1230135901/10000000000) ≤ rr 22 σ t ∧ rr 22 σ t ≤ (1257412907/10000000000) := imul_nn (1230135901/10000000000) (1257412907/10000000000) hp22 hc22 (by norm_num)
  have hi22 : (-236040369/2000000000) ≤ ii 22 σ t ∧ ii 22 σ t ≤ (-1153048093/10000000000) := imul_px (-236040369/2000000000) (-1153048093/10000000000) hp22 hs22 (by norm_num)
  have hS22 : (-304818023/5000000000) ≤ SR 22 σ t ∧ SR 22 σ t ≤ (-22089013/10000000000) := SR_step 21 hS21 hr22 (by norm_num)
  have hI22 : (-22729913/125000000) ≤ SI 22 σ t ∧ SI 22 σ t ≤ (-247730163/2000000000) := SI_step 21 hI21 hi22 (by norm_num)
  have hL23 := logb23
  have hp23 : (1385989/8388608) ≤ (((23:ℕ)):ℝ)^(-σ) ∧ (((23:ℕ)):ℝ)^(-σ) ≤ (21923/131072) := rpow_mid 23 (by norm_num) rp165 rp166 h1 h2
  have hx23r : (179590134458611890959/4096000000000000000) ≤ t * Real.log (((23:ℕ)):ℝ) ∧ t * Real.log (((23:ℕ)):ℝ) ≤ (17963246363063239263/409600000000000000) := imul_nn (179590134458611890959/4096000000000000000) (17963246363063239263/409600000000000000) hT hL23 (by norm_num)
  have hx23 := ared 6 (3222343/524288) (3227833/524288) hx23r (by norm_num)
  have hd23 := dtrig _ (6299/1024) (2745/524288) (by norm_num) hx23
  have hc23r : (4953114089/5000000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (4960063621/5000000000) := cos_encl2 _ (6299/1024) (isub (4953114089/5000000000) (4960063621/5000000000) (imul_nn (9913109773/10000000000) (9913245647/10000000000) pt164.1 hd23.1 (by norm_num)) (imul_nx (-1376319/2000000000) (1376319/2000000000) pt164.2 hd23.2 (by norm_num)) (by norm_num))
  have hs23r : (-1366269559/10000000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1262446537/10000000000) := sin_encl2 _ (6299/1024) (iadd (-1366269559/10000000000) (-1262446537/10000000000) (imul_py (-82147941/625000000) (-16429363/125000000) pt164.2 hd23.1 (by norm_num)) (imul_px (-51902503/10000000000) (51902503/10000000000) pt164.1 hd23.2 (by norm_num)) (by norm_num))
  have hc23 : (4953114089/5000000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ≤ (4960063621/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc23r; exact hc23r
  have hs23 : (-1366269559/10000000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ≤ (-1262446537/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs23r; exact hs23r
  have hr23 : (1022959/6250000) ≤ rr 23 σ t ∧ rr 23 σ t ≤ (1659232709/10000000000) := imul_nn (1022959/6250000) (1659232709/10000000000) hp23 hc23 (by norm_num)
  have hi23 : (-28565147/1250000000) ≤ ii 23 σ t ∧ ii 23 σ t ≤ (-104292453/5000000000) := imul_px (-28565147/1250000000) (-104292453/5000000000) hp23 hs23 (by norm_num)
  have hS23 : (513549177/5000000000) ≤ SR 23 σ t ∧ SR 23 σ t ≤ (102321481/625000000) := SR_step 22 hS22 hr23 (by norm_num)
  have hI23 : (-255864277/1250000000) ≤ SI 23 σ t ∧ SI 23 σ t ≤ (-1447235721/10000000000) := SI_step 22 hI22 hi23 (by norm_num)
  have e1 := imul_py (-351730091/5000000000) (-437319221/10000000000) hM hS23 (by norm_num)
  have e2 := imul_px (-28629813339/10000000000) (-1264840649/625000000) hT hI23 (by norm_num)
  have e3 := icmul (23528057/6250000) (38162352307/10000000000) (((23:ℕ)):ℝ) (by positivity) hr23 (by norm_num)
  have hPR : (8311617679/10000000000) ≤ PRe 23 σ t ∧ PRe 23 σ t ≤ (8743791351/5000000000) := iadd (8311617679/10000000000) (8743791351/5000000000) (iadd (-29333273521/10000000000) (-4134953921/2000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (897653181/625000000) (22898428307/10000000000) hT hS23 (by norm_num)
  have f2 := imul_nx (308102917/5000000000) (879533453/10000000000) hM hI23 (by norm_num)
  have f3 := icmul (-656998381/1250000000) (-2398726419/5000000000) (((23:ℕ)):ℝ) (by positivity) hi23 (by norm_num)
  have hPI : (18280370281/10000000000) ≤ PIm 23 σ t ∧ PIm 23 σ t ≤ (27538209521/10000000000) := isub (18280370281/10000000000) (27538209521/10000000000) (isub (13482917443/10000000000) (22282222473/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (73/128) ≤ σ ∧ σ ≤ (147/256) := ⟨h1, h2⟩
  have h2s : (9/64) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (19/128) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-142590311/2000000000) (-348445409/5000000000) hM hr23 (by norm_num)
  have u2 := imul_px (-1598141867/5000000000) (-291675131/1000000000) hT hi23 (by norm_num)
  have hY := iadd (-3909235289/10000000000) (-225852633/625000000) u1 u2 (by norm_num)
  have v1 := imul_nn (2860913631/1250000000) (23207383277/10000000000) hT hr23 (by norm_num)
  have v2 := imul_nx (44405771/5000000000) (98192693/10000000000) hM hi23 (by norm_num)
  have hYI := isub (4557823271/2000000000) (4623714347/2000000000) v1 v2 (by norm_num)
  have hm := imul_py (-154209137/625000000) (-2428283691/10000000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-979388839007/5000000000) (-391563348323/2000000000) hm hsq (by norm_num)
  have hwi := imul_nn (9832162857/5000000000) (5190420151/2500000000) hT h2s (by norm_num)
  have g1 := imul_py (-162503399651/5000000000) (-320442600989/10000000000) hw hr23 (by norm_num)
  have g2 := imul_px (-474448367/10000000000) (-410168153/10000000000) hwi hi23 (by norm_num)
  have hZ := iadd (-325481247669/10000000000) (-160426384571/5000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (1609263917/5000000000) (861211489/2500000000) hwi hr23 (by norm_num)
  have g4 := imul_nx (40837102101/10000000000) (44762217851/10000000000) hw hi23 (by norm_num)
  have hZI := isub (-41543690017/10000000000) (-7478451229/2000000000) g3 g4 (by norm_num)
  have hPR2 : (446957943/500000000) ≤ PRe2 23 σ t ∧ PRe2 23 σ t ≤ (9139845157/5000000000) := PRe2_encl 23 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (1642640949/2500000000) ≤ PIm2 23 σ t ∧ PIm2 23 σ t ≤ (4002043039/2500000000) := PIm2_encl 23 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (446957943/500000000)^2 ≤ PRe2 23 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (1642640949/2500000000)^2 ≤ PIm2 23 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 23 σ t (73/128) (147/256) (28645/2048) (21923/131072) (446957943/500000000) (1642640949/2500000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp23.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile4 (σ t : ℝ) (h1 : (147/256) ≤ σ) (h2 : σ ≤ (37/64)) (h3 : (57263/4096) ≤ t) (h4 : t ≤ (114553/8192)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (57263/4096) ≤ t ∧ t ≤ (114553/8192) := ⟨h3, h4⟩
  have hM : (-109/256) ≤ σ - 1 ∧ σ - 1 ≤ (-27/64) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11237943/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11268417/16777216) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2r : (19845843500175409341/2048000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (39701044487392608601/4096000000000000000) := imul_nn (19845843500175409341/2048000000000000000) (39701044487392608601/4096000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (111639/32768) (111721/32768) hx2r (by norm_num)
  have hd2 := dtrig _ (1745/512) (41/32768) (by norm_num) hx2
  have hc2r : (-2412497757/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9643390463/10000000000) := cos_encl2 _ (1745/512) (isub (-2412497757/2500000000) (-9643390463/10000000000) (imul_py (-4823347261/5000000000) (-9646686969/10000000000) pt80.1 hd2.1 (by norm_num)) (imul_nx (-1648253/5000000000) (1648253/5000000000) pt80.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-1323350981/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-262255961/1000000000) := sin_encl2 _ (1745/512) (iadd (-1323350981/5000000000) (-262255961/1000000000) (imul_py (-1317315909/5000000000) (-1317314877/5000000000) pt80.2 hd2.1 (by norm_num)) (imul_nx (-47149/39062500) (47149/39062500) pt80.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-2412497757/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-9643390463/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-1323350981/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-262255961/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-3240708201/5000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-1291893391/2000000000) := imul_px (-3240708201/5000000000) (-1291893391/2000000000) hp2 hc2 (by norm_num)
  have hi2 : (-1777657353/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-878339273/5000000000) := imul_px (-1777657353/10000000000) (-878339273/5000000000) hp2 hs2 (by norm_num)
  have hS2 : (1759291799/5000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (708106609/2000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-1777657353/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-878339273/5000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (8889637/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4463937/8388608) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3r : (31454917742974306907/2048000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (125849333503899842447/8192000000000000000) := imul_nn (31454917742974306907/2048000000000000000) (125849333503899842447/8192000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (2928121/1048576) (2932231/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (5723/2048) (2055/1048576) (by norm_num) hx3
  have hc3r : (-1882019703/2000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9396744883/10000000000) := cos_encl2 _ (5723/2048) (isub (-1882019703/2000000000) (-9396744883/10000000000) (imul_py (-9403430729/10000000000) (-9403412669/10000000000) pt83.1 hd3.1 (by norm_num)) (imul_px (-3333893/5000000000) (3333893/5000000000) pt83.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (3383841871/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (855176527/2500000000) := sin_encl2 _ (5723/2048) (iadd (3383841871/10000000000) (855176527/2500000000) (imul_nn (1701135361/5000000000) (3402277257/10000000000) pt83.2 hd3.1 (by norm_num)) (imul_nx (-18428851/10000000000) (18428851/10000000000) pt83.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-1882019703/2000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-9396744883/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (3383841871/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (855176527/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-5007515781/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-2489496797/5000000000) := imul_px (-5007515781/10000000000) (-2489496797/5000000000) hp3 hc3 (by norm_num)
  have hi3 : (1792974823/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (113768999/625000000) := imul_nn (1792974823/10000000000) (113768999/625000000) hp3 hs3 (by norm_num)
  have hS3 : (-1488932183/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-1438460549/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (1531747/1000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (31812719/5000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (7527553/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (473027/1048576) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4r : (39691687000377445977/2048000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (7940208897473435567/409600000000000000) := imul_nn (39691687000377445977/2048000000000000000) (7940208897473435567/409600000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (556461/1048576) (561747/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (273/512) (2643/1048576) (by norm_num) hx4
  have hc4r : (13758391/16000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (8624645479/10000000000) := cos_encl2 _ (273/512) (isub (13758391/16000000) (8624645479/10000000000) (imul_nn (1076475781/1250000000) (4305916803/5000000000) pt86.1 hd4.1 (by norm_num)) (imul_px (-12811873/10000000000) (12811873/10000000000) pt86.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (2530610709/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (2552325437/5000000000) := sin_encl2 _ (273/512) (iadd (2530610709/5000000000) (2552325437/5000000000) (imul_nn (635366009/1250000000) (254147211/500000000) pt86.2 hd4.1 (by norm_num)) (imul_px (-10853327/5000000000) (10853327/5000000000) pt86.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (13758391/16000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (8624645479/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (2530610709/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (2552325437/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (3858172053/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (3890695741/10000000000) := imul_nn (3858172053/10000000000) (3890695741/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (1135427131/5000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (575694487/2500000000) := imul_nn (1135427131/5000000000) (575694487/2500000000) hp4 hs4 (by norm_num)
  have hS4 : (236923987/1000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (306529399/1250000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (571542933/2500000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (1183201693/5000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (6616491/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (416139/1048576) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5r : (92161243179660441921/4096000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (18436594118316540947/819200000000000000) := imul_nn (92161243179660441921/4096000000000000000) (18436594118316540947/819200000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3827915/1048576) (3833653/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (3741/1024) (2869/1048576) (by norm_num) hx5
  have hc5r : (-8732396231/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8705567169/10000000000) := cos_encl2 _ (3741/1024) (isub (-8732396231/10000000000) (-8705567169/10000000000) (imul_py (-8718998019/10000000000) (-8718965381/10000000000) pt89.1 hd5.1 (by norm_num)) (imul_nx (-3349553/2500000000) (3349553/2500000000) pt89.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-4920699203/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1218242229/2500000000) := sin_encl2 _ (3741/1024) (iadd (-4920699203/10000000000) (-1218242229/2500000000) (imul_py (-195873729/400000000) (-2448412447/5000000000) pt89.2 hd5.1 (by norm_num)) (imul_nx (-11927989/5000000000) (11927989/5000000000) pt89.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-8732396231/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-8705567169/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-4920699203/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-1218242229/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-433193521/1250000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-3433245827/10000000000) := imul_px (-433193521/1250000000) (-3433245827/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (-1952833983/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-1921770273/10000000000) := imul_px (-1952833983/10000000000) (-1921770273/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (-548154149/5000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-196202127/2000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (333337749/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (444633113/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (2977289/8388608) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (2998203/8388608) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6r : (102601522486352629823/4096000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (41050284495716667317/1638400000000000000) := imul_nn (102601522486352629823/4096000000000000000) (41050284495716667317/1638400000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (6500795/1048576) (6507077/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (12703/2048) (3141/1048576) (by norm_num) hx6
  have hc6r : (4982561111/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9969987379/10000000000) := cos_encl2 _ (12703/2048) (isub (4982561111/5000000000) (9969987379/10000000000) (imul_nn (249188311/250000000) (9967577161/10000000000) pt92.1 hd6.1 (by norm_num)) (imul_nx (-1205109/5000000000) (1205109/5000000000) pt92.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-417236473/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-774753759/10000000000) := sin_encl2 _ (12703/2048) (iadd (-417236473/5000000000) (-774753759/10000000000) (imul_py (-402307579/5000000000) (-804611547/10000000000) pt92.2 hd6.1 (by norm_num)) (imul_px (-7464447/2500000000) (7464447/2500000000) pt92.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (4982561111/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (9969987379/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-417236473/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-774753759/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (1768413113/5000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (445426197/1250000000) := imul_nn (1768413113/5000000000) (445426197/1250000000) hp6 hc6 (by norm_num)
  have hi6 : (-149126011/5000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-68743999/2500000000) := imul_px (-149126011/5000000000) (-68743999/2500000000) hp6 hs6 (by norm_num)
  have hS6 : (305064741/1250000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (2582398941/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (35085727/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (169657117/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (5446875/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (686055/2097152) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7r : (111428652865300904677/4096000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (55727461326208834203/2048000000000000000) := imul_nn (111428652865300904677/4096000000000000000) (55727461326208834203/2048000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (2172099/1048576) (2178877/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (4249/2048) (3389/1048576) (by norm_num) hx7
  have hc7r : (-2428420487/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4800210403/10000000000) := cos_encl2 _ (4249/2048) (isub (-2428420487/5000000000) (-4800210403/10000000000) (imul_py (-4828538299/10000000000) (-2414256539/5000000000) pt95.1 hd7.1 (by norm_num)) (imul_px (-1132107/400000000) (1132107/400000000) pt95.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (4370679029/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (8772615491/10000000000) := sin_encl2 _ (4249/2048) (iadd (4370679029/5000000000) (8772615491/10000000000) (imul_nn (1751392781/2000000000) (2189252411/2500000000) pt95.2 hd7.1 (by norm_num)) (imul_nx (-15605847/10000000000) (15605847/10000000000) pt95.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-2428420487/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-4800210403/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (4370679029/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (8772615491/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-794425019/5000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-779215873/5000000000) := imul_px (-794425019/5000000000) (-779215873/5000000000) hp7 hc7 (by norm_num)
  have hi7 : (1418980499/5000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (2869842873/10000000000) := imul_nn (1418980499/5000000000) (2869842873/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (85166789/1000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (204793439/2000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (114921869/400000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (303949999/1000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (157569/524288) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (5083337/16777216) := rpow_mid 8 (by norm_num) rp19 rp20 h1 h2
  have hx8r : (119075061001158907963/4096000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (238206266924152320031/8192000000000000000) := imul_nn (119075061001158907963/4096000000000000000) (238206266924152320031/8192000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (4129623/1048576) (4137129/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (8073/2048) (3753/1048576) (by norm_num) hx8
  have hc8r : (-6990583943/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3469586961/5000000000) := cos_encl2 _ (8073/2048) (isub (-6990583943/10000000000) (-3469586961/5000000000) (imul_py (-6964901239/10000000000) (-3482428313/5000000000) pt98.1 hd8.1 (by norm_num)) (imul_nx (-1605169/625000000) (1605169/625000000) pt98.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-360029607/500000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1787672367/2500000000) := sin_encl2 _ (8073/2048) (iadd (-360029607/500000000) (-1787672367/2500000000) (imul_py (-1435132757/2000000000) (-7175617823/10000000000) pt98.2 hd8.1 (by norm_num)) (imul_nx (-4985671/2000000000) (4985671/2000000000) pt98.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-6990583943/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-3469586961/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-360029607/500000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-1787672367/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-1059040249/5000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-2085492507/10000000000) := imul_px (-1059040249/5000000000) (-2085492507/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (-1090855493/5000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-2149061181/10000000000) := imul_px (-1090855493/5000000000) (-2149061181/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (-19787697/156250000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-16586333/156250000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (691335739/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (890438809/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (588787/2097152) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (4750903/16777216) := rpow_mid 9 (by norm_num) rp22 rp23 h1 h2
  have hx9r : (31454917742987591923/1024000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (251698667007698076383/8192000000000000000) := imul_nn (31454917742987591923/1024000000000000000) (251698667007698076383/8192000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (2927917/524288) (2931923/524288) hx9r (by norm_num)
  have hd9 := dtrig _ (11445/2048) (2003/524288) (by norm_num) hx9
  have hc9r : (1531452173/2000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (7706236383/10000000000) := cos_encl2 _ (11445/2048) (isub (1531452173/2000000000) (7706236383/10000000000) (imul_nn (7681720593/10000000000) (1536355331/2000000000) pt101.1 hd9.1 (by norm_num)) (imul_nx (-1528733/625000000) (1528733/625000000) pt101.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-6431714939/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3186486499/5000000000) := sin_encl2 _ (11445/2048) (iadd (-6431714939/10000000000) (-3186486499/5000000000) (imul_py (-6402367331/10000000000) (-3201160303/5000000000) pt101.2 hd9.1 (by norm_num)) (imul_px (-3668451/1250000000) (3668451/1250000000) pt101.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (1531452173/2000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (7706236383/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-6431714939/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-3186486499/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (1074909127/5000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (2182220313/10000000000) := imul_nn (1074909127/5000000000) (2182220313/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (-72852263/400000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-1789247347/10000000000) := imul_px (-72852263/400000000) (-1789247347/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (441702823/5000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (1120695001/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-282492709/2500000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-449404269/5000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (1107987/4194304) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (1117999/4194304) := rpow_mid 10 (by norm_num) rp25 rp26 h1 h2
  have hx10r : (13185293018006445793/409600000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (131884015078924566357/4096000000000000000) := imul_nn (13185293018006445793/409600000000000000) (131884015078924566357/4096000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (811927/1048576) (820329/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (797/1024) (4201/1048576) (by norm_num) hx10
  have hc10r : (1418550577/2000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (142981329/200000000) := cos_encl2 _ (797/1024) (isub (1418550577/2000000000) (142981329/200000000) (imul_nn (1780220273/2500000000) (7120938243/10000000000) pt104.1 hd10.1 (by norm_num)) (imul_px (-28128207/10000000000) (28128207/10000000000) pt104.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (6992257577/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (7049372377/10000000000) := sin_encl2 _ (797/1024) (iadd (6992257577/10000000000) (7049372377/10000000000) (imul_nn (7020786803/10000000000) (7020843151/10000000000) pt104.2 hd10.1 (by norm_num)) (imul_px (-14264613/5000000000) (14264613/5000000000) pt104.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (1418550577/2000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (142981329/200000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (6992257577/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (7049372377/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (46841371/250000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (476399013/2500000000) := imul_nn (46841371/250000000) (476399013/2500000000) hp10 hc10 (by norm_num)
  have hi10 : (230888441/1250000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (234877803/1250000000) := imul_nn (230888441/1250000000) (234877803/1250000000) hp10 hs10 (by norm_num)
  have hS10 : (1378530243/5000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (3026291053/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (179284173/2500000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (490106943/5000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1048587/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4233825/16777216) := rpow_mid 11 (by norm_num) rp28 rp29 h1 h2
  have hx11r : (68655338503099731571/2048000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (274686097184973974439/8192000000000000000) := imul_nn (68655338503099731571/2048000000000000000) (274686097184973974439/8192000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (2209543/1048576) (2218233/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (1081/512) (4345/1048576) (by norm_num) hx11
  have hc11r : (-5181450137/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-5110346621/10000000000) := cos_encl2 _ (1081/512) (isub (-5181450137/10000000000) (-5110346621/10000000000) (imul_py (-5145920469/10000000000) (-5145876289/10000000000) pt107.1 hd11.1 (by norm_num)) (imul_px (-8882417/2500000000) (8882417/2500000000) pt107.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (8552954593/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (8595674663/10000000000) := sin_encl2 _ (1081/512) (iadd (8552954593/10000000000) (8595674663/10000000000) (imul_nn (8574277821/10000000000) (1714870287/2000000000) pt107.2 hd11.1 (by norm_num)) (imul_nx (-5330807/2500000000) (5330807/2500000000) pt107.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-5181450137/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-5110346621/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (8552954593/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (8595674663/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-1307568141/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-1277600057/10000000000) := imul_px (-1307568141/10000000000) (-1277600057/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (2138261079/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (108458347/500000000) := imul_nn (2138261079/10000000000) (108458347/500000000) hp11 hs11 (by norm_num)
  have hS11 : (289898469/2000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (437172749/2500000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (2855397771/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (1574690413/5000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (3988577/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (2013743/8388608) := rpow_mid 12 (by norm_num) rp31 rp32 h1 h2
  have hx12r : (142293209486756588569/4096000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (284653511453267059829/8192000000000000000) := imul_nn (142293209486756588569/4096000000000000000) (284653511453267059829/8192000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (1742445/524288) (1746835/524288) hx12r (by norm_num)
  have hd12 := dtrig _ (6815/2048) (2195/524288) (by norm_num) hx12
  have hc12r : (-9835180751/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1227450797/1250000000) := cos_encl2 _ (6815/2048) (isub (-9835180751/10000000000) (-1227450797/1250000000) (imul_py (-2456859157/2500000000) (-9827350499/10000000000) pt110.1 hd12.1 (by norm_num)) (imul_nx (-7744123/10000000000) (7744123/10000000000) pt110.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-189087067/1000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-180856677/1000000000) := sin_encl2 _ (6815/2048) (iadd (-189087067/1000000000) (-180856677/1000000000) (imul_py (-924863413/5000000000) (-924855307/5000000000) pt110.2 hd12.1 (by norm_num)) (imul_nx (-10285961/2500000000) (10285961/2500000000) pt110.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-9835180751/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-1227450797/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-189087067/1000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-180856677/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-2361002731/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-72952837/312500000) := imul_px (-2361002731/10000000000) (-72952837/312500000) hp12 hc12 (by norm_num)
  have hi12 : (-907833/20000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-429964531/10000000000) := imul_px (-907833/20000000) (-429964531/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (-455755193/5000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-146449947/2500000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (2401481271/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (543883259/2000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (952053/4194304) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (961641/4194304) := rpow_mid 13 (by norm_num) rp34 rp35 h1 h2
  have hx13r : (146876695056266280537/4096000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (29382264374539374379/819200000000000000) := imul_nn (146876695056266280537/4096000000000000000) (29382264374539374379/819200000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (4658249/1048576) (4667319/1048576) hx13r (by norm_num)
  have hd13 := dtrig _ (9107/2048) (4535/1048576) (by norm_num) hx13
  have hc13r : (-2666727527/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2583238023/10000000000) := cos_encl2 _ (9107/2048) (isub (-2666727527/10000000000) (-2583238023/10000000000) (imul_py (-2624995051/10000000000) (-2624970499/10000000000) pt113.1 hd13.1 (by norm_num)) (imul_nx (-10433119/2500000000) (10433119/2500000000) pt113.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-9660674147/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9637878149/10000000000) := sin_encl2 _ (9107/2048) (iadd (-9660674147/10000000000) (-9637878149/10000000000) (imul_py (-9649321271/10000000000) (-385969241/400000000) pt113.2 hd13.1 (by norm_num)) (imul_nx (-2838219/2500000000) (2838219/2500000000) pt113.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-2666727527/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-2583238023/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-9660674147/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-9637878149/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-152852209/2500000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-73295221/1250000000) := imul_px (-152852209/2500000000) (-73295221/1250000000) hp13 hc13 (by norm_num)
  have hi13 : (-88597301/400000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-2187674237/10000000000) := imul_px (-88597301/400000000) (-2187674237/10000000000) hp13 hs13 (by norm_num)
  have hS13 : (-761459611/5000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-293040389/2500000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (93274373/5000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (265871029/5000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (912125/4194304) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (3686311/16777216) := rpow_mid 14 (by norm_num) rp37 rp38 h1 h2
  have hx14r : (1889004248321310077/51200000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (37788991784939882507/1024000000000000000) := imul_nn (1889004248321310077/51200000000000000) (37788991784939882507/1024000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (1436137/262144) (1438487/262144) hx14r (by norm_num)
  have hd14 := dtrig _ (11229/2048) (1175/262144) (by norm_num) hx14
  have hc14r : (3466430313/5000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (3498627721/5000000000) := cos_encl2 _ (11229/2048) (isub (3466430313/5000000000) (3498627721/5000000000) (imul_nn (139300461/200000000) (3482546509/5000000000) pt116.1 hd14.1 (by norm_num)) (imul_nx (-4020303/1250000000) (4020303/1250000000) pt116.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-225209283/312500000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-446511633/625000000) := sin_encl2 _ (11229/2048) (iadd (-225209283/312500000) (-446511633/625000000) (imul_py (-7175477633/10000000000) (-7175405551/10000000000) pt116.2 hd14.1 (by norm_num)) (imul_px (-31219423/10000000000) (31219423/10000000000) pt116.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (3466430313/5000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (3498627721/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-225209283/312500000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-446511633/625000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (150767219/1000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (1537445767/10000000000) := imul_nn (150767219/1000000000) (1537445767/10000000000) hp14 hc14 (by norm_num)
  have hi14 : (-1583464541/10000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-388407157/2500000000) := imul_px (-1583464541/10000000000) (-388407157/2500000000) hp14 hs14 (by norm_num)
  have hS14 : (-1905879/1250000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (365284211/10000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-279383159/2000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (-102188657/1000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (1752919/8388608) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (1771563/8388608) := rpow_mid 15 (by norm_num) rp40 rp41 h1 h2
  have hx15r : (155071078665662081273/4096000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (1211778416745952627/32000000000000000) := imul_nn (155071078665662081273/4096000000000000000) (1211778416745952627/32000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 6 (167807/1048576) (177281/1048576) hx15r (by norm_num)
  have hd15 := dtrig _ (337/2048) (4737/1048576) (by norm_num) hx15
  have hc15r : (394296783/400000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (4936160291/5000000000) := cos_encl2 _ (337/2048) (isub (394296783/400000000) (4936160291/5000000000) (imul_nn (4932409873/5000000000) (9864920411/10000000000) pt119.1 hd15.1 (by norm_num)) (imul_px (-7400171/10000000000) (7400171/10000000000) pt119.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (1593509929/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (420664323/2500000000) := sin_encl2 _ (337/2048) (iadd (1593509929/10000000000) (420664323/2500000000) (imul_nn (409518813/2500000000) (1638091969/10000000000) pt119.2 hd15.1 (by norm_num)) (imul_px (-44565323/10000000000) (44565323/10000000000) pt119.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (394296783/400000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (4936160291/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (1593509929/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (420664323/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (2059848077/10000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (2084903463/10000000000) := imul_nn (2059848077/10000000000) (2084903463/10000000000) hp15 hc15 (by norm_num)
  have hi15 : (332986573/10000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (355354953/10000000000) := imul_nn (332986573/10000000000) (355354953/10000000000) hp15 hs15 (by norm_num)
  have hS15 : (408920209/2000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (1225093837/5000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-531964611/5000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-666531617/10000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (3377441/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (3414223/16777216) := rpow_mid 16 (by norm_num) rp43 rp44 h1 h2
  have hx16r : (79383374000781404723/2048000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (79402088974709039457/2048000000000000000) := imul_nn (79383374000781404723/2048000000000000000) (79402088974709039457/2048000000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (1113899/1048576) (1123541/1048576) hx16r (by norm_num)
  have hd16 := dtrig _ (2185/2048) (4821/1048576) (by norm_num) hx16
  have hc16r : (4788147263/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1217180567/2500000000) := cos_encl2 _ (2185/2048) (isub (4788147263/10000000000) (1217180567/2500000000) (imul_nn (150887789/312500000) (4828460283/10000000000) pt122.1 hd16.1 (by norm_num)) (imul_px (-8052397/2000000000) (8052397/2000000000) pt122.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (4367380233/5000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (8779252299/10000000000) := sin_encl2 _ (2185/2048) (iadd (4367380233/5000000000) (8779252299/10000000000) (imul_nn (1094620013/1250000000) (8757052661/10000000000) pt122.2 hd16.1 (by norm_num)) (imul_px (-11099819/5000000000) (11099819/5000000000) pt122.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (4788147263/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (1217180567/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (4367380233/5000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (8779252299/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (240976883/2500000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (495401131/5000000000) := imul_nn (240976883/2500000000) (495401131/5000000000) hp16 hc16 (by norm_num)
  have hi16 : (879202429/5000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (893304501/5000000000) := imul_nn (879202429/5000000000) (893304501/5000000000) hp16 hs16 (by norm_num)
  have hS16 : (3008508577/10000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (215061871/625000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (173618909/2500000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (224015477/2000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (815279/4194304) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (3297413/16777216) := rpow_mid 17 (by norm_num) rp46 rp47 h1 h2
  have hx17r : (40559573930159317397/1024000000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (324553088201774236383/8192000000000000000) := imul_nn (40559573930159317397/1024000000000000000) (324553088201774236383/8192000000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (2002615/1048576) (2012489/1048576) hx17r (by norm_num)
  have hd17 := dtrig _ (3921/2048) (4937/1048576) (by norm_num) hx17
  have hc17r : (-3414570991/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-332587691/1000000000) := cos_encl2 _ (3921/2048) (isub (-3414570991/10000000000) (-332587691/1000000000) (imul_py (-3370242629/10000000000) (-421275659/1250000000) pt125.1 hd17.1 (by norm_num)) (imul_px (-22164181/5000000000) (22164181/5000000000) pt125.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (9398987181/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (94308277/100000000) := sin_encl2 _ (3921/2048) (iadd (9398987181/10000000000) (94308277/100000000) (imul_nn (4707427631/5000000000) (9414959619/10000000000) pt125.2 hd17.1 (by norm_num)) (imul_nx (-15868081/10000000000) (15868081/10000000000) pt125.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (-3414570991/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-332587691/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (9398987181/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (94308277/100000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (-671103643/10000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-646476173/10000000000) := imul_px (-671103643/10000000000) (-646476173/10000000000) hp17 hc17 (by norm_num)
  have hi17 : (1826953141/10000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (1853545539/10000000000) := imul_nn (1826953141/10000000000) (1853545539/10000000000) hp17 hs17 (by norm_num)
  have hS17 : (1168702467/5000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (2794513763/10000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (2521428777/10000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (743405731/2500000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (3155115/16777216) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (99717/524288) := rpow_mid 18 (by norm_num) rp49 rp50 h1 h2
  have hx18r : (20688919746544276489/512000000000000000) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (16555037799119095709/409600000000000000) := imul_nn (20688919746544276489/512000000000000000) (16555037799119095709/409600000000000000) hT hL18 (by norm_num)
  have hx18 := ared 6 (2840519/1048576) (2850873/1048576) hx18r (by norm_num)
  have hd18 := dtrig _ (2779/1024) (5177/1048576) (by norm_num) hx18
  have hc18r : (-1823919069/2000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9078525443/10000000000) := cos_encl2 _ (2779/1024) (isub (-1823919069/2000000000) (-9078525443/10000000000) (imul_py (-2274778961/2500000000) (-568687809/625000000) pt128.1 hd18.1 (by norm_num)) (imul_px (-20479501/10000000000) (20479501/10000000000) pt128.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18r : (1025762017/2500000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (167717857/400000000) := sin_encl2 _ (2779/1024) (iadd (1025762017/2500000000) (167717857/400000000) (imul_nn (32406031/78125000) (165920901/400000000) pt128.2 hd18.1 (by norm_num)) (imul_nx (-449239/100000000) (449239/100000000) pt128.1 hd18.2 (by norm_num)) (by norm_num))
  have hc18 : (-1823919069/2000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-9078525443/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc18r; exact hc18r
  have hs18 : (1025762017/2500000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (167717857/400000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs18r; exact hs18r
  have hr18 : (-8672511/50000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-341460607/2000000000) := imul_px (-8672511/50000000) (-341460607/2000000000) hp18 hc18 (by norm_num)
  have hi18 : (192904301/2500000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (199369449/2500000000) := imul_nn (192904301/2500000000) (199369449/2500000000) hp18 hs18 (by norm_num)
  have hS18 : (301451367/5000000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (135901341/1250000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (3293045981/10000000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (47138759/125000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (3058019/16777216) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (3093399/16777216) := rpow_mid 19 (by norm_num) rp52 rp53 h1 h2
  have hx19r : (168607409263953969237/4096000000000000000) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (42161789797569480101/1024000000000000000) := imul_nn (168607409263953969237/4096000000000000000) (42161789797569480101/1024000000000000000) hT hL19 (by norm_num)
  have hx19 := ared 6 (908277/262144) (910859/262144) hx19r (by norm_num)
  have hd19 := dtrig _ (3553/1024) (1291/262144) (by norm_num) hx19
  have hc19r : (-2370581329/2500000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4725233841/5000000000) := cos_encl2 _ (3553/1024) (isub (-2370581329/2500000000) (-4725233841/5000000000) (imul_py (-4733226949/5000000000) (-94663391/100000000) pt131.1 hd19.1 (by norm_num)) (imul_nx (-7935709/5000000000) (7935709/5000000000) pt131.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19r : (-3269390789/10000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-317611141/1000000000) := sin_encl2 _ (3553/1024) (iadd (-3269390789/10000000000) (-317611141/1000000000) (imul_py (-3222770641/10000000000) (-1611365779/5000000000) pt131.2 hd19.1 (by norm_num)) (imul_nx (-11655037/2500000000) (11655037/2500000000) pt131.1 hd19.2 (by norm_num)) (by norm_num))
  have hc19 : (-2370581329/2500000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-4725233841/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc19r; exact hc19r
  have hs19 : (-3269390789/10000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-317611141/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs19r; exact hs19r
  have hr19 : (-1748360137/10000000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-430639233/2500000000) := imul_px (-1748360137/10000000000) (-430639233/2500000000) hp19 hc19 (by norm_num)
  have hi19 : (-4822507/80000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-578916611/10000000000) := imul_px (-4822507/80000000) (-578916611/10000000000) hp19 hs19 (by norm_num)
  have hS19 : (-1145457403/10000000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (-158836551/2500000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (1345116303/5000000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (3192184109/10000000000) := SI_step 18 hI18 hi19 (by norm_num)
  have hL20 := logb20
  have hp20 : (742167/4194304) ≤ (((20:ℕ)):ℝ)^(-σ) ∧ (((20:ℕ)):ℝ)^(-σ) ≤ (93863/524288) := rpow_mid 20 (by norm_num) rp55 rp56 h1 h2
  have hx20r : (171544617180468244887/4096000000000000000) ≤ t * Real.log (((20:ℕ)):ℝ) ∧ t * Real.log (((20:ℕ)):ℝ) ≤ (343170119132532970511/8192000000000000000) := imul_nn (171544617180468244887/4096000000000000000) (343170119132532970511/8192000000000000000) hT hL20 (by norm_num)
  have hx20 := ared 6 (4385033/1048576) (4395767/1048576) hx20r (by norm_num)
  have hd20 := dtrig _ (8575/2048) (5367/1048576) (by norm_num) hx20
  have hc20r : (-5059675027/10000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-310690483/625000000) := cos_encl2 _ (8575/2048) (isub (-5059675027/10000000000) (-310690483/625000000) (imul_py (-2507697113/5000000000) (-5015328529/10000000000) pt134.1 hd20.1 (by norm_num)) (imul_nx (-44280801/10000000000) (44280801/10000000000) pt134.2 hd20.2 (by norm_num)) (by norm_num))
  have hs20r : (-8677018561/10000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8625563949/10000000000) := sin_encl2 _ (8575/2048) (iadd (-8677018561/10000000000) (-8625563949/10000000000) (imul_py (-8651347917/10000000000) (-8651234593/10000000000) pt134.2 hd20.1 (by norm_num)) (imul_nx (-6417661/2500000000) (6417661/2500000000) pt134.1 hd20.2 (by norm_num)) (by norm_num))
  have hc20 : (-5059675027/10000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ≤ (-310690483/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc20r; exact hc20r
  have hs20 : (-8677018561/10000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ≤ (-8625563949/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs20r; exact hs20r
  have hr20 : (-1769201/19531250) ≤ rr 20 σ t ∧ rr 20 σ t ≤ (-879609007/10000000000) := imul_px (-1769201/19531250) (-879609007/10000000000) hp20 hc20 (by norm_num)
  have hi20 : (-1553441989/10000000000) ≤ ii 20 σ t ∧ ii 20 σ t ≤ (-763131251/5000000000) := imul_px (-1553441989/10000000000) (-763131251/5000000000) hp20 hs20 (by norm_num)
  have hS20 : (-410257663/2000000000) ≤ SR 20 σ t ∧ SR 20 σ t ≤ (-1514955211/10000000000) := SR_step 19 hS19 hr20 (by norm_num)
  have hI20 : (1136790617/10000000000) ≤ SI 20 σ t ∧ SI 20 σ t ≤ (1665921607/10000000000) := SI_step 19 hI19 hi20 (by norm_num)
  have hL21 := logb21
  have hp21 : (2886101/16777216) ≤ (((21:ℕ)):ℝ)^(-σ) ∧ (((21:ℕ)):ℝ)^(-σ) ≤ (1460317/8388608) := rpow_mid 21 (by norm_num) rp58 rp59 h1 h2
  have hx21r : (174338488351302429503/4096000000000000000) ≤ t * Real.log (((21:ℕ)):ℝ) ∧ t * Real.log (((21:ℕ)):ℝ) ≤ (2179744867553962681/51200000000000000) := imul_nn (174338488351302429503/4096000000000000000) (2179744867553962681/51200000000000000) hT hL21 (by norm_num)
  have hx21 := ared 6 (637533/131072) (638883/131072) hx21r (by norm_num)
  have hd21 := dtrig _ (2493/512) (675/131072) (by norm_num) hx21
  have hc21r : (1510217343/10000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1611972089/10000000000) := cos_encl2 _ (2493/512) (isub (1510217343/10000000000) (1611972089/10000000000) (imul_nn (312216873/2000000000) (1561105067/10000000000) pt137.1 hd21.1 (by norm_num)) (imul_nx (-25433511/5000000000) (25433511/5000000000) pt137.2 hd21.2 (by norm_num)) (by norm_num))
  have hs21r : (-4942717703/5000000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4934612769/5000000000) := sin_encl2 _ (2493/512) (iadd (-4942717703/5000000000) (-4934612769/5000000000) (imul_py (-4938697981/5000000000) (-4938632491/5000000000) pt137.2 hd21.1 (by norm_num)) (imul_px (-2009861/2500000000) (2009861/2500000000) pt137.1 hd21.2 (by norm_num)) (by norm_num))
  have hc21 : (1510217343/10000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ≤ (1611972089/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc21r; exact hc21r
  have hs21 : (-4942717703/5000000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ≤ (-4934612769/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs21r; exact hs21r
  have hr21 : (32474397/1250000000) ≤ rr 21 σ t ∧ rr 21 σ t ≤ (56123501/2000000000) := imul_nn (32474397/1250000000) (56123501/2000000000) hp21 hc21 (by norm_num)
  have hi21 : (-1720889733/10000000000) ≤ ii 21 σ t ∧ ii 21 σ t ≤ (-212219221/1250000000) := imul_px (-1720889733/10000000000) (-212219221/1250000000) hp21 hs21 (by norm_num)
  have hS21 : (-1791493139/10000000000) ≤ SR 21 σ t ∧ SR 21 σ t ≤ (-617168853/5000000000) := SR_step 20 hS20 hr21 (by norm_num)
  have hI21 : (-146024779/2500000000) ≤ SI 21 σ t ∧ SI 21 σ t ≤ (-31832161/10000000000) := SI_step 20 hI20 hi21 (by norm_num)
  have hL22 := logb22
  have hp22 : (2809515/16777216) ≤ (((22:ℕ)):ℝ)^(-σ) ∧ (((22:ℕ)):ℝ)^(-σ) ≤ (2843649/16777216) := rpow_mid 22 (by norm_num) rp167 rp168 h1 h2
  have hx22r : (177002364006603250099/4096000000000000000) ≤ t * Real.log (((22:ℕ)):ℝ) ∧ t * Real.log (((22:ℕ)):ℝ) ≤ (354088186159657926789/8192000000000000000) := imul_nn (177002364006603250099/4096000000000000000) (354088186159657926789/8192000000000000000) hT hL22 (by norm_num)
  have hx22 := ared 6 (722777/131072) (724135/131072) hx22r (by norm_num)
  have hd22 := dtrig _ (1413/256) (679/131072) (by norm_num) hx22
  have hc22r : (449200981/625000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (3629481881/5000000000) := cos_encl2 _ (1413/256) (isub (449200981/625000000) (3629481881/5000000000) (imul_nn (1805760317/2500000000) (722313819/1000000000) pt140.1 hd22.1 (by norm_num)) (imul_nx (-8956393/2500000000) (8956393/2500000000) pt140.2 hd22.2 (by norm_num)) (by norm_num))
  have hs22r : (-6953072771/10000000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6878143077/10000000000) := sin_encl2 _ (1413/256) (iadd (-6953072771/10000000000) (-6878143077/10000000000) (imul_py (-3457827161/5000000000) (-3457780763/5000000000) pt140.2 hd22.1 (by norm_num)) (imul_px (-37418449/10000000000) (37418449/10000000000) pt140.1 hd22.2 (by norm_num)) (by norm_num))
  have hc22 : (449200981/625000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ≤ (3629481881/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc22r; exact hc22r
  have hs22 : (-6953072771/10000000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ≤ (-6878143077/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs22r; exact hs22r
  have hr22 : (300893043/2500000000) ≤ rr 22 σ t ∧ rr 22 σ t ≤ (615177901/5000000000) := imul_nn (300893043/2500000000) (615177901/5000000000) hp22 hc22 (by norm_num)
  have hi22 : (-147313613/1250000000) ≤ ii 22 σ t ∧ ii 22 σ t ≤ (-1151814827/10000000000) := imul_px (-147313613/1250000000) (-1151814827/10000000000) hp22 hs22 (by norm_num)
  have hS22 : (-587920967/10000000000) ≤ SR 22 σ t ∧ SR 22 σ t ≤ (-248869/625000000) := SR_step 21 hS21 hr22 (by norm_num)
  have hI22 : (-88130401/500000000) ≤ SI 22 σ t ∧ SI 22 σ t ≤ (-295911747/2500000000) := SI_step 21 hI21 hi22 (by norm_num)
  have e1 := imul_nx (335973/2000000000) (10013029/400000000) hM hS22 (by norm_num)
  have e2 := imul_px (-4929493079/2000000000) (-66190603/40000000) hT hI22 (by norm_num)
  have e3 := icmul (3309823473/1250000000) (6766956911/2500000000) (((22:ℕ)):ℝ) (by positivity) hr22 (by norm_num)
  have hPR : (916401127/5000000000) ≤ PRe 22 σ t ∧ PRe 22 σ t ≤ (10770502619/10000000000) := iadd (916401127/5000000000) (10770502619/10000000000) (iadd (-2464578553/1000000000) (-651893001/400000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-82212049/100000000) (-6958489/1250000000) hT hS22 (by norm_num)
  have f2 := imul_nx (499351073/10000000000) (750485447/10000000000) hM hI22 (by norm_num)
  have f3 := icmul (-1620449743/625000000) (-12669963097/5000000000) (((22:ℕ)):ℝ) (by positivity) hi22 (by norm_num)
  have hPI : (16368235847/10000000000) ≤ PIm 22 σ t ∧ PIm 22 σ t ≤ (25372176903/10000000000) := isub (16368235847/10000000000) (25372176903/10000000000) (isub (-8971690347/10000000000) (-111003797/2000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (147/256) ≤ σ ∧ σ ≤ (37/64) := ⟨h1, h2⟩
  have h2s : (19/128) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (5/32) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-16370701/312500000) (-50775701/1000000000) hM hr22 (by norm_num)
  have u2 := imul_px (-4119925857/2500000000) (-16102629989/10000000000) hT hi22 (by norm_num)
  have hY := iadd (-850178293/500000000) (-16610386999/10000000000) u1 u2 (by norm_num)
  have v1 := imul_nn (8413104649/5000000000) (1720470559/1000000000) hT hr22 (by norm_num)
  have v2 := imul_nx (12148047/250000000) (100357399/2000000000) hM hi22 (by norm_num)
  have hYI := isub (16324422303/10000000000) (1671878371/1000000000) v1 v2 (by norm_num)
  have hm := imul_py (-615386963/2500000000) (-2422485351/10000000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-1957850005777/10000000000) (-489222321659/2500000000) hm hsq (by norm_num)
  have hwi := imul_nn (648496747/312500000) (10924625397/5000000000) hT h2s (by norm_num)
  have g1 := imul_py (-120442605703/5000000000) (-58881437227/2500000000) hw hr22 (by norm_num)
  have g2 := imul_px (-2574953661/10000000000) (-2390234139/10000000000) hwi hi22 (by norm_num)
  have hZ := iadd (-243460165067/10000000000) (-237915983047/10000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (1248820221/5000000000) (2688235249/10000000000) hwi hr22 (by norm_num)
  have g4 := imul_nx (112698704757/5000000000) (230734366451/10000000000) hw hi22 (by norm_num)
  have hZI := isub (-228236726009/10000000000) (-44541834853/2000000000) g3 g4 (by norm_num)
  have hPR2 : (4607899079/5000000000) ≤ PRe2 22 σ t ∧ PRe2 22 σ t ≤ (4592772161/2500000000) := PRe2_encl 22 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (3572155469/5000000000) ≤ PIm2 22 σ t ∧ PIm2 22 σ t ≤ (3273274079/2000000000) := PIm2_encl 22 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (4607899079/5000000000)^2 ≤ PRe2 22 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (3572155469/5000000000)^2 ≤ PIm2 22 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 22 σ t (147/256) (37/64) (114553/8192) (2843649/16777216) (4607899079/5000000000) (3572155469/5000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp22.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile5 (σ t : ℝ) (h1 : (147/256) ≤ σ) (h2 : σ ≤ (37/64)) (h3 : (114553/8192) ≤ t) (h4 : t ≤ (28645/2048)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (114553/8192) ≤ t ∧ t ≤ (28645/2048) := ⟨h3, h4⟩
  have hM : (-109/256) ≤ σ - 1 ∧ σ - 1 ≤ (-27/64) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11237943/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11268417/16777216) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2r : (39701044487288365371/4096000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (1985520098716508993/204800000000000000) := imul_nn (39701044487288365371/4096000000000000000) (1985520098716508993/204800000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (3575069/1048576) (3577571/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (6985/2048) (1251/1048576) (by norm_num) hx2
  have hc2r : (-96434049/100000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4818527691/5000000000) := cos_encl2 _ (6985/2048) (isub (-96434049/100000000) (-4818527691/5000000000) (imul_py (-2410058393/2500000000) (-964022671/1000000000) pt143.1 hd2.1 (by norm_num)) (imul_nx (-3097/9765625) (3097/9765625) pt143.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-2669676691/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1323336151/5000000000) := sin_encl2 _ (6985/2048) (iadd (-2669676691/10000000000) (-1323336151/5000000000) (imul_py (-2658175443/10000000000) (-53163471/200000000) pt143.2 hd2.1 (by norm_num)) (imul_nx (-179707/156250000) (179707/156250000) pt143.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-96434049/100000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-4818527691/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-2669676691/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-1323336151/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-6476992829/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-403451469/625000000) := imul_px (-6476992829/10000000000) (-403451469/625000000) hp2 hc2 (by norm_num)
  have hi2 : (-179308833/1000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-1772830037/10000000000) := imul_px (-179308833/1000000000) (-1772830037/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (3523007171/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (221548531/625000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-179308833/1000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-1772830037/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (8889637/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4463937/8388608) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3r : (62924666751845620717/4096000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (6293949801784695271/409600000000000000) := imul_nn (62924666751845620717/4096000000000000000) (6293949801784695271/409600000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (366475/131072) (366965/131072) hx3r (by norm_num)
  have hd3 := dtrig _ (2865/1024) (245/131072) (by norm_num) hx3
  have hc3r : (-2355326021/2500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9408688779/10000000000) := cos_encl2 _ (2865/1024) (isub (-2355326021/2500000000) (-9408688779/10000000000) (imul_py (-588437791/625000000) (-9414988207/10000000000) pt144.1 hd3.1 (by norm_num)) (imul_px (-1574857/2500000000) (1574857/2500000000) pt144.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (3352512381/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (846928839/2500000000) := sin_encl2 _ (2865/1024) (iadd (3352512381/10000000000) (846928839/2500000000) (imul_nn (842527731/2500000000) (3370116813/10000000000) pt144.2 hd3.1 (by norm_num)) (imul_nx (-17598543/10000000000) (17598543/10000000000) pt144.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-2355326021/2500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-9408688779/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (3352512381/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (846928839/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-5013478743/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-498532223/1000000000) := imul_px (-5013478743/10000000000) (-498532223/1000000000) hp3 hc3 (by norm_num)
  have hi3 : (355274893/2000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (360549639/2000000000) := imul_nn (355274893/2000000000) (360549639/2000000000) hp3 hs3 (by norm_num)
  have hS3 : (-372617893/2500000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-720272867/5000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (-3342773/2000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (14959079/5000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (7527553/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (473027/1048576) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4r : (79402088974629997887/4096000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (397104019743047431/20480000000000000) := imul_nn (79402088974629997887/4096000000000000000) (397104019743047431/20480000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (140435/262144) (141677/262144) hx4r (by norm_num)
  have hd4 := dtrig _ (551/1024) (621/262144) (by norm_num) hx4
  have hc4r : (8574747291/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (343962103/400000000) := cos_encl2 _ (551/1024) (isub (8574747291/10000000000) (343962103/400000000) (imul_nn (1717377577/2000000000) (8586911981/10000000000) pt145.1 hd4.1 (by norm_num)) (imul_px (-6070297/5000000000) (6070297/5000000000) pt145.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (5104577279/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (5145275197/10000000000) := sin_encl2 _ (551/1024) (iadd (5104577279/10000000000) (5145275197/10000000000) (imul_nn (5124919047/10000000000) (5124933429/10000000000) pt145.2 hd4.1 (by norm_num)) (imul_px (-2542721/1250000000) (2542721/1250000000) pt145.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (8574747291/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (343962103/400000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (5104577279/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (5145275197/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (3847292941/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (121223451/312500000) := imul_nn (3847292941/10000000000) (121223451/312500000) hp4 hc4 (by norm_num)
  have hi4 : (458061409/2000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (2321104137/10000000000) := imul_nn (458061409/2000000000) (2321104137/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (2356821369/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (1219302349/5000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (113679659/500000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (470204459/2000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (6616491/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (416139/1048576) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5r : (184365941182956579351/8192000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (922046980034005771/40960000000000000) := imul_nn (184365941182956579351/8192000000000000000) (922046980034005771/40960000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3833617/1048576) (3839215/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (7493/2048) (2799/1048576) (by norm_num) hx5
  have hc5r : (-4352883553/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2169835969/2500000000) := cos_encl2 _ (7493/2048) (isub (-4352883553/5000000000) (-2169835969/2500000000) (imul_py (-271642843/312500000) (-4346270003/5000000000) pt146.1 hd5.1 (by norm_num)) (imul_nx (-1319613/1000000000) (1319613/1000000000) pt146.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-4966806301/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4920381929/10000000000) := sin_encl2 _ (7493/2048) (iadd (-4966806301/10000000000) (-4920381929/10000000000) (imul_py (-2471801461/5000000000) (-1235896327/2500000000) pt146.2 hd5.1 (by norm_num)) (imul_nx (-23203379/10000000000) (23203379/10000000000) pt146.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-4352883553/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-2169835969/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-4966806301/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-4920381929/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-690996021/2000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-855726013/2500000000) := imul_px (-690996021/2000000000) (-855726013/2500000000) hp5 hc5 (by norm_num)
  have hi5 : (-394226419/2000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-1940468713/10000000000) := imul_px (-394226419/2000000000) (-1940468713/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (-68634921/625000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-492149677/5000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (60492217/2000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (205276791/5000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (2977289/8388608) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (2998203/8388608) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6r : (205251422478374391913/8192000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (2052997999842525181/81920000000000000) := imul_nn (205251422478374391913/8192000000000000000) (2052997999842525181/81920000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (6506973/1048576) (6513187/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (12715/2048) (3107/1048576) (by norm_num) hx6
  have hc6r : (62311661/62500000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4987165803/5000000000) := cos_encl2 _ (12715/2048) (isub (62311661/62500000) (4987165803/5000000000) (imul_nn (4986038397/5000000000) (2493030143/2500000000) pt147.1 hd6.1 (by norm_num)) (imul_nx (-1105517/5000000000) (1105517/5000000000) pt147.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-775745961/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-358323289/5000000000) := sin_encl2 _ (12715/2048) (iadd (-775745961/10000000000) (-358323289/5000000000) (imul_py (-186549477/2500000000) (-746194631/10000000000) pt147.2 hd6.1 (by norm_num)) (imul_px (-29548053/10000000000) (29548053/10000000000) pt147.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (62311661/62500000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (4987165803/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-775745961/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-358323289/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (707701961/2000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (1782481131/5000000000) := imul_nn (707701961/2000000000) (1782481131/5000000000) hp6 hc6 (by norm_num)
  have hi6 : (-69315549/2500000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-127176283/5000000000) := imul_px (-69315549/2500000000) (-127176283/5000000000) hp6 hs6 (by norm_num)
  have hS6 : (2440351069/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (645165727/2500000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (25198889/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (19525127/1250000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (5446875/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (686055/2097152) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7r : (222909845304626277587/8192000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (2787029810985748179/102400000000000000) := imul_nn (222909845304626277587/8192000000000000000) (2787029810985748179/102400000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (1089343/524288) (1092801/524288) hx7r (by norm_num)
  have hd7 := dtrig _ (2131/1024) (1729/524288) (by norm_num) hx7
  have hc7r : (-2456402197/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1213805829/2500000000) := cos_encl2 _ (2131/1024) (isub (-2456402197/5000000000) (-1213805829/2500000000) (imul_py (-976805427/2000000000) (-195360023/400000000) pt148.1 hd7.1 (by norm_num)) (imul_px (-28777259/10000000000) (28777259/10000000000) pt148.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (8710029503/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (8742290101/10000000000) := sin_encl2 _ (2131/1024) (iadd (8710029503/10000000000) (8742290101/10000000000) (imul_nn (2181534019/2500000000) (1090772941/1250000000) pt148.2 hd7.1 (by norm_num)) (imul_nx (-16106573/10000000000) (16106573/10000000000) pt148.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-2456402197/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-1213805829/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (8710029503/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (8742290101/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-1607157717/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-788146093/5000000000) := imul_px (-1607157717/10000000000) (-788146093/5000000000) hp7 hc7 (by norm_num)
  have hi7 : (2827789899/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (2859922331/10000000000) := imul_nn (2827789899/10000000000) (2859922331/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (104149169/1250000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (502185361/5000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (713247197/2500000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (3016123347/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (157569/524288) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (5083337/16777216) := rpow_mid 8 (by norm_num) rp19 rp20 h1 h2
  have hx8r : (238206266923943146253/8192000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (11913120592288884983/409600000000000000) := imul_nn (238206266923943146253/8192000000000000000) (11913120592288884983/409600000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (4136809/1048576) (4144279/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (8087/2048) (3735/1048576) (by norm_num) hx8
  have hc8r : (-1388283003/2000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3444957053/5000000000) := cos_encl2 _ (8087/2048) (isub (-1388283003/2000000000) (-3444957053/5000000000) (imul_py (-6915686497/10000000000) (-27014229/39062500) pt149.1 hd8.1 (by norm_num)) (imul_nx (-12864259/5000000000) (12864259/5000000000) pt149.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-7247740877/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7198428067/10000000000) := sin_encl2 _ (8087/2048) (iadd (-7247740877/10000000000) (-7198428067/10000000000) (imul_py (-902888423/1250000000) (-180576539/250000000) pt149.2 hd8.1 (by norm_num)) (imul_nx (-24633493/10000000000) (24633493/10000000000) pt149.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-1388283003/2000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-3444957053/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-7247740877/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-7198428067/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-105159139/500000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-207068801/1000000000) := imul_px (-105159139/500000000) (-207068801/1000000000) hp8 hc8 (by norm_num)
  have hi8 : (-439199321/2000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-2163408493/10000000000) := imul_px (-439199321/2000000000) (-2163408493/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (-317497357/2500000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-133289661/1250000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (656992183/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (426357427/5000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (588787/2097152) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (4750903/16777216) := rpow_mid 9 (by norm_num) rp22 rp23 h1 h2
  have hx9r : (62924666751872197013/2048000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (12587899603564308919/409600000000000000) := imul_nn (62924666751872197013/2048000000000000000) (12587899603564308919/409600000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (366475/65536) (366965/65536) hx9r (by norm_num)
  have hd9 := dtrig _ (2865/512) (245/65536) (by norm_num) hx9
  have hc9r : (7704684869/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (484511637/625000000) := cos_encl2 _ (2865/512) (isub (7704684869/10000000000) (484511637/625000000) (imul_nn (7728408527/10000000000) (3864231267/5000000000) pt150.1 hd9.1 (by norm_num)) (imul_nx (-11861829/5000000000) (11861829/5000000000) pt150.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-6374825207/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6316996641/10000000000) := sin_encl2 _ (2865/512) (iadd (-6374825207/10000000000) (-6316996641/10000000000) (imul_py (-6345933097/10000000000) (-6345888751/10000000000) pt150.2 hd9.1 (by norm_num)) (imul_px (-2889211/1000000000) (2889211/1000000000) pt150.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (7704684869/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (484511637/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-6374825207/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-6316996641/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (432626561/2000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (2195232191/10000000000) := imul_nn (432626561/2000000000) (2195232191/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (-72207871/400000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-70941267/400000000) := imul_px (-72207871/400000000) (-70941267/400000000) hp9 hs9 (by norm_num)
  have hS9 : (893143377/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (1128914903/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-71762787/625000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-920816821/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (1107987/4194304) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (1117999/4194304) := rpow_mid 10 (by norm_num) rp25 rp26 h1 h2
  have hx10r : (26376803015763972983/819200000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (6595754998883999901/204800000000000000) := imul_nn (26376803015763972983/819200000000000000) (6595754998883999901/204800000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (820317/1048576) (828323/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (805/1024) (4003/1048576) (by norm_num) hx10
  have hc10r : (7038805623/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (7092885189/10000000000) := cos_encl2 _ (805/1024) (isub (7038805623/10000000000) (7092885189/10000000000) (imul_nn (7065819661/10000000000) (7065871151/10000000000) pt151.1 hd10.1 (by norm_num)) (imul_px (-13507019/5000000000) (13507019/5000000000) pt151.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (7049234717/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (887904379/1250000000) := sin_encl2 _ (805/1024) (iadd (7049234717/10000000000) (887904379/1250000000) (imul_nn (1769052273/2500000000) (7076260657/10000000000) pt151.2 hd10.1 (by norm_num)) (imul_px (-43159/16000000) (43159/16000000) pt151.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (7038805623/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (7092885189/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (7049234717/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (887904379/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (929701939/5000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (47265521/250000000) := imul_nn (929701939/5000000000) (47265521/250000000) hp10 hc10 (by norm_num)
  have hi10 : (465539719/2500000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (236672451/1250000000) := imul_nn (465539719/2500000000) (236672451/1250000000) hp10 hs10 (by norm_num)
  have hS10 : (550509451/2000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (3019535743/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (178488571/2500000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (972562787/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1048587/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4233825/16777216) := rpow_mid 11 (by norm_num) rp28 rp29 h1 h2
  have hx11r : (137343048592382228501/4096000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (13737542017866977727/409600000000000000) := imul_nn (137343048592382228501/4096000000000000000) (13737542017866977727/409600000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (1108915/524288) (1113165/524288) hx11r (by norm_num)
  have hd11 := dtrig _ (1085/512) (2125/524288) (by norm_num) hx11
  have hc11r : (-327958669/625000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2589059107/5000000000) := cos_encl2 _ (1085/512) (isub (-327958669/625000000) (-2589059107/5000000000) (imul_py (-1303187467/2500000000) (-104254141/200000000) pt152.1 hd11.1 (by norm_num)) (imul_px (-8647209/2500000000) (8647209/2500000000) pt152.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (266021553/312500000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (4277507777/5000000000) := sin_encl2 _ (1085/512) (iadd (266021553/312500000) (4277507777/5000000000) (imul_nn (1066727197/1250000000) (4266943837/5000000000) pt152.2 hd11.1 (by norm_num)) (imul_nx (-528197/250000000) (528197/250000000) pt152.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-327958669/625000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-2589059107/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (266021553/312500000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (4277507777/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-331048873/2500000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-1294543133/10000000000) := imul_px (-331048873/2500000000) (-1294543133/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (2128194749/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (134931649/625000000) := imul_nn (2128194749/10000000000) (134931649/625000000) hp11 hs11 (by norm_num)
  have hS11 : (1428351763/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (172499261/1000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (2842149033/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (3131469171/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (3988577/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (2013743/8388608) := rpow_mid 12 (by norm_num) rp31 rp32 h1 h2
  have hx12r : (284653511453057427839/8192000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (14236030196640567997/409600000000000000) := imul_nn (284653511453057427839/8192000000000000000) (14236030196640567997/409600000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (3493659/1048576) (3502309/1048576) hx12r (by norm_num)
  have hd12 := dtrig _ (427/128) (4325/1048576) (by norm_num) hx12
  have hc12r : (-4909854861/5000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9803694933/10000000000) := cos_encl2 _ (427/128) (isub (-4909854861/5000000000) (-9803694933/10000000000) (imul_py (-9811744059/10000000000) (-2452915149/2500000000) pt153.1 hd12.1 (by norm_num)) (imul_nx (-7965663/10000000000) (7965663/10000000000) pt153.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-492926873/2500000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1890751211/10000000000) := sin_encl2 _ (427/128) (iadd (-492926873/2500000000) (-1890751211/10000000000) (imul_py (-965618783/5000000000) (-1931221137/10000000000) pt153.2 hd12.1 (by norm_num)) (imul_nx (-20234963/5000000000) (20234963/5000000000) pt153.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-4909854861/5000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-9803694933/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-492926873/2500000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-1890751211/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-589322201/2500000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-1165354017/5000000000) := imul_px (-589322201/2500000000) (-1165354017/5000000000) hp12 hc12 (by norm_num)
  have hi12 : (-236660967/5000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-56187859/1250000000) := imul_px (-236660967/5000000000) (-56187859/1250000000) hp12 hs12 (by norm_num)
  have hS12 : (-928937041/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-18928607/312500000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (2368827099/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (2681966299/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (952053/4194304) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (961641/4194304) := rpow_mid 13 (by norm_num) rp34 rp35 h1 h2
  have hx13r : (293822643745183997247/8192000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (1469459486890226147/40960000000000000) := imul_nn (293822643745183997247/8192000000000000000) (1469459486890226147/40960000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (1166827/262144) (1169173/262144) hx13r (by norm_num)
  have hd13 := dtrig _ (9125/2048) (1173/262144) (by norm_num) hx13
  have hc13r : (-1291682537/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2496782033/10000000000) := cos_encl2 _ (9125/2048) (isub (-1291682537/5000000000) (-2496782033/10000000000) (imul_py (-2540086269/10000000000) (-1270030419/5000000000) pt154.1 hd13.1 (by norm_num)) (imul_nx (-8655761/2000000000) (8655761/2000000000) pt154.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-9683385501/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9660556727/10000000000) := sin_encl2 _ (9125/2048) (iadd (-9683385501/10000000000) (-9660556727/10000000000) (imul_py (-9672019529/10000000000) (-9671922699/10000000000) pt154.2 hd13.1 (by norm_num)) (imul_nx (-2841493/2500000000) (2841493/2500000000) pt154.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-1291682537/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-2496782033/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-9683385501/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-9660556727/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-59229607/1000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-566737371/10000000000) := imul_px (-59229607/1000000000) (-566737371/10000000000) hp13 hc13 (by norm_num)
  have hi13 : (-2220139627/10000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-1096410991/5000000000) := imul_px (-2220139627/10000000000) (-1096410991/5000000000) hp13 hs13 (by norm_num)
  have hS13 : (-1521233111/10000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-234490559/2000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (9292967/625000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (489144317/10000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (912125/4194304) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (3686311/16777216) := rpow_mid 14 (by norm_num) rp37 rp38 h1 h2
  have hx14r : (3778899178491364987/102400000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (1889894930171366851/51200000000000000) := imul_nn (3778899178491364987/102400000000000000) (1889894930171366851/51200000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (5753859/1048576) (5763069/1048576) hx14r (by norm_num)
  have hd14 := dtrig _ (11247/2048) (4605/1048576) (by norm_num) hx14
  have hc14r : (3498289431/5000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (3529565593/5000000000) := cos_encl2 _ (11247/2048) (isub (3498289431/5000000000) (3529565593/5000000000) (imul_nn (7027821137/10000000000) (7027888911/10000000000) pt155.1 hd14.1 (by norm_num)) (imul_nx (-1249691/400000000) (1249691/400000000) pt155.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-1786212203/2500000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3541525933/5000000000) := sin_encl2 _ (11247/2048) (iadd (-1786212203/2500000000) (-3541525933/5000000000) (imul_py (-7113984641/10000000000) (-7113916037/10000000000) pt155.2 hd14.1 (by norm_num)) (imul_px (-30864171/10000000000) (30864171/10000000000) pt155.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (3498289431/5000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (3529565593/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-1786212203/2500000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-3541525933/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (760764419/5000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (1551041183/10000000000) := imul_nn (760764419/5000000000) (1551041183/10000000000) hp14 hc14 (by norm_num)
  have hi14 : (-1569875167/10000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-154033391/1000000000) := imul_px (-1569875167/10000000000) (-154033391/1000000000) hp14 hs14 (by norm_num)
  have hS14 : (295727/10000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (94647097/2500000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-284237539/2000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (-1051189593/10000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (1752919/8388608) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (1771563/8388608) := rpow_mid 15 (by norm_num) rp40 rp41 h1 h2
  have hx15r : (310215274686753896863/8192000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (60603201570780011/1600000000000000) := imul_nn (310215274686753896863/8192000000000000000) (60603201570780011/1600000000000000) hT hL15 (by norm_num)
  have hx15 := ared 6 (176981/1048576) (186539/1048576) hx15r (by norm_num)
  have hd15 := dtrig _ (355/2048) (4779/1048576) (by norm_num) hx15
  have hc15r : (984217933/1000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1232250367/1250000000) := cos_encl2 _ (355/2048) (isub (984217933/1000000000) (1232250367/1250000000) (imul_nn (9850039981/10000000000) (1970028457/2000000000) pt156.1 hd15.1 (by norm_num)) (imul_px (-7860651/10000000000) (7860651/10000000000) pt156.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (26247187/156250000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (221203011/1250000000) := sin_encl2 _ (355/2048) (iadd (26247187/156250000) (221203011/1250000000) (imul_nn (1724713071/10000000000) (344946197/2000000000) pt156.2 hd15.1 (by norm_num)) (imul_px (-44893103/10000000000) (44893103/10000000000) pt156.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (984217933/1000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (1232250367/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (26247187/156250000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (221203011/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (2056663411/10000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (1040939883/5000000000) := imul_nn (2056663411/10000000000) (1040939883/5000000000) hp15 hc15 (by norm_num)
  have hi15 : (351022283/10000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (37372119/1000000000) := imul_nn (351022283/10000000000) (37372119/1000000000) hp15 hs15 (by norm_num)
  have hS15 : (1028479569/5000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (1230234077/5000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-267541353/2500000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-677468403/10000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (3377441/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (3414223/16777216) := rpow_mid 16 (by norm_num) rp43 rp44 h1 h2
  have hx16r : (158804177949313033813/4096000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (3971040197429208201/102400000000000000) := imul_nn (158804177949313033813/4096000000000000000) (3971040197429208201/102400000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (1123481/1048576) (1133415/1048576) hx16r (by norm_num)
  have hd16 := dtrig _ (551/512) (4967/1048576) (by norm_num) hx16
  have hc16r : (1176316631/2500000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (4788703161/10000000000) := cos_encl2 _ (551/512) (isub (1176316631/2500000000) (4788703161/10000000000) (imul_nn (4746958213/10000000000) (296688217/625000000) pt157.1 hd16.1 (by norm_num)) (imul_px (-41691689/10000000000) (41691689/10000000000) pt157.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (548680349/625000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (2205989143/2500000000) := sin_encl2 _ (551/512) (iadd (548680349/625000000) (2205989143/2500000000) (imul_nn (1760274341/2000000000) (8801470451/10000000000) pt157.2 hd16.1 (by norm_num)) (imul_px (-22486121/10000000000) (22486121/10000000000) pt157.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (1176316631/2500000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (4788703161/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (548680349/625000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (2205989143/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (473611357/5000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (974518089/10000000000) := imul_nn (473611357/5000000000) (974518089/10000000000) hp16 hc16 (by norm_num)
  have hi16 : (1767287737/10000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (22446331/125000000) := imul_nn (1767287737/10000000000) (22446331/125000000) hp16 hs16 (by norm_num)
  have hS16 : (751045463/2500000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (3434986243/10000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (27884893/400000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (1118238077/10000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (815279/4194304) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (3297413/16777216) := rpow_mid 17 (by norm_num) rp46 rp47 h1 h2
  have hx17r : (81138272050391007907/2048000000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (16231479248103188919/409600000000000000) := imul_nn (81138272050391007907/2048000000000000000) (16231479248103188919/409600000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (503087/262144) (505553/262144) hx17r (by norm_num)
  have hd17 := dtrig _ (985/512) (1233/262144) (by norm_num) hx17
  have hc17r : (-3501576657/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3413269411/10000000000) := cos_encl2 _ (985/512) (isub (-3501576657/10000000000) (-3413269411/10000000000) (imul_py (-3457442157/10000000000) (-3457403911/10000000000) pt158.1 hd17.1 (by norm_num)) (imul_px (-88269/20000000) (88269/20000000) pt158.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (9366922053/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (4699775079/5000000000) := sin_encl2 _ (985/512) (iadd (9366922053/10000000000) (4699775079/5000000000) (imul_nn (586449013/625000000) (9383288003/10000000000) pt158.2 hd17.1 (by norm_num)) (imul_nx (-3252431/2000000000) (3252431/2000000000) pt158.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (-3501576657/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-3413269411/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (9366922053/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (4699775079/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (-137640767/2000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-663463323/10000000000) := imul_px (-137640767/2000000000) (-663463323/10000000000) hp17 hc17 (by norm_num)
  have hi17 : (1820720397/10000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (369479643/2000000000) := imul_nn (1820720397/10000000000) (369479643/2000000000) hp17 hs17 (by norm_num)
  have hS17 : (2315978017/10000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (69288073/250000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (1258921361/5000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (741409073/2500000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (3155115/16777216) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (99717/524288) := rpow_mid 18 (by norm_num) rp49 rp50 h1 h2
  have hx18r : (41387594497771449359/1024000000000000000) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (827946990049612837/20480000000000000) := imul_nn (41387594497771449359/1024000000000000000) (827946990049612837/20480000000000000) hT hL18 (by norm_num)
  have hx18 := ared 6 (2850337/1048576) (2860511/1048576) hx18r (by norm_num)
  have hd18 := dtrig _ (5577/2048) (5087/1048576) (by norm_num) hx18
  have hc18r : (-9156919433/10000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9117385739/10000000000) := cos_encl2 _ (5577/2048) (isub (-9156919433/10000000000) (-9117385739/10000000000) (imul_py (-9137206349/10000000000) (-9137098823/10000000000) pt159.1 hd18.1 (by norm_num)) (imul_px (-4928271/2500000000) (4928271/2500000000) pt159.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18r : (4019054077/10000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (410775731/1000000000) := sin_encl2 _ (5577/2048) (iadd (4019054077/10000000000) (410775731/1000000000) (imul_nn (507922723/1250000000) (4063429603/10000000000) pt159.2 hd18.1 (by norm_num)) (imul_nx (-44327707/10000000000) (44327707/10000000000) pt159.1 hd18.2 (by norm_num)) (by norm_num))
  have hc18 : (-9156919433/10000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-9117385739/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc18r; exact hc18r
  have hs18 : (4019054077/10000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (410775731/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs18r; exact hs18r
  have hr18 : (-870800529/5000000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-1714611083/10000000000) := imul_px (-870800529/5000000000) (-1714611083/10000000000) hp18 hc18 (by norm_num)
  have hi18 : (151164267/2000000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (390637623/5000000000) := imul_nn (151164267/2000000000) (390637623/5000000000) hp18 hs18 (by norm_num)
  have hS18 : (574376959/10000000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (1056911837/10000000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (3273664057/10000000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (1873455769/5000000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (3058019/16777216) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (3093399/16777216) := rpow_mid 19 (by norm_num) rp52 rp53 h1 h2
  have hx19r : (337294318380345406947/8192000000000000000) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (2108586363956208493/51200000000000000) := imul_nn (337294318380345406947/8192000000000000000) (2108586363956208493/51200000000000000) hT hL19 (by norm_num)
  have hx19 := ared 6 (910821/262144) (913435/262144) hx19r (by norm_num)
  have hd19 := dtrig _ (3563/1024) (1307/262144) (by norm_num) hx19
  have hc19r : (-9451058901/10000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2354471277/2500000000) := cos_encl2 _ (3563/1024) (isub (-9451058901/10000000000) (-2354471277/2500000000) (imul_py (-9434530637/10000000000) (-2358603343/2500000000) pt160.1 hd19.1 (by norm_num)) (imul_nx (-2066033/1250000000) (2066033/1250000000) pt160.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19r : (-3362100109/10000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1633990681/5000000000) := sin_encl2 _ (3563/1024) (iadd (-3362100109/10000000000) (-1633990681/5000000000) (imul_py (-1657530669/5000000000) (-3315020133/10000000000) pt160.2 hd19.1 (by norm_num)) (imul_nx (-47038771/10000000000) (47038771/10000000000) pt160.1 hd19.2 (by norm_num)) (by norm_num))
  have hc19 : (-9451058901/10000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-2354471277/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc19r; exact hc19r
  have hs19 : (-3362100109/10000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-1633990681/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs19r; exact hs19r
  have hr19 : (-348519041/2000000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-1716618037/10000000000) := imul_px (-348519041/2000000000) (-1716618037/10000000000) hp19 hc19 (by norm_num)
  have hi19 : (-77488401/1250000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-595661943/10000000000) := imul_px (-77488401/1250000000) (-595661943/10000000000) hp19 hs19 (by norm_num)
  have hS19 : (-584109123/5000000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (-3298531/50000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (2653756849/10000000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (630249919/2000000000) := SI_step 18 hI18 hi19 (by norm_num)
  have hL20 := logb20
  have hp20 : (742167/4194304) ≤ (((20:ℕ)):ℝ)^(-σ) ∧ (((20:ℕ)):ℝ)^(-σ) ≤ (93863/524288) := rpow_mid 20 (by norm_num) rp55 rp56 h1 h2
  have hx20r : (343170119132322422097/8192000000000000000) ≤ t * Real.log (((20:ℕ)):ℝ) ∧ t * Real.log (((20:ℕ)):ℝ) ≤ (17162550195195947623/409600000000000000) := imul_nn (343170119132322422097/8192000000000000000) (17162550195195947623/409600000000000000) hT hL20 (by norm_num)
  have hx20 := ared 6 (2197693/524288) (2202947/524288) hx20r (by norm_num)
  have hd20 := dtrig _ (8595/2048) (2627/524288) (by norm_num) hx20
  have hc20r : (-198970497/400000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2443508437/5000000000) := cos_encl2 _ (8595/2048) (isub (-198970497/400000000) (-2443508437/5000000000) (imul_py (-2465335299/5000000000) (-4930608701/10000000000) pt161.1 hd20.1 (by norm_num)) (imul_nx (-43591827/10000000000) (43591827/10000000000) pt161.2 hd20.2 (by norm_num)) (by norm_num))
  have hs20r : (-1744923743/2000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8675098217/10000000000) := sin_encl2 _ (8595/2048) (iadd (-1744923743/2000000000) (-8675098217/10000000000) (imul_py (-543744567/625000000) (-434990193/500000000) pt161.2 hd20.1 (by norm_num)) (imul_nx (-24705643/10000000000) (24705643/10000000000) pt161.1 hd20.2 (by norm_num)) (by norm_num))
  have hc20 : (-198970497/400000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ≤ (-2443508437/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc20r; exact hc20r
  have hs20 : (-1744923743/2000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ≤ (-8675098217/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs20r; exact hs20r
  have hr20 : (-44526977/500000000) ≤ rr 20 σ t ∧ rr 20 σ t ≤ (-17294801/200000000) := imul_px (-44526977/500000000) (-17294801/200000000) hp20 hc20 (by norm_num)
  have hi20 : (-1561963819/10000000000) ≤ ii 20 σ t ∧ ii 20 σ t ≤ (-383756853/2500000000) := imul_px (-1561963819/10000000000) (-383756853/2500000000) hp20 hs20 (by norm_num)
  have hS20 : (-1029378893/5000000000) ≤ SR 20 σ t ∧ SR 20 σ t ≤ (-1219557/8000000) := SR_step 19 hS19 hr20 (by norm_num)
  have hI20 : (109179303/1000000000) ≤ SI 20 σ t ∧ SI 20 σ t ≤ (1616222183/10000000000) := SI_step 19 hI19 hi20 (by norm_num)
  have hL21 := logb21
  have hp21 : (2886101/16777216) ≤ (((21:ℕ)):ℝ)^(-σ) ∧ (((21:ℕ)):ℝ)^(-σ) ≤ (1460317/8388608) := rpow_mid 21 (by norm_num) rp58 rp59 h1 h2
  have hx21r : (348759178808423365993/8192000000000000000) ≤ t * Real.log (((21:ℕ)):ℝ) ∧ t * Real.log (((21:ℕ)):ℝ) ≤ (109012931535766433/2560000000000000) := imul_nn (348759178808423365993/8192000000000000000) (109012931535766433/2560000000000000) hT hL21 (by norm_num)
  have hx21 := ared 6 (2555243/524288) (2560661/524288) hx21r (by norm_num)
  have hd21 := dtrig _ (1249/256) (2709/524288) (by norm_num) hx21
  have hc21r : (803255269/5000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (341688683/2000000000) := cos_encl2 _ (1249/256) (isub (803255269/5000000000) (341688683/2000000000) (imul_nn (1657465913/10000000000) (41437201/250000000) pt162.1 hd21.1 (by norm_num)) (imul_nx (-407643/80000000) (407643/80000000) pt162.2 hd21.2 (by norm_num)) (by norm_num))
  have hs21r : (-616890269/625000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9852984151/10000000000) := sin_encl2 _ (1249/256) (iadd (-616890269/625000000) (-9852984151/10000000000) (imul_py (-197233601/200000000) (-1972309681/2000000000) pt162.2 hd21.1 (by norm_num)) (imul_px (-4282127/5000000000) (4282127/5000000000) pt162.1 hd21.2 (by norm_num)) (by norm_num))
  have hc21 : (803255269/5000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ≤ (341688683/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc21r; exact hc21r
  have hs21 : (-616890269/625000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ≤ (-9852984151/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs21r; exact hs21r
  have hr21 : (55272003/2000000000) ≤ rr 21 σ t ∧ rr 21 σ t ≤ (297411557/10000000000) := imul_nn (55272003/2000000000) (297411557/10000000000) hp21 hc21 (by norm_num)
  have hi21 : (-343649043/2000000000) ≤ ii 21 σ t ∧ ii 21 σ t ≤ (-1694959843/10000000000) := imul_px (-343649043/2000000000) (-1694959843/10000000000) hp21 hs21 (by norm_num)
  have hS21 : (-1782397771/10000000000) ≤ SR 21 σ t ∧ SR 21 σ t ≤ (-1227034693/10000000000) := SR_step 20 hS20 hr21 (by norm_num)
  have hI21 : (-125290437/2000000000) ≤ SI 21 σ t ∧ SI 21 σ t ≤ (-3936883/500000000) := SI_step 20 hI20 hi21 (by norm_num)
  have hL22 := logb22
  have hp22 : (2809515/16777216) ≤ (((22:ℕ)):ℝ)^(-σ) ∧ (((22:ℕ)):ℝ)^(-σ) ≤ (2843649/16777216) := rpow_mid 22 (by norm_num) rp167 rp168 h1 h2
  have hx22r : (354088186159447149269/8192000000000000000) ≤ t * Real.log (((22:ℕ)):ℝ) ∧ t * Real.log (((22:ℕ)):ℝ) ≤ (17708582215294931277/409600000000000000) := imul_nn (354088186159447149269/8192000000000000000) (17708582215294931277/409600000000000000) hT hL22 (by norm_num)
  have hx22 := ared 6 (5792899/1048576) (5803901/1048576) hx22r (by norm_num)
  have hd22 := dtrig _ (11325/2048) (5501/1048576) (by norm_num) hx22
  have hc22r : (1451535827/2000000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (7329559879/10000000000) := cos_encl2 _ (11325/2048) (isub (1451535827/2000000000) (7329559879/10000000000) (imul_nn (3646784661/5000000000) (1823417423/2500000000) pt163.1 hd22.1 (by norm_num)) (imul_nx (-35890187/10000000000) (35890187/10000000000) pt163.2 hd22.2 (by norm_num)) (by norm_num))
  have hs22r : (-1719872613/2500000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1700717189/2500000000) := sin_encl2 _ (11325/2048) (iadd (-1719872613/2500000000) (-1700717189/2500000000) (imul_py (-1710306669/2500000000) (-1710283133/2500000000) pt163.2 hd22.1 (by norm_num)) (imul_px (-1195743/312500000) (1195743/312500000) pt163.1 hd22.2 (by norm_num)) (by norm_num))
  have hc22 : (1451535827/2000000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ≤ (7329559879/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc22r; exact hc22r
  have hs22 : (-1719872613/2500000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ≤ (-1700717189/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs22r; exact hs22r
  have hr22 : (1215371989/10000000000) ≤ rr 22 σ t ∧ rr 22 σ t ≤ (1242321469/10000000000) := imul_nn (1215371989/10000000000) (1242321469/10000000000) hp22 hc22 (by norm_num)
  have hi22 : (-291509273/2500000000) ≤ ii 22 σ t ∧ ii 22 σ t ≤ (-569604689/5000000000) := imul_px (-291509273/2500000000) (-569604689/5000000000) hp22 hs22 (by norm_num)
  have hS22 : (-283512891/5000000000) ≤ SR 22 σ t ∧ SR 22 σ t ≤ (1910847/1250000000) := SR_step 21 hS21 hr22 (by norm_num)
  have hI22 : (-1792489277/10000000000) ≤ SI 22 σ t ∧ SI 22 σ t ≤ (-608973519/5000000000) := SI_step 21 hI21 hi22 (by norm_num)
  have e1 := imul_nx (-6508823/10000000000) (241428947/10000000000) hM hS22 (by norm_num)
  have e2 := imul_px (-6267804607/2500000000) (-17031187383/10000000000) hT hI22 (by norm_num)
  have e3 := icmul (13369091879/5000000000) (13665536159/5000000000) (((22:ℕ)):ℝ) (by positivity) hr22 (by norm_num)
  have hPR : (1660456507/10000000000) ≤ PRe 22 σ t ∧ PRe 22 σ t ≤ (5270656941/5000000000) := iadd (1660456507/10000000000) (5270656941/5000000000) (iadd (-25077727251/10000000000) (-4197439609/2500000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-7930885511/10000000000) (21381333/1000000000) hT hS22 (by norm_num)
  have f2 := imul_nx (256910703/5000000000) (30528333/400000000) hM hI22 (by norm_num)
  have f3 := icmul (-3206602003/1250000000) (-6265651579/2500000000) (((22:ℕ)):ℝ) (by positivity) hi22 (by norm_num)
  have hPI : (102303203/62500000) ≤ PIm 22 σ t ∧ PIm 22 σ t ≤ (6338201987/2500000000) := isub (102303203/62500000) (6338201987/2500000000) (isub (-2173523459/2500000000) (-75002019/2500000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (147/256) ≤ σ ∧ σ ≤ (37/64) := ⟨h1, h2⟩
  have h2s : (19/128) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (5/32) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-132239297/2500000000) (-512735057/10000000000) hM hr22 (by norm_num)
  have u2 := imul_px (-16309146729/10000000000) (-15930157699/10000000000) hT hi22 (by norm_num)
  have hY := iadd (-16838103917/10000000000) (-4110723189/2500000000) u1 u2 (by norm_num)
  have v1 := imul_nn (4248794783/2500000000) (3475224461/2000000000) hT hr22 (by norm_num)
  have v2 := imul_nx (120150989/2500000000) (496476731/10000000000) hM hi22 (by norm_num)
  have hYI := isub (16498702401/10000000000) (16895518349/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-615386963/2500000000) (-2422485351/10000000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-979385939837/5000000000) (-78312437731/400000000) hm hsq (by norm_num)
  have hwi := imul_nn (20756788253/10000000000) (4370880127/2000000000) hT h2s (by norm_num)
  have g1 := imul_py (-2433424359/100000000) (-237946858021/10000000000) hw hr22 (by norm_num)
  have g2 := imul_px (-2548304177/10000000000) (-2364632783/10000000000) hwi hi22 (by norm_num)
  have hZ := iadd (-245890740077/10000000000) (-60077872701/2500000000) g1 g2 (by norm_num)
  have g3 := imul_nn (1261360951/5000000000) (2715019111/10000000000) hwi hr22 (by norm_num)
  have g4 := imul_nx (55758914673/2500000000) (228400066647/10000000000) hw hi22 (by norm_num)
  have hZI := isub (-45175468949/2000000000) (-220320639581/10000000000) g3 g4 (by norm_num)
  have hPR2 : (4475249283/5000000000) ≤ PRe2 22 σ t ∧ PRe2 22 σ t ≤ (18050095043/10000000000) := PRe2_encl 22 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (3532578651/5000000000) ≤ PIm2 22 σ t ∧ PIm2 22 σ t ≤ (16268908871/10000000000) := PIm2_encl 22 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (4475249283/5000000000)^2 ≤ PRe2 22 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (3532578651/5000000000)^2 ≤ PIm2 22 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 22 σ t (147/256) (37/64) (28645/2048) (2843649/16777216) (4475249283/5000000000) (3532578651/5000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp22.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile6 (σ t : ℝ) (h1 : (9/16) ≤ σ) (h2 : σ ≤ (145/256)) (h3 : (28645/2048) ≤ t) (h4 : t ≤ (114607/8192)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (28645/2048) ≤ t ∧ t ≤ (114607/8192) := ⟨h3, h4⟩
  have hM : (-7/16) ≤ σ - 1 ∧ σ - 1 ≤ (-111/256) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11329599/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11360321/16777216) := rpow_mid 2 (by norm_num) rp170 rp171 h1 h2
  have hx2r : (1985520098711295603/204800000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (39719759461267751119/4096000000000000000) := imul_nn (1985520098711295603/204800000000000000) (39719759461267751119/4096000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (447183/131072) (447537/131072) hx2r (by norm_num)
  have hd2 := dtrig _ (3495/1024) (177/131072) (by norm_num) hx2
  have hc2r : (-4818668271/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9630084997/10000000000) := cos_encl2 _ (3495/1024) (isub (-4818668271/5000000000) (-9630084997/10000000000) (imul_py (-4816857581/5000000000) (-9633706377/10000000000) pt169.1 hd2.1 (by norm_num)) (imul_nx (-181069/500000000) (181069/500000000) pt169.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-2694712621/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-133434569/500000000) := sin_encl2 _ (3495/1024) (iadd (-2694712621/10000000000) (-133434569/500000000) (imul_py (-335212903/1250000000) (-2681700777/10000000000) pt169.2 hd2.1 (by norm_num)) (imul_nx (-13009397/10000000000) (13009397/10000000000) pt169.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-4818668271/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-9630084997/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-2694712621/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-133434569/500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-6525709433/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-406447803/625000000) := imul_px (-6525709433/10000000000) (-406447803/625000000) hp2 hc2 (by norm_num)
  have hi2 : (-1824665093/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-360431709/2000000000) := imul_px (-1824665093/10000000000) (-360431709/2000000000) hp2 hs2 (by norm_num)
  have hS2 : (3474290567/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (218552197/625000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-1824665093/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-360431709/2000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (4502413/8388608) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4521779/8388608) := rpow_mid 3 (by norm_num) rp173 rp174 h1 h2
  have hx3r : (3146974900887131381/204800000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (125908658567487968393/8192000000000000000) := imul_nn (3146974900887131381/204800000000000000) (125908658567487968393/8192000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (2935715/1048576) (2939997/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (2869/1024) (2141/1048576) (by norm_num) hx3
  have hc3r : (-9434903327/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9421271641/10000000000) := cos_encl2 _ (2869/1024) (isub (-9434903327/10000000000) (-9421271641/10000000000) (imul_py (-9428097311/10000000000) (-9428077657/10000000000) pt172.1 hd3.1 (by norm_num)) (imul_px (-13293/19531250) (13293/19531250) pt172.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (828514109/2500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (83814107/250000000) := sin_encl2 _ (2869/1024) (iadd (828514109/2500000000) (83814107/250000000) (imul_nn (3333306883/10000000000) (3333313833/10000000000) pt172.2 hd3.1 (by norm_num)) (imul_nx (-19250447/10000000000) (19250447/10000000000) pt172.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-9434903327/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-9421271641/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (828514109/2500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (83814107/250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-2542886003/5000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-5056673993/10000000000) := imul_px (-2542886003/5000000000) (-5056673993/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (222343963/1250000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (1807159753/10000000000) := imul_nn (222343963/1250000000) (1807159753/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (-1611481439/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-1559838841/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (-45913389/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (625151/1250000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (3825421/8388608) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (3846195/8388608) := rpow_mid 4 (by norm_num) rp176 rp177 h1 h2
  have hx4r : (3971040197425255191/204800000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (7943951892248461673/409600000000000000) := imul_nn (3971040197425255191/204800000000000000) (7943951892248461673/409600000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (283167/524288) (285665/524288) hx4r (by norm_num)
  have hd4 := dtrig _ (1111/2048) (1249/524288) (by norm_num) hx4
  have hc4r : (8551984357/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (1715321251/2000000000) := cos_encl2 _ (1111/2048) (isub (8551984357/10000000000) (1715321251/2000000000) (imul_nn (4282141577/5000000000) (4282153729/5000000000) pt175.1 hd4.1 (by norm_num)) (imul_px (-12298797/10000000000) (12298797/10000000000) pt175.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (5142202057/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (64787773/125000000) := sin_encl2 _ (1111/2048) (iadd (5142202057/10000000000) (64787773/125000000) (imul_nn (5162604623/10000000000) (2581309637/5000000000) pt175.2 hd4.1 (by norm_num)) (imul_px (-10201283/5000000000) (10201283/5000000000) pt175.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (8551984357/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (1715321251/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (5142202057/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (64787773/125000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (194996241/500000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (3932392609/10000000000) := imul_nn (194996241/500000000) (3932392609/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (2344976393/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (2376426779/10000000000) := imul_nn (2344976393/10000000000) (2376426779/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (2288443381/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (296569221/1250000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (574765751/2500000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (2381427987/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (3371233/8388608) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (6784993/16777216) := rpow_mid 5 (by norm_num) rp179 rp180 h1 h2
  have hx5r : (9220469800329613743/409600000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (18445285083043689893/819200000000000000) := imul_nn (9220469800329613743/409600000000000000) (18445285083043689893/819200000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (479901/131072) (480611/131072) hx5r (by norm_num)
  have hd5 := dtrig _ (469/128) (355/131072) (by norm_num) hx5
  have hc5r : (-8679408851/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8652345691/10000000000) := cos_encl2 _ (469/128) (isub (-8679408851/10000000000) (-8652345691/10000000000) (imul_py (-2166473291/2500000000) (-4332930689/5000000000) pt178.1 hd5.1 (by norm_num)) (imul_nx (-13515687/10000000000) (13515687/10000000000) pt178.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-1253422753/2500000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4966730689/10000000000) := sin_encl2 _ (469/128) (iadd (-1253422753/2500000000) (-4966730689/10000000000) (imul_py (-4990220003/10000000000) (-2495100849/5000000000) pt178.2 hd5.1 (by norm_num)) (imul_nx (-23471009/10000000000) (23471009/10000000000) pt178.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-8679408851/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-8652345691/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-1253422753/2500000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-4966730689/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-3510101337/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-3477224507/10000000000) := imul_px (-3510101337/10000000000) (-3477224507/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (-63363199/312500000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-1996041107/10000000000) := imul_px (-63363199/312500000) (-1996041107/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (-305414489/2500000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-1104670739/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (67860159/2500000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (602167/15625000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (3040465/8388608) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6123645/16777216) := rpow_mid 6 (by norm_num) rp182 rp183 h1 h2
  have hx6r : (10264989999202176209/409600000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (41069635497984339923/1638400000000000000) := imul_nn (10264989999202176209/409600000000000000) (41069635497984339923/1638400000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (6513069/1048576) (6519379/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (12727/2048) (3155/1048576) (by norm_num) hx6
  have hc6r : (9974207111/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (1995678193/2000000000) := cos_encl2 _ (12727/2048) (isub (9974207111/10000000000) (1995678193/2000000000) (imul_nn (4988138229/5000000000) (4988160809/5000000000) pt181.1 hd6.1 (by norm_num)) (imul_nx (-2069347/10000000000) (2069347/10000000000) pt181.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-35888611/500000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-657734743/10000000000) := sin_encl2 _ (12727/2048) (iadd (-35888611/500000000) (-657734743/10000000000) (imul_py (-687755039/10000000000) (-171937981/2500000000) pt181.2 hd6.1 (by norm_num)) (imul_px (-30017181/10000000000) (30017181/10000000000) pt181.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (9974207111/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (1995678193/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-35888611/500000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-657734743/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (3615168049/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (1821044801/5000000000) := imul_nn (3615168049/10000000000) (1821044801/5000000000) hp6 hc6 (by norm_num)
  have hi6 : (-261985199/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-238397057/10000000000) := imul_px (-261985199/10000000000) (-238397057/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (2393510093/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (2537418863/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (9455437/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (146989823/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (2786255/8388608) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (5615035/16777216) := rpow_mid 7 (by norm_num) rp185 rp186 h1 h2
  have hx7r : (11148119243932537291/409600000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (55753731113221092957/2048000000000000000) := imul_nn (11148119243932537291/409600000000000000) (55753731113221092957/2048000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (2185273/1048576) (2192327/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (4275/2048) (3527/1048576) (by norm_num) hx7
  have hc7r : (-993713157/2000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1227511159/2500000000) := cos_encl2 _ (4275/2048) (isub (-993713157/2000000000) (-1227511159/2500000000) (imul_py (-2469659591/5000000000) (-4939291239/10000000000) pt184.1 hd7.1 (by norm_num)) (imul_px (-29246603/10000000000) (29246603/10000000000) pt184.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (216958567/250000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (8711619751/10000000000) := sin_encl2 _ (4275/2048) (iadd (216958567/250000000) (8711619751/10000000000) (imul_nn (8694956621/10000000000) (869500581/1000000000) pt184.2 hd7.1 (by norm_num)) (imul_nx (-16613941/10000000000) (16613941/10000000000) pt184.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-993713157/2000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-1227511159/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (216958567/250000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (8711619751/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-831445181/5000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-1630858947/10000000000) := imul_px (-831445181/5000000000) (-1630858947/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (2882489643/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (2915623773/10000000000) := imul_nn (2882489643/10000000000) (2915623773/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (730619731/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (226639979/2500000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (72298627/250000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (765653399/2500000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (1291647/4194304) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (1302183/4194304) := rpow_mid 8 (by norm_num) rp188 rp189 h1 h2
  have hx8r : (11913120592278423829/409600000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (238318556767403079289/8192000000000000000) := imul_nn (11913120592278423829/409600000000000000) (238318556767403079289/8192000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (1035999/262144) (1037857/262144) hx8r (by norm_num)
  have hd8 := dtrig _ (8101/2048) (929/262144) (by norm_num) hx8
  have hc8r : (-6891913161/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-213760653/312500000) := cos_encl2 _ (8101/2048) (isub (-6891913161/10000000000) (-213760653/312500000) (imul_py (-6866148587/10000000000) (-686610547/1000000000) pt187.1 hd8.1 (by norm_num)) (imul_nx (-12882287/5000000000) (12882287/5000000000) pt187.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-1823636519/2500000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-226432349/312500000) := sin_encl2 _ (8101/2048) (iadd (-1823636519/2500000000) (-226432349/312500000) (imul_py (-7270213449/10000000000) (-1454033559/2000000000) pt187.2 hd8.1 (by norm_num)) (imul_nx (-24332627/10000000000) (24332627/10000000000) pt187.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-6891913161/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-213760653/312500000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-1823636519/2500000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-226432349/312500000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-427939041/2000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-1053250527/5000000000) := imul_px (-427939041/2000000000) (-1053250527/5000000000) hp8 hc8 (by norm_num)
  have hi8 : (-28308731/125000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-1115687043/5000000000) := imul_px (-28308731/125000000) (-1115687043/5000000000) hp8 hs8 (by norm_num)
  have hS8 : (-704537737/5000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-599970569/5000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (3136233/50000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (83123951/1000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (4833155/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (4874821/16777216) := rpow_mid 9 (by norm_num) rp191 rp192 h1 h2
  have hx9r : (3146974900888460509/102400000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (251817317134874280377/8192000000000000000) := imul_nn (3146974900888460509/102400000000000000) (251817317134874280377/8192000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (5871367/1048576) (5879033/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (11475/2048) (3833/1048576) (by norm_num) hx9
  have hc9r : (7751692281/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (779772343/1000000000) := cos_encl2 _ (11475/2048) (isub (7751692281/10000000000) (779772343/1000000000) (imul_nn (7774681883/10000000000) (1943683457/2500000000) pt190.1 hd9.1 (by norm_num)) (imul_nx (-11494801/5000000000) (11494801/5000000000) pt190.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-6317578467/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6260696399/10000000000) := sin_encl2 _ (11475/2048) (iadd (-6317578467/10000000000) (-6260696399/10000000000) (imul_py (-6289158443/10000000000) (-6289116423/10000000000) pt190.2 hd9.1 (by norm_num)) (imul_px (-3552503/1250000000) (3552503/1250000000) pt190.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (7751692281/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (779772343/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-6317578467/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-6260696399/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (2233095783/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (2265721913/10000000000) := imul_nn (2233095783/10000000000) (2265721913/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (-1835648071/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-360714389/2000000000) := imul_px (-1835648071/10000000000) (-360714389/2000000000) hp9 hs9 (by norm_num)
  have hS9 : (824020309/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (42631231/400000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-1208401471/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-194466487/2000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (4553165/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (1148577/4194304) := rpow_mid 10 (by norm_num) rp194 rp195 h1 h2
  have hx10r : (1319150999775752719/40960000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (131946184876435429683/4096000000000000000) := imul_nn (1319150999775752719/40960000000000000) (131946184876435429683/4096000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (828275/1048576) (836749/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (813/1024) (4237/1048576) (by norm_num) hx10
  have hc10r : (6981500207/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (7039188151/10000000000) := cos_encl2 _ (813/1024) (isub (6981500207/10000000000) (7039188151/10000000000) (imul_nn (7010315563/10000000000) (1402074559/2000000000) pt193.1 hd10.1 (by norm_num)) (imul_px (-7203839/2500000000) (7203839/2500000000) pt193.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (1420572221/2000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (3579786603/5000000000) := sin_encl2 _ (813/1024) (iadd (1420572221/2000000000) (3579786603/5000000000) (imul_nn (3565594023/5000000000) (1426249253/2000000000) pt193.2 hd10.1 (by norm_num)) (imul_px (-28326941/10000000000) (28326941/10000000000) pt193.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (6981500207/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (7039188151/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (1420572221/2000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (3579786603/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (947353911/5000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (48190651/250000000) := imul_nn (947353911/5000000000) (48190651/250000000) hp10 hc10 (by norm_num)
  have hi10 : (1927643929/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (245074067/1250000000) := imul_nn (1927643929/10000000000) (245074067/1250000000) hp10 hs10 (by norm_num)
  have hS10 : (2718728131/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (598681363/2000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (359621229/5000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (988260101/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (4313883/16777216) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4354485/16777216) := rpow_mid 11 (by norm_num) rp197 rp198 h1 h2
  have hx11r : (6868771008928249693/204800000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (274815583529705134641/8192000000000000000) := imul_nn (6868771008928249693/204800000000000000) (274815583529705134641/8192000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (2226117/1048576) (2234427/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (1089/512) (4155/1048576) (by norm_num) hx11
  have hc11r : (-5312914379/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-5245566389/10000000000) := cos_encl2 _ (1089/512) (isub (-5312914379/10000000000) (-5245566389/10000000000) (imul_py (-1319815277/2500000000) (-263960983/500000000) pt196.1 hd11.1 (by norm_num)) (imul_px (-33653271/10000000000) (33653271/10000000000) pt196.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (8471917209/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (16628559/19531250) := sin_encl2 _ (1089/512) (iadd (8471917209/10000000000) (16628559/19531250) (imul_nn (849283637/1000000000) (8492903047/10000000000) pt196.2 hd11.1 (by norm_num)) (imul_nx (-20919161/10000000000) (20919161/10000000000) pt196.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-5312914379/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-5245566389/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (8471917209/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (16628559/19531250) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-1378953813/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-1348779181/10000000000) := imul_px (-1378953813/10000000000) (-1348779181/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (435672517/2000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (2209741539/10000000000) := imul_nn (435672517/2000000000) (2209741539/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (669887159/5000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (822313817/5000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (2897605043/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (79950041/250000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (64163/262144) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (4146491/16777216) := rpow_mid 12 (by norm_num) rp200 rp201 h1 h2
  have hx12r : (14236030196630083927/409600000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (284787696412355660051/8192000000000000000) := imul_nn (14236030196630083927/409600000000000000) (284787696412355660051/8192000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (3502247/1048576) (3511129/1048576) hx12r (by norm_num)
  have hd12 := dtrig _ (6849/2048) (4441/1048576) (by norm_num) hx12
  have hc12r : (-49019497/50000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-305836363/312500000) := cos_encl2 _ (6849/2048) (isub (-49019497/50000000) (-305836363/312500000) (imul_py (-1959075087/2000000000) (-9795287581/10000000000) pt199.1 hd12.1 (by norm_num)) (imul_nx (-1704793/2000000000) (1704793/2000000000) pt199.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-82164051/400000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1971111149/10000000000) := sin_encl2 _ (6849/2048) (iadd (-82164051/400000000) (-1971111149/10000000000) (imul_py (-1006307619/5000000000) (-1006298593/5000000000) pt199.2 hd12.1 (by norm_num)) (imul_nx (-41486037/10000000000) (41486037/10000000000) pt199.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-49019497/50000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-305836363/312500000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-82164051/400000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-1971111149/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-37859921/156250000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-2395431953/10000000000) := imul_px (-37859921/156250000) (-2395431953/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (-63458923/1250000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-30153371/625000000) := imul_px (-63458923/1250000000) (-30153371/625000000) hp12 hs12 (by norm_num)
  have hS12 : (-541630313/5000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-750804319/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (2389933659/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (339443463/1250000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (3924417/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (990985/4194304) := rpow_mid 13 (by norm_num) rp203 rp204 h1 h2
  have hx13r : (14694594868891771671/409600000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (29396115101069671501/819200000000000000) := imul_nn (14694594868891771671/409600000000000000) (29396115101069671501/819200000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (1169043/262144) (1171309/262144) hx13r (by norm_num)
  have hd13 := dtrig _ (4571/1024) (1133/262144) (by norm_num) hx13
  have hc13r : (-2501607023/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-302224841/1250000000) := cos_encl2 _ (4571/1024) (isub (-2501607023/10000000000) (-302224841/1250000000) (imul_py (-2459714363/10000000000) (-614922847/2500000000) pt202.1 hd13.1 (by norm_num)) (imul_nx (-2094633/500000000) (2094633/500000000) pt202.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-9703401787/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4841024613/5000000000) := sin_encl2 _ (4571/1024) (iadd (-9703401787/10000000000) (-4841024613/5000000000) (imul_py (-9692770773/10000000000) (-121158503/125000000) pt202.2 hd13.1 (by norm_num)) (imul_nx (-5315507/5000000000) (5315507/5000000000) pt202.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-2501607023/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-302224841/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-9703401787/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-4841024613/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-29552639/500000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-565555717/10000000000) := imul_px (-29552639/500000000) (-565555717/10000000000) hp13 hc13 (by norm_num)
  have hi13 : (-573153831/2500000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-2264761839/10000000000) := imul_px (-573153831/2500000000) (-2264761839/10000000000) hp13 hs13 (by norm_num)
  have hS13 : (-837156703/5000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-329090009/2500000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (19463667/2000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (90157173/2000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (1881549/8388608) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (3802097/16777216) := rpow_mid 14 (by norm_num) rp206 rp207 h1 h2
  have hx14r : (188989493017005491/5120000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (37806805421914791533/1024000000000000000) := imul_nn (188989493017005491/5120000000000000) (37806805421914791533/1024000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (5763057/1048576) (5772303/1048576) hx14r (by norm_num)
  have hd14 := dtrig _ (11265/2048) (4623/1048576) (by norm_num) hx14
  have hc14r : (7058982151/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (7121232779/10000000000) := cos_encl2 _ (11265/2048) (isub (7058982151/10000000000) (7121232779/10000000000) (imul_nn (709007301/1000000000) (44313387/62500000) pt205.1 hd14.1 (by norm_num)) (imul_nx (-31090859/10000000000) (31090859/10000000000) pt205.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-708320139/1000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7020614299/10000000000) := sin_encl2 _ (11265/2048) (iadd (-708320139/1000000000) (-7020614299/10000000000) (imul_py (-3525971057/5000000000) (-282074943/400000000) pt205.2 hd14.1 (by norm_num)) (imul_px (-7814819/2500000000) (7814819/2500000000) pt205.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (7058982151/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (7121232779/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-708320139/1000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-7020614299/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (791658211/5000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (1613832581/10000000000) := imul_nn (791658211/5000000000) (1613832581/10000000000) hp14 hc14 (by norm_num)
  have hi14 : (-1605213807/10000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-314942117/2000000000) := imul_px (-1605213807/10000000000) (-314942117/2000000000) hp14 hs14 (by norm_num)
  have hS14 : (-11374623/1250000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (59494509/2000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-94243467/625000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (-14049059/125000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (56545/262144) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (1828685/8388608) := rpow_mid 15 (by norm_num) rp209 rp210 h1 h2
  have hx15r : (15514419602109181559/409600000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (1212349646085247813/32000000000000000) := imul_nn (15514419602109181559/409600000000000000) (1212349646085247813/32000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 6 (93027/524288) (97949/524288) hx15r (by norm_num)
  have hd15 := dtrig _ (373/2048) (2461/524288) (by norm_num) hx15
  have hc15r : (4912996499/5000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (9843105183/10000000000) := cos_encl2 _ (373/2048) (isub (4912996499/5000000000) (9843105183/10000000000) (imul_nn (9834494917/10000000000) (38416419/39062500) pt208.1 hd15.1 (by norm_num)) (imul_px (-8501919/10000000000) (8501919/10000000000) pt208.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (220631667/1250000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1857400253/10000000000) := sin_encl2 _ (373/2048) (iadd (220631667/1250000000) (1857400253/10000000000) (imul_nn (1811216817/10000000000) (452809193/2500000000) pt208.2 hd15.1 (by norm_num)) (imul_px (-46163481/10000000000) (46163481/10000000000) pt208.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (4912996499/5000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (9843105183/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (220631667/1250000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (1857400253/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (21194869/100000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (2145759917/10000000000) := imul_nn (21194869/100000000) (2145759917/10000000000) hp15 hc15 (by norm_num)
  have hi15 : (76145127/2000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (404906271/10000000000) := imul_nn (76145127/2000000000) (404906271/10000000000) hp15 hs15 (by norm_num)
  have hS15 : (507122479/2500000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (1221616231/5000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-1127169837/10000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-719018449/10000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (872245/4194304) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (1763489/8388608) := rpow_mid 16 (by norm_num) rp212 rp213 h1 h2
  have hx16r : (7942080394853162909/204800000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (79439518922459288583/2048000000000000000) := imul_nn (7942080394853162909/204800000000000000) (79439518922459288583/2048000000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (1132669/1048576) (1142659/1048576) hx16r (by norm_num)
  have hd16 := dtrig _ (1111/1024) (4995/1048576) (by norm_num) hx16
  have hc16r : (4627295629/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1177899071/2500000000) := cos_encl2 _ (1111/1024) (isub (4627295629/10000000000) (1177899071/2500000000) (imul_nn (2334709733/5000000000) (4669472447/10000000000) pt211.1 hd16.1 (by norm_num)) (imul_px (-42123837/10000000000) (42123837/10000000000) pt211.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (34455109/39062500) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (277034227/312500000) := sin_encl2 _ (1111/1024) (iadd (34455109/39062500) (277034227/312500000) (imul_nn (4421375709/5000000000) (35371407/40000000) pt211.2 hd16.1 (by norm_num)) (imul_px (-11121757/5000000000) (11121757/5000000000) pt211.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (4627295629/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (1177899071/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (34455109/39062500) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (277034227/312500000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (192457937/2000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (495245947/5000000000) := imul_nn (192457937/2000000000) (495245947/5000000000) hp16 hc16 (by norm_num)
  have hi16 : (36686153/200000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (465914547/2500000000) := imul_nn (36686153/200000000) (465914547/2500000000) hp16 hs16 (by norm_num)
  have hS16 : (2990779601/10000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (858431089/2500000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (707137813/10000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (1144639739/10000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (3371209/16777216) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (3408731/16777216) := rpow_mid 17 (by norm_num) rp215 rp216 h1 h2
  have hx17r : (4057869812023169051/102400000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (324706081722353320377/8192000000000000000) := imul_nn (4057869812023169051/102400000000000000) (324706081722353320377/8192000000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (2022013/1048576) (2032003/1048576) hx17r (by norm_num)
  have hd17 := dtrig _ (3959/2048) (4995/1048576) (by norm_num) hx17
  have hc17r : (-3588887651/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-69995207/200000000) := cos_encl2 _ (3959/2048) (isub (-3588887651/10000000000) (-69995207/200000000) (imul_py (-886086027/2500000000) (-3544303893/10000000000) pt214.1 hd17.1 (by norm_num)) (imul_px (-44543543/10000000000) (44543543/10000000000) pt214.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (9333818837/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (936769263/1000000000) := sin_encl2 _ (3959/2048) (iadd (9333818837/10000000000) (936769263/1000000000) (imul_nn (4675351343/5000000000) (9350808781/10000000000) pt214.2 hd17.1 (by norm_num)) (imul_nx (-16883849/10000000000) (16883849/10000000000) pt214.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (-3588887651/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-69995207/200000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (9333818837/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (936769263/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (-729176557/10000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-351620423/5000000000) := imul_px (-729176557/10000000000) (-351620423/5000000000) hp17 hc17 (by norm_num)
  have hi17 : (117220931/625000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (380658439/2000000000) := imul_nn (117220931/625000000) (380658439/2000000000) hp17 hs17 (by norm_num)
  have hS17 : (565400761/2500000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (273048351/1000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (2582672709/10000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (1523965967/5000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (1631907/8388608) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (1650439/8388608) := rpow_mid 18 (by norm_num) rp218 rp219 h1 h2
  have hx18r : (2069867475122717287/51200000000000000) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (16562841802865417771/409600000000000000) := imul_nn (2069867475122717287/51200000000000000) (16562841802865417771/409600000000000000) hT hL18 (by norm_num)
  have hx18 := ared 6 (2860497/1048576) (2870831/1048576) hx18r (by norm_num)
  have hd18 := dtrig _ (5597/2048) (5167/1048576) (by norm_num) hx18
  have hc18r : (-2299008603/2500000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9156758089/10000000000) := cos_encl2 _ (5597/2048) (isub (-2299008603/2500000000) (-9156758089/10000000000) (imul_py (-2294112989/2500000000) (-1835268109/2000000000) pt217.1 hd18.1 (by norm_num)) (imul_px (-2447807/1250000000) (2447807/1250000000) pt217.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18r : (982185069/2500000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (4019224941/10000000000) := sin_encl2 _ (5597/2048) (iadd (982185069/2500000000) (4019224941/10000000000) (imul_nn (993489621/2500000000) (3974006733/10000000000) pt217.2 hd18.1 (by norm_num)) (imul_nx (-1413069/312500000) (1413069/312500000) pt217.1 hd18.2 (by norm_num)) (by norm_num))
  have hc18 : (-2299008603/2500000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-9156758089/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc18r; exact hc18r
  have hs18 : (982185069/2500000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (4019224941/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs18r; exact hs18r
  have hr18 : (-904649129/5000000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-890670873/5000000000) := imul_px (-904649129/5000000000) (-890670873/5000000000) hp18 hc18 (by norm_num)
  have hi18 : (382145569/5000000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (158154621/2000000000) := imul_nn (382145569/5000000000) (158154621/2000000000) hp18 hs18 (by norm_num)
  have hS18 : (226152393/5000000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (237285441/2500000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (3346963847/10000000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (3838705039/10000000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (1582689/8388608) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (200125/1048576) := rpow_mid 19 (by norm_num) rp221 rp222 h1 h2
  have hx19r : (16868690911639143771/409600000000000000) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (42181664760678859619/1024000000000000000) := imul_nn (16868690911639143771/409600000000000000) (42181664760678859619/1024000000000000000) hT hL19 (by norm_num)
  have hx19 := ared 6 (913365/262144) (916011/262144) hx19r (by norm_num)
  have hd19 := dtrig _ (3573/1024) (1323/262144) (by norm_num) hx19
  have hc19r : (-9418902417/10000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-58652457/62500000) := cos_encl2 _ (3573/1024) (isub (-9418902417/10000000000) (-58652457/62500000) (imul_py (-2350426909/2500000000) (-9401587901/10000000000) pt220.1 hd19.1 (by norm_num)) (imul_nx (-17194781/10000000000) (17194781/10000000000) pt220.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19r : (-690896969/2000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-167977177/500000000) := sin_encl2 _ (3573/1024) (iadd (-690896969/2000000000) (-167977177/500000000) (imul_py (-212939743/625000000) (-3406992497/10000000000) pt220.2 hd19.1 (by norm_num)) (imul_nx (-47448957/10000000000) (47448957/10000000000) pt220.1 hd19.2 (by norm_num)) (by norm_num))
  have hc19 : (-9418902417/10000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-58652457/62500000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc19r; exact hc19r
  have hs19 : (-690896969/2000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-167977177/500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs19r; exact hs19r
  have hr19 : (-898817943/5000000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-442641251/2500000000) := imul_px (-898817943/5000000000) (-442641251/2500000000) hp19 hc19 (by norm_num)
  have hi19 : (-329651251/5000000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-4951947/78125000) := imul_px (-329651251/5000000000) (-4951947/78125000) hp19 hs19 (by norm_num)
  have hS19 : (-13453311/100000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (-20535581/250000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (537532269/2000000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (3204855823/10000000000) := SI_step 18 hI18 hi19 (by norm_num)
  have hL20 := logb20
  have hp20 : (3074737/16777216) ≤ (((20:ℕ)):ℝ)^(-σ) ∧ (((20:ℕ)):ℝ)^(-σ) ≤ (3110935/16777216) := rpow_mid 20 (by norm_num) rp224 rp225 h1 h2
  have hx20r : (17162550195185417721/409600000000000000) ≤ t * Real.log (((20:ℕ)):ℝ) ∧ t * Real.log (((20:ℕ)):ℝ) ≤ (343331888675304934409/8192000000000000000) := imul_nn (17162550195185417721/409600000000000000) (343331888675304934409/8192000000000000000) hT hL20 (by norm_num)
  have hx20 := ared 6 (4405653/1048576) (4416107/1048576) hx20r (by norm_num)
  have hd20 := dtrig _ (8615/2048) (5227/1048576) (by norm_num) hx20
  have hc20r : (-977816503/2000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4801810779/10000000000) := cos_encl2 _ (8615/2048) (isub (-977816503/2000000000) (-4801810779/10000000000) (imul_py (-4845476749/10000000000) (-969083309/2000000000) pt223.1 hd20.1 (by norm_num)) (imul_nx (-21802883/5000000000) (21802883/5000000000) pt223.2 hd20.2 (by norm_num)) (by norm_num))
  have hs20r : (-8771802549/10000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8723385857/10000000000) := sin_encl2 _ (8615/2048) (iadd (-8771802549/10000000000) (-8723385857/10000000000) (imul_py (-4373824273/5000000000) (-437376993/500000000) pt223.2 hd20.1 (by norm_num)) (imul_nx (-24154003/10000000000) (24154003/10000000000) pt223.1 hd20.2 (by norm_num)) (by norm_num))
  have hc20 : (-977816503/2000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ≤ (-4801810779/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc20r; exact hc20r
  have hs20 : (-8771802549/10000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ≤ (-8723385857/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs20r; exact hs20r
  have hr20 : (-906563873/10000000000) ≤ rr 20 σ t ∧ rr 20 σ t ≤ (-88002117/1000000000) := imul_px (-906563873/10000000000) (-88002117/1000000000) hp20 hc20 (by norm_num)
  have hi20 : (-8132609/50000000) ≤ ii 20 σ t ∧ ii 20 σ t ≤ (-1598722771/10000000000) := imul_px (-8132609/50000000) (-1598722771/10000000000) hp20 hs20 (by norm_num)
  have hS20 : (-2251894973/10000000000) ≤ SR 20 σ t ∧ SR 20 σ t ≤ (-170144441/1000000000) := SR_step 19 hS19 hr20 (by norm_num)
  have hI20 : (212227909/2000000000) ≤ SI 20 σ t ∧ SI 20 σ t ≤ (401533263/2500000000) := SI_step 19 hI19 hi20 (by norm_num)
  have hL21 := logb21
  have hp21 : (1495465/8388608) ≤ (((21:ℕ)):ℝ)^(-σ) ∧ (((21:ℕ)):ℝ)^(-σ) ≤ (1513359/8388608) := rpow_mid 21 (by norm_num) rp227 rp228 h1 h2
  have hx21r : (17442069045712093649/409600000000000000) ≤ t * Real.log (((21:ℕ)):ℝ) ∧ t * Real.log (((21:ℕ)):ℝ) ≤ (2180772393876694639/51200000000000000) := imul_nn (17442069045712093649/409600000000000000) (2180772393876694639/51200000000000000) hT hL21 (by norm_num)
  have hx21 := ared 6 (1280327/262144) (1283001/262144) hx21r (by norm_num)
  have hd21 := dtrig _ (10013/2048) (1337/262144) (by norm_num) hx21
  have hc21r : (1708289291/10000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (904363793/5000000000) := cos_encl2 _ (10013/2048) (isub (1708289291/10000000000) (904363793/5000000000) (imul_nn (879248501/5000000000) (14068159/80000000) pt226.1 hd21.1 (by norm_num)) (imul_nx (-50207711/10000000000) (50207711/10000000000) pt226.2 hd21.2 (by norm_num)) (by norm_num))
  have hs21r : (-2463283769/2500000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1967013851/2000000000) := sin_encl2 _ (10013/2048) (iadd (-2463283769/2500000000) (-1967013851/2000000000) (imul_py (-1230520773/1250000000) (-9844038147/10000000000) pt226.2 hd21.1 (by norm_num)) (imul_px (-2242223/2500000000) (2242223/2500000000) pt226.1 hd21.2 (by norm_num)) (by norm_num))
  have hc21 : (1708289291/10000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ≤ (904363793/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc21r; exact hc21r
  have hs21 : (-2463283769/2500000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ≤ (-1967013851/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs21r; exact hs21r
  have hr21 : (304542403/10000000000) ≤ rr 21 σ t ∧ rr 21 σ t ≤ (163153063/5000000000) := imul_nn (304542403/10000000000) (163153063/5000000000) hp21 hc21 (by norm_num)
  have hi21 : (-1777569133/10000000000) ≤ ii 21 σ t ∧ ii 21 σ t ≤ (-35066609/200000000) := imul_px (-1777569133/10000000000) (-35066609/200000000) hp21 hs21 (by norm_num)
  have hS21 : (-194735257/1000000000) ≤ SR 21 σ t ∧ SR 21 σ t ≤ (-343784571/2500000000) := SR_step 20 hS20 hr21 (by norm_num)
  have hI21 : (-179107397/2500000000) ≤ SI 21 σ t ∧ SI 21 σ t ≤ (-73598699/5000000000) := SI_step 20 hI20 hi21 (by norm_num)
  have hL22 := logb22
  have hp22 : (2913151/16777216) ≤ (((22:ℕ)):ℝ)^(-σ) ∧ (((22:ℕ)):ℝ)^(-σ) ≤ (2948543/16777216) := rpow_mid 22 (by norm_num) rp230 rp231 h1 h2
  have hx22r : (17708582215284389917/409600000000000000) ≤ t * Real.log (((22:ℕ)):ℝ) ∧ t * Real.log (((22:ℕ)):ℝ) ≤ (354255102452139324291/8192000000000000000) := imul_nn (17708582215284389917/409600000000000000) (354255102452139324291/8192000000000000000) hT hL22 (by norm_num)
  have hx22 := ared 6 (2901791/524288) (2907361/524288) hx22r (by norm_num)
  have hd22 := dtrig _ (5673/1024) (2785/524288) (by norm_num) hx22
  have hc22r : (7327389251/10000000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (7399375511/10000000000) := cos_encl2 _ (5673/1024) (isub (7327389251/10000000000) (7399375511/10000000000) (imul_nn (7363330437/10000000000) (294537373/400000000) pt229.1 hd22.1 (by norm_num)) (imul_nx (-17970593/5000000000) (17970593/5000000000) pt229.2 hd22.2 (by norm_num)) (by norm_num))
  have hs22r : (-3402597023/5000000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6726869959/10000000000) := sin_encl2 _ (5673/1024) (iadd (-3402597023/5000000000) (-6726869959/10000000000) (imul_py (-6766079733/10000000000) (-422874017/625000000) pt229.2 hd22.1 (by norm_num)) (imul_px (-39114313/10000000000) (39114313/10000000000) pt229.1 hd22.2 (by norm_num)) (by norm_num))
  have hc22 : (7327389251/10000000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ≤ (7399375511/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc22r; exact hc22r
  have hs22 : (-3402597023/5000000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ≤ (-6726869959/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs22r; exact hs22r
  have hr22 : (1272308309/10000000000) ≤ rr 22 σ t ∧ rr 22 σ t ≤ (1300416999/10000000000) := imul_nn (1272308309/10000000000) (1300416999/10000000000) hp22 hc22 (by norm_num)
  have hi22 : (-1195991473/10000000000) ≤ ii 22 σ t ∧ ii 22 σ t ≤ (-584017871/5000000000) := imul_px (-1195991473/10000000000) (-584017871/5000000000) hp22 hs22 (by norm_num)
  have hS22 : (-675044261/10000000000) ≤ SR 22 σ t ∧ SR 22 σ t ≤ (-14944257/2000000000) := SR_step 21 hS21 hr22 (by norm_num)
  have hI22 : (-1912421061/10000000000) ≤ SI 22 σ t ∧ SI 22 σ t ≤ (-65761657/500000000) := SI_step 21 hI21 hi22 (by norm_num)
  have hL23 := logb23
  have hp23 : (177545/1048576) ≤ (((23:ℕ)):ℝ)^(-σ) ∧ (((23:ℕ)):ℝ)^(-σ) ≤ (718933/4194304) := rpow_mid 23 (by norm_num) rp233 rp234 h1 h2
  have hx23r : (8981623181526346087/204800000000000000) ≤ t * Real.log (((23:ℕ)):ℝ) ∧ t * Real.log (((23:ℕ)):ℝ) ≤ (359349585605094896529/8192000000000000000) := imul_nn (8981623181526346087/204800000000000000) (359349585605094896529/8192000000000000000) hT hL23 (by norm_num)
  have hx23 := ared 6 (1613871/262144) (1616593/262144) hx23r (by norm_num)
  have hd23 := dtrig _ (12619/2048) (1361/262144) (by norm_num) hx23
  have hc23r : (9919772037/10000000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (4966248751/5000000000) := cos_encl2 _ (12619/2048) (isub (9919772037/10000000000) (4966248751/5000000000) (imul_nn (9926067879/10000000000) (496310083/500000000) pt232.1 hd23.1 (by norm_num)) (imul_nx (-3147921/5000000000) (3147921/5000000000) pt232.2 hd23.2 (by norm_num)) (by norm_num))
  have hs23r : (-1264185133/10000000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-58054951/500000000) := sin_encl2 _ (12619/2048) (iadd (-1264185133/10000000000) (-58054951/500000000) (imul_py (-1212650249/10000000000) (-75789619/625000000) pt232.2 hd23.1 (by norm_num)) (imul_px (-12883721/2500000000) (12883721/2500000000) pt232.1 hd23.2 (by norm_num)) (by norm_num))
  have hc23 : (9919772037/10000000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ≤ (4966248751/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc23r; exact hc23r
  have hs23 : (-1264185133/10000000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ≤ (-58054951/500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs23r; exact hs23r
  have hr23 : (1679616857/10000000000) ≤ rr 23 σ t ∧ rr 23 σ t ≤ (425624861/2500000000) := imul_nn (1679616857/10000000000) (425624861/2500000000) hp23 hc23 (by norm_num)
  have hi23 : (-108345081/5000000000) ≤ ii 23 σ t ∧ ii 23 σ t ≤ (-196597409/10000000000) := imul_px (-108345081/5000000000) (-196597409/10000000000) hp23 hs23 (by norm_num)
  have hS23 : (251143149/2500000000) ≤ SR 23 σ t ∧ SR 23 σ t ≤ (1627778159/10000000000) := SR_step 22 hS22 hr23 (by norm_num)
  have hI23 : (-2129111223/10000000000) ≤ SI 23 σ t ∧ SI 23 σ t ≤ (-1511830549/10000000000) := SI_step 22 hI22 hi23 (by norm_num)
  have hL24 := logb24
  have hp24 : (693265/4194304) ≤ (((24:ℕ)):ℝ)^(-σ) ∧ (((24:ℕ)):ℝ)^(-σ) ≤ (2807705/16777216) := rpow_mid 24 (by norm_num) rp236 rp237 h1 h2
  have hx24r : (18207070394057968729/409600000000000000) ≤ t * Real.log (((24:ℕ)):ℝ) ∧ t * Real.log (((24:ℕ)):ℝ) ≤ (364227215334789849701/8192000000000000000) := imul_nn (18207070394057968729/409600000000000000) (364227215334789849701/8192000000000000000) hT hL24 (by norm_num)
  have hx24 := ared 7 (61371/131072) (62789/131072) hx24r (by norm_num)
  have hd24 := dtrig _ (485/1024) (709/131072) (by norm_num) hx24
  have hc24r : (4437184317/5000000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (4461922163/5000000000) := cos_encl2 _ (485/1024) (isub (4437184317/5000000000) (4461922163/5000000000) (imul_nn (4449520691/5000000000) (4449585789/5000000000) pt235.1 hd24.1 (by norm_num)) (imul_px (-6168187/2500000000) (6168187/2500000000) pt235.2 hd24.2 (by norm_num)) (by norm_num))
  have hs24r : (4513017409/10000000000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (921871933/2000000000) := sin_encl2 _ (485/1024) (iadd (4513017409/10000000000) (921871933/2000000000) (imul_nn (4561155171/10000000000) (4561221903/10000000000) pt235.2 hd24.1 (by norm_num)) (imul_px (-24068881/5000000000) (24068881/5000000000) pt235.1 hd24.2 (by norm_num)) (by norm_num))
  have hc24 : (4437184317/5000000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ≤ (4461922163/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc24r; exact hc24r
  have hs24 : (4513017409/10000000000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ≤ (921871933/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs24r; exact hs24r
  have hr24 : (733410021/5000000000) ≤ rr 24 σ t ∧ rr 24 σ t ≤ (1493425509/10000000000) := imul_nn (733410021/5000000000) (1493425509/10000000000) hp24 hc24 (by norm_num)
  have hi24 : (93243033/1250000000) ≤ ii 24 σ t ∧ ii 24 σ t ≤ (385693377/5000000000) := imul_nn (93243033/1250000000) (385693377/5000000000) hp24 hs24 (by norm_num)
  have hS24 : (1235696319/5000000000) ≤ SR 24 σ t ∧ SR 24 σ t ≤ (780300917/2500000000) := SR_step 23 hS23 hr24 (by norm_num)
  have hI24 : (-1383166959/10000000000) ≤ SI 24 σ t ∧ SI 24 σ t ≤ (-148088759/2000000000) := SI_step 23 hI23 hi24 (by norm_num)
  have hL25 := logb25
  have hp25 : (2709677/16777216) ≤ (((25:ℕ)):ℝ)^(-σ) ∧ (((25:ℕ)):ℝ)^(-σ) ≤ (85749/524288) := rpow_mid 25 (by norm_num) rp239 rp240 h1 h2
  have hx25r : (2305117450083063703/51200000000000000) ≤ t * Real.log (((25:ℕ)):ℝ) ∧ t * Real.log (((25:ℕ)):ℝ) ≤ (368905701660772829093/8192000000000000000) := imul_nn (2305117450083063703/51200000000000000) (368905701660772829093/8192000000000000000) hT hL25 (by norm_num)
  have hx25 := ared 7 (1090019/1048576) (1101341/1048576) hx25r (by norm_num)
  have hd25 := dtrig _ (535/512) (5661/1048576) (by norm_num) hx25
  have hc25r : (310808051/625000000) ≤ Real.cos (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (5066387971/10000000000) := cos_encl2 _ (535/512) (isub (310808051/625000000) (5066387971/10000000000) (imul_nn (627452727/1250000000) (5019694971/10000000000) pt238.1 hd25.1 (by norm_num)) (imul_px (-46693/10000000) (46693/10000000) pt238.2 hd25.2 (by norm_num)) (by norm_num))
  have hs25r : (107770339/125000000) ≤ Real.sin (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (8675953323/10000000000) := sin_encl2 _ (535/512) (iadd (107770339/125000000) (8675953323/10000000000) (imul_nn (10810909/12500000) (8648853243/10000000000) pt238.2 hd25.1 (by norm_num)) (imul_px (-338751/125000000) (338751/125000000) pt238.1 hd25.2 (by norm_num)) (by norm_num))
  have hc25 : (310808051/625000000) ≤ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ≤ (5066387971/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc25r; exact hc25r
  have hs25 : (107770339/125000000) ≤ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ≤ (8675953323/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs25r; exact hs25r
  have hr25 : (401587213/5000000000) ≤ rr 25 σ t ∧ rr 25 σ t ≤ (414312079/5000000000) := imul_nn (401587213/5000000000) (414312079/5000000000) hp25 hc25 (by norm_num)
  have hi25 : (1392473263/10000000000) ≤ ii 25 σ t ∧ ii 25 σ t ≤ (709490129/5000000000) := imul_nn (1392473263/10000000000) (709490129/5000000000) hp25 hs25 (by norm_num)
  have hS25 : (409320883/1250000000) ≤ SR 25 σ t ∧ SR 25 σ t ≤ (1974913913/5000000000) := SR_step 24 hS24 hr25 (by norm_num)
  have hI25 : (145411/156250000) ≤ SI 25 σ t ∧ SI 25 σ t ≤ (678536463/10000000000) := SI_step 24 hI24 hi25 (by norm_num)
  have e1 := imul_py (-864024837/5000000000) (-354957953/2500000000) hM hS25 (by norm_num)
  have e2 := imul_nn (26033113/2000000000) (9492801321/10000000000) hT hI25 (by norm_num)
  have e3 := icmul (401587213/200000000) (414312079/200000000) (((25:ℕ)):ℝ) (by positivity) hr25 (by norm_num)
  have hPR : (18481476541/10000000000) ≤ PRe 25 σ t ∧ PRe 25 σ t ≤ (28788573459/10000000000) := iadd (18481476541/10000000000) (28788573459/10000000000) (iadd (-1597884109/10000000000) (8072969509/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (22900384167/5000000000) (5525853487/1000000000) hT hS25 (by norm_num)
  have f2 := imul_py (-296859703/10000000000) (-807031/2000000000) hM hI25 (by norm_num)
  have f3 := icmul (1392473263/400000000) (709490129/200000000) (((25:ℕ)):ℝ) (by positivity) hi25 (by norm_num)
  have hPI : (10330297039/10000000000) ≤ PIm 25 σ t ∧ PIm 25 σ t ≤ (10371781499/5000000000) := isub (10330297039/10000000000) (10371781499/5000000000) (isub (45804803489/10000000000) (55555394573/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (9/16) ≤ σ ∧ σ ≤ (145/256) := ⟨h1, h2⟩
  have h2s : (1/8) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (17/128) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-36252307/1000000000) (-348251411/10000000000) hM hr25 (by norm_num)
  have u2 := imul_nn (486906697/250000000) (1240730823/625000000) hT hi25 (by norm_num)
  have hY := iadd (1911374481/1000000000) (19503441757/10000000000) u1 u2 (by norm_num)
  have v1 := imul_nn (5616926619/5000000000) (11592545029/10000000000) hT hr25 (by norm_num)
  have v2 := imul_py (-620803863/10000000000) (-603767703/10000000000) hM hi25 (by norm_num)
  have hYI := isub (11837620941/10000000000) (3053337223/2500000000) v1 v2 (by norm_num)
  have hm := imul_py (-154876709/625000000) (-2438964843/10000000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-979855225161/5000000000) (-244843662083/1250000000) hm hsq (by norm_num)
  have hwi := imul_nn (17483520507/10000000000) (3716123581/2000000000) hT h2s (by norm_num)
  have g1 := imul_py (-162386342183/10000000000) (-78660867101/5000000000) hw hr25 (by norm_num)
  have g2 := imul_nn (608633371/2500000000) (2636552999/10000000000) hwi hi25 (by norm_num)
  have hZ := iadd (-159951808699/10000000000) (-154685181203/10000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (702115827/5000000000) (1539634887/10000000000) hwi hr25 (by norm_num)
  have g4 := imul_py (-278079044041/10000000000) (-68187650613/2500000000) hw hi25 (by norm_num)
  have hZI := isub (137077417053/5000000000) (17476167433/625000000) g3 g4 (by norm_num)
  have hPR2 : (4098291483/5000000000) ≤ PRe2 25 σ t ∧ PRe2 25 σ t ≤ (2339510473/1250000000) := PRe2_encl 25 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (128436801/250000000) ≤ PIm2 25 σ t ∧ PIm2 25 σ t ≤ (1969601849/1250000000) := PIm2_encl 25 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (4098291483/5000000000)^2 ≤ PRe2 25 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (128436801/250000000)^2 ≤ PIm2 25 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 25 σ t (9/16) (145/256) (114607/8192) (85749/524288) (4098291483/5000000000) (128436801/250000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp25.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile7 (σ t : ℝ) (h1 : (9/16) ≤ σ) (h2 : σ ≤ (145/256)) (h3 : (114607/8192) ≤ t) (h4 : t ≤ (57317/4096)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (114607/8192) ≤ t ∧ t ≤ (57317/4096) := ⟨h3, h4⟩
  have hM : (-7/16) ≤ σ - 1 ∧ σ - 1 ≤ (-111/256) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11329599/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11360321/16777216) := rpow_mid 2 (by norm_num) rp170 rp171 h1 h2
  have hx2r : (39719759461163458749/4096000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (19864558474102661189/2048000000000000000) := imul_nn (39719759461163458749/4096000000000000000) (19864558474102661189/2048000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (1789799/524288) (1791129/524288) hx2r (by norm_num)
  have hd2 := dtrig _ (3497/1024) (665/524288) (by norm_num) hx2
  have hc2r : (-4815942193/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1925005209/2000000000) := cos_encl2 _ (3497/1024) (isub (-4815942193/5000000000) (-1925005209/2000000000) (imul_py (-9628459089/10000000000) (-4814225671/5000000000) pt241.1 hd2.1 (by norm_num)) (imul_nx (-3425297/10000000000) (3425297/10000000000) pt241.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-1356363279/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1344149581/5000000000) := sin_encl2 _ (3497/1024) (iadd (-1356363279/5000000000) (-1344149581/5000000000) (imul_py (-2700513947/10000000000) (-2700511773/10000000000) pt241.2 hd2.1 (by norm_num)) (imul_nx (-12212611/10000000000) (12212611/10000000000) pt241.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-4815942193/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-1925005209/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-1356363279/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-1344149581/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-3261008813/5000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-1299949711/2000000000) := imul_px (-3261008813/5000000000) (-1299949711/2000000000) hp2 hc2 (by norm_num)
  have hi2 : (-114803927/625000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-28365619/156250000) := imul_px (-114803927/625000000) (-28365619/156250000) hp2 hs2 (by norm_num)
  have hS2 : (1738991187/5000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (700050289/2000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-114803927/625000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-28365619/156250000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (4502413/8388608) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4521779/8388608) := rpow_mid 3 (by norm_num) rp173 rp174 h1 h2
  have hx3r : (62954329283639634523/4096000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (62969160549641015683/4096000000000000000) := imul_nn (62954329283639634523/4096000000000000000) (62969160549641015683/4096000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (367439/131072) (367921/131072) hx3r (by norm_num)
  have hd3 := dtrig _ (5745/2048) (241/131072) (by norm_num) hx3
  have hc3r : (-9445505003/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9433349797/10000000000) := cos_encl2 _ (5745/2048) (isub (-9445505003/10000000000) (-9433349797/10000000000) (imul_py (-9439435379/10000000000) (-9439419421/10000000000) pt242.1 hd3.1 (by norm_num)) (imul_px (-758703/1250000000) (758703/1250000000) pt242.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (3283707761/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (3318425623/10000000000) := sin_encl2 _ (5745/2048) (iadd (3283707761/10000000000) (3318425623/10000000000) (imul_nn (3301063901/10000000000) (3301069483/10000000000) pt242.2 hd3.1 (by norm_num)) (imul_nx (-867807/500000000) (867807/500000000) pt242.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-9445505003/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-9433349797/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (3283707761/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (3318425623/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-5091486713/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-1012631339/2000000000) := imul_px (-5091486713/10000000000) (-1012631339/2000000000) hp3 hc3 (by norm_num)
  have hi3 : (440615669/2500000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (894378859/5000000000) := imul_nn (440615669/2500000000) (894378859/5000000000) hp3 hs3 (by norm_num)
  have hS3 : (-1613504339/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-6251621/40000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (-18600039/2500000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (-13320949/5000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (3825421/8388608) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (3846195/8388608) := rpow_mid 4 (by norm_num) rp176 rp177 h1 h2
  have hx4r : (79439518922380209753/4096000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (3972911694817987363/204800000000000000) := imul_nn (79439518922380209753/4096000000000000000) (3972911694817987363/204800000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (285661/524288) (288291/524288) hx4r (by norm_num)
  have hd4 := dtrig _ (1121/2048) (1315/524288) (by norm_num) hx4
  have hc4r : (8525917077/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (8552050787/10000000000) := cos_encl2 _ (1121/2048) (isub (8525917077/10000000000) (8552050787/10000000000) (imul_nn (4269485251/5000000000) (4269498681/5000000000) pt243.1 hd4.1 (by norm_num)) (imul_px (-522137/400000000) (522137/400000000) pt243.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (5182941899/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (209031707/400000000) := sin_encl2 _ (1121/2048) (iadd (5182941899/10000000000) (209031707/400000000) (imul_nn (5204359101/10000000000) (5204375473/10000000000) pt243.2 hd4.1 (by norm_num)) (imul_px (-10708601/5000000000) (10708601/5000000000) pt243.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (8525917077/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (8552050787/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (5182941899/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (209031707/400000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (388803747/1000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (1960566937/5000000000) := imul_nn (388803747/1000000000) (1960566937/5000000000) hp4 hc4 (by norm_num)
  have hi4 : (2363554809/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (23960373/100000000) := imul_nn (2363554809/10000000000) (23960373/100000000) hp4 hs4 (by norm_num)
  have hS4 : (2274533131/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (147389289/625000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (2289154653/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (1184697701/5000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (3371233/8388608) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (6784993/16777216) := rpow_mid 5 (by norm_num) rp179 rp180 h1 h2
  have hx5r : (184452850830227970369/8192000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (9224815282703632183/409600000000000000) := imul_nn (184452850830227970369/8192000000000000000) (9224815282703632183/409600000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (1922385/524288) (1925295/524288) hx5r (by norm_num)
  have hd5 := dtrig _ (7515/2048) (1455/524288) (by norm_num) hx5
  have hc5r : (-4326471573/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8624954293/10000000000) := cos_encl2 _ (7515/2048) (isub (-4326471573/5000000000) (-8624954293/10000000000) (imul_py (-4319482677/5000000000) (-1727786417/2000000000) pt244.1 hd5.1 (by norm_num)) (imul_nx (-218403/156250000) (218403/156250000) pt244.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-5060667913/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-626587367/1250000000) := sin_encl2 _ (7515/2048) (iadd (-5060667913/10000000000) (-626587367/1250000000) (imul_py (-5036693123/10000000000) (-2518336863/5000000000) pt244.2 hd5.1 (by norm_num)) (imul_nx (-2397479/1000000000) (2397479/1000000000) pt244.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-4326471573/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-8624954293/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-5060667913/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-626587367/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-3499398153/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-3466216389/10000000000) := imul_px (-3499398153/10000000000) (-3466216389/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (-204662063/1000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-2014514931/10000000000) := imul_px (-204662063/1000000000) (-2014514931/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (-612432511/5000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-221597553/2000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (242534023/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (354880471/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (3040465/8388608) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6123645/16777216) := rpow_mid 6 (by norm_num) rp182 rp183 h1 h2
  have hx6r : (205348177489712656447/8192000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (20539655499559088113/819200000000000000) := imul_nn (205348177489712656447/8192000000000000000) (20539655499559088113/819200000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (1629791/262144) (1631393/262144) hx6r (by norm_num)
  have hd6 := dtrig _ (12739/2048) (801/262144) (by norm_num) hx6
  have hc6r : (4989105363/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (623881437/625000000) := cos_encl2 _ (12739/2048) (isub (4989105363/5000000000) (623881437/625000000) (imul_nn (9980133563/10000000000) (1996036031/2000000000) pt245.1 hd6.1 (by norm_num)) (imul_nx (-1922837/10000000000) (1922837/10000000000) pt245.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-659783723/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-299395227/5000000000) := sin_encl2 _ (12739/2048) (iadd (-659783723/10000000000) (-299395227/5000000000) (imul_py (-314644279/5000000000) (-629285619/10000000000) pt245.2 hd6.1 (by norm_num)) (imul_px (-6099033/2000000000) (6099033/2000000000) pt245.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (4989105363/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (623881437/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-659783723/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-299395227/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (1808309583/5000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (910861121/2500000000) := imul_nn (1808309583/5000000000) (910861121/2500000000) hp6 hc6 (by norm_num)
  have hi6 : (-60204883/2500000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-217032601/10000000000) := imul_px (-60204883/2500000000) (-217032601/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (74742317/312500000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (2535456719/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (1714491/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (13784787/1000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (2786255/8388608) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (5615035/16777216) := rpow_mid 7 (by norm_num) rp185 rp186 h1 h2
  have hx7r : (223014924452675214053/8192000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (27883433003363611167/1024000000000000000) := imul_nn (223014924452675214053/8192000000000000000) (27883433003363611167/1024000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (547965/262144) (549763/262144) hx7r (by norm_num)
  have hd7 := dtrig _ (67/32) (899/262144) (by norm_num) hx7
  have hc7r : (-1256030713/2500000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4964672197/10000000000) := cos_encl2 _ (67/32) (isub (-1256030713/2500000000) (-4964672197/10000000000) (imul_py (-499441221/1000000000) (-4994382839/10000000000) pt246.1 hd7.1 (by norm_num)) (imul_px (-14855321/5000000000) (14855321/5000000000) pt246.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (8646298899/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (173612113/200000000) := sin_encl2 _ (67/32) (iadd (8646298899/10000000000) (173612113/200000000) (imul_nn (8663426801/10000000000) (2165869437/2500000000) pt246.2 hd7.1 (by norm_num)) (imul_nx (-8563951/5000000000) (8563951/5000000000) pt246.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-1256030713/2500000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-4964672197/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (8646298899/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (173612113/200000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-840742161/5000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-824501677/5000000000) := imul_px (-840742161/5000000000) (-824501677/5000000000) hp7 hc7 (by norm_num)
  have hi7 : (1435923191/5000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (2905243907/10000000000) := imul_nn (1435923191/5000000000) (2905243907/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (355134911/5000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (177290673/2000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (2873560873/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (3043091777/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (1291647/4194304) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (1302183/4194304) := rpow_mid 8 (by norm_num) rp188 rp189 h1 h2
  have hx8r : (238318556767193806907/8192000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (119187350844514229459/4096000000000000000) := imul_nn (238318556767193806907/8192000000000000000) (119187350844514229459/4096000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (4151183/1048576) (4158577/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (8115/2048) (3697/1048576) (by norm_num) hx8
  have hc8r : (-3421043773/5000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6790449731/10000000000) := cos_encl2 _ (8115/2048) (isub (-3421043773/5000000000) (-6790449731/10000000000) (imul_py (-3408144911/5000000000) (-1363249491/2000000000) pt247.1 hd8.1 (by norm_num)) (imul_nx (-6449431/2500000000) (6449431/2500000000) pt247.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-7341012203/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3646450937/5000000000) := sin_encl2 _ (8115/2048) (iadd (-7341012203/10000000000) (-3646450937/5000000000) (imul_py (-3658489889/5000000000) (-7316934299/10000000000) pt247.2 hd8.1 (by norm_num)) (imul_nx (-961297/400000000) (961297/400000000) pt247.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-3421043773/5000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-6790449731/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-7341012203/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-3646450937/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-424845223/2000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-1045568469/5000000000) := imul_px (-424845223/2000000000) (-1045568469/5000000000) hp8 hc8 (by norm_num)
  have hi8 : (-2279124569/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-2245868403/10000000000) := imul_px (-2279124569/10000000000) (-2245868403/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (-1413956293/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-1204683573/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (37152269/625000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (398611687/5000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (4833155/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (4874821/16777216) := rpow_mid 9 (by norm_num) rp191 rp192 h1 h2
  have hx9r : (62954329283666223347/2048000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (125938321099231191187/4096000000000000000) := imul_nn (62954329283666223347/2048000000000000000) (125938321099231191187/4096000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (367439/65536) (367921/65536) hx9r (by norm_num)
  have hd9 := dtrig _ (5745/1024) (241/65536) (by norm_num) hx9
  have hc9r : (1949404411/2500000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (1568701117/2000000000) := cos_encl2 _ (5745/1024) (isub (1949404411/2500000000) (1568701117/2000000000) (imul_nn (3910267587/5000000000) (1564117611/2000000000) pt248.1 hd9.1 (by norm_num)) (imul_nx (-2291753/1000000000) (2291753/1000000000) pt248.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-1252161119/2000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6203245091/10000000000) := sin_encl2 _ (5745/1024) (iadd (-1252161119/2000000000) (-6203245091/10000000000) (imul_py (-6232046413/10000000000) (-6232004273/10000000000) pt248.2 hd9.1 (by norm_num)) (imul_px (-14379591/5000000000) (14379591/5000000000) pt248.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (1949404411/2500000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (1568701117/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-1252161119/2000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-6203245091/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (561581473/2500000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (2279024467/10000000000) := imul_nn (561581473/2500000000) (2279024467/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (-1819152033/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-1787021459/10000000000) := imul_px (-1819152033/10000000000) (-1787021459/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (832369599/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (537170447/5000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-1224715729/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-197959617/2000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (4553165/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (1148577/4194304) := rpow_mid 10 (by norm_num) rp194 rp195 h1 h2
  have hx10r : (26389236975266135777/819200000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (65988634887595430673/2048000000000000000) := imul_nn (26389236975266135777/819200000000000000) (65988634887595430673/2048000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (418091/524288) (422101/524288) hx10r (by norm_num)
  have hd10 := dtrig _ (1641/2048) (2005/524288) (by norm_num) hx10
  have hc10r : (3465218181/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (6985421601/10000000000) := cos_encl2 _ (1641/2048) (isub (3465218181/5000000000) (6985421601/10000000000) (imul_nn (6957903541/10000000000) (3478977211/5000000000) pt249.1 hd10.1 (by norm_num)) (imul_px (-27467179/10000000000) (27467179/10000000000) pt249.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (1788934667/2500000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (3604504441/5000000000) := sin_encl2 _ (1641/2048) (iadd (1788934667/2500000000) (3604504441/5000000000) (imul_nn (3591173757/5000000000) (1795600009/2500000000) pt249.2 hd10.1 (by norm_num)) (imul_px (-13304423/5000000000) (13304423/5000000000) pt249.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (3465218181/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (6985421601/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (1788934667/2500000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (3604504441/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (117553101/625000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (382580499/2000000000) := imul_nn (117553101/625000000) (382580499/2000000000) hp10 hc10 (by norm_num)
  have hi10 : (48549859/250000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (394826021/2000000000) := imul_nn (48549859/250000000) (394826021/2000000000) hp10 hs10 (by norm_num)
  have hS10 : (542643843/2000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (2987243389/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (717278631/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (49216601/500000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (4313883/16777216) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4354485/16777216) := rpow_mid 11 (by norm_num) rp197 rp198 h1 h2
  have hx11r : (137407791764747759219/4096000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (137440163351035357371/4096000000000000000) := imul_nn (137407791764747759219/4096000000000000000) (137440163351035357371/4096000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (2234225/1048576) (2242703/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (1093/512) (4239/1048576) (by norm_num) hx11
  have hc11r : (-5379615973/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2655620301/5000000000) := cos_encl2 _ (1093/512) (isub (-5379615973/10000000000) (-2655620301/5000000000) (imul_py (-334090633/625000000) (-5345406447/10000000000) pt250.1 hd11.1 (by norm_num)) (imul_px (-6833169/2000000000) (6833169/2000000000) pt250.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (32928599/39062500) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (8473009711/10000000000) := sin_encl2 _ (1093/512) (iadd (32928599/39062500) (8473009711/10000000000) (imul_nn (8451330997/10000000000) (4225700029/5000000000) pt250.2 hd11.1 (by norm_num)) (imul_nx (-21609653/10000000000) (21609653/10000000000) pt250.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-5379615973/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-2655620301/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (32928599/39062500) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (8473009711/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-1396266047/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-54626633/400000000) := imul_px (-1396266047/10000000000) (-54626633/400000000) hp11 hc11 (by norm_num)
  have hi11 : (2167512869/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (549787189/2500000000) := imul_nn (2167512869/10000000000) (549787189/2500000000) hp11 hs11 (by norm_num)
  have hS11 : (82309573/625000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (405394391/2500000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (5769583/20000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (397935097/1250000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (64163/262144) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (4146491/16777216) := rpow_mid 12 (by norm_num) rp200 rp201 h1 h2
  have hx12r : (284787696412145929241/8192000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (142427394445949980081/4096000000000000000) := imul_nn (284787696412145929241/8192000000000000000) (142427394445949980081/4096000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (1755163/524288) (1759717/524288) hx12r (by norm_num)
  have hd12 := dtrig _ (6865/2048) (2277/524288) (by norm_num) hx12
  have hc12r : (-195768521/200000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4885093969/5000000000) := cos_encl2 _ (6865/2048) (isub (-195768521/200000000) (-4885093969/5000000000) (imul_py (-9779353109/10000000000) (-9779260879/10000000000) pt251.1 hd12.1 (by norm_num)) (imul_nx (-9072941/10000000000) (9072941/10000000000) pt251.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-1065775731/5000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1023293827/5000000000) := sin_encl2 _ (6865/2048) (iadd (-1065775731/5000000000) (-1023293827/5000000000) (imul_py (-208907941/1000000000) (-1044529853/5000000000) pt251.2 hd12.1 (by norm_num)) (imul_nx (-10618013/2500000000) (10618013/2500000000) pt251.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-195768521/200000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-4885093969/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-1065775731/5000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-1023293827/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-151200669/625000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-2391374849/10000000000) := imul_px (-151200669/625000000) (-2391374849/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (-526813207/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-125231937/2500000000) := imul_px (-526813207/10000000000) (-125231937/2500000000) hp12 hs12 (by norm_num)
  have hS12 : (-8611387/78125000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-153959457/2000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (2357978293/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (670638257/2500000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (3924417/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (990985/4194304) := rpow_mid 13 (by norm_num) rp203 rp204 h1 h2
  have hx13r : (293961151010486869593/8192000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (14701520232167410031/409600000000000000) := imul_nn (293961151010486869593/8192000000000000000) (14701520232167410031/409600000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (4684903/1048576) (4693913/1048576) hx13r (by norm_num)
  have hd13 := dtrig _ (9159/2048) (4505/1048576) (by norm_num) hx13
  have hc13r : (-121045117/500000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-467484331/2000000000) := cos_encl2 _ (9159/2048) (isub (-121045117/500000000) (-467484331/2000000000) (imul_py (-2379172977/10000000000) (-1189575509/5000000000) pt252.1 hd13.1 (by norm_num)) (imul_nx (-41729363/10000000000) (41729363/10000000000) pt252.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-9723075809/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9702542871/10000000000) := sin_encl2 _ (9159/2048) (iadd (-9723075809/10000000000) (-9702542871/10000000000) (imul_py (-9712854161/10000000000) (-9712764519/10000000000) pt252.2 hd13.1 (by norm_num)) (imul_nx (-638853/625000000) (638853/625000000) pt252.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-121045117/500000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-467484331/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-9723075809/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-9702542871/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-285992373/5000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-136688609/2500000000) := imul_px (-285992373/5000000000) (-136688609/2500000000) hp13 hc13 (by norm_num)
  have hi13 : (-229726369/1000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-2269555579/10000000000) := imul_px (-229726369/1000000000) (-2269555579/10000000000) hp13 hs13 (by norm_num)
  have hS13 : (-837121141/5000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-1316551721/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (60714603/10000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (412997449/10000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (1881549/8388608) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (3802097/16777216) := rpow_mid 14 (by norm_num) rp206 rp207 h1 h2
  have hx14r : (3780680542188854653/102400000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (18907856120201123023/512000000000000000) := imul_nn (3780680542188854653/102400000000000000) (18907856120201123023/512000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (2886089/524288) (2890807/524288) hx14r (by norm_num)
  have hd14 := dtrig _ (11283/2048) (2359/524288) (by norm_num) hx14
  have hc14r : (222510209/312500000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (3591647693/5000000000) := cos_encl2 _ (11283/2048) (isub (222510209/312500000) (3591647693/5000000000) (imul_nn (7151774839/10000000000) (1430369447/2000000000) pt253.1 hd14.1 (by norm_num)) (imul_nx (-31448151/10000000000) (31448151/10000000000) pt253.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-7021534119/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3478552409/5000000000) := sin_encl2 _ (11283/2048) (iadd (-7021534119/10000000000) (-3478552409/5000000000) (imul_py (-1747338711/2500000000) (-6989284093/10000000000) pt253.2 hd14.1 (by norm_num)) (imul_px (-1287171/400000000) (1287171/400000000) pt253.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (222510209/312500000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (3591647693/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-7021534119/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-3478552409/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (798537943/5000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (1627897373/10000000000) := imul_nn (798537943/5000000000) (1627897373/10000000000) hp14 hc14 (by norm_num)
  have hi14 : (-1591238607/10000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-195058191/1250000000) := imul_px (-1591238607/10000000000) (-195058191/1250000000) hp14 hs14 (by norm_num)
  have hS14 : (-19291599/2500000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (77836413/2500000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-382631001/2500000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (-1147468079/10000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (56545/262144) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (1828685/8388608) := rpow_mid 15 (by norm_num) rp209 rp210 h1 h2
  have hx15r : (310361509397613365497/8192000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (606317630377447703/16000000000000000) := imul_nn (310361509397613365497/8192000000000000000) (606317630377447703/16000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 6 (48971/262144) (51381/262144) hx15r (by norm_num)
  have hd15 := dtrig _ (49/256) (1205/262144) (by norm_num) hx15
  have hc15r : (1226066041/1250000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (9826121581/10000000000) := cos_encl2 _ (49/256) (isub (1226066041/1250000000) (9826121581/10000000000) (imul_nn (4908636547/5000000000) (1963475363/2000000000) pt254.1 hd15.1 (by norm_num)) (imul_px (-4372383/5000000000) (4372383/5000000000) pt254.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (232156097/1250000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (38950483/200000000) := sin_encl2 _ (49/256) (iadd (232156097/1250000000) (38950483/200000000) (imul_nn (1902376413/10000000000) (1902396513/10000000000) pt254.2 hd15.1 (by norm_num)) (imul_px (-45127637/10000000000) (45127637/10000000000) pt254.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (1226066041/1250000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (9826121581/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (232156097/1250000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (38950483/200000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (423143947/2000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (535514389/2500000000) := imul_nn (423143947/2000000000) (535514389/2500000000) hp15 hc15 (by norm_num)
  have hi15 : (400612381/10000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (212276471/5000000000) := imul_nn (400612381/10000000000) (212276471/5000000000) hp15 hs15 (by norm_num)
  have hS15 : (2038553339/10000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (306675401/1250000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-1129911623/10000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-722915137/10000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (872245/4194304) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (1763489/8388608) := rpow_mid 16 (by norm_num) rp212 rp213 h1 h2
  have hx16r : (158879037844813482547/4096000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (39729116948167206573/1024000000000000000) := imul_nn (158879037844813482547/4096000000000000000) (39729116948167206573/1024000000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (1142543/1048576) (1152241/1048576) hx16r (by norm_num)
  have hd16 := dtrig _ (2241/2048) (4849/1048576) (by norm_num) hx16
  have hc16r : (2273047147/5000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (2314162829/5000000000) := cos_encl2 _ (2241/2048) (isub (2273047147/5000000000) (2314162829/5000000000) (imul_nn (4587185451/10000000000) (4587234501/10000000000) pt255.1 hd16.1 (by norm_num)) (imul_px (-41091157/10000000000) (41091157/10000000000) pt255.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (8864482817/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (8907003939/10000000000) := sin_encl2 _ (2241/2048) (iadd (8864482817/10000000000) (8907003939/10000000000) (imul_nn (69419499/78125000) (2221447721/2500000000) pt255.2 hd16.1 (by norm_num)) (imul_px (-4242611/2000000000) (4242611/2000000000) pt255.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (2273047147/5000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (2314162829/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (8864482817/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (8907003939/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (945403103/10000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (972986387/10000000000) := imul_nn (945403103/10000000000) (972986387/10000000000) hp16 hc16 (by norm_num)
  have hi16 : (1843452647/10000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (1872468409/10000000000) := imul_nn (1843452647/10000000000) (1872468409/10000000000) hp16 hs16 (by norm_num)
  have hS16 : (1491978221/5000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (685277919/2000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (22298157/312500000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (143694159/1250000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (3371209/16777216) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (3408731/16777216) := rpow_mid 17 (by norm_num) rp215 rp216 h1 h2
  have hx17r : (81176520430535754133/2048000000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (162391289241321431187/4096000000000000000) := imul_nn (81176520430535754133/2048000000000000000) (162391289241321431187/4096000000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (2031677/1048576) (2041795/1048576) hx17r (by norm_num)
  have hd17 := dtrig _ (1989/1024) (5059/1048576) (by norm_num) hx17
  have hc17r : (-3675894691/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-717189011/2000000000) := cos_encl2 _ (1989/1024) (isub (-3675894691/10000000000) (-717189011/2000000000) (imul_py (-3630941003/10000000000) (-3630898743/10000000000) pt256.1 hd17.1 (by norm_num)) (imul_px (-5619211/1250000000) (5619211/1250000000) pt256.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (9299898327/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (9335042727/10000000000) := sin_encl2 _ (1989/1024) (iadd (9299898327/10000000000) (9335042727/10000000000) (imul_nn (1863483261/2000000000) (9317524749/10000000000) pt256.2 hd17.1 (by norm_num)) (imul_nx (-8758989/5000000000) (8758989/5000000000) pt256.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (-3675894691/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-717189011/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (9299898327/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (9335042727/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (-746854317/10000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-720558777/10000000000) := imul_px (-746854317/10000000000) (-720558777/10000000000) hp17 hc17 (by norm_num)
  have hi17 : (934359459/5000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (118541157/625000000) := imul_nn (934359459/5000000000) (118541157/625000000) hp17 hs17 (by norm_num)
  have hS17 : (17896817/80000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (1352915409/5000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (1291129971/5000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (380776473/1250000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (1631907/8388608) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (1650439/8388608) := rpow_mid 18 (by norm_num) rp218 rp219 h1 h2
  have hx18r : (41407104507137242121/1024000000000000000) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (8283371902369289401/204800000000000000) := imul_nn (41407104507137242121/1024000000000000000) (8283371902369289401/204800000000000000) hT hL18 (by norm_num)
  have hx18 := ared 6 (2870295/1048576) (2880489/1048576) hx18r (by norm_num)
  have hd18 := dtrig _ (351/128) (5097/1048576) (by norm_num) hx18
  have hc18r : (-9231827267/10000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9193913393/10000000000) := cos_encl2 _ (351/128) (isub (-9231827267/10000000000) (-9193913393/10000000000) (imul_py (-575807797/625000000) (-2303203977/2500000000) pt257.1 hd18.1 (by norm_num)) (imul_px (-3780503/2000000000) (3780503/2000000000) pt257.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18r : (384387499/1000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (3933486741/10000000000) := sin_encl2 _ (351/128) (iadd (384387499/1000000000) (3933486741/10000000000) (imul_nn (1944328947/5000000000) (3888703837/10000000000) pt257.2 hd18.1 (by norm_num)) (imul_nx (-5597863/1250000000) (5597863/1250000000) pt257.1 hd18.2 (by norm_num)) (by norm_num))
  have hc18 : (-9231827267/10000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-9193913393/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc18r; exact hc18r
  have hs18 : (384387499/1000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (3933486741/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs18r; exact hs18r
  have hr18 : (-1816340419/10000000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-894284941/5000000000) := imul_px (-1816340419/10000000000) (-894284941/5000000000) hp18 hc18 (by norm_num)
  have hi18 : (29911263/400000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (154780863/2000000000) := imul_nn (29911263/400000000) (154780863/2000000000) hp18 hs18 (by norm_num)
  have hS18 : (210380853/5000000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (114657617/1250000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (3330041517/10000000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (3820116099/10000000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (1582689/8388608) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (200125/1048576) := rpow_mid 19 (by norm_num) rp221 rp222 h1 h2
  have hx19r : (337453318085220343893/8192000000000000000) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (21095801121116774689/512000000000000000) := imul_nn (337453318085220343893/8192000000000000000) (21095801121116774689/512000000000000000) hT hL19 (by norm_num)
  have hx19 := ared 6 (1831567/524288) (1836913/524288) hx19r (by norm_num)
  have hd19 := dtrig _ (7165/2048) (2673/524288) (by norm_num) hx19
  have hc19r : (-9387509427/10000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-93517593/100000000) := cos_encl2 _ (7165/2048) (isub (-9387509427/10000000000) (-93517593/100000000) (imul_py (-9369695251/10000000000) (-2342393369/2500000000) pt258.1 hd19.1 (by norm_num)) (imul_nx (-556693/312500000) (556693/312500000) pt258.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19r : (-885470203/2500000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3446295559/10000000000) := sin_encl2 _ (7165/2048) (iadd (-885470203/2500000000) (-3446295559/10000000000) (imul_py (-873527723/2500000000) (-3494065479/10000000000) pt258.2 hd19.1 (by norm_num)) (imul_nx (-149281/31250000) (149281/31250000) pt258.1 hd19.2 (by norm_num)) (by norm_num))
  have hc19 : (-9387509427/10000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-93517593/100000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc19r; exact hc19r
  have hs19 : (-885470203/2500000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-3446295559/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs19r; exact hs19r
  have hr19 : (-895822203/5000000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-1764407941/10000000000) := imul_px (-895822203/5000000000) (-1764407941/10000000000) hp19 hc19 (by norm_num)
  have hi19 : (-337991189/5000000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-325108413/5000000000) := imul_px (-337991189/5000000000) (-325108413/5000000000) hp19 hs19 (by norm_num)
  have hS19 : (-13708827/100000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (-169429401/2000000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (2654059139/10000000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (3169899273/10000000000) := SI_step 18 hI18 hi19 (by norm_num)
  have hL20 := logb20
  have hp20 : (3074737/16777216) ≤ (((20:ℕ)):ℝ)^(-σ) ∧ (((20:ℕ)):ℝ)^(-σ) ≤ (3110935/16777216) := rpow_mid 20 (by norm_num) rp224 rp225 h1 h2
  have hx20r : (343331888675094286743/8192000000000000000) ≤ t * Real.log (((20:ℕ)):ℝ) ∧ t * Real.log (((20:ℕ)):ℝ) ≤ (171706386723345458179/4096000000000000000) := imul_nn (343331888675094286743/8192000000000000000) (171706386723345458179/4096000000000000000) hT hL20 (by norm_num)
  have hx20 := ared 6 (1103945/262144) (1106615/262144) hx20r (by norm_num)
  have hd20 := dtrig _ (8635/2048) (1335/262144) (by norm_num) hx20
  have hc20r : (-4804608111/10000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4714971771/10000000000) := cos_encl2 _ (8635/2048) (isub (-4804608111/10000000000) (-4714971771/10000000000) (imul_py (-4759820803/10000000000) (-4759759079/10000000000) pt259.1 hd20.1 (by norm_num)) (imul_nx (-11196827/2500000000) (11196827/2500000000) pt259.2 hd20.2 (by norm_num)) (by norm_num))
  have hs20r : (-8818789749/10000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8770195779/10000000000) := sin_encl2 _ (8635/2048) (iadd (-8818789749/10000000000) (-8770195779/10000000000) (imul_py (-4397274893/5000000000) (-4397217871/5000000000) pt259.2 hd20.1 (by norm_num)) (imul_nx (-24239963/10000000000) (24239963/10000000000) pt259.1 hd20.2 (by norm_num)) (by norm_num))
  have hc20 : (-4804608111/10000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ≤ (-4714971771/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc20r; exact hc20r
  have hs20 : (-8818789749/10000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ≤ (-8770195779/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs20r; exact hs20r
  have hr20 : (-222725027/2500000000) ≤ rr 20 σ t ∧ rr 20 σ t ≤ (-432053153/5000000000) := imul_px (-222725027/2500000000) (-432053153/5000000000) hp20 hc20 (by norm_num)
  have hi20 : (-1635234457/10000000000) ≤ ii 20 σ t ∧ ii 20 σ t ≤ (-40182539/250000000) := imul_px (-1635234457/10000000000) (-40182539/250000000) hp20 hs20 (by norm_num)
  have hS20 : (-282722851/1250000000) ≤ SR 20 σ t ∧ SR 20 σ t ≤ (-1711253311/10000000000) := SR_step 19 hS19 hr20 (by norm_num)
  have hI20 : (509412341/5000000000) ≤ SI 20 σ t ∧ SI 20 σ t ≤ (1562597713/10000000000) := SI_step 19 hI19 hi20 (by norm_num)
  have hL21 := logb21
  have hp21 : (1495465/8388608) ≤ (((21:ℕ)):ℝ)^(-σ) ∧ (((21:ℕ)):ℝ)^(-σ) ≤ (1513359/8388608) := rpow_mid 21 (by norm_num) rp227 rp228 h1 h2
  have hx21r : (348923583020060379967/8192000000000000000) ≤ t * Real.log (((21:ℕ)):ℝ) ∧ t * Real.log (((21:ℕ)):ℝ) ≤ (1090643078519030309/25600000000000000) := imul_nn (348923583020060379967/8192000000000000000) (1090643078519030309/25600000000000000) hT hL21 (by norm_num)
  have hx21 := ared 6 (5131427/1048576) (5142365/1048576) hx21r (by norm_num)
  have hd21 := dtrig _ (10033/2048) (5469/1048576) (by norm_num) hx21
  have hc21r : (450823011/2500000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (190582059/1000000000) := cos_encl2 _ (10033/2048) (isub (450823011/2500000000) (190582059/1000000000) (imul_nn (231817963/1250000000) (185456893/1000000000) pt260.1 hd21.1 (by norm_num)) (imul_nx (-2562583/500000000) (2562583/500000000) pt260.2 hd21.2 (by norm_num)) (by norm_num))
  have hs21r : (-4918098391/5000000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9816717579/10000000000) := sin_encl2 _ (10033/2048) (iadd (-4918098391/5000000000) (-9816717579/10000000000) (imul_py (-9826524009/10000000000) (-614149397/625000000) pt260.2 hd21.1 (by norm_num)) (imul_px (-9672773/10000000000) (9672773/10000000000) pt260.1 hd21.2 (by norm_num)) (by norm_num))
  have hc21 : (450823011/2500000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ≤ (190582059/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc21r; exact hc21r
  have hs21 : (-4918098391/5000000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ≤ (-9816717579/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs21r; exact hs21r
  have hr21 : (321478859/10000000000) ≤ rr 21 σ t ∧ rr 21 σ t ≤ (34382233/1000000000) := imul_nn (321478859/10000000000) (34382233/1000000000) hp21 hc21 (by norm_num)
  have hi21 : (-354902671/2000000000) ≤ ii 21 σ t ∧ ii 21 σ t ≤ (-437514709/2500000000) := imul_px (-354902671/2000000000) (-437514709/2500000000) hp21 hs21 (by norm_num)
  have hS21 : (-1940303949/10000000000) ≤ SR 21 σ t ∧ SR 21 σ t ≤ (-1367430981/10000000000) := SR_step 20 hS20 hr21 (by norm_num)
  have hI21 : (-755688673/10000000000) ≤ SI 21 σ t ∧ SI 21 σ t ≤ (-187461123/10000000000) := SI_step 20 hI20 hi21 (by norm_num)
  have hL22 := logb22
  have hp22 : (2913151/16777216) ≤ (((22:ℕ)):ℝ)^(-σ) ∧ (((22:ℕ)):ℝ)^(-σ) ≤ (2948543/16777216) := rpow_mid 22 (by norm_num) rp230 rp231 h1 h2
  have hx22r : (354255102451928447411/8192000000000000000) ≤ t * Real.log (((22:ℕ)):ℝ) ∧ t * Real.log (((22:ℕ)):ℝ) ≤ (177169280299190011521/4096000000000000000) := imul_nn (354255102451928447411/8192000000000000000) (177169280299190011521/4096000000000000000) hT hL22 (by norm_num)
  have hx22 := ared 6 (5813823/1048576) (5824961/1048576) hx22r (by norm_num)
  have hd22 := dtrig _ (5683/1024) (5569/1048576) (by norm_num) hx22
  have hc22r : (7393501263/10000000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (7464708277/10000000000) := cos_encl2 _ (5683/1024) (isub (7393501263/10000000000) (7464708277/10000000000) (imul_nn (7429052381/10000000000) (7429157159/10000000000) pt261.1 hd22.1 (by norm_num)) (imul_nx (-17775559/5000000000) (17775559/5000000000) pt261.2 hd22.2 (by norm_num)) (by norm_num))
  have hs22r : (-6733306053/10000000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1330859791/2000000000) := sin_encl2 _ (5683/1024) (iadd (-6733306053/10000000000) (-1330859791/2000000000) (imul_py (-1673462427/2500000000) (-66937553/100000000) pt261.2 hd22.1 (by norm_num)) (imul_px (-7891269/2000000000) (7891269/2000000000) pt261.1 hd22.2 (by norm_num)) (by norm_num))
  have hc22 : (7393501263/10000000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ≤ (7464708277/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc22r; exact hc22r
  have hs22 : (-6733306053/10000000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ≤ (-1330859791/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs22r; exact hs22r
  have hr22 : (641893911/5000000000) ≤ rr 22 σ t ∧ rr 22 σ t ≤ (1311899027/10000000000) := imul_nn (641893911/5000000000) (1311899027/10000000000) hp22 hc22 (by norm_num)
  have hi22 : (-147919673/1250000000) ≤ ii 22 σ t ∧ ii 22 σ t ≤ (-1155434707/10000000000) := imul_px (-147919673/1250000000) (-1155434707/10000000000) hp22 hs22 (by norm_num)
  have hS22 : (-656516127/10000000000) ≤ SR 22 σ t ∧ SR 22 σ t ≤ (-27765977/5000000000) := SR_step 21 hS21 hr22 (by norm_num)
  have hI22 : (-1939046057/10000000000) ≤ SI 22 σ t ∧ SI 22 σ t ≤ (-134289583/1000000000) := SI_step 21 hI21 hi22 (by norm_num)
  have hL23 := logb23
  have hp23 : (177545/1048576) ≤ (((23:ℕ)):ℝ)^(-σ) ∧ (((23:ℕ)):ℝ)^(-σ) ≤ (718933/4194304) := rpow_mid 23 (by norm_num) rp233 rp234 h1 h2
  have hx23r : (179674792802441952521/4096000000000000000) ≤ t * Real.log (((23:ℕ)):ℝ) ∧ t * Real.log (((23:ℕ)):ℝ) ≤ (179717121974462503899/4096000000000000000) := imul_nn (179674792802441952521/4096000000000000000) (179717121974462503899/4096000000000000000) hT hL23 (by norm_num)
  have hx23 := ared 6 (808269/131072) (809651/131072) hx23r (by norm_num)
  have hd23 := dtrig _ (395/64) (691/131072) (by norm_num) hx23
  have hc23r : (9932119837/10000000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (4971985043/5000000000) := cos_encl2 _ (395/64) (isub (9932119837/10000000000) (4971985043/5000000000) (imul_nn (2484493977/2500000000) (1987622803/2000000000) pt262.1 hd23.1 (by norm_num)) (imul_nx (-5856071/10000000000) (5856071/10000000000) pt262.2 hd23.2 (by norm_num)) (by norm_num))
  have hs23r : (-2907997/25000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-264599411/2500000000) := sin_encl2 _ (395/64) (iadd (-2907997/25000000) (-264599411/2500000000) (imul_py (-1110805941/10000000000) (-1110790503/10000000000) pt262.2 hd23.1 (by norm_num)) (imul_px (-52392859/10000000000) (52392859/10000000000) pt262.1 hd23.2 (by norm_num)) (by norm_num))
  have hc23 : (9932119837/10000000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ≤ (4971985043/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc23r; exact hc23r
  have hs23 : (-2907997/25000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ≤ (-264599411/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs23r; exact hs23r
  have hr23 : (420426897/2500000000) ≤ rr 23 σ t ∧ rr 23 σ t ≤ (68178637/400000000) := imul_nn (420426897/2500000000) (68178637/400000000) hp23 hc23 (by norm_num)
  have hi23 : (-199380399/10000000000) ≤ ii 23 σ t ∧ ii 23 σ t ≤ (-179208001/10000000000) := imul_px (-199380399/10000000000) (-179208001/10000000000) hp23 hs23 (by norm_num)
  have hS23 : (1025191461/10000000000) ≤ SR 23 σ t ∧ SR 23 σ t ≤ (1648933971/10000000000) := SR_step 22 hS22 hr23 (by norm_num)
  have hI23 : (-267303307/1250000000) ≤ SI 23 σ t ∧ SI 23 σ t ≤ (-1522103831/10000000000) := SI_step 22 hI22 hi23 (by norm_num)
  have hL24 := logb24
  have hp24 : (693265/4194304) ≤ (((24:ℕ)):ℝ)^(-σ) ∧ (((24:ℕ)):ℝ)^(-σ) ≤ (2807705/16777216) := rpow_mid 24 (by norm_num) rp236 rp237 h1 h2
  have hx24r : (364227215334578743607/8192000000000000000) ≤ t * Real.log (((24:ℕ)):ℝ) ∧ t * Real.log (((24:ℕ)):ℝ) ≤ (182156511394104634231/4096000000000000000) := imul_nn (364227215334578743607/8192000000000000000) (182156511394104634231/4096000000000000000) hT hL24 (by norm_num)
  have hx24 := ared 7 (502297/1048576) (513511/1048576) hx24r (by norm_num)
  have hd24 := dtrig _ (31/64) (5607/1048576) (by norm_num) hx24
  have hc24r : (110307941/125000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (8874561331/10000000000) := cos_encl2 _ (31/64) (isub (110307941/125000000) (8874561331/10000000000) (imul_nn (1769907009/2000000000) (4424830783/5000000000) pt263.1 hd24.1 (by norm_num)) (imul_px (-4979953/2000000000) (4979953/2000000000) pt263.2 hd24.2 (by norm_num)) (by norm_num))
  have hs24r : (2304582761/5000000000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (1175968709/2500000000) := sin_encl2 _ (31/64) (iadd (2304582761/5000000000) (1175968709/2500000000) (imul_nn (1164121723/2500000000) (2328276733/5000000000) pt263.2 hd24.1 (by norm_num)) (imul_px (-4732137/1000000000) (4732137/1000000000) pt263.1 hd24.2 (by norm_num)) (by norm_num))
  have hc24 : (110307941/125000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ≤ (8874561331/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc24r; exact hc24r
  have hs24 : (2304582761/5000000000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ≤ (1175968709/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs24r; exact hs24r
  have hr24 : (182324969/1250000000) ≤ rr 24 σ t ∧ rr 24 σ t ≤ (46411809/312500000) := imul_nn (182324969/1250000000) (46411809/312500000) hp24 hc24 (by norm_num)
  have hi24 : (380918161/5000000000) ≤ ii 24 σ t ∧ ii 24 σ t ≤ (787204081/10000000000) := imul_nn (380918161/5000000000) (787204081/10000000000) hp24 hs24 (by norm_num)
  have hS24 : (2483791213/10000000000) ≤ SR 24 σ t ∧ SR 24 σ t ≤ (3134111859/10000000000) := SR_step 23 hS23 hr24 (by norm_num)
  have hI24 : (-688295067/5000000000) ≤ SI 24 σ t ∧ SI 24 σ t ≤ (-2939599/40000000) := SI_step 23 hI23 hi24 (by norm_num)
  have hL25 := logb25
  have hp25 : (2709677/16777216) ≤ (((25:ℕ)):ℝ)^(-σ) ∧ (((25:ℕ)):ℝ)^(-σ) ≤ (85749/524288) := rpow_mid 25 (by norm_num) rp239 rp240 h1 h2
  have hx25r : (46113212707570201049/1024000000000000000) ≤ t * Real.log (((25:ℕ)):ℝ) ∧ t * Real.log (((25:ℕ)):ℝ) ≤ (184496305654022147383/4096000000000000000) := imul_nn (46113212707570201049/1024000000000000000) (184496305654022147383/4096000000000000000) hT hL25 (by norm_num)
  have hx25 := ared 7 (1101143/1048576) (1112745/1048576) hx25r (by norm_num)
  have hd25 := dtrig _ (1081/1024) (5801/1048576) (by norm_num) hx25
  have hc25r : (4878280849/10000000000) ≤ Real.cos (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (4974642827/10000000000) := cos_encl2 _ (1081/1024) (isub (4878280849/10000000000) (4974642827/10000000000) (imul_nn (2463212071/5000000000) (2463249767/5000000000) pt264.1 hd25.1 (by norm_num)) (imul_px (-48143293/10000000000) (48143293/10000000000) pt264.2 hd25.2 (by norm_num)) (by norm_num))
  have hs25r : (2168721957/2500000000) ≤ Real.sin (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (10911913/12500000) := sin_encl2 _ (1081/1024) (iadd (2168721957/2500000000) (10911913/12500000) (imul_nn (135970977/156250000) (87022757/100000000) pt264.2 hd25.1 (by norm_num)) (imul_px (-272547/100000000) (272547/100000000) pt264.1 hd25.2 (by norm_num)) (by norm_num))
  have hc25 : (4878280849/10000000000) ≤ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ≤ (4974642827/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc25r; exact hc25r
  have hs25 : (2168721957/2500000000) ≤ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ≤ (10911913/12500000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs25r; exact hs25r
  have hr25 : (98485987/1250000000) ≤ rr 25 σ t ∧ rr 25 σ t ≤ (406809471/5000000000) := imul_nn (98485987/1250000000) (406809471/5000000000) hp25 hc25 (by norm_num)
  have hi25 : (350268841/2500000000) ≤ ii 25 σ t ∧ ii 25 σ t ≤ (1427742963/10000000000) := imul_nn (350268841/2500000000) (1427742963/10000000000) hp25 hs25 (by norm_num)
  have hS25 : (3271679109/10000000000) ≤ SR 25 σ t ∧ SR 25 σ t ≤ (3947730801/10000000000) := SR_step 24 hS24 hr25 (by norm_num)
  have hI25 : (2448523/1000000000) ≤ SI 25 σ t ∧ SI 25 σ t ≤ (692843213/10000000000) := SI_step 24 hI24 hi25 (by norm_num)
  have hL26 := logb26
  have hp26 : (1325073/8388608) ≤ (((26:ℕ)):ℝ)^(-σ) ∧ (((26:ℕ)):ℝ)^(-σ) ≤ (1342047/8388608) := rpow_mid 26 (by norm_num) rp266 rp267 h1 h2
  have hx26r : (373400669932919683959/8192000000000000000) ≤ t * Real.log (((26:ℕ)):ℝ) ∧ t * Real.log (((26:ℕ)):ℝ) ≤ (186744319269828811777/4096000000000000000) := imul_nn (373400669932919683959/8192000000000000000) (186744319269828811777/4096000000000000000) hT hL26 (by norm_num)
  have hx26 := ared 7 (1676065/1048576) (1687775/1048576) hx26r (by norm_num)
  have hd26 := dtrig _ (3285/2048) (5855/1048576) (by norm_num) hx26
  have hc26r : (-387821613/10000000000) ≤ Real.cos (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-138101371/5000000000) := cos_encl2 _ (3285/2048) (isub (-387821613/10000000000) (-138101371/5000000000) (imul_py (-166007383/5000000000) (-332009589/10000000000) pt265.1 hd26.1 (by norm_num)) (imul_px (-55806847/10000000000) (55806847/10000000000) pt265.2 hd26.2 (by norm_num)) (by norm_num))
  have hs26r : (999247709/1000000000) ≤ Real.sin (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (4998170341/5000000000) := sin_encl2 _ (3285/2048) (iadd (999247709/1000000000) (4998170341/5000000000) (imul_nn (4997165491/5000000000) (999448679/1000000000) pt265.2 hd26.1 (by norm_num)) (imul_nx (-463473/2500000000) (463473/2500000000) pt265.1 hd26.2 (by norm_num)) (by norm_num))
  have hc26 : (-387821613/10000000000) ≤ Real.cos (t * Real.log (((26:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((26:ℕ)):ℝ)) ≤ (-138101371/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc26r; exact hc26r
  have hs26 : (999247709/1000000000) ≤ Real.sin (t * Real.log (((26:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((26:ℕ)):ℝ)) ≤ (4998170341/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs26r; exact hs26r
  have hr26 : (-12409087/2000000000) ≤ rr 26 σ t ∧ rr 26 σ t ≤ (-2726829/625000000) := imul_px (-12409087/2000000000) (-2726829/625000000) hp26 hc26 (by norm_num)
  have hi26 : (789210891/5000000000) ≤ ii 26 σ t ∧ ii 26 σ t ≤ (1599259261/10000000000) := imul_nn (789210891/5000000000) (1599259261/10000000000) hp26 hs26 (by norm_num)
  have hS26 : (1604816837/5000000000) ≤ SR 26 σ t ∧ SR 26 σ t ≤ (3904101537/10000000000) := SR_step 25 hS25 hr26 (by norm_num)
  have hI26 : (400726753/2500000000) ≤ SI 26 σ t ∧ SI 26 σ t ≤ (1146051237/5000000000) := SI_step 25 hI25 hi26 (by norm_num)
  have e1 := imul_py (-1708044423/10000000000) (-13916771/100000000) hM hS26 (by norm_num)
  have e2 := imul_nn (22424849111/10000000000) (32074325563/10000000000) hT hI26 (by norm_num)
  have e3 := icmul (-161318131/1000000000) (-35448777/312500000) (((26:ℕ)):ℝ) (by positivity) hr26 (by norm_num)
  have hPR : (9551811689/5000000000) ≤ PRe 26 σ t ∧ PRe 26 σ t ≤ (29548287599/10000000000) := iadd (9551811689/5000000000) (29548287599/10000000000) (iadd (1294800293/625000000) (30682648463/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (11225783889/2500000000) (27315843237/5000000000) hT hS26 (by norm_num)
  have f2 := imul_py (-1002794833/10000000000) (-347505231/5000000000) hM hI26 (by norm_num)
  have f3 := icmul (10259741583/2500000000) (20790370393/5000000000) (((26:ℕ)):ℝ) (by positivity) hi26 (by norm_num)
  have hPI : (251087827/625000000) ≤ PIm 26 σ t ∧ PIm 26 σ t ≤ (583820599/400000000) := isub (251087827/625000000) (583820599/400000000) (isub (22799073009/5000000000) (55634481307/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (9/16) ≤ σ ∧ σ ≤ (145/256) := ⟨h1, h2⟩
  have h2s : (1/8) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (17/128) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (18474/9765625) (13572439/5000000000) hM hr26 (by norm_num)
  have u2 := imul_nn (11041148997/5000000000) (11189543831/5000000000) hT hi26 (by norm_num)
  have hY := iadd (2210121537/1000000000) (1120311627/500000000) u1 u2 (by norm_num)
  have v1 := imul_px (-8682271/100000000) (-610378303/10000000000) hT hr26 (by norm_num)
  have v2 := imul_py (-699675927/10000000000) (-684393819/10000000000) hM hi26 (by norm_num)
  have hYI := isub (-183833281/10000000000) (11162203/1250000000) v1 v2 (by norm_num)
  have hm := imul_py (-154876709/625000000) (-2438964843/10000000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-1960632758737/10000000000) (-97983569391/500000000) hm hsq (by norm_num)
  have hwi := imul_nn (874382019/500000000) (1858499527/1000000000) hT h2s (by norm_num)
  have g1 := imul_nx (8549902033/10000000000) (304120781/250000000) hw hr26 (by norm_num)
  have g2 := imul_nn (2760287249/10000000000) (2972222581/10000000000) hwi hi26 (by norm_num)
  have hZ := iadd (5655094641/5000000000) (15137053821/10000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-28827853/2500000000) (-76297287/10000000000) hwi hr26 (by norm_num)
  have g4 := imul_py (-78389002421/2500000000) (-309318800409/10000000000) hw hi26 (by norm_num)
  have hZI := isub (309203488997/10000000000) (313479712397/10000000000) g3 g4 (by norm_num)
  have hPR2 : (3968378857/5000000000) ≤ PRe2 26 σ t ∧ PRe2 26 σ t ≤ (18546196113/10000000000) := PRe2_encl 26 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (4963793243/10000000000) ≤ PIm2 26 σ t ∧ PIm2 26 σ t ≤ (3923043571/2500000000) := PIm2_encl 26 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (3968378857/5000000000)^2 ≤ PRe2 26 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (4963793243/10000000000)^2 ≤ PIm2 26 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 26 σ t (9/16) (145/256) (57317/4096) (1342047/8388608) (3968378857/5000000000) (4963793243/10000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp26.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile8 (σ t : ℝ) (h1 : (145/256) ≤ σ) (h2 : σ ≤ (73/128)) (h3 : (28645/2048) ≤ t) (h4 : t ≤ (114607/8192)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (28645/2048) ≤ t ∧ t ≤ (114607/8192) := ⟨h3, h4⟩
  have hM : (-111/256) ≤ σ - 1 ∧ σ - 1 ≤ (-55/128) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2824741/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (2832401/4194304) := rpow_mid 2 (by norm_num) rp268 rp269 h1 h2
  have hx2r : (1985520098711295603/204800000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (39719759461267751119/4096000000000000000) := imul_nn (1985520098711295603/204800000000000000) (39719759461267751119/4096000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (447183/131072) (447537/131072) hx2r (by norm_num)
  have hd2 := dtrig _ (3495/1024) (177/131072) (by norm_num) hx2
  have hc2r : (-4818668271/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9630084997/10000000000) := cos_encl2 _ (3495/1024) (isub (-4818668271/5000000000) (-9630084997/10000000000) (imul_py (-4816857581/5000000000) (-9633706377/10000000000) pt169.1 hd2.1 (by norm_num)) (imul_nx (-181069/500000000) (181069/500000000) pt169.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-2694712621/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-133434569/500000000) := sin_encl2 _ (3495/1024) (iadd (-2694712621/10000000000) (-133434569/500000000) (imul_py (-335212903/1250000000) (-2681700777/10000000000) pt169.2 hd2.1 (by norm_num)) (imul_nx (-13009397/10000000000) (13009397/10000000000) pt169.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-4818668271/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-9630084997/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-2694712621/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-133434569/500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-3254032333/5000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-3242790213/5000000000) := imul_px (-3254032333/5000000000) (-3242790213/5000000000) hp2 hc2 (by norm_num)
  have hi2 : (-113733213/625000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-898642773/5000000000) := imul_px (-113733213/625000000) (-898642773/5000000000) hp2 hs2 (by norm_num)
  have hS2 : (1745967667/5000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (1757209787/5000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-113733213/625000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-898642773/5000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (8966265/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9004831/16777216) := rpow_mid 3 (by norm_num) rp270 rp271 h1 h2
  have hx3r : (3146974900887131381/204800000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (125908658567487968393/8192000000000000000) := imul_nn (3146974900887131381/204800000000000000) (125908658567487968393/8192000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (2935715/1048576) (2939997/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (2869/1024) (2141/1048576) (by norm_num) hx3
  have hc3r : (-9434903327/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9421271641/10000000000) := cos_encl2 _ (2869/1024) (isub (-9434903327/10000000000) (-9421271641/10000000000) (imul_py (-9428097311/10000000000) (-9428077657/10000000000) pt172.1 hd3.1 (by norm_num)) (imul_px (-13293/19531250) (13293/19531250) pt172.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (828514109/2500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (83814107/250000000) := sin_encl2 _ (2869/1024) (iadd (828514109/2500000000) (83814107/250000000) (imul_nn (3333306883/10000000000) (3333313833/10000000000) pt172.2 hd3.1 (by norm_num)) (imul_nx (-19250447/10000000000) (19250447/10000000000) pt172.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-9434903327/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-9421271641/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (828514109/2500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (83814107/250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-5063993333/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-5035020003/10000000000) := imul_px (-5063993333/10000000000) (-5035020003/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (442783657/2500000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (899710499/5000000000) := imul_nn (442783657/2500000000) (899710499/5000000000) hp3 hs3 (by norm_num)
  have hS3 : (-1572057999/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-1520600429/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (-2429839/500000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (533863/2500000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (7609523/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (7650847/16777216) := rpow_mid 4 (by norm_num) rp272 rp273 h1 h2
  have hx4r : (3971040197425255191/204800000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (7943951892248461673/409600000000000000) := imul_nn (3971040197425255191/204800000000000000) (7943951892248461673/409600000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (283167/524288) (285665/524288) hx4r (by norm_num)
  have hd4 := dtrig _ (1111/2048) (1249/524288) (by norm_num) hx4
  have hc4r : (8551984357/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (1715321251/2000000000) := cos_encl2 _ (1111/2048) (isub (8551984357/10000000000) (1715321251/2000000000) (imul_nn (4282141577/5000000000) (4282153729/5000000000) pt175.1 hd4.1 (by norm_num)) (imul_px (-12298797/10000000000) (12298797/10000000000) pt175.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (5142202057/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (64787773/125000000) := sin_encl2 _ (1111/2048) (iadd (5142202057/10000000000) (64787773/125000000) (imul_nn (5162604623/10000000000) (2581309637/5000000000) pt175.2 hd4.1 (by norm_num)) (imul_px (-10201283/5000000000) (10201283/5000000000) pt175.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (8551984357/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (1715321251/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (5142202057/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (64787773/125000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (969715739/2500000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (977788899/2500000000) := imul_nn (969715739/2500000000) (977788899/2500000000) hp4 hc4 (by norm_num)
  have hi4 : (583078039/2500000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (236359281/1000000000) := imul_nn (583078039/2500000000) (236359281/1000000000) hp4 hs4 (by norm_num)
  have hS4 : (2306804957/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (2390555167/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (142732211/625000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (1182864131/5000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (3350105/8388608) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (6742471/16777216) := rpow_mid 5 (by norm_num) rp274 rp275 h1 h2
  have hx5r : (9220469800329613743/409600000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (18445285083043689893/819200000000000000) := imul_nn (9220469800329613743/409600000000000000) (18445285083043689893/819200000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (479901/131072) (480611/131072) hx5r (by norm_num)
  have hd5 := dtrig _ (469/128) (355/131072) (by norm_num) hx5
  have hc5r : (-8679408851/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8652345691/10000000000) := cos_encl2 _ (469/128) (isub (-8679408851/10000000000) (-8652345691/10000000000) (imul_py (-2166473291/2500000000) (-4332930689/5000000000) pt178.1 hd5.1 (by norm_num)) (imul_nx (-13515687/10000000000) (13515687/10000000000) pt178.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-1253422753/2500000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4966730689/10000000000) := sin_encl2 _ (469/128) (iadd (-1253422753/2500000000) (-4966730689/10000000000) (imul_py (-4990220003/10000000000) (-2495100849/5000000000) pt178.2 hd5.1 (by norm_num)) (imul_nx (-23471009/10000000000) (23471009/10000000000) pt178.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-8679408851/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-8652345691/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-1253422753/2500000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-4966730689/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-3488103299/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-3455432243/10000000000) := imul_px (-3488103299/10000000000) (-3455432243/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (-503728781/2500000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-1983531631/10000000000) := imul_px (-503728781/2500000000) (-1983531631/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (-590649171/5000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-266219269/2500000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (67200063/2500000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (382196631/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (3019259/8388608) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6080935/16777216) := rpow_mid 6 (by norm_num) rp276 rp277 h1 h2
  have hx6r : (10264989999202176209/409600000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (41069635497984339923/1638400000000000000) := imul_nn (10264989999202176209/409600000000000000) (41069635497984339923/1638400000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (6513069/1048576) (6519379/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (12727/2048) (3155/1048576) (by norm_num) hx6
  have hc6r : (9974207111/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (1995678193/2000000000) := cos_encl2 _ (12727/2048) (isub (9974207111/10000000000) (1995678193/2000000000) (imul_nn (4988138229/5000000000) (4988160809/5000000000) pt181.1 hd6.1 (by norm_num)) (imul_nx (-2069347/10000000000) (2069347/10000000000) pt181.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-35888611/500000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-657734743/10000000000) := sin_encl2 _ (12727/2048) (iadd (-35888611/500000000) (-657734743/10000000000) (imul_py (-687755039/10000000000) (-171937981/2500000000) pt181.2 hd6.1 (by norm_num)) (imul_px (-30017181/10000000000) (30017181/10000000000) pt181.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (9974207111/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (1995678193/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-35888611/500000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-657734743/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (3589953731/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (3616687469/10000000000) := imul_nn (3589953731/10000000000) (3616687469/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (-65039489/2500000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-47346867/2000000000) := imul_px (-65039489/2500000000) (-47346867/2000000000) hp6 hs6 (by norm_num)
  have hS6 : (2408655389/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (2551810393/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (1080287/1250000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (18182787/1250000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (5530313/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (5572515/16777216) := rpow_mid 7 (by norm_num) rp278 rp279 h1 h2
  have hx7r : (11148119243932537291/409600000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (55753731113221092957/2048000000000000000) := imul_nn (11148119243932537291/409600000000000000) (55753731113221092957/2048000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (2185273/1048576) (2192327/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (4275/2048) (3527/1048576) (by norm_num) hx7
  have hc7r : (-993713157/2000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1227511159/2500000000) := cos_encl2 _ (4275/2048) (isub (-993713157/2000000000) (-1227511159/2500000000) (imul_py (-2469659591/5000000000) (-4939291239/10000000000) pt184.1 hd7.1 (by norm_num)) (imul_px (-29246603/10000000000) (29246603/10000000000) pt184.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (216958567/250000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (8711619751/10000000000) := sin_encl2 _ (4275/2048) (iadd (216958567/250000000) (8711619751/10000000000) (imul_nn (8694956621/10000000000) (869500581/1000000000) pt184.2 hd7.1 (by norm_num)) (imul_nx (-16613941/10000000000) (16613941/10000000000) pt184.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-993713157/2000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-1227511159/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (216958567/250000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (8711619751/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-1650298081/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-202313689/1250000000) := imul_px (-1650298081/10000000000) (-202313689/1250000000) hp7 hc7 (by norm_num)
  have hi7 : (2860662421/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (180846571/625000000) := imul_nn (2860662421/10000000000) (180846571/625000000) hp7 hs7 (by norm_num)
  have hS7 : (189589327/2500000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (933300881/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (2869304717/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (379875929/1250000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5124791/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (5166593/16777216) := rpow_mid 8 (by norm_num) rp280 rp281 h1 h2
  have hx8r : (11913120592278423829/409600000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (238318556767403079289/8192000000000000000) := imul_nn (11913120592278423829/409600000000000000) (238318556767403079289/8192000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (1035999/262144) (1037857/262144) hx8r (by norm_num)
  have hd8 := dtrig _ (8101/2048) (929/262144) (by norm_num) hx8
  have hc8r : (-6891913161/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-213760653/312500000) := cos_encl2 _ (8101/2048) (isub (-6891913161/10000000000) (-213760653/312500000) (imul_py (-6866148587/10000000000) (-686610547/1000000000) pt187.1 hd8.1 (by norm_num)) (imul_nx (-12882287/5000000000) (12882287/5000000000) pt187.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-1823636519/2500000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-226432349/312500000) := sin_encl2 _ (8101/2048) (iadd (-1823636519/2500000000) (-226432349/312500000) (imul_py (-7270213449/10000000000) (-1454033559/2000000000) pt187.2 hd8.1 (by norm_num)) (imul_nx (-24332627/10000000000) (24332627/10000000000) pt187.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-6891913161/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-213760653/312500000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-1823636519/2500000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-226432349/312500000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-530596231/2500000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-65295617/312500000) := imul_px (-530596231/2500000000) (-65295617/312500000) hp8 hc8 (by norm_num)
  have hi8 : (-1123188457/5000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-2213322571/10000000000) := imul_px (-1123188457/5000000000) (-2213322571/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (-42625863/312500000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-1156158863/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (622927803/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (825684861/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (2395925/8388608) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (604145/2097152) := rpow_mid 9 (by norm_num) rp282 rp283 h1 h2
  have hx9r : (3146974900888460509/102400000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (251817317134874280377/8192000000000000000) := imul_nn (3146974900888460509/102400000000000000) (251817317134874280377/8192000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (5871367/1048576) (5879033/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (11475/2048) (3833/1048576) (by norm_num) hx9
  have hc9r : (7751692281/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (779772343/1000000000) := cos_encl2 _ (11475/2048) (isub (7751692281/10000000000) (779772343/1000000000) (imul_nn (7774681883/10000000000) (1943683457/2500000000) pt190.1 hd9.1 (by norm_num)) (imul_nx (-11494801/5000000000) (11494801/5000000000) pt190.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-6317578467/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6260696399/10000000000) := sin_encl2 _ (11475/2048) (iadd (-6317578467/10000000000) (-6260696399/10000000000) (imul_py (-6289158443/10000000000) (-6289116423/10000000000) pt190.2 hd9.1 (by norm_num)) (imul_px (-3552503/1250000000) (3552503/1250000000) pt190.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (7751692281/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (779772343/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-6317578467/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-6260696399/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (44280227/200000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (561589673/2500000000) := imul_nn (44280227/200000000) (561589673/2500000000) hp9 hc9 (by norm_num)
  have hi9 : (-1819960329/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-1788158299/10000000000) := imul_px (-1819960329/10000000000) (-1788158299/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (424991867/5000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (1090199829/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-598516263/5000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-481236719/5000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (4512395/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (2276585/8388608) := rpow_mid 10 (by norm_num) rp284 rp285 h1 h2
  have hx10r : (1319150999775752719/40960000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (131946184876435429683/4096000000000000000) := imul_nn (1319150999775752719/40960000000000000) (131946184876435429683/4096000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (828275/1048576) (836749/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (813/1024) (4237/1048576) (by norm_num) hx10
  have hc10r : (6981500207/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (7039188151/10000000000) := cos_encl2 _ (813/1024) (isub (6981500207/10000000000) (7039188151/10000000000) (imul_nn (7010315563/10000000000) (1402074559/2000000000) pt193.1 hd10.1 (by norm_num)) (imul_px (-7203839/2500000000) (7203839/2500000000) pt193.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (1420572221/2000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (3579786603/5000000000) := sin_encl2 _ (813/1024) (iadd (1420572221/2000000000) (3579786603/5000000000) (imul_nn (3565594023/5000000000) (1426249253/2000000000) pt193.2 hd10.1 (by norm_num)) (imul_px (-28326941/10000000000) (28326941/10000000000) pt193.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (6981500207/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (7039188151/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (1420572221/2000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (3579786603/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (14669861/78125000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (1910365839/10000000000) := imul_nn (14669861/78125000) (1910365839/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (1910383399/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (1943037149/10000000000) := imul_nn (1910383399/10000000000) (1943037149/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (1363862971/5000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (750141417/2500000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (713350873/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (980563711/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (8347/32768) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (134809/524288) := rpow_mid 11 (by norm_num) rp286 rp287 h1 h2
  have hx11r : (6868771008928249693/204800000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (274815583529705134641/8192000000000000000) := imul_nn (6868771008928249693/204800000000000000) (274815583529705134641/8192000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (2226117/1048576) (2234427/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (1089/512) (4155/1048576) (by norm_num) hx11
  have hc11r : (-5312914379/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-5245566389/10000000000) := cos_encl2 _ (1089/512) (isub (-5312914379/10000000000) (-5245566389/10000000000) (imul_py (-1319815277/2500000000) (-263960983/500000000) pt196.1 hd11.1 (by norm_num)) (imul_px (-33653271/10000000000) (33653271/10000000000) pt196.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (8471917209/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (16628559/19531250) := sin_encl2 _ (1089/512) (iadd (8471917209/10000000000) (16628559/19531250) (imul_nn (849283637/1000000000) (8492903047/10000000000) pt196.2 hd11.1 (by norm_num)) (imul_nx (-20919161/10000000000) (20919161/10000000000) pt196.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-5312914379/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-5245566389/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (8471917209/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (16628559/19531250) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-170762223/1250000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-83512769/625000000) := imul_px (-170762223/1250000000) (-83512769/625000000) hp11 hc11 (by norm_num)
  have hi11 : (2158053373/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (43782801/200000000) := imul_nn (2158053373/10000000000) (43782801/200000000) hp11 hs11 (by norm_num)
  have hS11 : (680814079/5000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (416090341/2500000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (1435702123/5000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (3169703761/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (4066765/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (4106437/16777216) := rpow_mid 12 (by norm_num) rp288 rp289 h1 h2
  have hx12r : (14236030196630083927/409600000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (284787696412355660051/8192000000000000000) := imul_nn (14236030196630083927/409600000000000000) (284787696412355660051/8192000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (3502247/1048576) (3511129/1048576) hx12r (by norm_num)
  have hd12 := dtrig _ (6849/2048) (4441/1048576) (by norm_num) hx12
  have hc12r : (-49019497/50000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-305836363/312500000) := cos_encl2 _ (6849/2048) (isub (-49019497/50000000) (-305836363/312500000) (imul_py (-1959075087/2000000000) (-9795287581/10000000000) pt199.1 hd12.1 (by norm_num)) (imul_nx (-1704793/2000000000) (1704793/2000000000) pt199.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-82164051/400000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1971111149/10000000000) := sin_encl2 _ (6849/2048) (iadd (-82164051/400000000) (-1971111149/10000000000) (imul_py (-1006307619/5000000000) (-1006298593/5000000000) pt199.2 hd12.1 (by norm_num)) (imul_nx (-41486037/10000000000) (41486037/10000000000) pt199.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-49019497/50000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-305836363/312500000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-82164051/400000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-1971111149/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-2399629071/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-2372292741/10000000000) := imul_px (-2399629071/10000000000) (-2372292741/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (-502767413/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-119448391/2500000000) := imul_px (-502767413/10000000000) (-119448391/2500000000) hp12 hs12 (by norm_num)
  have hS12 : (-1038000913/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-707931377/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (2368636833/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (2691910197/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (3885293/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (1962211/8388608) := rpow_mid 13 (by norm_num) rp290 rp291 h1 h2
  have hx13r : (14694594868891771671/409600000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (29396115101069671501/819200000000000000) := imul_nn (14694594868891771671/409600000000000000) (29396115101069671501/819200000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (1169043/262144) (1171309/262144) hx13r (by norm_num)
  have hd13 := dtrig _ (4571/1024) (1133/262144) (by norm_num) hx13
  have hc13r : (-2501607023/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-302224841/1250000000) := cos_encl2 _ (4571/1024) (isub (-2501607023/10000000000) (-302224841/1250000000) (imul_py (-2459714363/10000000000) (-614922847/2500000000) pt202.1 hd13.1 (by norm_num)) (imul_nx (-2094633/500000000) (2094633/500000000) pt202.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-9703401787/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4841024613/5000000000) := sin_encl2 _ (4571/1024) (iadd (-9703401787/10000000000) (-4841024613/5000000000) (imul_py (-9692770773/10000000000) (-121158503/125000000) pt202.2 hd13.1 (by norm_num)) (imul_nx (-5315507/5000000000) (5315507/5000000000) pt202.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-2501607023/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-302224841/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-9703401787/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-4841024613/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-585160353/10000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-279958739/5000000000) := imul_px (-585160353/10000000000) (-279958739/5000000000) hp13 hc13 (by norm_num)
  have hi13 : (-283719923/1250000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-2242183571/10000000000) := imul_px (-283719923/1250000000) (-2242183571/10000000000) hp13 hs13 (by norm_num)
  have hS13 : (-811580633/5000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-253569771/2000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (98877449/10000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (224863313/5000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (465563/2097152) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (3763103/16777216) := rpow_mid 14 (by norm_num) rp292 rp293 h1 h2
  have hx14r : (188989493017005491/5120000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (37806805421914791533/1024000000000000000) := imul_nn (188989493017005491/5120000000000000) (37806805421914791533/1024000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (5763057/1048576) (5772303/1048576) hx14r (by norm_num)
  have hd14 := dtrig _ (11265/2048) (4623/1048576) (by norm_num) hx14
  have hc14r : (7058982151/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (7121232779/10000000000) := cos_encl2 _ (11265/2048) (isub (7058982151/10000000000) (7121232779/10000000000) (imul_nn (709007301/1000000000) (44313387/62500000) pt205.1 hd14.1 (by norm_num)) (imul_nx (-31090859/10000000000) (31090859/10000000000) pt205.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-708320139/1000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7020614299/10000000000) := sin_encl2 _ (11265/2048) (iadd (-708320139/1000000000) (-7020614299/10000000000) (imul_py (-3525971057/5000000000) (-282074943/400000000) pt205.2 hd14.1 (by norm_num)) (imul_px (-7814819/2500000000) (7814819/2500000000) pt205.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (7058982151/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (7121232779/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-708320139/1000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-7020614299/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (1567078069/10000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (399320311/2500000000) := imul_nn (1567078069/10000000000) (399320311/2500000000) hp14 hc14 (by norm_num)
  have hi14 : (-99296929/625000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-389640123/2500000000) := imul_px (-99296929/625000000) (-389640123/2500000000) hp14 hs14 (by norm_num)
  have hS14 : (-56083197/10000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (329432389/10000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-297974683/2000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (-554416933/5000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (27975/131072) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (3618885/16777216) := rpow_mid 15 (by norm_num) rp294 rp295 h1 h2
  have hx15r : (15514419602109181559/409600000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (1212349646085247813/32000000000000000) := imul_nn (15514419602109181559/409600000000000000) (1212349646085247813/32000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 6 (93027/524288) (97949/524288) hx15r (by norm_num)
  have hd15 := dtrig _ (373/2048) (2461/524288) (by norm_num) hx15
  have hc15r : (4912996499/5000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (9843105183/10000000000) := cos_encl2 _ (373/2048) (isub (4912996499/5000000000) (9843105183/10000000000) (imul_nn (9834494917/10000000000) (38416419/39062500) pt208.1 hd15.1 (by norm_num)) (imul_px (-8501919/10000000000) (8501919/10000000000) pt208.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (220631667/1250000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1857400253/10000000000) := sin_encl2 _ (373/2048) (iadd (220631667/1250000000) (1857400253/10000000000) (imul_nn (1811216817/10000000000) (452809193/2500000000) pt208.2 hd15.1 (by norm_num)) (imul_px (-46163481/10000000000) (46163481/10000000000) pt208.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (4912996499/5000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (9843105183/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (220631667/1250000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (1857400253/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (2097184403/10000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (265397621/1250000000) := imul_nn (2097184403/10000000000) (265397621/1250000000) hp15 hc15 (by norm_num)
  have hi15 : (188359707/5000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (400645609/10000000000) := imul_nn (188359707/5000000000) (400645609/10000000000) hp15 hs15 (by norm_num)
  have hS15 : (1020550603/5000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (2452613357/10000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-1113154001/10000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-708188257/10000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (3451397/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (3488985/16777216) := rpow_mid 16 (by norm_num) rp296 rp297 h1 h2
  have hx16r : (7942080394853162909/204800000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (79439518922459288583/2048000000000000000) := imul_nn (7942080394853162909/204800000000000000) (79439518922459288583/2048000000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (1132669/1048576) (1142659/1048576) hx16r (by norm_num)
  have hd16 := dtrig _ (1111/1024) (4995/1048576) (by norm_num) hx16
  have hc16r : (4627295629/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1177899071/2500000000) := cos_encl2 _ (1111/1024) (isub (4627295629/10000000000) (1177899071/2500000000) (imul_nn (2334709733/5000000000) (4669472447/10000000000) pt211.1 hd16.1 (by norm_num)) (imul_px (-42123837/10000000000) (42123837/10000000000) pt211.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (34455109/39062500) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (277034227/312500000) := sin_encl2 _ (1111/1024) (iadd (34455109/39062500) (277034227/312500000) (imul_nn (4421375709/5000000000) (35371407/40000000) pt211.2 hd16.1 (by norm_num)) (imul_px (-11121757/5000000000) (11121757/5000000000) pt211.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (4627295629/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (1177899071/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (34455109/39062500) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (277034227/312500000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (951923981/10000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (195964441/2000000000) := imul_nn (951923981/10000000000) (195964441/2000000000) hp16 hc16 (by norm_num)
  have hi16 : (907274321/5000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (921791327/5000000000) := imul_nn (907274321/5000000000) (921791327/5000000000) hp16 hs16 (by norm_num)
  have hS16 : (2993025187/10000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (1716217781/5000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (701394641/10000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (1135394397/10000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (416763/2097152) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (1685607/8388608) := rpow_mid 17 (by norm_num) rp298 rp299 h1 h2
  have hx17r : (4057869812023169051/102400000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (324706081722353320377/8192000000000000000) := imul_nn (4057869812023169051/102400000000000000) (324706081722353320377/8192000000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (2022013/1048576) (2032003/1048576) hx17r (by norm_num)
  have hd17 := dtrig _ (3959/2048) (4995/1048576) (by norm_num) hx17
  have hc17r : (-3588887651/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-69995207/200000000) := cos_encl2 _ (3959/2048) (isub (-3588887651/10000000000) (-69995207/200000000) (imul_py (-886086027/2500000000) (-3544303893/10000000000) pt214.1 hd17.1 (by norm_num)) (imul_px (-44543543/10000000000) (44543543/10000000000) pt214.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (9333818837/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (936769263/1000000000) := sin_encl2 _ (3959/2048) (iadd (9333818837/10000000000) (936769263/1000000000) (imul_nn (4675351343/5000000000) (9350808781/10000000000) pt214.2 hd17.1 (by norm_num)) (imul_nx (-16883849/10000000000) (16883849/10000000000) pt214.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (-3588887651/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-69995207/200000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (9333818837/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (936769263/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (-180287783/2500000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-69550067/1000000000) := imul_px (-180287783/2500000000) (-69550067/1000000000) hp17 hc17 (by norm_num)
  have hi17 : (1854891939/10000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (1882344279/10000000000) := imul_nn (1854891939/10000000000) (1882344279/10000000000) hp17 hs17 (by norm_num)
  have hS17 : (454374811/2000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (684233723/2500000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (127814329/500000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (754434669/2500000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (3227171/16777216) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (3263819/16777216) := rpow_mid 18 (by norm_num) rp300 rp301 h1 h2
  have hx18r : (2069867475122717287/51200000000000000) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (16562841802865417771/409600000000000000) := imul_nn (2069867475122717287/51200000000000000) (16562841802865417771/409600000000000000) hT hL18 (by norm_num)
  have hx18 := ared 6 (2860497/1048576) (2870831/1048576) hx18r (by norm_num)
  have hd18 := dtrig _ (5597/2048) (5167/1048576) (by norm_num) hx18
  have hc18r : (-2299008603/2500000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9156758089/10000000000) := cos_encl2 _ (5597/2048) (isub (-2299008603/2500000000) (-9156758089/10000000000) (imul_py (-2294112989/2500000000) (-1835268109/2000000000) pt217.1 hd18.1 (by norm_num)) (imul_px (-2447807/1250000000) (2447807/1250000000) pt217.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18r : (982185069/2500000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (4019224941/10000000000) := sin_encl2 _ (5597/2048) (iadd (982185069/2500000000) (4019224941/10000000000) (imul_nn (993489621/2500000000) (3974006733/10000000000) pt217.2 hd18.1 (by norm_num)) (imul_nx (-1413069/312500000) (1413069/312500000) pt217.1 hd18.2 (by norm_num)) (by norm_num))
  have hc18 : (-2299008603/2500000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-9156758089/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc18r; exact hc18r
  have hs18 : (982185069/2500000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (4019224941/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs18r; exact hs18r
  have hr18 : (-1788985243/10000000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-880671267/5000000000) := imul_px (-1788985243/10000000000) (-880671267/5000000000) hp18 hc18 (by norm_num)
  have hi18 : (188927601/2500000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (156379017/2000000000) := imul_nn (188927601/2500000000) (156379017/2000000000) hp18 hs18 (by norm_num)
  have hS18 : (120722203/2500000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (487796179/5000000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (413999623/1250000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (3799633761/10000000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (3129179/16777216) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (3165383/16777216) := rpow_mid 19 (by norm_num) rp302 rp303 h1 h2
  have hx19r : (16868690911639143771/409600000000000000) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (42181664760678859619/1024000000000000000) := imul_nn (16868690911639143771/409600000000000000) (42181664760678859619/1024000000000000000) hT hL19 (by norm_num)
  have hx19 := ared 6 (913365/262144) (916011/262144) hx19r (by norm_num)
  have hd19 := dtrig _ (3573/1024) (1323/262144) (by norm_num) hx19
  have hc19r : (-9418902417/10000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-58652457/62500000) := cos_encl2 _ (3573/1024) (isub (-9418902417/10000000000) (-58652457/62500000) (imul_py (-2350426909/2500000000) (-9401587901/10000000000) pt220.1 hd19.1 (by norm_num)) (imul_nx (-17194781/10000000000) (17194781/10000000000) pt220.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19r : (-690896969/2000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-167977177/500000000) := sin_encl2 _ (3573/1024) (iadd (-690896969/2000000000) (-167977177/500000000) (imul_py (-212939743/625000000) (-3406992497/10000000000) pt220.2 hd19.1 (by norm_num)) (imul_nx (-47448957/10000000000) (47448957/10000000000) pt220.1 hd19.2 (by norm_num)) (by norm_num))
  have hc19 : (-9418902417/10000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-58652457/62500000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc19r; exact hc19r
  have hs19 : (-690896969/2000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-167977177/500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs19r; exact hs19r
  have hr19 : (-444269681/2500000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-175031697/1000000000) := imul_px (-444269681/2500000000) (-175031697/1000000000) hp19 hc19 (by norm_num)
  have hi19 : (-651762939/10000000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-626600569/10000000000) := imul_px (-651762939/10000000000) (-626600569/10000000000) hp19 hs19 (by norm_num)
  have hS19 : (-161773739/1250000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (-193681153/2500000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (532046809/2000000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (396629149/1250000000) := SI_step 18 hI18 hi19 (by norm_num)
  have hL20 := logb20
  have hp20 : (1519483/8388608) ≤ (((20:ℕ)):ℝ)^(-σ) ∧ (((20:ℕ)):ℝ)^(-σ) ≤ (1537371/8388608) := rpow_mid 20 (by norm_num) rp304 rp305 h1 h2
  have hx20r : (17162550195185417721/409600000000000000) ≤ t * Real.log (((20:ℕ)):ℝ) ∧ t * Real.log (((20:ℕ)):ℝ) ≤ (343331888675304934409/8192000000000000000) := imul_nn (17162550195185417721/409600000000000000) (343331888675304934409/8192000000000000000) hT hL20 (by norm_num)
  have hx20 := ared 6 (4405653/1048576) (4416107/1048576) hx20r (by norm_num)
  have hd20 := dtrig _ (8615/2048) (5227/1048576) (by norm_num) hx20
  have hc20r : (-977816503/2000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4801810779/10000000000) := cos_encl2 _ (8615/2048) (isub (-977816503/2000000000) (-4801810779/10000000000) (imul_py (-4845476749/10000000000) (-969083309/2000000000) pt223.1 hd20.1 (by norm_num)) (imul_nx (-21802883/5000000000) (21802883/5000000000) pt223.2 hd20.2 (by norm_num)) (by norm_num))
  have hs20r : (-8771802549/10000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8723385857/10000000000) := sin_encl2 _ (8615/2048) (iadd (-8771802549/10000000000) (-8723385857/10000000000) (imul_py (-4373824273/5000000000) (-437376993/500000000) pt223.2 hd20.1 (by norm_num)) (imul_nx (-24154003/10000000000) (24154003/10000000000) pt223.1 hd20.2 (by norm_num)) (by norm_num))
  have hc20 : (-977816503/2000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ≤ (-4801810779/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc20r; exact hc20r
  have hs20 : (-8771802549/10000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ≤ (-8723385857/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs20r; exact hs20r
  have hr20 : (-448008399/5000000000) ≤ rr 20 σ t ∧ rr 20 σ t ≤ (-108722893/1250000000) := imul_px (-448008399/5000000000) (-108722893/1250000000) hp20 hc20 (by norm_num)
  have hi20 : (-803799323/5000000000) ≤ ii 20 σ t ∧ ii 20 σ t ≤ (-316024697/2000000000) := imul_px (-803799323/5000000000) (-316024697/2000000000) hp20 hs20 (by norm_num)
  have hS20 : (-219020671/1000000000) ≤ SR 20 σ t ∧ SR 20 σ t ≤ (-411126939/2500000000) := SR_step 19 hS19 hr20 (by norm_num)
  have hI20 : (1052635399/10000000000) ≤ SI 20 σ t ∧ SI 20 σ t ≤ (1592909707/10000000000) := SI_step 19 hI19 hi20 (by norm_num)
  have hL21 := logb21
  have hp21 : (2955571/16777216) ≤ (((21:ℕ)):ℝ)^(-σ) ∧ (((21:ℕ)):ℝ)^(-σ) ≤ (2990935/16777216) := rpow_mid 21 (by norm_num) rp306 rp307 h1 h2
  have hx21r : (17442069045712093649/409600000000000000) ≤ t * Real.log (((21:ℕ)):ℝ) ∧ t * Real.log (((21:ℕ)):ℝ) ≤ (2180772393876694639/51200000000000000) := imul_nn (17442069045712093649/409600000000000000) (2180772393876694639/51200000000000000) hT hL21 (by norm_num)
  have hx21 := ared 6 (1280327/262144) (1283001/262144) hx21r (by norm_num)
  have hd21 := dtrig _ (10013/2048) (1337/262144) (by norm_num) hx21
  have hc21r : (1708289291/10000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (904363793/5000000000) := cos_encl2 _ (10013/2048) (isub (1708289291/10000000000) (904363793/5000000000) (imul_nn (879248501/5000000000) (14068159/80000000) pt226.1 hd21.1 (by norm_num)) (imul_nx (-50207711/10000000000) (50207711/10000000000) pt226.2 hd21.2 (by norm_num)) (by norm_num))
  have hs21r : (-2463283769/2500000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1967013851/2000000000) := sin_encl2 _ (10013/2048) (iadd (-2463283769/2500000000) (-1967013851/2000000000) (imul_py (-1230520773/1250000000) (-9844038147/10000000000) pt226.2 hd21.1 (by norm_num)) (imul_px (-2242223/2500000000) (2242223/2500000000) pt226.1 hd21.2 (by norm_num)) (by norm_num))
  have hc21 : (1708289291/10000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ≤ (904363793/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc21r; exact hc21r
  have hs21 : (-2463283769/2500000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ≤ (-1967013851/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs21r; exact hs21r
  have hr21 : (235111/7812500) ≤ rr 21 σ t ∧ rr 21 σ t ≤ (80612103/2500000000) := imul_nn (235111/7812500) (80612103/2500000000) hp21 hc21 (by norm_num)
  have hi21 : (-1756554041/10000000000) ≤ ii 21 σ t ∧ ii 21 σ t ≤ (-346520489/2000000000) := imul_px (-1756554041/10000000000) (-346520489/2000000000) hp21 hs21 (by norm_num)
  have hS21 : (-188926463/1000000000) ≤ SR 21 σ t ∧ SR 21 σ t ≤ (-82628709/625000000) := SR_step 20 hS20 hr21 (by norm_num)
  have hI21 : (-351959321/5000000000) ≤ SI 21 σ t ∧ SI 21 σ t ≤ (-69846369/5000000000) := SI_step 20 hI20 hi21 (by norm_num)
  have hL22 := logb22
  have hp22 : (719547/4194304) ≤ (((22:ℕ)):ℝ)^(-σ) ∧ (((22:ℕ)):ℝ)^(-σ) ≤ (728289/4194304) := rpow_mid 22 (by norm_num) rp308 rp309 h1 h2
  have hx22r : (17708582215284389917/409600000000000000) ≤ t * Real.log (((22:ℕ)):ℝ) ∧ t * Real.log (((22:ℕ)):ℝ) ≤ (354255102452139324291/8192000000000000000) := imul_nn (17708582215284389917/409600000000000000) (354255102452139324291/8192000000000000000) hT hL22 (by norm_num)
  have hx22 := ared 6 (2901791/524288) (2907361/524288) hx22r (by norm_num)
  have hd22 := dtrig _ (5673/1024) (2785/524288) (by norm_num) hx22
  have hc22r : (7327389251/10000000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (7399375511/10000000000) := cos_encl2 _ (5673/1024) (isub (7327389251/10000000000) (7399375511/10000000000) (imul_nn (7363330437/10000000000) (294537373/400000000) pt229.1 hd22.1 (by norm_num)) (imul_nx (-17970593/5000000000) (17970593/5000000000) pt229.2 hd22.2 (by norm_num)) (by norm_num))
  have hs22r : (-3402597023/5000000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6726869959/10000000000) := sin_encl2 _ (5673/1024) (iadd (-3402597023/5000000000) (-6726869959/10000000000) (imul_py (-6766079733/10000000000) (-422874017/625000000) pt229.2 hd22.1 (by norm_num)) (imul_px (-39114313/10000000000) (39114313/10000000000) pt229.1 hd22.2 (by norm_num)) (by norm_num))
  have hc22 : (7327389251/10000000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ≤ (7399375511/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc22r; exact hc22r
  have hs22 : (-3402597023/5000000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ≤ (-6726869959/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs22r; exact hs22r
  have hr22 : (1257038343/10000000000) ≤ rr 22 σ t ∧ rr 22 σ t ≤ (1284810017/10000000000) := imul_nn (1257038343/10000000000) (1284810017/10000000000) hp22 hc22 (by norm_num)
  have hi22 : (-1181637757/10000000000) ≤ ii 22 σ t ∧ ii 22 σ t ≤ (-1154017233/10000000000) := imul_px (-1181637757/10000000000) (-1154017233/10000000000) hp22 hs22 (by norm_num)
  have hS22 : (-632226287/10000000000) ≤ SR 22 σ t ∧ SR 22 σ t ≤ (-37249327/10000000000) := SR_step 21 hS21 hr22 (by norm_num)
  have hI22 : (-1885556399/10000000000) ≤ SI 22 σ t ∧ SI 22 σ t ≤ (-1293709971/10000000000) := SI_step 21 hI21 hi22 (by norm_num)
  have hL23 := logb23
  have hp23 : (2806139/16777216) ≤ (((23:ℕ)):ℝ)^(-σ) ∧ (((23:ℕ)):ℝ)^(-σ) ≤ (2840725/16777216) := rpow_mid 23 (by norm_num) rp310 rp311 h1 h2
  have hx23r : (8981623181526346087/204800000000000000) ≤ t * Real.log (((23:ℕ)):ℝ) ∧ t * Real.log (((23:ℕ)):ℝ) ≤ (359349585605094896529/8192000000000000000) := imul_nn (8981623181526346087/204800000000000000) (359349585605094896529/8192000000000000000) hT hL23 (by norm_num)
  have hx23 := ared 6 (1613871/262144) (1616593/262144) hx23r (by norm_num)
  have hd23 := dtrig _ (12619/2048) (1361/262144) (by norm_num) hx23
  have hc23r : (9919772037/10000000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (4966248751/5000000000) := cos_encl2 _ (12619/2048) (isub (9919772037/10000000000) (4966248751/5000000000) (imul_nn (9926067879/10000000000) (496310083/500000000) pt232.1 hd23.1 (by norm_num)) (imul_nx (-3147921/5000000000) (3147921/5000000000) pt232.2 hd23.2 (by norm_num)) (by norm_num))
  have hs23r : (-1264185133/10000000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-58054951/500000000) := sin_encl2 _ (12619/2048) (iadd (-1264185133/10000000000) (-58054951/500000000) (imul_py (-1212650249/10000000000) (-75789619/625000000) pt232.2 hd23.1 (by norm_num)) (imul_px (-12883721/2500000000) (12883721/2500000000) pt232.1 hd23.2 (by norm_num)) (by norm_num))
  have hc23 : (9919772037/10000000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ≤ (4966248751/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc23r; exact hc23r
  have hs23 : (-1264185133/10000000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ≤ (-58054951/500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs23r; exact hs23r
  have hr23 : (82958517/500000000) ≤ rr 23 σ t ∧ rr 23 σ t ≤ (52555453/312500000) := imul_nn (82958517/500000000) (52555453/312500000) hp23 hc23 (by norm_num)
  have hi23 : (-214052339/10000000000) ≤ ii 23 σ t ∧ ii 23 σ t ≤ (-97102083/5000000000) := imul_px (-214052339/10000000000) (-97102083/5000000000) hp23 hs23 (by norm_num)
  have hS23 : (1026944053/10000000000) ≤ SR 23 σ t ∧ SR 23 σ t ≤ (1644525169/10000000000) := SR_step 22 hS22 hr23 (by norm_num)
  have hI23 : (-1049804369/5000000000) ≤ SI 23 σ t ∧ SI 23 σ t ≤ (-1487914137/10000000000) := SI_step 22 hI22 hi23 (by norm_num)
  have hL24 := logb24
  have hp24 : (2738847/16777216) ≤ (((24:ℕ)):ℝ)^(-σ) ∧ (((24:ℕ)):ℝ)^(-σ) ≤ (2773065/16777216) := rpow_mid 24 (by norm_num) rp312 rp313 h1 h2
  have hx24r : (18207070394057968729/409600000000000000) ≤ t * Real.log (((24:ℕ)):ℝ) ∧ t * Real.log (((24:ℕ)):ℝ) ≤ (364227215334789849701/8192000000000000000) := imul_nn (18207070394057968729/409600000000000000) (364227215334789849701/8192000000000000000) hT hL24 (by norm_num)
  have hx24 := ared 7 (61371/131072) (62789/131072) hx24r (by norm_num)
  have hd24 := dtrig _ (485/1024) (709/131072) (by norm_num) hx24
  have hc24r : (4437184317/5000000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (4461922163/5000000000) := cos_encl2 _ (485/1024) (isub (4437184317/5000000000) (4461922163/5000000000) (imul_nn (4449520691/5000000000) (4449585789/5000000000) pt235.1 hd24.1 (by norm_num)) (imul_px (-6168187/2500000000) (6168187/2500000000) pt235.2 hd24.2 (by norm_num)) (by norm_num))
  have hs24r : (4513017409/10000000000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (921871933/2000000000) := sin_encl2 _ (485/1024) (iadd (4513017409/10000000000) (921871933/2000000000) (imul_nn (4561155171/10000000000) (4561221903/10000000000) pt235.2 hd24.1 (by norm_num)) (imul_px (-24068881/5000000000) (24068881/5000000000) pt235.1 hd24.2 (by norm_num)) (by norm_num))
  have hc24 : (4437184317/5000000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ≤ (4461922163/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc24r; exact hc24r
  have hs24 : (4513017409/10000000000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ≤ (921871933/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs24r; exact hs24r
  have hr24 : (1448722953/10000000000) ≤ rr 24 σ t ∧ rr 24 σ t ≤ (368750101/2500000000) := imul_nn (1448722953/10000000000) (368750101/2500000000) hp24 hc24 (by norm_num)
  have hi24 : (736741077/10000000000) ≤ ii 24 σ t ∧ ii 24 σ t ≤ (380934893/5000000000) := imul_nn (736741077/10000000000) (380934893/5000000000) hp24 hs24 (by norm_num)
  have hS24 : (1237833503/5000000000) ≤ SR 24 σ t ∧ SR 24 σ t ≤ (3119525573/10000000000) := SR_step 23 hS23 hr24 (by norm_num)
  have hI24 : (-1362867661/10000000000) ≤ SI 24 σ t ∧ SI 24 σ t ≤ (-726044351/10000000000) := SI_step 23 hI23 hi24 (by norm_num)
  have e1 := imul_py (-169075849/1250000000) (-531881583/5000000000) hM hS24 (by norm_num)
  have e2 := imul_px (-9533335817/5000000000) (-126938113/125000000) hT hI24 (by norm_num)
  have e3 := icmul (4346168859/1250000000) (1106250303/312500000) (((24:ℕ)):ℝ) (by positivity) hr24 (by norm_num)
  have hPR : (7175036223/5000000000) ≤ PRe 24 σ t ∧ PRe 24 σ t ≤ (2418119749/1000000000) := iadd (7175036223/5000000000) (2418119749/1000000000) (iadd (-10209639213/5000000000) (-5609406103/5000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (6925339979/2000000000) (2727657069/625000000) hT hS24 (by norm_num)
  have f2 := imul_nx (155986091/5000000000) (5909309/100000000) hM hI24 (by norm_num)
  have f3 := icmul (2210223231/1250000000) (1142804679/625000000) (((24:ℕ)):ℝ) (by positivity) hi24 (by norm_num)
  have hPI : (15750894131/10000000000) ≤ PIm 24 σ t ∧ PIm 24 σ t ≤ (12824377537/5000000000) := isub (15750894131/10000000000) (12824377537/5000000000) (isub (6807153799/2000000000) (21665270461/5000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (145/256) ≤ σ ∧ σ ≤ (73/128) := ⟨h1, h2⟩
  have h2s : (17/128) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (9/64) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-639550957/10000000000) (-622498143/10000000000) hM hr24 (by norm_num)
  have u2 := imul_nn (5152331091/5000000000) (2664660967/2500000000) hT hi24 (by norm_num)
  have hY := iadd (386604449/400000000) (401445829/400000000) u1 u2 (by norm_num)
  have v1 := imul_nn (20263021967/10000000000) (10317710651/5000000000) hT hr24 (by norm_num)
  have v2 := imul_py (-165170989/5000000000) (-316568431/10000000000) hM hi24 (by norm_num)
  have hYI := isub (10289795199/5000000000) (262072041/125000000) v1 v2 (by norm_num)
  have hm := imul_py (-618209839/2500000000) (-486755371/2000000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-979852631167/5000000000) (-489686027169/2500000000) hm hsq (by norm_num)
  have hwi := imul_nn (18576240539/10000000000) (19673595429/10000000000) hT h2s (by norm_num)
  have g1 := imul_py (-289056605367/10000000000) (-283767754929/10000000000) hw hr24 (by norm_num)
  have g2 := imul_nn (684293973/5000000000) (749435897/5000000000) hwi hi24 (by norm_num)
  have hZ := iadd (-287688017421/10000000000) (-56453776627/2000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (672795651/2500000000) (2901856121/10000000000) hwi hr24 (by norm_num)
  have g4 := imul_py (-37326005721/2500000000) (-144308724419/10000000000) hw hi24 (by norm_num)
  have hZI := isub (146999907023/10000000000) (30441175801/2000000000) g3 g4 (by norm_num)
  have hPR2 : (1666616571/2000000000) ≤ PRe2 24 σ t ∧ PRe2 24 σ t ≤ (1836854159/1000000000) := PRe2_encl 24 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (2889214417/5000000000) ≤ PIm2 24 σ t ∧ PIm2 24 σ t ≤ (15887452511/10000000000) := PIm2_encl 24 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (1666616571/2000000000)^2 ≤ PRe2 24 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (2889214417/5000000000)^2 ≤ PIm2 24 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 24 σ t (145/256) (73/128) (114607/8192) (2773065/16777216) (1666616571/2000000000) (2889214417/5000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp24.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile9 (σ t : ℝ) (h1 : (145/256) ≤ σ) (h2 : σ ≤ (73/128)) (h3 : (114607/8192) ≤ t) (h4 : t ≤ (57317/4096)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (114607/8192) ≤ t ∧ t ≤ (57317/4096) := ⟨h3, h4⟩
  have hM : (-111/256) ≤ σ - 1 ∧ σ - 1 ≤ (-55/128) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2824741/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (2832401/4194304) := rpow_mid 2 (by norm_num) rp268 rp269 h1 h2
  have hx2r : (39719759461163458749/4096000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (19864558474102661189/2048000000000000000) := imul_nn (39719759461163458749/4096000000000000000) (19864558474102661189/2048000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (1789799/524288) (1791129/524288) hx2r (by norm_num)
  have hd2 := dtrig _ (3497/1024) (665/524288) (by norm_num) hx2
  have hc2r : (-4815942193/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1925005209/2000000000) := cos_encl2 _ (3497/1024) (isub (-4815942193/5000000000) (-1925005209/2000000000) (imul_py (-9628459089/10000000000) (-4814225671/5000000000) pt241.1 hd2.1 (by norm_num)) (imul_nx (-3425297/10000000000) (3425297/10000000000) pt241.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-1356363279/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1344149581/5000000000) := sin_encl2 _ (3497/1024) (iadd (-1356363279/5000000000) (-1344149581/5000000000) (imul_py (-2700513947/10000000000) (-2700511773/10000000000) pt241.2 hd2.1 (by norm_num)) (imul_nx (-12212611/10000000000) (12212611/10000000000) pt241.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-4815942193/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-1925005209/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-1356363279/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-1344149581/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-6504382841/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-648217337/1000000000) := imul_px (-6504382841/10000000000) (-648217337/1000000000) hp2 hc2 (by norm_num)
  have hi2 : (-915948083/5000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-905245407/5000000000) := imul_px (-915948083/5000000000) (-905245407/5000000000) hp2 hs2 (by norm_num)
  have hS2 : (3495617159/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (351782663/1000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-915948083/5000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-905245407/5000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (8966265/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9004831/16777216) := rpow_mid 3 (by norm_num) rp270 rp271 h1 h2
  have hx3r : (62954329283639634523/4096000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (62969160549641015683/4096000000000000000) := imul_nn (62954329283639634523/4096000000000000000) (62969160549641015683/4096000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (367439/131072) (367921/131072) hx3r (by norm_num)
  have hd3 := dtrig _ (5745/2048) (241/131072) (by norm_num) hx3
  have hc3r : (-9445505003/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9433349797/10000000000) := cos_encl2 _ (5745/2048) (isub (-9445505003/10000000000) (-9433349797/10000000000) (imul_py (-9439435379/10000000000) (-9439419421/10000000000) pt242.1 hd3.1 (by norm_num)) (imul_px (-758703/1250000000) (758703/1250000000) pt242.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (3283707761/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (3318425623/10000000000) := sin_encl2 _ (5745/2048) (iadd (3283707761/10000000000) (3318425623/10000000000) (imul_nn (3301063901/10000000000) (3301069483/10000000000) pt242.2 hd3.1 (by norm_num)) (imul_nx (-867807/500000000) (867807/500000000) pt242.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-9445505003/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-9433349797/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (3283707761/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (3318425623/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-316855223/625000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-1008294989/2000000000) := imul_px (-316855223/625000000) (-1008294989/2000000000) hp3 hc3 (by norm_num)
  have hi3 : (877457677/5000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (890548883/5000000000) := imul_nn (877457677/5000000000) (890548883/5000000000) hp3 hs3 (by norm_num)
  have hS3 : (-1574066409/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-304729663/2000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (-19245203/2500000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (-3674131/1250000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (7609523/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (7650847/16777216) := rpow_mid 4 (by norm_num) rp272 rp273 h1 h2
  have hx4r : (79439518922380209753/4096000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (3972911694817987363/204800000000000000) := imul_nn (79439518922380209753/4096000000000000000) (3972911694817987363/204800000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (285661/524288) (288291/524288) hx4r (by norm_num)
  have hd4 := dtrig _ (1121/2048) (1315/524288) (by norm_num) hx4
  have hc4r : (8525917077/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (8552050787/10000000000) := cos_encl2 _ (1121/2048) (isub (8525917077/10000000000) (8552050787/10000000000) (imul_nn (4269485251/5000000000) (4269498681/5000000000) pt243.1 hd4.1 (by norm_num)) (imul_px (-522137/400000000) (522137/400000000) pt243.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (5182941899/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (209031707/400000000) := sin_encl2 _ (1121/2048) (iadd (5182941899/10000000000) (209031707/400000000) (imul_nn (5204359101/10000000000) (5204375473/10000000000) pt243.2 hd4.1 (by norm_num)) (imul_px (-10708601/5000000000) (10708601/5000000000) pt243.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (8525917077/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (8552050787/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (5182941899/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (209031707/400000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (773407961/2000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (121873677/312500000) := imul_nn (773407961/2000000000) (121873677/312500000) hp4 hc4 (by norm_num)
  have hi4 : (2350790237/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (2383097423/10000000000) := imul_nn (2350790237/10000000000) (2383097423/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (573243349/2500000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (2376309349/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (90952377/400000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (3765927/16000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (3350105/8388608) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (6742471/16777216) := rpow_mid 5 (by norm_num) rp274 rp275 h1 h2
  have hx5r : (184452850830227970369/8192000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (9224815282703632183/409600000000000000) := imul_nn (184452850830227970369/8192000000000000000) (9224815282703632183/409600000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (1922385/524288) (1925295/524288) hx5r (by norm_num)
  have hd5 := dtrig _ (7515/2048) (1455/524288) (by norm_num) hx5
  have hc5r : (-4326471573/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8624954293/10000000000) := cos_encl2 _ (7515/2048) (isub (-4326471573/5000000000) (-8624954293/10000000000) (imul_py (-4319482677/5000000000) (-1727786417/2000000000) pt244.1 hd5.1 (by norm_num)) (imul_nx (-218403/156250000) (218403/156250000) pt244.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-5060667913/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-626587367/1250000000) := sin_encl2 _ (7515/2048) (iadd (-5060667913/10000000000) (-626587367/1250000000) (imul_py (-5036693123/10000000000) (-2518336863/5000000000) pt244.2 hd5.1 (by norm_num)) (imul_nx (-2397479/1000000000) (2397479/1000000000) pt244.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-4326471573/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-8624954293/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-5060667913/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-626587367/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-3477467193/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-688898623/2000000000) := imul_px (-3477467193/10000000000) (-688898623/2000000000) hp5 hc5 (by norm_num)
  have hi5 : (-2033794323/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-1000944839/5000000000) := imul_px (-2033794323/10000000000) (-1000944839/5000000000) hp5 hs5 (by norm_num)
  have hS5 : (-1184493797/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-534091883/5000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (120007551/5000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (351814697/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (3019259/8388608) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6080935/16777216) := rpow_mid 6 (by norm_num) rp276 rp277 h1 h2
  have hx6r : (205348177489712656447/8192000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (20539655499559088113/819200000000000000) := imul_nn (205348177489712656447/8192000000000000000) (20539655499559088113/819200000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (1629791/262144) (1631393/262144) hx6r (by norm_num)
  have hd6 := dtrig _ (12739/2048) (801/262144) (by norm_num) hx6
  have hc6r : (4989105363/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (623881437/625000000) := cos_encl2 _ (12739/2048) (isub (4989105363/5000000000) (623881437/625000000) (imul_nn (9980133563/10000000000) (1996036031/2000000000) pt245.1 hd6.1 (by norm_num)) (imul_nx (-1922837/10000000000) (1922837/10000000000) pt245.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-659783723/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-299395227/5000000000) := sin_encl2 _ (12739/2048) (iadd (-659783723/10000000000) (-299395227/5000000000) (imul_py (-314644279/5000000000) (-629285619/10000000000) pt245.2 hd6.1 (by norm_num)) (imul_px (-6099033/2000000000) (6099033/2000000000) pt245.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (4989105363/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (623881437/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-659783723/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-299395227/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (3591394727/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (36180329/100000000) := imul_nn (3591394727/10000000000) (36180329/100000000) hp6 hc6 (by norm_num)
  have hi6 : (-239139911/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-215518887/10000000000) := imul_px (-239139911/10000000000) (-215518887/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (240690093/1000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (1274924567/5000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (875191/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (13629581/1000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (5530313/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (5572515/16777216) := rpow_mid 7 (by norm_num) rp278 rp279 h1 h2
  have hx7r : (223014924452675214053/8192000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (27883433003363611167/1024000000000000000) := imul_nn (223014924452675214053/8192000000000000000) (27883433003363611167/1024000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (547965/262144) (549763/262144) hx7r (by norm_num)
  have hd7 := dtrig _ (67/32) (899/262144) (by norm_num) hx7
  have hc7r : (-1256030713/2500000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4964672197/10000000000) := cos_encl2 _ (67/32) (isub (-1256030713/2500000000) (-4964672197/10000000000) (imul_py (-499441221/1000000000) (-4994382839/10000000000) pt246.1 hd7.1 (by norm_num)) (imul_px (-14855321/5000000000) (14855321/5000000000) pt246.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (8646298899/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (173612113/200000000) := sin_encl2 _ (67/32) (iadd (8646298899/10000000000) (173612113/200000000) (imul_nn (8663426801/10000000000) (2165869437/2500000000) pt246.2 hd7.1 (by norm_num)) (imul_nx (-8563951/5000000000) (8563951/5000000000) pt246.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-1256030713/2500000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-4964672197/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (8646298899/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (173612113/200000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-834375619/5000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-818258261/5000000000) := imul_px (-834375619/5000000000) (-818258261/5000000000) hp7 hc7 (by norm_num)
  have hi7 : (1425049877/5000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (2883243871/10000000000) := imul_nn (1425049877/5000000000) (2883243871/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (184537423/2500000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (228333153/2500000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (570194989/2000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (3019539681/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5124791/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (5166593/16777216) := rpow_mid 8 (by norm_num) rp280 rp281 h1 h2
  have hx8r : (238318556767193806907/8192000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (119187350844514229459/4096000000000000000) := imul_nn (238318556767193806907/8192000000000000000) (119187350844514229459/4096000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (4151183/1048576) (4158577/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (8115/2048) (3697/1048576) (by norm_num) hx8
  have hc8r : (-3421043773/5000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6790449731/10000000000) := cos_encl2 _ (8115/2048) (isub (-3421043773/5000000000) (-6790449731/10000000000) (imul_py (-3408144911/5000000000) (-1363249491/2000000000) pt247.1 hd8.1 (by norm_num)) (imul_nx (-6449431/2500000000) (6449431/2500000000) pt247.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-7341012203/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3646450937/5000000000) := sin_encl2 _ (8115/2048) (iadd (-7341012203/10000000000) (-3646450937/5000000000) (imul_py (-3658489889/5000000000) (-7316934299/10000000000) pt247.2 hd8.1 (by norm_num)) (imul_nx (-961297/400000000) (961297/400000000) pt247.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-3421043773/5000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-6790449731/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-7341012203/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-3646450937/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-2107040979/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-1037109961/5000000000) := imul_px (-2107040979/10000000000) (-1037109961/5000000000) hp8 hc8 (by norm_num)
  have hi8 : (-1130343147/5000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-222769963/1000000000) := imul_px (-1130343147/5000000000) (-222769963/1000000000) hp8 hs8 (by norm_num)
  have hS8 : (-1368891287/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-116088731/1000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (590288651/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (791840051/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (2395925/8388608) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (604145/2097152) := rpow_mid 9 (by norm_num) rp282 rp283 h1 h2
  have hx9r : (62954329283666223347/2048000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (125938321099231191187/4096000000000000000) := imul_nn (62954329283666223347/2048000000000000000) (125938321099231191187/4096000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (367439/65536) (367921/65536) hx9r (by norm_num)
  have hd9 := dtrig _ (5745/1024) (241/65536) (by norm_num) hx9
  have hc9r : (1949404411/2500000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (1568701117/2000000000) := cos_encl2 _ (5745/1024) (isub (1949404411/2500000000) (1568701117/2000000000) (imul_nn (3910267587/5000000000) (1564117611/2000000000) pt248.1 hd9.1 (by norm_num)) (imul_nx (-2291753/1000000000) (2291753/1000000000) pt248.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-1252161119/2000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6203245091/10000000000) := sin_encl2 _ (5745/1024) (iadd (-1252161119/2000000000) (-6203245091/10000000000) (imul_py (-6232046413/10000000000) (-6232004273/10000000000) pt248.2 hd9.1 (by norm_num)) (imul_px (-14379591/5000000000) (14379591/5000000000) pt248.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (1949404411/2500000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (1568701117/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-1252161119/2000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-6203245091/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (278391049/1250000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (2259547559/10000000000) := imul_nn (278391049/1250000000) (2259547559/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (-1803605269/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-1771749257/10000000000) := imul_px (-1803605269/10000000000) (-1771749257/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (171647421/2000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (1098660249/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-606658309/5000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-489954603/5000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (4512395/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (2276585/8388608) := rpow_mid 10 (by norm_num) rp284 rp285 h1 h2
  have hx10r : (26389236975266135777/819200000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (65988634887595430673/2048000000000000000) := imul_nn (26389236975266135777/819200000000000000) (65988634887595430673/2048000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (418091/524288) (422101/524288) hx10r (by norm_num)
  have hd10 := dtrig _ (1641/2048) (2005/524288) (by norm_num) hx10
  have hc10r : (3465218181/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (6985421601/10000000000) := cos_encl2 _ (1641/2048) (isub (3465218181/5000000000) (6985421601/10000000000) (imul_nn (6957903541/10000000000) (3478977211/5000000000) pt249.1 hd10.1 (by norm_num)) (imul_px (-27467179/10000000000) (27467179/10000000000) pt249.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (1788934667/2500000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (3604504441/5000000000) := sin_encl2 _ (1641/2048) (iadd (1788934667/2500000000) (3604504441/5000000000) (imul_nn (3591173757/5000000000) (1795600009/2500000000) pt249.2 hd10.1 (by norm_num)) (imul_px (-13304423/5000000000) (13304423/5000000000) pt249.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (3465218181/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (6985421601/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (1788934667/2500000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (3604504441/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (466002023/2500000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (1895774131/10000000000) := imul_nn (466002023/2500000000) (1895774131/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (1924605333/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (1956453501/10000000000) := imul_nn (1924605333/10000000000) (1956453501/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (2722245197/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (149721719/500000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (142257743/2000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (195308859/2000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (8347/32768) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (134809/524288) := rpow_mid 11 (by norm_num) rp286 rp287 h1 h2
  have hx11r : (137407791764747759219/4096000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (137440163351035357371/4096000000000000000) := imul_nn (137407791764747759219/4096000000000000000) (137440163351035357371/4096000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (2234225/1048576) (2242703/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (1093/512) (4239/1048576) (by norm_num) hx11
  have hc11r : (-5379615973/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2655620301/5000000000) := cos_encl2 _ (1093/512) (isub (-5379615973/10000000000) (-2655620301/5000000000) (imul_py (-334090633/625000000) (-5345406447/10000000000) pt250.1 hd11.1 (by norm_num)) (imul_px (-6833169/2000000000) (6833169/2000000000) pt250.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (32928599/39062500) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (8473009711/10000000000) := sin_encl2 _ (1093/512) (iadd (32928599/39062500) (8473009711/10000000000) (imul_nn (8451330997/10000000000) (4225700029/5000000000) pt250.2 hd11.1 (by norm_num)) (imul_nx (-21609653/10000000000) (21609653/10000000000) pt250.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-5379615973/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-2655620301/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (32928599/39062500) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (8473009711/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-276649723/2000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-1352933511/10000000000) := imul_px (-276649723/2000000000) (-1352933511/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (2147304811/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (272330753/1250000000) := imul_nn (2147304811/10000000000) (272330753/1250000000) hp11 hs11 (by norm_num)
  have hS11 : (669498291/5000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (1641500869/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (1429296763/5000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (3155190319/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (4066765/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (4106437/16777216) := rpow_mid 12 (by norm_num) rp288 rp289 h1 h2
  have hx12r : (284787696412145929241/8192000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (142427394445949980081/4096000000000000000) := imul_nn (284787696412145929241/8192000000000000000) (142427394445949980081/4096000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (1755163/524288) (1759717/524288) hx12r (by norm_num)
  have hd12 := dtrig _ (6865/2048) (2277/524288) (by norm_num) hx12
  have hc12r : (-195768521/200000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4885093969/5000000000) := cos_encl2 _ (6865/2048) (isub (-195768521/200000000) (-4885093969/5000000000) (imul_py (-9779353109/10000000000) (-9779260879/10000000000) pt251.1 hd12.1 (by norm_num)) (imul_nx (-9072941/10000000000) (9072941/10000000000) pt251.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-1065775731/5000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1023293827/5000000000) := sin_encl2 _ (6865/2048) (iadd (-1065775731/5000000000) (-1023293827/5000000000) (imul_py (-208907941/1000000000) (-1044529853/5000000000) pt251.2 hd12.1 (by norm_num)) (imul_nx (-10618013/2500000000) (10618013/2500000000) pt251.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-195768521/200000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-4885093969/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-1065775731/5000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-1023293827/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-598960443/2500000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-592068707/2500000000) := imul_px (-598960443/2500000000) (-592068707/2500000000) hp12 hc12 (by norm_num)
  have hi12 : (-521724331/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-124022231/2500000000) := imul_px (-521724331/10000000000) (-124022231/2500000000) hp12 hs12 (by norm_num)
  have hS12 : (-105684519/1000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-726773959/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (467373839/2000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (531820279/2000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (3885293/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (1962211/8388608) := rpow_mid 13 (by norm_num) rp290 rp291 h1 h2
  have hx13r : (293961151010486869593/8192000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (14701520232167410031/409600000000000000) := imul_nn (293961151010486869593/8192000000000000000) (14701520232167410031/409600000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (4684903/1048576) (4693913/1048576) hx13r (by norm_num)
  have hd13 := dtrig _ (9159/2048) (4505/1048576) (by norm_num) hx13
  have hc13r : (-121045117/500000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-467484331/2000000000) := cos_encl2 _ (9159/2048) (isub (-121045117/500000000) (-467484331/2000000000) (imul_py (-2379172977/10000000000) (-1189575509/5000000000) pt252.1 hd13.1 (by norm_num)) (imul_nx (-41729363/10000000000) (41729363/10000000000) pt252.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-9723075809/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9702542871/10000000000) := sin_encl2 _ (9159/2048) (iadd (-9723075809/10000000000) (-9702542871/10000000000) (imul_py (-9712854161/10000000000) (-9712764519/10000000000) pt252.2 hd13.1 (by norm_num)) (imul_nx (-638853/625000000) (638853/625000000) pt252.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-121045117/500000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-467484331/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-9723075809/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-9702542871/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-35392651/625000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-270651817/5000000000) := imul_px (-35392651/625000000) (-270651817/5000000000) hp13 hc13 (by norm_num)
  have hi13 : (-2274361409/10000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-28086619/125000000) := imul_px (-2274361409/10000000000) (-28086619/125000000) hp13 hs13 (by norm_num)
  have hS13 : (-811563803/5000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-1268077593/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (31253893/5000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (26379/640000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (465563/2097152) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (3763103/16777216) := rpow_mid 14 (by norm_num) rp292 rp293 h1 h2
  have hx14r : (3780680542188854653/102400000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (18907856120201123023/512000000000000000) := imul_nn (3780680542188854653/102400000000000000) (18907856120201123023/512000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (2886089/524288) (2890807/524288) hx14r (by norm_num)
  have hd14 := dtrig _ (11283/2048) (2359/524288) (by norm_num) hx14
  have hc14r : (222510209/312500000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (3591647693/5000000000) := cos_encl2 _ (11283/2048) (isub (222510209/312500000) (3591647693/5000000000) (imul_nn (7151774839/10000000000) (1430369447/2000000000) pt253.1 hd14.1 (by norm_num)) (imul_nx (-31448151/10000000000) (31448151/10000000000) pt253.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-7021534119/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3478552409/5000000000) := sin_encl2 _ (11283/2048) (iadd (-7021534119/10000000000) (-3478552409/5000000000) (imul_py (-1747338711/2500000000) (-6989284093/10000000000) pt253.2 hd14.1 (by norm_num)) (imul_px (-1287171/400000000) (1287171/400000000) pt253.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (222510209/312500000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (3591647693/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-7021534119/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-3478552409/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (1580696417/10000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (1611201789/10000000000) := imul_nn (1580696417/10000000000) (1611201789/10000000000) hp14 hc14 (by norm_num)
  have hi14 : (-98432437/625000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-1544461531/10000000000) := imul_px (-98432437/625000000) (-1544461531/10000000000) hp14 hs14 (by norm_num)
  have hS14 : (-42431189/10000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (85781049/2500000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-756205603/5000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (-141536207/1250000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (27975/131072) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (3618885/16777216) := rpow_mid 15 (by norm_num) rp294 rp295 h1 h2
  have hx15r : (310361509397613365497/8192000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (606317630377447703/16000000000000000) := imul_nn (310361509397613365497/8192000000000000000) (606317630377447703/16000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 6 (48971/262144) (51381/262144) hx15r (by norm_num)
  have hd15 := dtrig _ (49/256) (1205/262144) (by norm_num) hx15
  have hc15r : (1226066041/1250000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (9826121581/10000000000) := cos_encl2 _ (49/256) (isub (1226066041/1250000000) (9826121581/10000000000) (imul_nn (4908636547/5000000000) (1963475363/2000000000) pt254.1 hd15.1 (by norm_num)) (imul_px (-4372383/5000000000) (4372383/5000000000) pt254.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (232156097/1250000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (38950483/200000000) := sin_encl2 _ (49/256) (iadd (232156097/1250000000) (38950483/200000000) (imul_nn (1902376413/10000000000) (1902396513/10000000000) pt254.2 hd15.1 (by norm_num)) (imul_px (-45127637/10000000000) (45127637/10000000000) pt254.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (1226066041/1250000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (9826121581/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (232156097/1250000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (38950483/200000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (1046728439/5000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (423903513/2000000000) := imul_nn (1046728439/5000000000) (423903513/2000000000) hp15 hc15 (by norm_num)
  have hi15 : (3963969/100000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (210042773/5000000000) := imul_nn (3963969/100000000) (210042773/5000000000) hp15 hs15 (by norm_num)
  have hS15 : (2051025689/10000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (2462641761/10000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-558007153/5000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-71220411/1000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (3451397/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (3488985/16777216) := rpow_mid 16 (by norm_num) rp296 rp297 h1 h2
  have hx16r : (158879037844813482547/4096000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (39729116948167206573/1024000000000000000) := imul_nn (158879037844813482547/4096000000000000000) (39729116948167206573/1024000000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (1142543/1048576) (1152241/1048576) hx16r (by norm_num)
  have hd16 := dtrig _ (2241/2048) (4849/1048576) (by norm_num) hx16
  have hc16r : (2273047147/5000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (2314162829/5000000000) := cos_encl2 _ (2241/2048) (isub (2273047147/5000000000) (2314162829/5000000000) (imul_nn (4587185451/10000000000) (4587234501/10000000000) pt255.1 hd16.1 (by norm_num)) (imul_px (-41091157/10000000000) (41091157/10000000000) pt255.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (8864482817/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (8907003939/10000000000) := sin_encl2 _ (2241/2048) (iadd (8864482817/10000000000) (8907003939/10000000000) (imul_nn (69419499/78125000) (2221447721/2500000000) pt255.2 hd16.1 (by norm_num)) (imul_px (-4242611/2000000000) (4242611/2000000000) pt255.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (2273047147/5000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (2314162829/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (8864482817/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (8907003939/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (9352193/100000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (962505269/10000000000) := imul_nn (9352193/100000000) (962505269/10000000000) hp16 hc16 (by norm_num)
  have hi16 : (182359513/1000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (185229797/1000000000) := imul_nn (182359513/1000000000) (185229797/1000000000) hp16 hs16 (by norm_num)
  have hS16 : (2986244989/10000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (342514703/1000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (88447603/1250000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (57004693/500000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (416763/2097152) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (1685607/8388608) := rpow_mid 17 (by norm_num) rp298 rp299 h1 h2
  have hx17r : (81176520430535754133/2048000000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (162391289241321431187/4096000000000000000) := imul_nn (81176520430535754133/2048000000000000000) (162391289241321431187/4096000000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (2031677/1048576) (2041795/1048576) hx17r (by norm_num)
  have hd17 := dtrig _ (1989/1024) (5059/1048576) (by norm_num) hx17
  have hc17r : (-3675894691/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-717189011/2000000000) := cos_encl2 _ (1989/1024) (isub (-3675894691/10000000000) (-717189011/2000000000) (imul_py (-3630941003/10000000000) (-3630898743/10000000000) pt256.1 hd17.1 (by norm_num)) (imul_px (-5619211/1250000000) (5619211/1250000000) pt256.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (9299898327/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (9335042727/10000000000) := sin_encl2 _ (1989/1024) (iadd (9299898327/10000000000) (9335042727/10000000000) (imul_nn (1863483261/2000000000) (9317524749/10000000000) pt256.2 hd17.1 (by norm_num)) (imul_nx (-8758989/5000000000) (8758989/5000000000) pt256.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (-3675894691/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-717189011/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (9299898327/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (9335042727/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (-738634327/10000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-89078499/1250000000) := imul_px (-738634327/10000000000) (-89078499/1250000000) hp17 hc17 (by norm_num)
  have hi17 : (1848150981/10000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (1875783607/10000000000) := imul_nn (1848150981/10000000000) (1875783607/10000000000) hp17 hs17 (by norm_num)
  have hS17 : (1123805331/5000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (1356259519/5000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (511146361/2000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (3015877467/10000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (3227171/16777216) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (3263819/16777216) := rpow_mid 18 (by norm_num) rp300 rp301 h1 h2
  have hx18r : (41407104507137242121/1024000000000000000) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (8283371902369289401/204800000000000000) := imul_nn (41407104507137242121/1024000000000000000) (8283371902369289401/204800000000000000) hT hL18 (by norm_num)
  have hx18 := ared 6 (2870295/1048576) (2880489/1048576) hx18r (by norm_num)
  have hd18 := dtrig _ (351/128) (5097/1048576) (by norm_num) hx18
  have hc18r : (-9231827267/10000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9193913393/10000000000) := cos_encl2 _ (351/128) (isub (-9231827267/10000000000) (-9193913393/10000000000) (imul_py (-575807797/625000000) (-2303203977/2500000000) pt257.1 hd18.1 (by norm_num)) (imul_px (-3780503/2000000000) (3780503/2000000000) pt257.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18r : (384387499/1000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (3933486741/10000000000) := sin_encl2 _ (351/128) (iadd (384387499/1000000000) (3933486741/10000000000) (imul_nn (1944328947/5000000000) (3888703837/10000000000) pt257.2 hd18.1 (by norm_num)) (imul_nx (-5597863/1250000000) (5597863/1250000000) pt257.1 hd18.2 (by norm_num)) (by norm_num))
  have hc18 : (-9231827267/10000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-9193913393/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc18r; exact hc18r
  have hs18 : (384387499/1000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (3933486741/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs18r; exact hs18r
  have hr18 : (-1795948341/10000000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-22106119/125000000) := imul_px (-1795948341/10000000000) (-22106119/125000000) hp18 hc18 (by norm_num)
  have hi18 : (369693097/5000000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (765215681/10000000000) := imul_nn (369693097/5000000000) (765215681/10000000000) hp18 hs18 (by norm_num)
  have hS18 : (451662321/10000000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (472014759/5000000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (3295117999/10000000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (945273287/2500000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (3129179/16777216) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (3165383/16777216) := rpow_mid 19 (by norm_num) rp302 rp303 h1 h2
  have hx19r : (337453318085220343893/8192000000000000000) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (21095801121116774689/512000000000000000) := imul_nn (337453318085220343893/8192000000000000000) (21095801121116774689/512000000000000000) hT hL19 (by norm_num)
  have hx19 := ared 6 (1831567/524288) (1836913/524288) hx19r (by norm_num)
  have hd19 := dtrig _ (7165/2048) (2673/524288) (by norm_num) hx19
  have hc19r : (-9387509427/10000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-93517593/100000000) := cos_encl2 _ (7165/2048) (isub (-9387509427/10000000000) (-93517593/100000000) (imul_py (-9369695251/10000000000) (-2342393369/2500000000) pt258.1 hd19.1 (by norm_num)) (imul_nx (-556693/312500000) (556693/312500000) pt258.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19r : (-885470203/2500000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3446295559/10000000000) := sin_encl2 _ (7165/2048) (iadd (-885470203/2500000000) (-3446295559/10000000000) (imul_py (-873527723/2500000000) (-3494065479/10000000000) pt258.2 hd19.1 (by norm_num)) (imul_nx (-149281/31250000) (149281/31250000) pt258.1 hd19.2 (by norm_num)) (by norm_num))
  have hc19 : (-9387509427/10000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-93517593/100000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc19r; exact hc19r
  have hs19 : (-885470203/2500000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-3446295559/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs19r; exact hs19r
  have hr19 : (-22139447/125000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-872115159/5000000000) := imul_px (-22139447/125000000) (-872115159/5000000000) hp19 hc19 (by norm_num)
  have hi19 : (-66825207/1000000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-642781/10000000) := imul_px (-66825207/1000000000) (-642781/10000000) hp19 hs19 (by norm_num)
  have hS19 : (-1319493439/10000000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (-1000251/12500000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (2626865929/10000000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (784578037/2500000000) := SI_step 18 hI18 hi19 (by norm_num)
  have hL20 := logb20
  have hp20 : (1519483/8388608) ≤ (((20:ℕ)):ℝ)^(-σ) ∧ (((20:ℕ)):ℝ)^(-σ) ≤ (1537371/8388608) := rpow_mid 20 (by norm_num) rp304 rp305 h1 h2
  have hx20r : (343331888675094286743/8192000000000000000) ≤ t * Real.log (((20:ℕ)):ℝ) ∧ t * Real.log (((20:ℕ)):ℝ) ≤ (171706386723345458179/4096000000000000000) := imul_nn (343331888675094286743/8192000000000000000) (171706386723345458179/4096000000000000000) hT hL20 (by norm_num)
  have hx20 := ared 6 (1103945/262144) (1106615/262144) hx20r (by norm_num)
  have hd20 := dtrig _ (8635/2048) (1335/262144) (by norm_num) hx20
  have hc20r : (-4804608111/10000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4714971771/10000000000) := cos_encl2 _ (8635/2048) (isub (-4804608111/10000000000) (-4714971771/10000000000) (imul_py (-4759820803/10000000000) (-4759759079/10000000000) pt259.1 hd20.1 (by norm_num)) (imul_nx (-11196827/2500000000) (11196827/2500000000) pt259.2 hd20.2 (by norm_num)) (by norm_num))
  have hs20r : (-8818789749/10000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8770195779/10000000000) := sin_encl2 _ (8635/2048) (iadd (-8818789749/10000000000) (-8770195779/10000000000) (imul_py (-4397274893/5000000000) (-4397217871/5000000000) pt259.2 hd20.1 (by norm_num)) (imul_nx (-24239963/10000000000) (24239963/10000000000) pt259.1 hd20.2 (by norm_num)) (by norm_num))
  have hc20 : (-4804608111/10000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ≤ (-4714971771/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc20r; exact hc20r
  have hs20 : (-8818789749/10000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ≤ (-8770195779/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs20r; exact hs20r
  have hr20 : (-440267633/5000000000) ≤ rr 20 σ t ∧ rr 20 σ t ≤ (-854053431/10000000000) := imul_px (-440267633/5000000000) (-854053431/10000000000) hp20 hc20 (by norm_num)
  have hi20 : (-808104969/5000000000) ≤ ii 20 σ t ∧ ii 20 σ t ≤ (-158860247/1000000000) := imul_px (-808104969/5000000000) (-158860247/1000000000) hp20 hs20 (by norm_num)
  have hS20 : (-440005741/2000000000) ≤ SR 20 σ t ∧ SR 20 σ t ≤ (-1654254231/10000000000) := SR_step 19 hS19 hr20 (by norm_num)
  have hI20 : (1010655991/10000000000) ≤ SI 20 σ t ∧ SI 20 σ t ≤ (774854839/5000000000) := SI_step 19 hI19 hi20 (by norm_num)
  have hL21 := logb21
  have hp21 : (2955571/16777216) ≤ (((21:ℕ)):ℝ)^(-σ) ∧ (((21:ℕ)):ℝ)^(-σ) ≤ (2990935/16777216) := rpow_mid 21 (by norm_num) rp306 rp307 h1 h2
  have hx21r : (348923583020060379967/8192000000000000000) ≤ t * Real.log (((21:ℕ)):ℝ) ∧ t * Real.log (((21:ℕ)):ℝ) ≤ (1090643078519030309/25600000000000000) := imul_nn (348923583020060379967/8192000000000000000) (1090643078519030309/25600000000000000) hT hL21 (by norm_num)
  have hx21 := ared 6 (5131427/1048576) (5142365/1048576) hx21r (by norm_num)
  have hd21 := dtrig _ (10033/2048) (5469/1048576) (by norm_num) hx21
  have hc21r : (450823011/2500000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (190582059/1000000000) := cos_encl2 _ (10033/2048) (isub (450823011/2500000000) (190582059/1000000000) (imul_nn (231817963/1250000000) (185456893/1000000000) pt260.1 hd21.1 (by norm_num)) (imul_nx (-2562583/500000000) (2562583/500000000) pt260.2 hd21.2 (by norm_num)) (by norm_num))
  have hs21r : (-4918098391/5000000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9816717579/10000000000) := sin_encl2 _ (10033/2048) (iadd (-4918098391/5000000000) (-9816717579/10000000000) (imul_py (-9826524009/10000000000) (-614149397/625000000) pt260.2 hd21.1 (by norm_num)) (imul_px (-9672773/10000000000) (9672773/10000000000) pt260.1 hd21.2 (by norm_num)) (by norm_num))
  have hc21 : (450823011/2500000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ≤ (190582059/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc21r; exact hc21r
  have hs21 : (-4918098391/5000000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ≤ (-9816717579/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs21r; exact hs21r
  have hr21 : (39709789/1250000000) ≤ rr 21 σ t ∧ rr 21 σ t ≤ (339757533/10000000000) := imul_nn (39709789/1250000000) (339757533/10000000000) hp21 hc21 (by norm_num)
  have hi21 : (-175353439/1000000000) ≤ ii 21 σ t ∧ ii 21 σ t ≤ (-432342377/2500000000) := imul_px (-175353439/1000000000) (-432342377/2500000000) hp21 hs21 (by norm_num)
  have hS21 : (-1882350393/10000000000) ≤ SR 21 σ t ∧ SR 21 σ t ≤ (-657248349/5000000000) := SR_step 20 hS20 hr21 (by norm_num)
  have hI21 : (-742878399/10000000000) ≤ SI 21 σ t ∧ SI 21 σ t ≤ (-17965983/1000000000) := SI_step 20 hI20 hi21 (by norm_num)
  have hL22 := logb22
  have hp22 : (719547/4194304) ≤ (((22:ℕ)):ℝ)^(-σ) ∧ (((22:ℕ)):ℝ)^(-σ) ≤ (728289/4194304) := rpow_mid 22 (by norm_num) rp308 rp309 h1 h2
  have hx22r : (354255102451928447411/8192000000000000000) ≤ t * Real.log (((22:ℕ)):ℝ) ∧ t * Real.log (((22:ℕ)):ℝ) ≤ (177169280299190011521/4096000000000000000) := imul_nn (354255102451928447411/8192000000000000000) (177169280299190011521/4096000000000000000) hT hL22 (by norm_num)
  have hx22 := ared 6 (5813823/1048576) (5824961/1048576) hx22r (by norm_num)
  have hd22 := dtrig _ (5683/1024) (5569/1048576) (by norm_num) hx22
  have hc22r : (7393501263/10000000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (7464708277/10000000000) := cos_encl2 _ (5683/1024) (isub (7393501263/10000000000) (7464708277/10000000000) (imul_nn (7429052381/10000000000) (7429157159/10000000000) pt261.1 hd22.1 (by norm_num)) (imul_nx (-17775559/5000000000) (17775559/5000000000) pt261.2 hd22.2 (by norm_num)) (by norm_num))
  have hs22r : (-6733306053/10000000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1330859791/2000000000) := sin_encl2 _ (5683/1024) (iadd (-6733306053/10000000000) (-1330859791/2000000000) (imul_py (-1673462427/2500000000) (-66937553/100000000) pt261.2 hd22.1 (by norm_num)) (imul_px (-7891269/2000000000) (7891269/2000000000) pt261.1 hd22.2 (by norm_num)) (by norm_num))
  have hc22 : (7393501263/10000000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ≤ (7464708277/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc22r; exact hc22r
  have hs22 : (-6733306053/10000000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ≤ (-1330859791/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs22r; exact hs22r
  have hr22 : (634190041/5000000000) ≤ rr 22 σ t ∧ rr 22 σ t ≤ (324038561/2500000000) := imul_nn (634190041/5000000000) (324038561/2500000000) hp22 hc22 (by norm_num)
  have hi22 : (-36536103/312500000) ≤ ii 22 σ t ∧ ii 22 σ t ≤ (-142695929/1250000000) := imul_px (-36536103/312500000) (-142695929/1250000000) hp22 hs22 (by norm_num)
  have hS22 : (-613970311/10000000000) ≤ SR 22 σ t ∧ SR 22 σ t ≤ (-9171227/5000000000) := SR_step 21 hS21 hr22 (by norm_num)
  have hI22 : (-382406739/2000000000) ≤ SI 22 σ t ∧ SI 22 σ t ≤ (-660613631/5000000000) := SI_step 21 hI21 hi22 (by norm_num)
  have hL23 := logb23
  have hp23 : (2806139/16777216) ≤ (((23:ℕ)):ℝ)^(-σ) ∧ (((23:ℕ)):ℝ)^(-σ) ≤ (2840725/16777216) := rpow_mid 23 (by norm_num) rp310 rp311 h1 h2
  have hx23r : (179674792802441952521/4096000000000000000) ≤ t * Real.log (((23:ℕ)):ℝ) ∧ t * Real.log (((23:ℕ)):ℝ) ≤ (179717121974462503899/4096000000000000000) := imul_nn (179674792802441952521/4096000000000000000) (179717121974462503899/4096000000000000000) hT hL23 (by norm_num)
  have hx23 := ared 6 (808269/131072) (809651/131072) hx23r (by norm_num)
  have hd23 := dtrig _ (395/64) (691/131072) (by norm_num) hx23
  have hc23r : (9932119837/10000000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (4971985043/5000000000) := cos_encl2 _ (395/64) (isub (9932119837/10000000000) (4971985043/5000000000) (imul_nn (2484493977/2500000000) (1987622803/2000000000) pt262.1 hd23.1 (by norm_num)) (imul_nx (-5856071/10000000000) (5856071/10000000000) pt262.2 hd23.2 (by norm_num)) (by norm_num))
  have hs23r : (-2907997/25000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-264599411/2500000000) := sin_encl2 _ (395/64) (iadd (-2907997/25000000) (-264599411/2500000000) (imul_py (-1110805941/10000000000) (-1110790503/10000000000) pt262.2 hd23.1 (by norm_num)) (imul_px (-52392859/10000000000) (52392859/10000000000) pt262.1 hd23.2 (by norm_num)) (by norm_num))
  have hc23 : (9932119837/10000000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ≤ (4971985043/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc23r; exact hc23r
  have hs23 : (-2907997/25000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ≤ (-264599411/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs23r; exact hs23r
  have hr23 : (83061781/500000000) ≤ rr 23 σ t ∧ rr 23 σ t ≤ (841858519/5000000000) := imul_nn (83061781/500000000) (841858519/5000000000) hp23 hc23 (by norm_num)
  have hi23 : (-49238323/2500000000) ≤ ii 23 σ t ∧ ii 23 σ t ≤ (-35405289/2000000000) := imul_px (-49238323/2500000000) (-35405289/2000000000) hp23 hs23 (by norm_num)
  have hS23 : (1047265309/10000000000) ≤ SR 23 σ t ∧ SR 23 σ t ≤ (208171823/1250000000) := SR_step 22 hS22 hr23 (by norm_num)
  have hI23 : (-2108986987/10000000000) ≤ SI 23 σ t ∧ SI 23 σ t ≤ (-1498253707/10000000000) := SI_step 22 hI22 hi23 (by norm_num)
  have hL24 := logb24
  have hp24 : (2738847/16777216) ≤ (((24:ℕ)):ℝ)^(-σ) ∧ (((24:ℕ)):ℝ)^(-σ) ≤ (2773065/16777216) := rpow_mid 24 (by norm_num) rp312 rp313 h1 h2
  have hx24r : (364227215334578743607/8192000000000000000) ≤ t * Real.log (((24:ℕ)):ℝ) ∧ t * Real.log (((24:ℕ)):ℝ) ≤ (182156511394104634231/4096000000000000000) := imul_nn (364227215334578743607/8192000000000000000) (182156511394104634231/4096000000000000000) hT hL24 (by norm_num)
  have hx24 := ared 7 (502297/1048576) (513511/1048576) hx24r (by norm_num)
  have hd24 := dtrig _ (31/64) (5607/1048576) (by norm_num) hx24
  have hc24r : (110307941/125000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (8874561331/10000000000) := cos_encl2 _ (31/64) (isub (110307941/125000000) (8874561331/10000000000) (imul_nn (1769907009/2000000000) (4424830783/5000000000) pt263.1 hd24.1 (by norm_num)) (imul_px (-4979953/2000000000) (4979953/2000000000) pt263.2 hd24.2 (by norm_num)) (by norm_num))
  have hs24r : (2304582761/5000000000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (1175968709/2500000000) := sin_encl2 _ (31/64) (iadd (2304582761/5000000000) (1175968709/2500000000) (imul_nn (1164121723/2500000000) (2328276733/5000000000) pt263.2 hd24.1 (by norm_num)) (imul_px (-4732137/1000000000) (4732137/1000000000) pt263.1 hd24.2 (by norm_num)) (by norm_num))
  have hc24 : (110307941/125000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ≤ (8874561331/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc24r; exact hc24r
  have hs24 : (2304582761/5000000000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ≤ (1175968709/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs24r; exact hs24r
  have hr24 : (720302041/5000000000) ≤ rr 24 σ t ∧ rr 24 σ t ≤ (733427269/5000000000) := imul_nn (720302041/5000000000) (733427269/5000000000) hp24 hc24 (by norm_num)
  have hi24 : (94054633/1250000000) ≤ ii 24 σ t ∧ ii 24 σ t ≤ (1518539/19531250) := imul_nn (94054633/1250000000) (1518539/19531250) hp24 hs24 (by norm_num)
  have hS24 : (2487869391/10000000000) ≤ SR 24 σ t ∧ SR 24 σ t ≤ (1566114561/5000000000) := SR_step 23 hS23 hr24 (by norm_num)
  have hI24 : (-1356549923/10000000000) ≤ SI 24 σ t ∧ SI 24 σ t ≤ (-720761739/10000000000) := SI_step 23 hI23 hi24 (by norm_num)
  have hL25 := logb25
  have hp25 : (668955/4194304) ≤ (((25:ℕ)):ℝ)^(-σ) ∧ (((25:ℕ)):ℝ)^(-σ) ≤ (1354841/8388608) := rpow_mid 25 (by norm_num) rp314 rp315 h1 h2
  have hx25r : (46113212707570201049/1024000000000000000) ≤ t * Real.log (((25:ℕ)):ℝ) ∧ t * Real.log (((25:ℕ)):ℝ) ≤ (184496305654022147383/4096000000000000000) := imul_nn (46113212707570201049/1024000000000000000) (184496305654022147383/4096000000000000000) hT hL25 (by norm_num)
  have hx25 := ared 7 (1101143/1048576) (1112745/1048576) hx25r (by norm_num)
  have hd25 := dtrig _ (1081/1024) (5801/1048576) (by norm_num) hx25
  have hc25r : (4878280849/10000000000) ≤ Real.cos (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (4974642827/10000000000) := cos_encl2 _ (1081/1024) (isub (4878280849/10000000000) (4974642827/10000000000) (imul_nn (2463212071/5000000000) (2463249767/5000000000) pt264.1 hd25.1 (by norm_num)) (imul_px (-48143293/10000000000) (48143293/10000000000) pt264.2 hd25.2 (by norm_num)) (by norm_num))
  have hs25r : (2168721957/2500000000) ≤ Real.sin (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (10911913/12500000) := sin_encl2 _ (1081/1024) (iadd (2168721957/2500000000) (10911913/12500000) (imul_nn (135970977/156250000) (87022757/100000000) pt264.2 hd25.1 (by norm_num)) (imul_px (-272547/100000000) (272547/100000000) pt264.1 hd25.2 (by norm_num)) (by norm_num))
  have hc25 : (4878280849/10000000000) ≤ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ≤ (4974642827/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc25r; exact hc25r
  have hs25 : (2168721957/2500000000) ≤ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ≤ (10911913/12500000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs25r; exact hs25r
  have hr25 : (778043357/10000000000) ≤ rr 25 σ t ∧ rr 25 σ t ≤ (401726369/5000000000) := imul_nn (778043357/10000000000) (401726369/5000000000) hp25 hc25 (by norm_num)
  have hi25 : (691784571/5000000000) ≤ ii 25 σ t ∧ ii 25 σ t ≤ (352475813/2500000000) := imul_nn (691784571/5000000000) (352475813/2500000000) hp25 hs25 (by norm_num)
  have hS25 : (816478187/2500000000) ≤ SR 25 σ t ∧ SR 25 σ t ≤ (196784093/500000000) := SR_step 24 hS24 hr25 (by norm_num)
  have hI25 : (27019219/10000000000) ≤ SI 25 σ t ∧ SI 25 σ t ≤ (689141513/10000000000) := SI_step 24 hI24 hi25 (by norm_num)
  have e1 := imul_py (-1706487057/10000000000) (-1403321883/10000000000) hM hS25 (by norm_num)
  have e2 := imul_nn (94500477/2500000000) (4821719251/5000000000) hT hI25 (by norm_num)
  have e3 := icmul (778043357/400000000) (401726369/200000000) (((25:ℕ)):ℝ) (by positivity) hr25 (by norm_num)
  have hPR : (2265324847/1250000000) ≤ PRe 25 σ t ∧ PRe 25 σ t ≤ (28326435069/10000000000) := iadd (2265324847/1250000000) (28326435069/10000000000) (iadd (-1328485149/10000000000) (8240116619/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (45690486121/10000000000) (2202944113/400000000) hT hS25 (by norm_num)
  have f2 := imul_py (-298807453/10000000000) (-580491/500000000) hM hI25 (by norm_num)
  have f3 := icmul (691784571/200000000) (352475813/100000000) (((25:ℕ)):ℝ) (by positivity) hi25 (by norm_num)
  have hPI : (10454514641/10000000000) ≤ PIm 25 σ t ∧ PIm 25 σ t ≤ (649474429/312500000) := isub (10454514641/10000000000) (649474429/312500000) (isub (45702095941/10000000000) (27686205139/5000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (145/256) ≤ σ ∧ σ ≤ (73/128) := ⟨h1, h2⟩
  have h2s : (17/128) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (9/64) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-174186043/5000000000) (-20894719/625000000) hM hr25 (by norm_num)
  have u2 := imul_nn (19356287677/10000000000) (19729351733/10000000000) hT hi25 (by norm_num)
  have hY := iadd (19007915591/10000000000) (19395036229/10000000000) u1 u2 (by norm_num)
  have v1 := imul_nn (5442456971/5000000000) (2248608427/2000000000) hT hr25 (by norm_num)
  have v2 := imul_py (-611325239/10000000000) (-118900473/2000000000) hM hi25 (by norm_num)
  have hYI := isub (11479416307/10000000000) (5927183687/5000000000) v1 v2 (by norm_num)
  have hm := imul_py (-618209839/2500000000) (-486755371/2000000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-1960627570749/10000000000) (-244958274979/1250000000) hm hsq (by norm_num)
  have hwi := imul_nn (1161288619/625000000) (9839115143/5000000000) hT h2s (by norm_num)
  have g1 := imul_py (-9845447437/625000000) (-152470526871/10000000000) hw hr25 (by norm_num)
  have g2 := imul_nn (2570756957/10000000000) (346805011/1250000000) hwi hi25 (by norm_num)
  have hZ := iadd (-30991280407/2000000000) (-149696086783/10000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (180706579/1250000000) (1581052801/10000000000) hwi hr25 (by norm_num)
  have g4 := imul_py (-69107379699/2500000000) (-27113336827/1000000000) hw hi25 (by norm_num)
  have hZI := isub (136289510451/5000000000) (278010571597/10000000000) g3 g4 (by norm_num)
  have hPR2 : (197713983/250000000) ≤ PRe2 25 σ t ∧ PRe2 25 σ t ≤ (18323490319/10000000000) := PRe2_encl 25 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (543592769/1000000000) ≤ PIm2 25 σ t ∧ PIm2 25 σ t ≤ (15970175481/10000000000) := PIm2_encl 25 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (197713983/250000000)^2 ≤ PRe2 25 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (543592769/1000000000)^2 ≤ PIm2 25 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 25 σ t (145/256) (73/128) (57317/4096) (1354841/8388608) (197713983/250000000) (543592769/1000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp25.2 hdR hdI (by norm_num)

end RB2_H_c82
end EM

#print axioms EM.RB2_H_c82.tile0
#print axioms EM.RB2_H_c82.tile1
#print axioms EM.RB2_H_c82.tile2
#print axioms EM.RB2_H_c82.tile3
#print axioms EM.RB2_H_c82.tile4
#print axioms EM.RB2_H_c82.tile5
#print axioms EM.RB2_H_c82.tile6
#print axioms EM.RB2_H_c82.tile7
#print axioms EM.RB2_H_c82.tile8
#print axioms EM.RB2_H_c82.tile9
