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
namespace RB2_H_c84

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

theorem pt0 : ((-9621837349/10000000000) ≤ Real.cos (6999/2048) ∧ Real.cos (6999/2048) ≤ (-2405459337/2500000000)) ∧ ((-340501607/1250000000) ≤ Real.sin (6999/2048) ∧ Real.sin (6999/2048) ≤ (-544802571/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp1 : (11237943/16777216) ≤ (((2:ℕ)):ℝ)^(-((37/64):ℝ)) :=
  rpow_lo 2 (by norm_num) (37/64) 148 256 (11237943/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp2 : (((2:ℕ)):ℝ)^(-((147/256):ℝ)) ≤ (11268417/16777216) :=
  rpow_hi 2 (by norm_num) (147/256) 147 256 (11268417/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt3 : ((-2362665793/2500000000) ≤ Real.cos (719/256) ∧ Real.cos (719/256) ≤ (-9450663171/10000000000)) ∧ ((3268786567/10000000000) ≤ Real.sin (719/256) ∧ Real.sin (719/256) ≤ (408598321/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp4 : (8889637/16777216) ≤ (((3:ℕ)):ℝ)^(-((37/64):ℝ)) :=
  rpow_lo 3 (by norm_num) (37/64) 148 256 (8889637/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp5 : (((3:ℕ)):ℝ)^(-((147/256):ℝ)) ≤ (4463937/8388608) :=
  rpow_hi 3 (by norm_num) (147/256) 147 256 (4463937/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt6 : ((266126381/312500000) ≤ Real.cos (565/1024) ∧ Real.cos (565/1024) ≤ (8516044193/10000000000)) ∧ ((1310462497/2500000000) ≤ Real.sin (565/1024) ∧ Real.sin (565/1024) ≤ (5241849989/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp7 : (7527553/16777216) ≤ (((4:ℕ)):ℝ)^(-((37/64):ℝ)) :=
  rpow_lo 4 (by norm_num) (37/64) 148 256 (7527553/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp8 : (((4:ℕ)):ℝ)^(-((147/256):ℝ)) ≤ (473027/1048576) :=
  rpow_hi 4 (by norm_num) (147/256) 147 256 (473027/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt9 : ((-8611788323/10000000000) ≤ Real.cos (3763/1024) ∧ Real.cos (3763/1024) ≤ (-4305894161/5000000000)) ∧ ((-2541510471/5000000000) ≤ Real.sin (3763/1024) ∧ Real.sin (3763/1024) ≤ (-5083020941/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp10 : (6616491/16777216) ≤ (((5:ℕ)):ℝ)^(-((37/64):ℝ)) :=
  rpow_lo 5 (by norm_num) (37/64) 148 256 (6616491/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp11 : (((5:ℕ)):ℝ)^(-((147/256):ℝ)) ≤ (416139/1048576) :=
  rpow_hi 5 (by norm_num) (147/256) 147 256 (416139/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt12 : ((199673921/200000000) ≤ Real.cos (12751/2048) ∧ Real.cos (12751/2048) ≤ (9983696051/10000000000)) ∧ ((-71350059/1250000000) ≤ Real.sin (12751/2048) ∧ Real.sin (12751/2048) ≤ (-570800471/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp13 : (2977289/8388608) ≤ (((6:ℕ)):ℝ)^(-((37/64):ℝ)) :=
  rpow_lo 6 (by norm_num) (37/64) 148 256 (2977289/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp14 : (((6:ℕ)):ℝ)^(-((147/256):ℝ)) ≤ (2998203/8388608) :=
  rpow_hi 6 (by norm_num) (147/256) 147 256 (2998203/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt15 : ((-5053518047/10000000000) ≤ Real.cos (2151/1024) ∧ Real.cos (2151/1024) ≤ (-2526759023/5000000000)) ∧ ((4314567051/5000000000) ≤ Real.sin (2151/1024) ∧ Real.sin (2151/1024) ≤ (8629134103/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp16 : (5446875/16777216) ≤ (((7:ℕ)):ℝ)^(-((37/64):ℝ)) :=
  rpow_lo 7 (by norm_num) (37/64) 148 256 (5446875/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp17 : (((7:ℕ)):ℝ)^(-((147/256):ℝ)) ≤ (686055/2097152) :=
  rpow_hi 7 (by norm_num) (147/256) 147 256 (686055/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt18 : ((-6766112533/10000000000) ≤ Real.cos (8129/2048) ∧ Real.cos (8129/2048) ≤ (-1691528133/2500000000)) ∧ ((-3681702093/5000000000) ≤ Real.sin (8129/2048) ∧ Real.sin (8129/2048) ≤ (-1472680837/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp19 : (157569/524288) ≤ (((8:ℕ)):ℝ)^(-((37/64):ℝ)) :=
  rpow_lo 8 (by norm_num) (37/64) 148 256 (157569/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp20 : (((8:ℕ)):ℝ)^(-((147/256):ℝ)) ≤ (5083337/16777216) :=
  rpow_hi 8 (by norm_num) (147/256) 147 256 (5083337/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt21 : ((7866022753/10000000000) ≤ Real.cos (11505/2048) ∧ Real.cos (11505/2048) ≤ (3933011377/5000000000)) ∧ ((-771825009/1250000000) ≤ Real.sin (11505/2048) ∧ Real.sin (11505/2048) ≤ (-6174600071/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp22 : (588787/2097152) ≤ (((9:ℕ)):ℝ)^(-((37/64):ℝ)) :=
  rpow_lo 9 (by norm_num) (37/64) 148 256 (588787/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp23 : (((9:ℕ)):ℝ)^(-((147/256):ℝ)) ≤ (4750903/16777216) :=
  rpow_hi 9 (by norm_num) (147/256) 147 256 (4750903/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt24 : ((6901630153/10000000000) ≤ Real.cos (1657/2048) ∧ Real.cos (1657/2048) ≤ (3450815077/5000000000)) ∧ ((452283707/625000000) ≤ Real.sin (1657/2048) ∧ Real.sin (1657/2048) ≤ (7236539313/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp25 : (1107987/4194304) ≤ (((10:ℕ)):ℝ)^(-((37/64):ℝ)) :=
  rpow_lo 10 (by norm_num) (37/64) 148 256 (1107987/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp26 : (((10:ℕ)):ℝ)^(-((147/256):ℝ)) ≤ (1117999/4194304) :=
  rpow_hi 10 (by norm_num) (147/256) 147 256 (1117999/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt27 : ((-541131289/1000000000) ≤ Real.cos (1097/512) ∧ Real.cos (1097/512) ≤ (-5411312889/10000000000)) ∧ ((4204690619/5000000000) ≤ Real.sin (1097/512) ∧ Real.sin (1097/512) ≤ (8409381239/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp28 : (1048587/4194304) ≤ (((11:ℕ)):ℝ)^(-((37/64):ℝ)) :=
  rpow_lo 11 (by norm_num) (37/64) 148 256 (1048587/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp29 : (((11:ℕ)):ℝ)^(-((147/256):ℝ)) ≤ (4233825/16777216) :=
  rpow_hi 11 (by norm_num) (147/256) 147 256 (4233825/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt30 : ((-4880837703/5000000000) ≤ Real.cos (3441/1024) ∧ Real.cos (3441/1024) ≤ (-1952335081/2000000000)) ∧ ((-2170182777/10000000000) ≤ Real.sin (3441/1024) ∧ Real.sin (3441/1024) ≤ (-271272847/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp31 : (3988577/16777216) ≤ (((12:ℕ)):ℝ)^(-((37/64):ℝ)) :=
  rpow_lo 12 (by norm_num) (37/64) 148 256 (3988577/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp32 : (((12:ℕ)):ℝ)^(-((147/256):ℝ)) ≤ (2013743/8388608) :=
  rpow_hi 12 (by norm_num) (147/256) 147 256 (2013743/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt33 : ((-2298467659/10000000000) ≤ Real.cos (1147/256) ∧ Real.cos (1147/256) ≤ (-1149233829/5000000000)) ∧ ((-9732268309/10000000000) ≤ Real.sin (1147/256) ∧ Real.sin (1147/256) ≤ (-2433067077/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp34 : (952053/4194304) ≤ (((13:ℕ)):ℝ)^(-((37/64):ℝ)) :=
  rpow_lo 13 (by norm_num) (37/64) 148 256 (952053/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp35 : (((13:ℕ)):ℝ)^(-((147/256):ℝ)) ≤ (961641/4194304) :=
  rpow_hi 13 (by norm_num) (147/256) 147 256 (961641/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt36 : ((721300009/1000000000) ≤ Real.cos (11301/2048) ∧ Real.cos (11301/2048) ≤ (7213000091/10000000000)) ∧ ((-1731556917/2500000000) ≤ Real.sin (11301/2048) ∧ Real.sin (11301/2048) ≤ (-6926227667/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp37 : (912125/4194304) ≤ (((14:ℕ)):ℝ)^(-((37/64):ℝ)) :=
  rpow_lo 14 (by norm_num) (37/64) 148 256 (912125/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp38 : (((14:ℕ)):ℝ)^(-((147/256):ℝ)) ≤ (3686311/16777216) :=
  rpow_hi 14 (by norm_num) (147/256) 147 256 (3686311/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt39 : ((1960055513/2000000000) ≤ Real.cos (205/1024) ∧ Real.cos (205/1024) ≤ (4900138783/5000000000)) ∧ ((994303731/5000000000) ≤ Real.sin (205/1024) ∧ Real.sin (205/1024) ≤ (1988607463/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp40 : (1752919/8388608) ≤ (((15:ℕ)):ℝ)^(-((37/64):ℝ)) :=
  rpow_lo 15 (by norm_num) (37/64) 148 256 (1752919/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp41 : (((15:ℕ)):ℝ)^(-((147/256):ℝ)) ≤ (1771563/8388608) :=
  rpow_hi 15 (by norm_num) (147/256) 147 256 (1771563/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt42 : ((2252300869/5000000000) ≤ Real.cos (565/512) ∧ Real.cos (565/512) ≤ (4504601739/10000000000)) ∧ ((8927965231/10000000000) ≤ Real.sin (565/512) ∧ Real.sin (565/512) ≤ (557997827/625000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp43 : (3377441/16777216) ≤ (((16:ℕ)):ℝ)^(-((37/64):ℝ)) :=
  rpow_lo 16 (by norm_num) (37/64) 148 256 (3377441/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp44 : (((16:ℕ)):ℝ)^(-((147/256):ℝ)) ≤ (3414223/16777216) :=
  rpow_hi 16 (by norm_num) (147/256) 147 256 (3414223/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt45 : ((-929306347/2500000000) ≤ Real.cos (3997/2048) ∧ Real.cos (3997/2048) ≤ (-3717225387/10000000000)) ∧ ((9283438771/10000000000) ≤ Real.sin (3997/2048) ∧ Real.sin (3997/2048) ≤ (2320859693/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp46 : (815279/4194304) ≤ (((17:ℕ)):ℝ)^(-((37/64):ℝ)) :=
  rpow_lo 17 (by norm_num) (37/64) 148 256 (815279/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp47 : (((17:ℕ)):ℝ)^(-((147/256):ℝ)) ≤ (3297413/16777216) :=
  rpow_hi 17 (by norm_num) (147/256) 147 256 (3297413/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt48 : ((-9250460469/10000000000) ≤ Real.cos (1409/512) ∧ Real.cos (1409/512) ≤ (-2312615117/2500000000)) ∧ ((3798549871/10000000000) ≤ Real.sin (1409/512) ∧ Real.sin (1409/512) ≤ (237409367/625000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp49 : (3155115/16777216) ≤ (((18:ℕ)):ℝ)^(-((37/64):ℝ)) :=
  rpow_lo 18 (by norm_num) (37/64) 148 256 (3155115/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp50 : (((18:ℕ)):ℝ)^(-((147/256):ℝ)) ≤ (99717/524288) :=
  rpow_hi 18 (by norm_num) (147/256) 147 256 (99717/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt51 : ((-4667563419/5000000000) ≤ Real.cos (7185/2048) ∧ Real.cos (7185/2048) ≤ (-9335126837/10000000000)) ∧ ((-3585443757/10000000000) ≤ Real.sin (7185/2048) ∧ Real.sin (7185/2048) ≤ (-896360939/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp52 : (3058019/16777216) ≤ (((19:ℕ)):ℝ)^(-((37/64):ℝ)) :=
  rpow_lo 19 (by norm_num) (37/64) 148 256 (3058019/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp53 : (((19:ℕ)):ℝ)^(-((147/256):ℝ)) ≤ (3093399/16777216) :=
  rpow_hi 19 (by norm_num) (147/256) 147 256 (3093399/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt54 : ((-4669393667/10000000000) ≤ Real.cos (541/128) ∧ Real.cos (541/128) ≤ (-2334696833/5000000000)) ∧ ((-176857867/200000000) ≤ Real.sin (541/128) ∧ Real.sin (541/128) ≤ (-8842893349/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp55 : (742167/4194304) ≤ (((20:ℕ)):ℝ)^(-((37/64):ℝ)) :=
  rpow_lo 20 (by norm_num) (37/64) 148 256 (742167/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp56 : (((20:ℕ)):ℝ)^(-((147/256):ℝ)) ≤ (93863/524288) :=
  rpow_hi 20 (by norm_num) (147/256) 147 256 (93863/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt57 : ((1955229923/10000000000) ≤ Real.cos (5027/1024) ∧ Real.cos (5027/1024) ≤ (488807481/2500000000)) ∧ ((-9806991177/10000000000) ≤ Real.sin (5027/1024) ∧ Real.sin (5027/1024) ≤ (-1225873897/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp58 : (2886101/16777216) ≤ (((21:ℕ)):ℝ)^(-((37/64):ℝ)) :=
  rpow_lo 21 (by norm_num) (37/64) 148 256 (2886101/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp59 : (((21:ℕ)):ℝ)^(-((147/256):ℝ)) ≤ (1460317/8388608) :=
  rpow_hi 21 (by norm_num) (147/256) 147 256 (1460317/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt60 : ((3748701753/5000000000) ≤ Real.cos (11387/2048) ∧ Real.cos (11387/2048) ≤ (7497403507/10000000000)) ∧ ((-6617321261/10000000000) ≤ Real.sin (11387/2048) ∧ Real.sin (11387/2048) ≤ (-330866063/500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp61 : (2809515/16777216) ≤ (((22:ℕ)):ℝ)^(-((37/64):ℝ)) :=
  rpow_lo 22 (by norm_num) (37/64) 148 256 (2809515/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp62 : (((22:ℕ)):ℝ)^(-((147/256):ℝ)) ≤ (2843649/16777216) :=
  rpow_hi 22 (by norm_num) (147/256) 147 256 (2843649/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt63 : ((9948981459/10000000000) ≤ Real.cos (12661/2048) ∧ Real.cos (12661/2048) ≤ (497449073/500000000)) ∧ ((-1008844841/10000000000) ≤ Real.sin (12661/2048) ∧ Real.sin (12661/2048) ≤ (-25221121/250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp64 : (1369117/8388608) ≤ (((23:ℕ)):ℝ)^(-((37/64):ℝ)) :=
  rpow_lo 23 (by norm_num) (37/64) 148 256 (1369117/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp65 : (((23:ℕ)):ℝ)^(-((147/256):ℝ)) ≤ (2771983/16777216) :=
  rpow_hi 23 (by norm_num) (147/256) 147 256 (2771983/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt66 : ((1760289861/2000000000) ≤ Real.cos (1013/2048) ∧ Real.cos (1013/2048) ≤ (4400724653/5000000000)) ∧ ((1186762669/2500000000) ≤ Real.sin (1013/2048) ∧ Real.sin (1013/2048) ≤ (4747050677/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp67 : (2671683/16777216) ≤ (((24:ℕ)):ℝ)^(-((37/64):ℝ)) :=
  rpow_lo 24 (by norm_num) (37/64) 148 256 (2671683/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp68 : (((24:ℕ)):ℝ)^(-((147/256):ℝ)) ≤ (2705061/16777216) :=
  rpow_hi 24 (by norm_num) (147/256) 147 256 (2705061/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt69 : ((-9615158259/10000000000) ≤ Real.cos (1751/512) ∧ Real.cos (1751/512) ≤ (-4807579129/5000000000)) ∧ ((-343436941/1250000000) ≤ Real.sin (1751/512) ∧ Real.sin (1751/512) ≤ (-2747495527/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt70 : ((-4731679867/5000000000) ≤ Real.cos (45/16) ∧ Real.cos (45/16) ≤ (-9463359733/10000000000)) ∧ ((3231845069/10000000000) ≤ Real.sin (45/16) ∧ Real.sin (45/16) ≤ (323184507/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt71 : ((4246463281/5000000000) ≤ Real.cos (1139/2048) ∧ Real.cos (1139/2048) ≤ (8492926563/10000000000)) ∧ ((211168931/400000000) ≤ Real.sin (1139/2048) ∧ Real.sin (1139/2048) ≤ (1319805819/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt72 : ((-8586866323/10000000000) ≤ Real.cos (471/128) ∧ Real.cos (471/128) ≤ (-4293433161/5000000000)) ∧ ((-5125009929/10000000000) ≤ Real.sin (471/128) ∧ Real.sin (471/128) ≤ (-640626241/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt73 : ((9986869183/10000000000) ≤ Real.cos (12763/2048) ∧ Real.cos (12763/2048) ≤ (156044831/156250000)) ∧ ((-51229279/1000000000) ≤ Real.sin (12763/2048) ∧ Real.sin (12763/2048) ≤ (-512292789/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt74 : ((-2554095323/5000000000) ≤ Real.cos (4315/2048) ∧ Real.cos (4315/2048) ≤ (-1021638129/2000000000)) ∧ ((8596882477/10000000000) ≤ Real.sin (4315/2048) ∧ Real.sin (4315/2048) ≤ (4298441239/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt75 : ((-839452383/1250000000) ≤ Real.cos (8143/2048) ∧ Real.cos (8143/2048) ≤ (-6715619063/10000000000)) ∧ ((-7409484503/10000000000) ≤ Real.sin (8143/2048) ∧ Real.sin (8143/2048) ≤ (-3704742251/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt76 : ((247219859/312500000) ≤ Real.cos (45/8) ∧ Real.cos (45/8) ≤ (7911035489/10000000000)) ∧ ((-2446729/4000000) ≤ Real.sin (45/8) ∧ Real.sin (45/8) ≤ (-6116822499/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt77 : ((1369688703/2000000000) ≤ Real.cos (209/256) ∧ Real.cos (209/256) ≤ (1712110879/2500000000)) ∧ ((7286893811/10000000000) ≤ Real.sin (209/256) ∧ Real.sin (209/256) ≤ (1821723453/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt78 : ((-342558131/625000000) ≤ Real.cos (4405/2048) ∧ Real.cos (4405/2048) ≤ (-1096186019/2000000000)) ∧ ((1672834783/2000000000) ≤ Real.sin (4405/2048) ∧ Real.sin (4405/2048) ≤ (2091043479/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt79 : ((-4871662549/5000000000) ≤ Real.cos (6899/2048) ∧ Real.cos (6899/2048) ≤ (-9743325097/10000000000)) ∧ ((-2251136613/10000000000) ≤ Real.sin (6899/2048) ∧ Real.sin (6899/2048) ≤ (-562784153/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt80 : ((-2212842471/10000000000) ≤ Real.cos (4597/1024) ∧ Real.cos (4597/1024) ≤ (-221284247/1000000000)) ∧ ((-975209353/1000000000) ≤ Real.sin (4597/1024) ∧ Real.sin (4597/1024) ≤ (-9752093529/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt81 : ((7270244033/10000000000) ≤ Real.cos (5659/1024) ∧ Real.cos (5659/1024) ≤ (3635122017/5000000000)) ∧ ((-3433058101/5000000000) ≤ Real.sin (5659/1024) ∧ Real.sin (5659/1024) ≤ (-6866116201/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt82 : ((9782421273/10000000000) ≤ Real.cos (107/512) ∧ Real.cos (107/512) ≤ (4891210637/5000000000)) ∧ ((1037332399/5000000000) ≤ Real.sin (107/512) ∧ Real.sin (107/512) ≤ (2074664799/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt83 : ((552697659/1250000000) ≤ Real.cos (2279/2048) ∧ Real.cos (2279/2048) ≤ (4421581273/10000000000)) ∧ ((4484685581/5000000000) ≤ Real.sin (2279/2048) ∧ Real.sin (2279/2048) ≤ (8969371163/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt84 : ((-3807705279/10000000000) ≤ Real.cos (4017/2048) ∧ Real.cos (4017/2048) ≤ (-1903852639/5000000000)) ∧ ((9246695653/10000000000) ≤ Real.sin (4017/2048) ∧ Real.sin (4017/2048) ≤ (4623347827/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt85 : ((-9285302329/10000000000) ≤ Real.cos (5655/2048) ∧ Real.cos (5655/2048) ≤ (-1160662791/1250000000)) ∧ ((3712567933/10000000000) ≤ Real.sin (5655/2048) ∧ Real.sin (5655/2048) ≤ (1856283967/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt86 : ((-1859933633/2000000000) ≤ Real.cos (7205/2048) ∧ Real.cos (7205/2048) ≤ (-2324917041/2500000000)) ∧ ((-367643469/1000000000) ≤ Real.sin (7205/2048) ∧ Real.sin (7205/2048) ≤ (-3676434689/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt87 : ((-4582816007/10000000000) ≤ Real.cos (2169/512) ∧ Real.cos (2169/512) ≤ (-2291408003/5000000000)) ∧ ((-4444035257/5000000000) ≤ Real.sin (2169/512) ∧ Real.sin (2169/512) ≤ (-8888070513/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt88 : ((256363321/1250000000) ≤ Real.cos (5037/1024) ∧ Real.cos (5037/1024) ≤ (2050906569/10000000000)) ∧ ((-9787429809/10000000000) ≤ Real.sin (5037/1024) ∧ Real.sin (5037/1024) ≤ (-611714363/625000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt89 : ((1891215391/2500000000) ≤ Real.cos (713/128) ∧ Real.cos (713/128) ≤ (1512972313/2000000000)) ∧ ((-6540097057/10000000000) ≤ Real.sin (713/128) ∧ Real.sin (713/128) ≤ (-204378033/312500000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt90 : ((2489811107/2500000000) ≤ Real.cos (12683/2048) ∧ Real.cos (12683/2048) ≤ (9959244429/10000000000)) ∧ ((-180382973/2000000000) ≤ Real.sin (12683/2048) ∧ Real.sin (12683/2048) ≤ (-56369679/625000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt91 : ((4374974381/5000000000) ≤ Real.cos (1035/2048) ∧ Real.cos (1035/2048) ≤ (8749948763/10000000000)) ∧ ((4841321787/10000000000) ≤ Real.sin (1035/2048) ∧ Real.sin (1035/2048) ≤ (1210330447/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt92 : ((148209791/312500000) ≤ Real.cos (2205/2048) ∧ Real.cos (2205/2048) ≤ (4742713313/10000000000)) ∧ ((4401893639/5000000000) ≤ Real.sin (2205/2048) ∧ Real.sin (2205/2048) ≤ (8803787279/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp93 : (326171/2097152) ≤ (((25:ℕ)):ℝ)^(-((37/64):ℝ)) :=
  rpow_lo 25 (by norm_num) (37/64) 148 256 (326171/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp94 : (((25:ℕ)):ℝ)^(-((147/256):ℝ)) ≤ (1321195/8388608) :=
  rpow_hi 25 (by norm_num) (147/256) 147 256 (1321195/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt95 : ((-1931128649/2000000000) ≤ Real.cos (6973/2048) ∧ Real.cos (6973/2048) ≤ (-2413910811/2500000000)) ∧ ((-325205549/1250000000) ≤ Real.sin (6973/2048) ∧ Real.sin (6973/2048) ≤ (-2601644391/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp96 : (2801889/4194304) ≤ (((2:ℕ)):ℝ)^(-((149/256):ℝ)) :=
  rpow_lo 2 (by norm_num) (149/256) 149 256 (2801889/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp97 : (((2:ℕ)):ℝ)^(-((37/64):ℝ)) ≤ (2809487/4194304) :=
  rpow_hi 2 (by norm_num) (37/64) 148 256 (2809487/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt98 : ((-9385021229/10000000000) ≤ Real.cos (357/128) ∧ Real.cos (357/128) ≤ (-2346255307/2500000000)) ∧ ((1726367323/5000000000) ≤ Real.sin (357/128) ∧ Real.sin (357/128) ≤ (3452734647/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp99 : (4425785/8388608) ≤ (((3:ℕ)):ℝ)^(-((149/256):ℝ)) :=
  rpow_lo 3 (by norm_num) (149/256) 149 256 (4425785/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp100 : (((3:ℕ)):ℝ)^(-((37/64):ℝ)) ≤ (4444821/8388608) :=
  rpow_hi 3 (by norm_num) (37/64) 148 256 (4444821/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt101 : ((8646378809/10000000000) ≤ Real.cos (539/1024) ∧ Real.cos (539/1024) ≤ (864637881/1000000000)) ∧ ((5023955959/10000000000) ≤ Real.sin (539/1024) ∧ Real.sin (539/1024) ≤ (125598899/250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp102 : (1871725/4194304) ≤ (((4:ℕ)):ℝ)^(-((149/256):ℝ)) :=
  rpow_lo 4 (by norm_num) (149/256) 149 256 (1871725/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp103 : (((4:ℕ)):ℝ)^(-((37/64):ℝ)) ≤ (3763779/8388608) :=
  rpow_hi 4 (by norm_num) (37/64) 148 256 (3763779/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt104 : ((-1094623517/1250000000) ≤ Real.cos (3733/1024) ∧ Real.cos (3733/1024) ≤ (-1751397627/2000000000)) ∧ ((-2414288653/5000000000) ≤ Real.sin (3733/1024) ∧ Real.sin (3733/1024) ≤ (-965715461/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp105 : (410939/1048576) ≤ (((5:ℕ)):ℝ)^(-((149/256):ℝ)) :=
  rpow_lo 5 (by norm_num) (149/256) 149 256 (410939/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp106 : (((5:ℕ)):ℝ)^(-((37/64):ℝ)) ≤ (413531/1048576) :=
  rpow_hi 5 (by norm_num) (37/64) 148 256 (413531/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt107 : ((1992024091/2000000000) ≤ Real.cos (12685/2048) ∧ Real.cos (12685/2048) ≤ (1245015057/1250000000)) ∧ ((-223047153/2500000000) ≤ Real.sin (12685/2048) ∧ Real.sin (12685/2048) ≤ (-892188611/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp108 : (5913047/16777216) ≤ (((6:ℕ)):ℝ)^(-((149/256):ℝ)) :=
  rpow_lo 6 (by norm_num) (149/256) 149 256 (5913047/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp109 : (((6:ℕ)):ℝ)^(-((37/64):ℝ)) ≤ (5954583/16777216) :=
  rpow_hi 6 (by norm_num) (37/64) 148 256 (5954583/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt110 : ((-948558349/2000000000) ≤ Real.cos (4229/2048) ∧ Real.cos (4229/2048) ≤ (-74106121/156250000)) ∧ ((352149801/400000000) ≤ Real.sin (4229/2048) ∧ Real.sin (4229/2048) ≤ (4401872513/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp111 : (5405629/16777216) ≤ (((7:ℕ)):ℝ)^(-((149/256):ℝ)) :=
  rpow_lo 7 (by norm_num) (149/256) 149 256 (5405629/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp112 : (((7:ℕ)):ℝ)^(-((37/64):ℝ)) ≤ (170215/524288) :=
  rpow_hi 7 (by norm_num) (37/64) 148 256 (170215/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt113 : ((-3519056191/5000000000) ≤ Real.cos (2013/512) ∧ Real.cos (2013/512) ≤ (-7038112381/10000000000)) ∧ ((-7103870361/10000000000) ≤ Real.sin (2013/512) ∧ Real.sin (2013/512) ≤ (-177596759/250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp114 : (5001417/16777216) ≤ (((8:ℕ)):ℝ)^(-((149/256):ℝ)) :=
  rpow_lo 8 (by norm_num) (149/256) 149 256 (5001417/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp115 : (((8:ℕ)):ℝ)^(-((37/64):ℝ)) ≤ (5042213/16777216) :=
  rpow_hi 8 (by norm_num) (37/64) 148 256 (5042213/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt116 : ((7612559333/10000000000) ≤ Real.cos (11423/2048) ∧ Real.cos (11423/2048) ≤ (3806279667/5000000000)) ∧ ((-6484515433/10000000000) ≤ Real.sin (11423/2048) ∧ Real.sin (11423/2048) ≤ (-810564429/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp117 : (4670041/16777216) ≤ (((9:ℕ)):ℝ)^(-((149/256):ℝ)) :=
  rpow_lo 9 (by norm_num) (149/256) 149 256 (4670041/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp118 : (((9:ℕ)):ℝ)^(-((37/64):ℝ)) ≤ (4710301/16777216) :=
  rpow_hi 9 (by norm_num) (37/64) 148 256 (4710301/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt119 : ((719933489/1000000000) ≤ Real.cos (1571/2048) ∧ Real.cos (1571/2048) ≤ (7199334891/10000000000)) ∧ ((1388086123/2000000000) ≤ Real.sin (1571/2048) ∧ Real.sin (1571/2048) ≤ (867553827/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp120 : (549033/2097152) ≤ (((10:ℕ)):ℝ)^(-((149/256):ℝ)) :=
  rpow_lo 10 (by norm_num) (149/256) 149 256 (549033/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp121 : (((10:ℕ)):ℝ)^(-((37/64):ℝ)) ≤ (4431953/16777216) :=
  rpow_hi 10 (by norm_num) (37/64) 148 256 (4431953/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt122 : ((-630109037/1250000000) ≤ Real.cos (4299/2048) ∧ Real.cos (4299/2048) ≤ (-1008174459/2000000000)) ∧ ((1727305491/2000000000) ≤ Real.sin (4299/2048) ∧ Real.sin (4299/2048) ≤ (269891483/312500000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp123 : (1038811/4194304) ≤ (((11:ℕ)):ℝ)^(-((149/256):ℝ)) :=
  rpow_lo 11 (by norm_num) (149/256) 149 256 (1038811/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp124 : (((11:ℕ)):ℝ)^(-((37/64):ℝ)) ≤ (4194353/16777216) :=
  rpow_hi 11 (by norm_num) (37/64) 148 256 (4194353/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt125 : ((-9849283549/10000000000) ≤ Real.cos (3395/1024) ∧ Real.cos (3395/1024) ≤ (-2462320887/2500000000)) ∧ ((-864814083/5000000000) ≤ Real.sin (3395/1024) ∧ Real.sin (3395/1024) ≤ (-345925633/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp126 : (123439/524288) ≤ (((12:ℕ)):ℝ)^(-((149/256):ℝ)) :=
  rpow_lo 12 (by norm_num) (149/256) 149 256 (123439/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp127 : (((12:ℕ)):ℝ)^(-((37/64):ℝ)) ≤ (1994291/8388608) :=
  rpow_hi 12 (by norm_num) (37/64) 148 256 (1994291/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt128 : ((-85852543/312500000) ≤ Real.cos (9081/2048) ∧ Real.cos (9081/2048) ≤ (-21978251/80000000)) ∧ ((-9615219449/10000000000) ≤ Real.sin (9081/2048) ∧ Real.sin (9081/2048) ≤ (-1201902431/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp129 : (3770247/16777216) ≤ (((13:ℕ)):ℝ)^(-((149/256):ℝ)) :=
  rpow_lo 13 (by norm_num) (149/256) 149 256 (3770247/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp130 : (((13:ℕ)):ℝ)^(-((37/64):ℝ)) ≤ (3808217/16777216) :=
  rpow_hi 13 (by norm_num) (37/64) 148 256 (3808217/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt131 : ((859179907/1250000000) ≤ Real.cos (11203/2048) ∧ Real.cos (11203/2048) ≤ (6873439257/10000000000)) ∧ ((-7263321059/10000000000) ≤ Real.sin (11203/2048) ∧ Real.sin (11203/2048) ≤ (-3631660529/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp132 : (3611081/16777216) ≤ (((14:ℕ)):ℝ)^(-((149/256):ℝ)) :=
  rpow_lo 14 (by norm_num) (149/256) 149 256 (3611081/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp133 : (((14:ℕ)):ℝ)^(-((37/64):ℝ)) ≤ (3648505/16777216) :=
  rpow_hi 14 (by norm_num) (37/64) 148 256 (3648505/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt134 : ((9886393539/10000000000) ≤ Real.cos (309/2048) ∧ Real.cos (309/2048) ≤ (494319677/500000000)) ∧ ((1503071117/10000000000) ≤ Real.sin (309/2048) ∧ Real.sin (309/2048) ≤ (751535559/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp135 : (3468947/16777216) ≤ (((15:ℕ)):ℝ)^(-((149/256):ℝ)) :=
  rpow_lo 15 (by norm_num) (149/256) 149 256 (3468947/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp136 : (((15:ℕ)):ℝ)^(-((37/64):ℝ)) ≤ (3505843/16777216) :=
  rpow_hi 15 (by norm_num) (37/64) 148 256 (3505843/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt137 : ((247386531/500000000) ≤ Real.cos (2157/2048) ∧ Real.cos (2157/2048) ≤ (4947730621/10000000000)) ∧ ((8690222189/10000000000) ≤ Real.sin (2157/2048) ∧ Real.sin (2157/2048) ≤ (869022219/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp138 : (3341059/16777216) ≤ (((16:ℕ)):ℝ)^(-((149/256):ℝ)) :=
  rpow_lo 16 (by norm_num) (149/256) 149 256 (3341059/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp139 : (((16:ℕ)):ℝ)^(-((37/64):ℝ)) ≤ (1688723/8388608) :=
  rpow_hi 16 (by norm_num) (37/64) 148 256 (1688723/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt140 : ((-3236591907/10000000000) ≤ Real.cos (973/512) ∧ Real.cos (973/512) ≤ (-1618295953/5000000000)) ∧ ((1892347461/2000000000) ≤ Real.sin (973/512) ∧ Real.sin (973/512) ≤ (4730868653/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp141 : (403153/2097152) ≤ (((17:ℕ)):ℝ)^(-((149/256):ℝ)) :=
  rpow_lo 17 (by norm_num) (149/256) 149 256 (403153/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp142 : (((17:ℕ)):ℝ)^(-((37/64):ℝ)) ≤ (3261121/16777216) :=
  rpow_hi 17 (by norm_num) (37/64) 148 256 (3261121/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt143 : ((-9037379757/10000000000) ≤ Real.cos (691/256) ∧ Real.cos (691/256) ≤ (-2259344939/2500000000)) ∧ ((53510757/125000000) ≤ Real.sin (691/256) ∧ Real.sin (691/256) ≤ (4280860561/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp144 : (779923/4194304) ≤ (((18:ℕ)):ℝ)^(-((149/256):ℝ)) :=
  rpow_lo 18 (by norm_num) (149/256) 149 256 (779923/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp145 : (((18:ℕ)):ℝ)^(-((37/64):ℝ)) ≤ (197195/1048576) :=
  rpow_hi 18 (by norm_num) (37/64) 148 256 (197195/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt146 : ((-4756322571/5000000000) ≤ Real.cos (1769/512) ∧ Real.cos (1769/512) ≤ (-9512645141/10000000000)) ∧ ((-1541880541/5000000000) ≤ Real.sin (1769/512) ∧ Real.sin (1769/512) ≤ (-3083761081/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp147 : (377881/2097152) ≤ (((19:ℕ)):ℝ)^(-((149/256):ℝ)) :=
  rpow_lo 19 (by norm_num) (149/256) 149 256 (377881/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp148 : (((19:ℕ)):ℝ)^(-((37/64):ℝ)) ≤ (382253/2097152) :=
  rpow_hi 19 (by norm_num) (37/64) 148 256 (382253/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt149 : ((-1286441923/2500000000) ≤ Real.cos (267/64) ∧ Real.cos (267/64) ≤ (-5145767691/10000000000)) ∧ ((-8574443123/10000000000) ≤ Real.sin (267/64) ∧ Real.sin (267/64) ≤ (-4287221561/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp150 : (1467065/8388608) ≤ (((20:ℕ)):ℝ)^(-((149/256):ℝ)) :=
  rpow_lo 20 (by norm_num) (149/256) 149 256 (1467065/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp151 : (((20:ℕ)):ℝ)^(-((37/64):ℝ)) ≤ (2968673/16777216) :=
  rpow_hi 20 (by norm_num) (37/64) 148 256 (2968673/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt152 : ((705710287/5000000000) ≤ Real.cos (9941/2048) ∧ Real.cos (9941/2048) ≤ (56456823/400000000)) ∧ ((-9899893533/10000000000) ≤ Real.sin (9941/2048) ∧ Real.sin (9941/2048) ≤ (-2474973383/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp153 : (2851981/16777216) ≤ (((21:ℕ)):ℝ)^(-((149/256):ℝ)) :=
  rpow_lo 21 (by norm_num) (149/256) 149 256 (2851981/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp154 : (((21:ℕ)):ℝ)^(-((37/64):ℝ)) ≤ (1443053/8388608) :=
  rpow_hi 21 (by norm_num) (37/64) 148 256 (1443053/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt155 : ((1779408601/2500000000) ≤ Real.cos (11273/2048) ∧ Real.cos (11273/2048) ≤ (1423526881/2000000000)) ∧ ((-1404838503/2000000000) ≤ Real.sin (11273/2048) ∧ Real.sin (11273/2048) ≤ (-3512096257/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp156 : (693949/4194304) ≤ (((22:ℕ)):ℝ)^(-((149/256):ℝ)) :=
  rpow_lo 22 (by norm_num) (149/256) 149 256 (693949/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp157 : (((22:ℕ)):ℝ)^(-((37/64):ℝ)) ≤ (175595/1048576) :=
  rpow_hi 22 (by norm_num) (37/64) 148 256 (175595/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt158 : ((9875915707/10000000000) ≤ Real.cos (12545/2048) ∧ Real.cos (12545/2048) ≤ (2468978927/2500000000)) ∧ ((-785221137/5000000000) ≤ Real.sin (12545/2048) ∧ Real.sin (12545/2048) ≤ (-1570442273/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp159 : (2704901/16777216) ≤ (((23:ℕ)):ℝ)^(-((149/256):ℝ)) :=
  rpow_lo 23 (by norm_num) (149/256) 149 256 (2704901/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp160 : (((23:ℕ)):ℝ)^(-((37/64):ℝ)) ≤ (2738239/16777216) :=
  rpow_hi 23 (by norm_num) (37/64) 148 256 (2738239/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt161 : ((4530102243/5000000000) ≤ Real.cos (895/2048) ∧ Real.cos (895/2048) ≤ (9060204487/10000000000)) ∧ ((1058084787/2500000000) ≤ Real.sin (895/2048) ∧ Real.sin (895/2048) ≤ (4232339149/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp162 : (2638721/16777216) ≤ (((24:ℕ)):ℝ)^(-((149/256):ℝ)) :=
  rpow_lo 24 (by norm_num) (149/256) 149 256 (2638721/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp163 : (((24:ℕ)):ℝ)^(-((37/64):ℝ)) ≤ (333961/2097152) :=
  rpow_hi 24 (by norm_num) (37/64) 148 256 (333961/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt164 : ((133427973/250000000) ≤ Real.cos (129/128) ∧ Real.cos (129/128) ≤ (5337118921/10000000000)) ∧ ((8456663741/10000000000) ≤ Real.sin (129/128) ∧ Real.sin (129/128) ≤ (4228331871/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp165 : (644191/4194304) ≤ (((25:ℕ)):ℝ)^(-((149/256):ℝ)) :=
  rpow_lo 25 (by norm_num) (149/256) 149 256 (644191/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp166 : (((25:ℕ)):ℝ)^(-((37/64):ℝ)) ≤ (2609373/16777216) :=
  rpow_hi 25 (by norm_num) (37/64) 148 256 (2609373/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt167 : ((151316867/10000000000) ≤ Real.cos (1593/1024) ∧ Real.cos (1593/1024) ≤ (37829217/2500000000)) ∧ ((4999427547/5000000000) ≤ Real.sin (1593/1024) ∧ Real.sin (1593/1024) ≤ (1999771019/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp168 : (2518609/16777216) ≤ (((26:ℕ)):ℝ)^(-((149/256):ℝ)) :=
  rpow_lo 26 (by norm_num) (149/256) 149 256 (2518609/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp169 : (((26:ℕ)):ℝ)^(-((37/64):ℝ)) ≤ (2550873/16777216) :=
  rpow_hi 26 (by norm_num) (37/64) 148 256 (2550873/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt170 : ((-2452658359/5000000000) ≤ Real.cos (4267/2048) ∧ Real.cos (4267/2048) ≤ (-4905316717/10000000000)) ∧ ((4357116819/5000000000) ≤ Real.sin (4267/2048) ∧ Real.sin (4267/2048) ≤ (8714233639/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp171 : (153993/1048576) ≤ (((27:ℕ)):ℝ)^(-((149/256):ℝ)) :=
  rpow_lo 27 (by norm_num) (149/256) 149 256 (153993/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp172 : (((27:ℕ)):ℝ)^(-((37/64):ℝ)) ≤ (2495819/16777216) :=
  rpow_hi 27 (by norm_num) (37/64) 148 256 (2495819/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt173 : ((-8526312483/10000000000) ≤ Real.cos (1327/512) ∧ Real.cos (1327/512) ≤ (-4263156241/5000000000)) ∧ ((2612565571/5000000000) ≤ Real.sin (1327/512) ∧ Real.sin (1327/512) ≤ (5225131143/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp174 : (2412283/16777216) ≤ (((28:ℕ)):ℝ)^(-((149/256):ℝ)) :=
  rpow_lo 28 (by norm_num) (149/256) 149 256 (2412283/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp175 : (((28:ℕ)):ℝ)^(-((37/64):ℝ)) ≤ (2443893/16777216) :=
  rpow_hi 28 (by norm_num) (37/64) 148 256 (2443893/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt176 : ((-124778343/125000000) ≤ Real.cos (789/256) ∧ Real.cos (789/256) ≤ (-9982267439/10000000000)) ∧ ((119052387/2000000000) ≤ Real.sin (789/256) ∧ Real.sin (789/256) ≤ (37203871/625000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp177 : (1181757/8388608) ≤ (((29:ℕ)):ℝ)^(-((149/256):ℝ)) :=
  rpow_lo 29 (by norm_num) (149/256) 149 256 (1181757/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp178 : (((29:ℕ)):ℝ)^(-((37/64):ℝ)) ≤ (598703/4194304) :=
  rpow_hi 29 (by norm_num) (37/64) 148 256 (598703/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp179 : (2794313/4194304) ≤ (((2:ℕ)):ℝ)^(-((75/128):ℝ)) :=
  rpow_lo 2 (by norm_num) (75/128) 150 256 (2794313/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp180 : (((2:ℕ)):ℝ)^(-((149/256):ℝ)) ≤ (11207561/16777216) :=
  rpow_hi 2 (by norm_num) (149/256) 149 256 (11207561/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp181 : (8813665/16777216) ≤ (((3:ℕ)):ℝ)^(-((75/128):ℝ)) :=
  rpow_lo 3 (by norm_num) (75/128) 150 256 (8813665/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp182 : (((3:ℕ)):ℝ)^(-((149/256):ℝ)) ≤ (8851575/16777216) :=
  rpow_hi 3 (by norm_num) (149/256) 149 256 (8851575/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp183 : (3723233/8388608) ≤ (((4:ℕ)):ℝ)^(-((75/128):ℝ)) :=
  rpow_lo 4 (by norm_num) (75/128) 150 256 (3723233/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp184 : (((4:ℕ)):ℝ)^(-((149/256):ℝ)) ≤ (7486905/16777216) :=
  rpow_hi 4 (by norm_num) (149/256) 149 256 (7486905/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp185 : (6533817/16777216) ≤ (((5:ℕ)):ℝ)^(-((75/128):ℝ)) :=
  rpow_lo 5 (by norm_num) (75/128) 150 256 (6533817/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp186 : (((5:ℕ)):ℝ)^(-((149/256):ℝ)) ≤ (6575029/16777216) :=
  rpow_hi 5 (by norm_num) (149/256) 149 256 (6575029/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp187 : (2935903/8388608) ≤ (((6:ℕ)):ℝ)^(-((75/128):ℝ)) :=
  rpow_lo 6 (by norm_num) (75/128) 150 256 (2935903/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp188 : (((6:ℕ)):ℝ)^(-((149/256):ℝ)) ≤ (1478263/4194304) :=
  rpow_hi 6 (by norm_num) (149/256) 149 256 (1478263/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp189 : (5364695/16777216) ≤ (((7:ℕ)):ℝ)^(-((75/128):ℝ)) :=
  rpow_lo 7 (by norm_num) (75/128) 150 256 (5364695/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp190 : (((7:ℕ)):ℝ)^(-((149/256):ℝ)) ≤ (2702817/8388608) :=
  rpow_hi 7 (by norm_num) (149/256) 149 256 (2702817/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp191 : (1240239/4194304) ≤ (((8:ℕ)):ℝ)^(-((75/128):ℝ)) :=
  rpow_lo 8 (by norm_num) (75/128) 150 256 (1240239/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp192 : (((8:ℕ)):ℝ)^(-((149/256):ℝ)) ≤ (2500711/8388608) :=
  rpow_hi 8 (by norm_num) (149/256) 149 256 (2500711/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp193 : (2315065/8388608) ≤ (((9:ℕ)):ℝ)^(-((75/128):ℝ)) :=
  rpow_lo 9 (by norm_num) (75/128) 150 256 (2315065/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp194 : (((9:ℕ)):ℝ)^(-((149/256):ℝ)) ≤ (2335023/8388608) :=
  rpow_hi 9 (by norm_num) (149/256) 149 256 (2335023/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp195 : (4352935/16777216) ≤ (((10:ℕ)):ℝ)^(-((75/128):ℝ)) :=
  rpow_lo 10 (by norm_num) (75/128) 150 256 (4352935/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp196 : (((10:ℕ)):ℝ)^(-((149/256):ℝ)) ≤ (4392269/16777216) :=
  rpow_hi 10 (by norm_num) (149/256) 149 256 (4392269/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp197 : (4116505/16777216) ≤ (((11:ℕ)):ℝ)^(-((75/128):ℝ)) :=
  rpow_lo 11 (by norm_num) (75/128) 150 256 (4116505/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp198 : (((11:ℕ)):ℝ)^(-((149/256):ℝ)) ≤ (4155249/16777216) :=
  rpow_hi 11 (by norm_num) (149/256) 149 256 (4155249/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp199 : (977973/4194304) ≤ (((12:ℕ)):ℝ)^(-((75/128):ℝ)) :=
  rpow_lo 12 (by norm_num) (75/128) 150 256 (977973/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp200 : (((12:ℕ)):ℝ)^(-((149/256):ℝ)) ≤ (3950053/16777216) :=
  rpow_hi 12 (by norm_num) (149/256) 149 256 (3950053/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp201 : (933165/4194304) ≤ (((13:ℕ)):ℝ)^(-((75/128):ℝ)) :=
  rpow_lo 13 (by norm_num) (75/128) 150 256 (933165/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp202 : (((13:ℕ)):ℝ)^(-((149/256):ℝ)) ≤ (942563/4194304) :=
  rpow_hi 13 (by norm_num) (149/256) 149 256 (942563/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp203 : (1787023/8388608) ≤ (((14:ℕ)):ℝ)^(-((75/128):ℝ)) :=
  rpow_lo 14 (by norm_num) (75/128) 150 256 (1787023/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp204 : (((14:ℕ)):ℝ)^(-((149/256):ℝ)) ≤ (1805543/8388608) :=
  rpow_hi 14 (by norm_num) (149/256) 149 256 (1805543/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp205 : (3432445/16777216) ≤ (((15:ℕ)):ℝ)^(-((75/128):ℝ)) :=
  rpow_lo 15 (by norm_num) (75/128) 150 256 (3432445/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp206 : (((15:ℕ)):ℝ)^(-((149/256):ℝ)) ≤ (433619/2097152) :=
  rpow_hi 15 (by norm_num) (149/256) 149 256 (433619/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp207 : (3305069/16777216) ≤ (((16:ℕ)):ℝ)^(-((75/128):ℝ)) :=
  rpow_lo 16 (by norm_num) (75/128) 150 256 (3305069/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp208 : (((16:ℕ)):ℝ)^(-((149/256):ℝ)) ≤ (417633/2097152) :=
  rpow_hi 16 (by norm_num) (149/256) 149 256 (417633/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp209 : (1594863/8388608) ≤ (((17:ℕ)):ℝ)^(-((75/128):ℝ)) :=
  rpow_lo 17 (by norm_num) (75/128) 150 256 (1594863/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp210 : (((17:ℕ)):ℝ)^(-((149/256):ℝ)) ≤ (3225229/16777216) :=
  rpow_hi 17 (by norm_num) (149/256) 149 256 (3225229/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp211 : (3084667/16777216) ≤ (((18:ℕ)):ℝ)^(-((75/128):ℝ)) :=
  rpow_lo 18 (by norm_num) (75/128) 150 256 (3084667/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp212 : (((18:ℕ)):ℝ)^(-((149/256):ℝ)) ≤ (3119697/16777216) :=
  rpow_hi 18 (by norm_num) (149/256) 149 256 (3119697/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp213 : (747119/4194304) ≤ (((19:ℕ)):ℝ)^(-((75/128):ℝ)) :=
  rpow_lo 19 (by norm_num) (75/128) 150 256 (747119/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp214 : (((19:ℕ)):ℝ)^(-((149/256):ℝ)) ≤ (3023053/16777216) :=
  rpow_hi 19 (by norm_num) (149/256) 149 256 (3023053/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp215 : (2899995/16777216) ≤ (((20:ℕ)):ℝ)^(-((75/128):ℝ)) :=
  rpow_lo 20 (by norm_num) (75/128) 150 256 (2899995/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp216 : (((20:ℕ)):ℝ)^(-((149/256):ℝ)) ≤ (2934135/16777216) :=
  rpow_hi 20 (by norm_num) (149/256) 149 256 (2934135/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp217 : (352283/2097152) ≤ (((21:ℕ)):ℝ)^(-((75/128):ℝ)) :=
  rpow_lo 21 (by norm_num) (75/128) 150 256 (352283/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp218 : (((21:ℕ)):ℝ)^(-((149/256):ℝ)) ≤ (1425993/8388608) :=
  rpow_hi 21 (by norm_num) (149/256) 149 256 (1425993/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp219 : (1371241/8388608) ≤ (((22:ℕ)):ℝ)^(-((75/128):ℝ)) :=
  rpow_lo 22 (by norm_num) (75/128) 150 256 (1371241/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp220 : (((22:ℕ)):ℝ)^(-((149/256):ℝ)) ≤ (2775801/16777216) :=
  rpow_hi 22 (by norm_num) (149/256) 149 256 (2775801/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp221 : (2671973/16777216) ≤ (((23:ℕ)):ℝ)^(-((75/128):ℝ)) :=
  rpow_lo 23 (by norm_num) (75/128) 150 256 (2671973/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp222 : (((23:ℕ)):ℝ)^(-((149/256):ℝ)) ≤ (1352453/8388608) :=
  rpow_hi 23 (by norm_num) (149/256) 149 256 (1352453/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp223 : (2606165/16777216) ≤ (((24:ℕ)):ℝ)^(-((75/128):ℝ)) :=
  rpow_lo 24 (by norm_num) (75/128) 150 256 (2606165/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp224 : (((24:ℕ)):ℝ)^(-((149/256):ℝ)) ≤ (1319363/8388608) :=
  rpow_hi 24 (by norm_num) (149/256) 149 256 (1319363/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp225 : (318071/2097152) ≤ (((25:ℕ)):ℝ)^(-((75/128):ℝ)) :=
  rpow_lo 25 (by norm_num) (75/128) 150 256 (318071/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp226 : (((25:ℕ)):ℝ)^(-((149/256):ℝ)) ≤ (2576769/16777216) :=
  rpow_hi 25 (by norm_num) (149/256) 149 256 (2576769/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp227 : (1243379/8388608) ≤ (((26:ℕ)):ℝ)^(-((75/128):ℝ)) :=
  rpow_lo 26 (by norm_num) (75/128) 150 256 (1243379/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp228 : (((26:ℕ)):ℝ)^(-((149/256):ℝ)) ≤ (1259307/8388608) :=
  rpow_hi 26 (by norm_num) (149/256) 149 256 (1259307/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt229 : ((-4823347261/5000000000) ≤ Real.cos (1745/512) ∧ Real.cos (1745/512) ≤ (-9646694521/10000000000)) ∧ ((-1317315909/5000000000) ≤ Real.sin (1745/512) ∧ Real.sin (1745/512) ≤ (-2634631817/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt230 : ((-9403430729/10000000000) ≤ Real.cos (5723/2048) ∧ Real.cos (5723/2048) ≤ (-1175428841/1250000000)) ∧ ((425284657/1250000000) ≤ Real.sin (5723/2048) ∧ Real.sin (5723/2048) ≤ (3402277257/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt231 : ((1722366721/2000000000) ≤ Real.cos (273/512) ∧ Real.cos (273/512) ≤ (4305916803/5000000000)) ∧ ((5082944219/10000000000) ≤ Real.sin (273/512) ∧ Real.sin (273/512) ≤ (254147211/500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt232 : ((-8718998019/10000000000) ≤ Real.cos (3741/1024) ∧ Real.cos (3741/1024) ≤ (-4359499009/5000000000)) ∧ ((-195873729/400000000) ≤ Real.sin (3741/1024) ∧ Real.sin (3741/1024) ≤ (-612105403/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt233 : ((249189429/250000000) ≤ Real.cos (12703/2048) ∧ Real.cos (12703/2048) ≤ (9967577161/10000000000)) ∧ ((-402307579/5000000000) ≤ Real.sin (12703/2048) ∧ Real.sin (12703/2048) ≤ (-804615157/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt234 : ((-4828538299/10000000000) ≤ Real.cos (4249/2048) ∧ Real.cos (4249/2048) ≤ (-2414269149/5000000000)) ∧ ((8757009643/10000000000) ≤ Real.sin (4249/2048) ∧ Real.sin (4249/2048) ≤ (2189252411/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt235 : ((-6964901239/10000000000) ≤ Real.cos (8073/2048) ∧ Real.cos (8073/2048) ≤ (-3482450619/5000000000)) ∧ ((-1435132757/2000000000) ≤ Real.sin (8073/2048) ∧ Real.sin (8073/2048) ≤ (-896957973/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt236 : ((3840888327/5000000000) ≤ Real.cos (11445/2048) ∧ Real.cos (11445/2048) ≤ (1536355331/2000000000)) ∧ ((-6402367331/10000000000) ≤ Real.sin (11445/2048) ∧ Real.sin (11445/2048) ≤ (-640236733/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt237 : ((3560469121/5000000000) ≤ Real.cos (797/1024) ∧ Real.cos (797/1024) ≤ (7120938243/10000000000)) ∧ ((140416863/200000000) ≤ Real.sin (797/1024) ∧ Real.sin (797/1024) ≤ (7020843151/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt238 : ((-5145920469/10000000000) ≤ Real.cos (1081/512) ∧ Real.cos (1081/512) ≤ (-1286480117/2500000000)) ∧ ((4287175717/5000000000) ≤ Real.sin (1081/512) ∧ Real.sin (1081/512) ≤ (1714870287/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt239 : ((-2456859157/2500000000) ≤ Real.cos (6815/2048) ∧ Real.cos (6815/2048) ≤ (-9827436627/10000000000)) ∧ ((-924863413/5000000000) ≤ Real.sin (6815/2048) ∧ Real.sin (6815/2048) ≤ (-73989073/400000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt240 : ((-2624995051/10000000000) ≤ Real.cos (9107/2048) ∧ Real.cos (9107/2048) ≤ (-52499901/200000000)) ∧ ((-9649321271/10000000000) ≤ Real.sin (9107/2048) ∧ Real.sin (9107/2048) ≤ (-964932127/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt241 : ((6965093017/10000000000) ≤ Real.cos (11229/2048) ∧ Real.cos (11229/2048) ≤ (3482546509/5000000000)) ∧ ((-7175477633/10000000000) ≤ Real.sin (11229/2048) ∧ Real.sin (11229/2048) ≤ (-56058419/78125000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt242 : ((986492041/1000000000) ≤ Real.cos (337/2048) ∧ Real.cos (337/2048) ≤ (9864920411/10000000000)) ∧ ((25595187/156250000) ≤ Real.sin (337/2048) ∧ Real.sin (337/2048) ≤ (1638091969/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt243 : ((2414230141/5000000000) ≤ Real.cos (2185/2048) ∧ Real.cos (2185/2048) ≤ (4828460283/10000000000)) ∧ ((437852633/500000000) ≤ Real.sin (2185/2048) ∧ Real.sin (2185/2048) ≤ (8757052661/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt244 : ((-3370242629/10000000000) ≤ Real.cos (3921/2048) ∧ Real.cos (3921/2048) ≤ (-842560657/2500000000)) ∧ ((4707479809/5000000000) ≤ Real.sin (3921/2048) ∧ Real.sin (3921/2048) ≤ (9414959619/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt245 : ((-2274778961/2500000000) ≤ Real.cos (2779/1024) ∧ Real.cos (2779/1024) ≤ (-9099115843/10000000000)) ∧ ((1037005631/2500000000) ≤ Real.sin (2779/1024) ∧ Real.sin (2779/1024) ≤ (165920901/400000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt246 : ((-4733226949/5000000000) ≤ Real.cos (3553/1024) ∧ Real.cos (3553/1024) ≤ (-9466453897/10000000000)) ∧ ((-3222770641/10000000000) ≤ Real.sin (3553/1024) ∧ Real.sin (3553/1024) ≤ (-40284633/125000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt247 : ((-2507697113/5000000000) ≤ Real.cos (8575/2048) ∧ Real.cos (8575/2048) ≤ (-200615769/400000000)) ∧ ((-8651347917/10000000000) ≤ Real.sin (8575/2048) ∧ Real.sin (8575/2048) ≤ (-2162836979/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt248 : ((780552533/5000000000) ≤ Real.cos (2493/512) ∧ Real.cos (2493/512) ≤ (1561105067/10000000000)) ∧ ((-4938697981/5000000000) ≤ Real.sin (2493/512) ∧ Real.sin (2493/512) ≤ (-9877395961/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt249 : ((-2410058393/2500000000) ≤ Real.cos (6985/2048) ∧ Real.cos (6985/2048) ≤ (-9640233571/10000000000)) ∧ ((-2658175443/10000000000) ≤ Real.sin (6985/2048) ∧ Real.sin (6985/2048) ≤ (-1329087721/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt250 : ((-588437791/625000000) ≤ Real.cos (2865/1024) ∧ Real.cos (2865/1024) ≤ (-1883000931/2000000000)) ∧ ((842529203/2500000000) ≤ Real.sin (2865/1024) ∧ Real.sin (2865/1024) ≤ (3370116813/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt251 : ((429345599/500000000) ≤ Real.cos (551/1024) ∧ Real.cos (551/1024) ≤ (8586911981/10000000000)) ∧ ((1281233357/2500000000) ≤ Real.sin (551/1024) ∧ Real.sin (551/1024) ≤ (5124933429/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt252 : ((-271642843/312500000) ≤ Real.cos (7493/2048) ∧ Real.cos (7493/2048) ≤ (-347702839/400000000)) ∧ ((-2471801461/5000000000) ≤ Real.sin (7493/2048) ∧ Real.sin (7493/2048) ≤ (-4943602921/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt253 : ((9972120571/10000000000) ≤ Real.cos (12715/2048) ∧ Real.cos (12715/2048) ≤ (2493030143/2500000000)) ∧ ((-186549477/2500000000) ≤ Real.sin (12715/2048) ∧ Real.sin (12715/2048) ≤ (-746197907/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt254 : ((-976805427/2000000000) ≤ Real.cos (2131/1024) ∧ Real.cos (2131/1024) ≤ (-2442013567/5000000000)) ∧ ((8726183527/10000000000) ≤ Real.sin (2131/1024) ∧ Real.sin (2131/1024) ≤ (1090772941/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt255 : ((-6915686497/10000000000) ≤ Real.cos (8087/2048) ∧ Real.cos (8087/2048) ≤ (-216115203/312500000)) ∧ ((-902888423/1250000000) ≤ Real.sin (8087/2048) ∧ Real.sin (8087/2048) ≤ (-7223107383/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt256 : ((7728462533/10000000000) ≤ Real.cos (2865/512) ∧ Real.cos (2865/512) ≤ (3864231267/5000000000)) ∧ ((-6345933097/10000000000) ≤ Real.sin (2865/512) ∧ Real.sin (2865/512) ≤ (-793241637/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt257 : ((141317423/200000000) ≤ Real.cos (805/1024) ∧ Real.cos (805/1024) ≤ (7065871151/10000000000)) ∧ ((442266291/625000000) ≤ Real.sin (805/1024) ∧ Real.sin (805/1024) ≤ (7076260657/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt258 : ((-1303187467/2500000000) ≤ Real.cos (1085/512) ∧ Real.cos (1085/512) ≤ (-5212749867/10000000000)) ∧ ((8533887673/10000000000) ≤ Real.sin (1085/512) ∧ Real.sin (1085/512) ≤ (4266943837/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt259 : ((-9811744059/10000000000) ≤ Real.cos (427/128) ∧ Real.cos (427/128) ≤ (-4905872029/5000000000)) ∧ ((-965618783/5000000000) ≤ Real.sin (427/128) ∧ Real.sin (427/128) ≤ (-386247513/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt260 : ((-2540086269/10000000000) ≤ Real.cos (9125/2048) ∧ Real.cos (9125/2048) ≤ (-635021567/2500000000)) ∧ ((-9672019529/10000000000) ≤ Real.sin (9125/2048) ∧ Real.sin (9125/2048) ≤ (-1209002441/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt261 : ((702788891/1000000000) ≤ Real.cos (11247/2048) ∧ Real.cos (11247/2048) ≤ (7027888911/10000000000)) ∧ ((-7113984641/10000000000) ≤ Real.sin (11247/2048) ∧ Real.sin (11247/2048) ≤ (-11115601/15625000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt262 : ((2462535571/2500000000) ≤ Real.cos (355/2048) ∧ Real.cos (355/2048) ≤ (1970028457/2000000000)) ∧ ((215591373/1250000000) ≤ Real.sin (355/2048) ∧ Real.sin (355/2048) ≤ (344946197/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt263 : ((4747011471/10000000000) ≤ Real.cos (551/512) ∧ Real.cos (551/512) ≤ (296688217/625000000)) ∧ ((176029409/200000000) ≤ Real.sin (551/512) ∧ Real.sin (551/512) ≤ (8801470451/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt264 : ((-3457442157/10000000000) ≤ Real.cos (985/512) ∧ Real.cos (985/512) ≤ (-864360539/2500000000)) ∧ ((4691644001/5000000000) ≤ Real.sin (985/512) ∧ Real.sin (985/512) ≤ (9383288003/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt265 : ((-9137206349/10000000000) ≤ Real.cos (5577/2048) ∧ Real.cos (5577/2048) ≤ (-2284301587/2500000000)) ∧ ((2031714801/5000000000) ≤ Real.sin (5577/2048) ∧ Real.sin (5577/2048) ≤ (4063429603/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt266 : ((-9434530637/10000000000) ≤ Real.cos (3563/1024) ∧ Real.cos (3563/1024) ≤ (-2358632659/2500000000)) ∧ ((-1657530669/5000000000) ≤ Real.sin (3563/1024) ∧ Real.sin (3563/1024) ≤ (-3315061337/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt267 : ((-2465335299/5000000000) ≤ Real.cos (8595/2048) ∧ Real.cos (8595/2048) ≤ (-4930670597/10000000000)) ∧ ((-543744567/625000000) ≤ Real.sin (8595/2048) ∧ Real.sin (8595/2048) ≤ (-8699913071/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt268 : ((1657488039/10000000000) ≤ Real.cos (1249/256) ∧ Real.cos (1249/256) ≤ (41437201/250000000)) ∧ ((-197233601/200000000) ≤ Real.sin (1249/256) ∧ Real.sin (1249/256) ≤ (-9861680049/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp269 : (11147029/16777216) ≤ (((2:ℕ)):ℝ)^(-((151/256):ℝ)) :=
  rpow_lo 2 (by norm_num) (151/256) 151 256 (11147029/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp270 : (((2:ℕ)):ℝ)^(-((75/128):ℝ)) ≤ (11177257/16777216) :=
  rpow_hi 2 (by norm_num) (75/128) 150 256 (11177257/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp271 : (8775923/16777216) ≤ (((3:ℕ)):ℝ)^(-((151/256):ℝ)) :=
  rpow_lo 3 (by norm_num) (151/256) 151 256 (8775923/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp272 : (((3:ℕ)):ℝ)^(-((75/128):ℝ)) ≤ (4406835/8388608) :=
  rpow_hi 3 (by norm_num) (75/128) 150 256 (4406835/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp273 : (7406251/16777216) ≤ (((4:ℕ)):ℝ)^(-((151/256):ℝ)) :=
  rpow_lo 4 (by norm_num) (151/256) 151 256 (7406251/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp274 : (((4:ℕ)):ℝ)^(-((75/128):ℝ)) ≤ (7446471/16777216) :=
  rpow_hi 4 (by norm_num) (75/128) 150 256 (7446471/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp275 : (6492869/16777216) ≤ (((5:ℕ)):ℝ)^(-((151/256):ℝ)) :=
  rpow_lo 5 (by norm_num) (151/256) 151 256 (6492869/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp276 : (((5:ℕ)):ℝ)^(-((75/128):ℝ)) ≤ (3266911/8388608) :=
  rpow_hi 5 (by norm_num) (75/128) 150 256 (3266911/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp277 : (5830853/16777216) ≤ (((6:ℕ)):ℝ)^(-((151/256):ℝ)) :=
  rpow_lo 6 (by norm_num) (151/256) 151 256 (5830853/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp278 : (((6:ℕ)):ℝ)^(-((75/128):ℝ)) ≤ (5871811/16777216) :=
  rpow_hi 6 (by norm_num) (75/128) 150 256 (5871811/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp279 : (665509/2097152) ≤ (((7:ℕ)):ℝ)^(-((151/256):ℝ)) :=
  rpow_lo 7 (by norm_num) (151/256) 151 256 (665509/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp280 : (((7:ℕ)):ℝ)^(-((75/128):ℝ)) ≤ (1341175/4194304) :=
  rpow_hi 7 (by norm_num) (75/128) 150 256 (1341175/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp281 : (2460411/8388608) ≤ (((8:ℕ)):ℝ)^(-((151/256):ℝ)) :=
  rpow_lo 8 (by norm_num) (151/256) 151 256 (2460411/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp282 : (((8:ℕ)):ℝ)^(-((75/128):ℝ)) ≤ (4960961/16777216) :=
  rpow_hi 8 (by norm_num) (75/128) 150 256 (4960961/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp283 : (143455/524288) ≤ (((9:ℕ)):ℝ)^(-((151/256):ℝ)) :=
  rpow_lo 9 (by norm_num) (151/256) 151 256 (143455/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp284 : (((9:ℕ)):ℝ)^(-((75/128):ℝ)) ≤ (4630135/16777216) :=
  rpow_hi 9 (by norm_num) (75/128) 150 256 (4630135/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp285 : (2156979/8388608) ≤ (((10:ℕ)):ℝ)^(-((151/256):ℝ)) :=
  rpow_lo 10 (by norm_num) (151/256) 151 256 (2156979/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp286 : (((10:ℕ)):ℝ)^(-((75/128):ℝ)) ≤ (1088235/4194304) :=
  rpow_hi 10 (by norm_num) (75/128) 150 256 (1088235/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp287 : (2039063/8388608) ≤ (((11:ℕ)):ℝ)^(-((151/256):ℝ)) :=
  rpow_lo 11 (by norm_num) (151/256) 151 256 (2039063/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp288 : (((11:ℕ)):ℝ)^(-((75/128):ℝ)) ≤ (2058255/8388608) :=
  rpow_hi 11 (by norm_num) (75/128) 150 256 (2058255/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp289 : (484263/2097152) ≤ (((12:ℕ)):ℝ)^(-((151/256):ℝ)) :=
  rpow_lo 12 (by norm_num) (151/256) 151 256 (484263/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp290 : (((12:ℕ)):ℝ)^(-((75/128):ℝ)) ≤ (3911897/16777216) :=
  rpow_hi 12 (by norm_num) (75/128) 150 256 (3911897/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp291 : (461931/2097152) ≤ (((13:ℕ)):ℝ)^(-((151/256):ℝ)) :=
  rpow_lo 13 (by norm_num) (151/256) 151 256 (461931/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp292 : (((13:ℕ)):ℝ)^(-((75/128):ℝ)) ≤ (3732665/16777216) :=
  rpow_hi 13 (by norm_num) (75/128) 150 256 (3732665/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp293 : (221087/1048576) ≤ (((14:ℕ)):ℝ)^(-((151/256):ℝ)) :=
  rpow_lo 14 (by norm_num) (151/256) 151 256 (221087/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp294 : (((14:ℕ)):ℝ)^(-((75/128):ℝ)) ≤ (3574051/16777216) :=
  rpow_hi 14 (by norm_num) (75/128) 150 256 (3574051/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp295 : (3396327/16777216) ≤ (((15:ℕ)):ℝ)^(-((151/256):ℝ)) :=
  rpow_lo 15 (by norm_num) (151/256) 151 256 (3396327/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp296 : (((15:ℕ)):ℝ)^(-((75/128):ℝ)) ≤ (1716225/8388608) :=
  rpow_hi 15 (by norm_num) (75/128) 150 256 (1716225/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp297 : (3269467/16777216) ≤ (((16:ℕ)):ℝ)^(-((151/256):ℝ)) :=
  rpow_lo 16 (by norm_num) (151/256) 151 256 (3269467/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp298 : (((16:ℕ)):ℝ)^(-((75/128):ℝ)) ≤ (1652537/8388608) :=
  rpow_hi 16 (by norm_num) (75/128) 150 256 (1652537/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp299 : (3154619/16777216) ≤ (((17:ℕ)):ℝ)^(-((151/256):ℝ)) :=
  rpow_lo 17 (by norm_num) (151/256) 151 256 (3154619/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp300 : (((17:ℕ)):ℝ)^(-((75/128):ℝ)) ≤ (3189731/16777216) :=
  rpow_hi 17 (by norm_num) (75/128) 150 256 (3189731/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp301 : (762509/4194304) ≤ (((18:ℕ)):ℝ)^(-((151/256):ℝ)) :=
  rpow_lo 18 (by norm_num) (151/256) 151 256 (762509/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp302 : (((18:ℕ)):ℝ)^(-((75/128):ℝ)) ≤ (24099/131072) :=
  rpow_hi 18 (by norm_num) (75/128) 150 256 (24099/131072) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp303 : (2954301/16777216) ≤ (((19:ℕ)):ℝ)^(-((151/256):ℝ)) :=
  rpow_lo 19 (by norm_num) (151/256) 151 256 (2954301/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp304 : (((19:ℕ)):ℝ)^(-((75/128):ℝ)) ≤ (2988481/16777216) :=
  rpow_hi 19 (by norm_num) (75/128) 150 256 (2988481/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp305 : (2866257/16777216) ≤ (((20:ℕ)):ℝ)^(-((151/256):ℝ)) :=
  rpow_lo 20 (by norm_num) (151/256) 151 256 (2866257/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp306 : (((20:ℕ)):ℝ)^(-((75/128):ℝ)) ≤ (90625/524288) :=
  rpow_hi 20 (by norm_num) (75/128) 150 256 (90625/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp307 : (1392473/8388608) ≤ (((21:ℕ)):ℝ)^(-((151/256):ℝ)) :=
  rpow_lo 21 (by norm_num) (151/256) 151 256 (1392473/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp308 : (((21:ℕ)):ℝ)^(-((75/128):ℝ)) ≤ (2818269/16777216) :=
  rpow_hi 21 (by norm_num) (75/128) 150 256 (2818269/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp309 : (2709567/16777216) ≤ (((22:ℕ)):ℝ)^(-((151/256):ℝ)) :=
  rpow_lo 22 (by norm_num) (151/256) 151 256 (2709567/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp310 : (((22:ℕ)):ℝ)^(-((75/128):ℝ)) ≤ (2742487/16777216) :=
  rpow_hi 22 (by norm_num) (75/128) 150 256 (2742487/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp311 : (1319723/8388608) ≤ (((23:ℕ)):ℝ)^(-((151/256):ℝ)) :=
  rpow_lo 23 (by norm_num) (151/256) 151 256 (1319723/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp312 : (((23:ℕ)):ℝ)^(-((75/128):ℝ)) ≤ (1335989/8388608) :=
  rpow_hi 23 (by norm_num) (75/128) 150 256 (1335989/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp313 : (643503/4194304) ≤ (((24:ℕ)):ℝ)^(-((151/256):ℝ)) :=
  rpow_lo 24 (by norm_num) (151/256) 151 256 (643503/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp314 : (((24:ℕ)):ℝ)^(-((75/128):ℝ)) ≤ (1303085/8388608) :=
  rpow_hi 24 (by norm_num) (75/128) 150 256 (1303085/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp315 : (2512773/16777216) ≤ (((25:ℕ)):ℝ)^(-((151/256):ℝ)) :=
  rpow_lo 25 (by norm_num) (151/256) 151 256 (2512773/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp316 : (((25:ℕ)):ℝ)^(-((75/128):ℝ)) ≤ (2544573/16777216) :=
  rpow_hi 25 (by norm_num) (75/128) 150 256 (2544573/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp317 : (1389611/2097152) ≤ (((2:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 2 (by norm_num) (19/32) 152 256 (1389611/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp318 : (((2:ℕ)):ℝ)^(-((151/256):ℝ)) ≤ (5573517/8388608) :=
  rpow_hi 2 (by norm_num) (151/256) 151 256 (5573517/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp319 : (4369171/8388608) ≤ (((3:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 3 (by norm_num) (19/32) 152 256 (4369171/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp320 : (((3:ℕ)):ℝ)^(-((151/256):ℝ)) ≤ (1096991/2097152) :=
  rpow_hi 3 (by norm_num) (151/256) 151 256 (1096991/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp321 : (7366253/16777216) ≤ (((4:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 4 (by norm_num) (19/32) 152 256 (7366253/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp322 : (((4:ℕ)):ℝ)^(-((151/256):ℝ)) ≤ (462891/1048576) :=
  rpow_hi 4 (by norm_num) (151/256) 151 256 (462891/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp323 : (6452177/16777216) ≤ (((5:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 5 (by norm_num) (19/32) 152 256 (6452177/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp324 : (((5:ℕ)):ℝ)^(-((151/256):ℝ)) ≤ (3246437/8388608) :=
  rpow_hi 5 (by norm_num) (151/256) 151 256 (3246437/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp325 : (5790185/16777216) ≤ (((6:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 6 (by norm_num) (19/32) 152 256 (5790185/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp326 : (((6:ℕ)):ℝ)^(-((151/256):ℝ)) ≤ (2915429/8388608) :=
  rpow_hi 6 (by norm_num) (151/256) 151 256 (2915429/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp327 : (1320939/4194304) ≤ (((7:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 7 (by norm_num) (19/32) 152 256 (1320939/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp328 : (((7:ℕ)):ℝ)^(-((151/256):ℝ)) ≤ (5324077/16777216) :=
  rpow_hi 7 (by norm_num) (151/256) 151 256 (5324077/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp329 : (4881013/16777216) ≤ (((8:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 8 (by norm_num) (19/32) 152 256 (4881013/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp330 : (((8:ℕ)):ℝ)^(-((151/256):ℝ)) ≤ (4920827/16777216) :=
  rpow_hi 8 (by norm_num) (151/256) 151 256 (4920827/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp331 : (142229/524288) ≤ (((9:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 9 (by norm_num) (19/32) 152 256 (142229/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp332 : (((9:ℕ)):ℝ)^(-((151/256):ℝ)) ≤ (4590565/16777216) :=
  rpow_hi 9 (by norm_num) (151/256) 151 256 (4590565/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp333 : (2137665/8388608) ≤ (((10:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 10 (by norm_num) (19/32) 152 256 (2137665/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp334 : (((10:ℕ)):ℝ)^(-((151/256):ℝ)) ≤ (4313963/16777216) :=
  rpow_hi 10 (by norm_num) (151/256) 151 256 (4313963/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp335 : (2020053/8388608) ≤ (((11:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 11 (by norm_num) (19/32) 152 256 (2020053/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp336 : (((11:ℕ)):ℝ)^(-((151/256):ℝ)) ≤ (4078131/16777216) :=
  rpow_hi 11 (by norm_num) (151/256) 151 256 (4078131/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp337 : (1918341/8388608) ≤ (((12:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 12 (by norm_num) (19/32) 152 256 (1918341/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp338 : (((12:ℕ)):ℝ)^(-((151/256):ℝ)) ≤ (3874109/16777216) :=
  rpow_hi 12 (by norm_num) (151/256) 151 256 (3874109/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp339 : (3658607/16777216) ≤ (((13:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 13 (by norm_num) (19/32) 152 256 (3658607/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp340 : (((13:ℕ)):ℝ)^(-((151/256):ℝ)) ≤ (3695453/16777216) :=
  rpow_hi 13 (by norm_num) (151/256) 151 256 (3695453/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp341 : (437639/2097152) ≤ (((14:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 14 (by norm_num) (19/32) 152 256 (437639/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp342 : (((14:ℕ)):ℝ)^(-((151/256):ℝ)) ≤ (3537397/16777216) :=
  rpow_hi 14 (by norm_num) (151/256) 151 256 (3537397/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp343 : (3360589/16777216) ≤ (((15:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 15 (by norm_num) (19/32) 152 256 (3360589/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp344 : (((15:ℕ)):ℝ)^(-((151/256):ℝ)) ≤ (849083/4194304) :=
  rpow_hi 15 (by norm_num) (151/256) 151 256 (849083/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp345 : (404281/2097152) ≤ (((16:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 16 (by norm_num) (19/32) 152 256 (404281/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp346 : (((16:ℕ)):ℝ)^(-((151/256):ℝ)) ≤ (102171/524288) :=
  rpow_hi 16 (by norm_num) (151/256) 151 256 (102171/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp347 : (3119899/16777216) ≤ (((17:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 17 (by norm_num) (19/32) 152 256 (3119899/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp348 : (((17:ℕ)):ℝ)^(-((151/256):ℝ)) ≤ (49291/262144) :=
  rpow_hi 17 (by norm_num) (151/256) 151 256 (49291/262144) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp349 : (3015793/16777216) ≤ (((18:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 18 (by norm_num) (19/32) 152 256 (3015793/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp350 : (((18:ℕ)):ℝ)^(-((151/256):ℝ)) ≤ (3050041/16777216) :=
  rpow_hi 18 (by norm_num) (151/256) 151 256 (3050041/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp351 : (730129/4194304) ≤ (((19:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 19 (by norm_num) (19/32) 152 256 (730129/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp352 : (((19:ℕ)):ℝ)^(-((151/256):ℝ)) ≤ (1477153/8388608) :=
  rpow_hi 19 (by norm_num) (151/256) 151 256 (1477153/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp353 : (2832911/16777216) ≤ (((20:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 20 (by norm_num) (19/32) 152 256 (2832911/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp354 : (((20:ℕ)):ℝ)^(-((151/256):ℝ)) ≤ (1433131/8388608) :=
  rpow_hi 20 (by norm_num) (151/256) 151 256 (1433131/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp355 : (2752021/16777216) ≤ (((21:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 21 (by norm_num) (19/32) 152 256 (2752021/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp356 : (((21:ℕ)):ℝ)^(-((151/256):ℝ)) ≤ (2784951/16777216) :=
  rpow_hi 21 (by norm_num) (151/256) 151 256 (2784951/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp357 : (2677047/16777216) ≤ (((22:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 22 (by norm_num) (19/32) 152 256 (2677047/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp358 : (((22:ℕ)):ℝ)^(-((151/256):ℝ)) ≤ (677393/4194304) :=
  rpow_hi 22 (by norm_num) (151/256) 151 256 (677393/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp359 : (2607315/16777216) ≤ (((23:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 23 (by norm_num) (19/32) 152 256 (2607315/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp360 : (((23:ℕ)):ℝ)^(-((151/256):ℝ)) ≤ (2639451/16777216) :=
  rpow_hi 23 (by norm_num) (151/256) 151 256 (2639451/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile0 (σ t : ℝ) (h1 : (147/256) ≤ σ) (h2 : σ ≤ (37/64)) (h3 : (57317/4096) ≤ t) (h4 : t ≤ (114661/8192)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (57317/4096) ≤ t ∧ t ≤ (114661/8192) := ⟨h3, h4⟩
  have hM : (-109/256) ≤ σ - 1 ∧ σ - 1 ≤ (-27/64) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11237943/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11268417/16777216) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2r : (19864558474050502719/2048000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (39738474435142893637/4096000000000000000) := imul_nn (19864558474050502719/2048000000000000000) (39738474435142893637/4096000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (3582255/1048576) (3584721/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (6999/2048) (1233/1048576) (by norm_num) hx2
  have hc2r : (-9625040463/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9618627581/10000000000) := cos_encl2 _ (6999/2048) (isub (-9625040463/10000000000) (-9618627581/10000000000) (imul_py (-9621837349/10000000000) (-1924366139/2000000000) pt0.1 hd2.1 (by norm_num)) (imul_nx (-1601557/5000000000) (1601557/5000000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-2735326987/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-67817421/250000000) := sin_encl2 _ (6999/2048) (iadd (-2735326987/10000000000) (-67817421/250000000) (imul_py (-340501607/1250000000) (-2724010971/10000000000) pt0.2 hd2.1 (by norm_num)) (imul_nx (-11314131/10000000000) (11314131/10000000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-9625040463/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-9618627581/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-2735326987/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-67817421/250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-1292931671/2000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-805359993/1250000000) := imul_px (-1292931671/2000000000) (-805359993/1250000000) hp2 hc2 (by norm_num)
  have hi2 : (-1837182351/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-1817055491/10000000000) := imul_px (-1837182351/10000000000) (-1817055491/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (707068329/2000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (444640007/1250000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-1837182351/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-1817055491/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (8889637/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4463937/8388608) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3r : (31484580274768320713/2048000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (125967983631076094339/8192000000000000000) := imul_nn (31484580274768320713/2048000000000000000) (125967983631076094339/8192000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (2942937/1048576) (2947111/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (719/256) (2087/1048576) (by norm_num) hx3
  have hc3r : (-4728584549/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4722069263/5000000000) := cos_encl2 _ (719/256) (isub (-4728584549/5000000000) (-4722069263/5000000000) (imul_py (-2362665793/2500000000) (-2362661113/2500000000) pt3.1 hd3.1 (by norm_num)) (imul_px (-3252963/5000000000) (3252963/5000000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (406246283/1250000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (821899099/2500000000) := sin_encl2 _ (719/256) (iadd (406246283/1250000000) (821899099/2500000000) (imul_nn (817195023/2500000000) (408598321/1250000000) pt3.2 hd3.1 (by norm_num)) (imul_nx (-4702457/2500000000) (4702457/2500000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-4728584549/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-4722069263/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (406246283/1250000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (821899099/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-5032564051/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-5004105763/10000000000) := imul_px (-5032564051/10000000000) (-5004105763/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (430510281/2500000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (349894123/2000000000) := imul_nn (430510281/2500000000) (349894123/2000000000) hp3 hs3 (by norm_num)
  have hS3 : (-748611203/5000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-1446985707/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (-115141227/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (-16896219/2500000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (7527553/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (473027/1048576) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4r : (39729116948127657843/2048000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (7947694887023487779/409600000000000000) := imul_nn (39729116948127657843/2048000000000000000) (7947694887023487779/409600000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (576113/1048576) (581007/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (565/1024) (2447/1048576) (by norm_num) hx4
  have hc4r : (4251894203/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (852827679/1000000000) := cos_encl2 _ (565/1024) (isub (4251894203/5000000000) (852827679/1000000000) (imul_nn (8516021003/10000000000) (8516044193/10000000000) pt6.1 hd4.1 (by norm_num)) (imul_px (-12232597/10000000000) (12232597/10000000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (5221962323/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (263086169/500000000) := sin_encl2 _ (565/1024) (iadd (5221962323/10000000000) (263086169/500000000) (imul_nn (2620917857/5000000000) (5241849989/10000000000) pt6.2 hd4.1 (by norm_num)) (imul_px (-19873391/10000000000) (19873391/10000000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (4251894203/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (852827679/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (5221962323/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (263086169/500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (3815455313/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (769444501/2000000000) := imul_nn (3815455313/10000000000) (769444501/2000000000) hp4 hc4 (by norm_num)
  have hi4 : (2342975029/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (2373635507/10000000000) := imul_nn (2342975029/10000000000) (2373635507/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (2318232907/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (1200118399/5000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (1113916901/5000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (2306050631/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (6616491/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (416139/1048576) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5r : (92248152826931832939/4096000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (18453976047770838839/819200000000000000) := imul_nn (92248152826931832939/4096000000000000000) (18453976047770838839/819200000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (962583/262144) (964073/262144) hx5r (by norm_num)
  have hd5 := dtrig _ (3763/1024) (745/262144) (by norm_num) hx5
  have hc5r : (-2156558503/2500000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1719461571/2000000000) := cos_encl2 _ (3763/1024) (isub (-2156558503/2500000000) (-1719461571/2000000000) (imul_py (-8611788323/10000000000) (-1076469193/1250000000) pt9.1 hd5.1 (by norm_num)) (imul_nx (-14445689/10000000000) (14445689/10000000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-510749521/1000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2529263073/5000000000) := sin_encl2 _ (3763/1024) (iadd (-510749521/1000000000) (-2529263073/5000000000) (imul_py (-2541510471/5000000000) (-2541500207/5000000000) pt9.2 hd5.1 (by norm_num)) (imul_nx (-6118567/2500000000) (6118567/2500000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-2156558503/2500000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-1719461571/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-510749521/1000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-2529263073/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-684683303/2000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-847637803/2500000000) := imul_px (-684683303/2000000000) (-847637803/2500000000) hp5 hc5 (by norm_num)
  have hi5 : (-2026966047/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-398989829/2000000000) := imul_px (-2026966047/10000000000) (-398989829/2000000000) hp5 hs5 (by norm_num)
  have hS5 : (-138147951/1250000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-495157207/5000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (40173551/2000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (155550743/5000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (2977289/8388608) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (2998203/8388608) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6r : (102698277497690894357/4096000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (41088986500252012529/1638400000000000000) := imul_nn (102698277497690894357/4096000000000000000) (41088986500252012529/1638400000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (1631315/262144) (1632941/262144) hx6r (by norm_num)
  have hd6 := dtrig _ (12751/2048) (813/262144) (by norm_num) hx6
  have hc6r : (1247734723/1250000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9985466303/10000000000) := cos_encl2 _ (12751/2048) (isub (1247734723/1250000000) (9985466303/10000000000) (imul_nn (2495912009/2500000000) (9983696051/10000000000) pt12.1 hd6.1 (by norm_num)) (imul_nx (-442563/2500000000) (442563/2500000000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-601763397/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1349587/25000000) := sin_encl2 _ (12751/2048) (iadd (-601763397/10000000000) (-1349587/25000000) (imul_py (-71350059/1250000000) (-22831909/400000000) pt12.2 hd6.1 (by norm_num)) (imul_px (-1238517/400000000) (1238517/400000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (1247734723/1250000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (9985466303/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-601763397/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-1349587/25000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (1771386559/5000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (1784470977/5000000000) := imul_nn (1771386559/5000000000) (1784470977/5000000000) hp6 hc6 (by norm_num)
  have hi6 : (-53769613/2500000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-4789961/250000000) := imul_px (-53769613/2500000000) (-4789961/250000000) hp6 hs6 (by norm_num)
  have hS6 : (243758951/1000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (128931377/500000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (-14210697/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (59751523/5000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (5446875/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (686055/2097152) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7r : (111533732013349841143/4096000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (55780000900233351711/2048000000000000000) := imul_nn (111533732013349841143/4096000000000000000) (55780000900233351711/2048000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (2199043/1048576) (2206205/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (2151/1024) (3581/1048576) (by norm_num) hx7
  have hc7r : (-508298747/1000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-5024019153/10000000000) := cos_encl2 _ (2151/1024) (isub (-508298747/1000000000) (-5024019153/10000000000) (imul_py (-5053518047/10000000000) (-78960759/156250000) pt15.1 hd7.1 (by norm_num)) (imul_px (-29469423/10000000000) (29469423/10000000000) pt15.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (134559773/156250000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (2161598103/2500000000) := sin_encl2 _ (2151/1024) (iadd (134559773/156250000) (2161598103/2500000000) (imul_nn (8629083781/10000000000) (8629134103/10000000000) pt15.2 hd7.1 (by norm_num)) (imul_nx (-17258309/10000000000) (17258309/10000000000) pt15.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-508298747/1000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-5024019153/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (134559773/156250000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (2161598103/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-332566163/2000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-815546641/5000000000) := imul_px (-332566163/2000000000) (-815546641/5000000000) hp7 hc7 (by norm_num)
  have hi7 : (2730378/9765625) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (565710139/2000000000) := imul_nn (2730378/9765625) (565710139/2000000000) hp7 hs7 (by norm_num)
  have hS7 : (154951739/2000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (473767129/5000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (22253571/80000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (2948053741/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (157569/524288) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (5083337/16777216) := rpow_mid 8 (by norm_num) rp19 rp20 h1 h2
  have hx8r : (119187350844409568617/4096000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (238430846610653838547/8192000000000000000) := imul_nn (119187350844409568617/4096000000000000000) (238430846610653838547/8192000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (4158369/1048576) (4165727/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (8129/2048) (3679/1048576) (by norm_num) hx8
  have hc8r : (-424496721/625000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6740235883/10000000000) := cos_encl2 _ (8129/2048) (isub (-424496721/625000000) (-6740235883/10000000000) (imul_py (-6766112533/10000000000) (-3383035443/5000000000) pt18.1 hd8.1 (by norm_num)) (imul_nx (-25835003/10000000000) (25835003/10000000000) pt18.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-7387143551/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3669809749/5000000000) := sin_encl2 _ (8129/2048) (iadd (-7387143551/10000000000) (-3669809749/5000000000) (imul_py (-3681702093/5000000000) (-7363358863/10000000000) pt18.2 hd8.1 (by norm_num)) (imul_nx (-4747873/2000000000) (4747873/2000000000) pt18.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-424496721/625000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-6740235883/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-7387143551/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-3669809749/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-1028947777/5000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-253212983/1250000000) := imul_px (-1028947777/5000000000) (-253212983/1250000000) hp8 hc8 (by norm_num)
  have hi8 : (-223823429/1000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-2205842027/10000000000) := imul_px (-223823429/1000000000) (-2205842027/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (-1283136859/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-539084803/5000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (108692417/2000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (371105857/5000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (588787/2097152) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (4750903/16777216) := rpow_mid 9 (by norm_num) rp22 rp23 h1 h2
  have hx9r : (31484580274781618257/1024000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (251935967262050484371/8192000000000000000) := imul_nn (31484580274781618257/1024000000000000000) (251935967262050484371/8192000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (2943309/524288) (2947251/524288) hx9r (by norm_num)
  have hd9 := dtrig _ (11505/2048) (1971/524288) (by norm_num) hx9
  have hc9r : (7842754473/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (986154431/1250000000) := cos_encl2 _ (11505/2048) (isub (7842754473/10000000000) (986154431/1250000000) (imul_nn (7865967167/10000000000) (3933011377/5000000000) pt21.1 hd9.1 (by norm_num)) (imul_nx (-11606347/5000000000) (11606347/5000000000) pt21.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-3102085737/5000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1536246259/2500000000) := sin_encl2 _ (11505/2048) (iadd (-3102085737/5000000000) (-1536246259/2500000000) (imul_py (-771825009/1250000000) (-3087278219/5000000000) pt21.2 hd9.1 (by norm_num)) (imul_px (-14785701/5000000000) (14785701/5000000000) pt21.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (7842754473/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (986154431/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-3102085737/5000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-1536246259/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (2201896609/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (558510309/2500000000) := imul_nn (2201896609/10000000000) (558510309/2500000000) hp9 hc9 (by norm_num)
  have hi9 : (-1756871753/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-431309617/2500000000) := imul_px (-1756871753/10000000000) (-431309617/2500000000) hp9 hs9 (by norm_num)
  have hS9 : (3675039/40000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (115587163/1000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-303352417/2500000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-491513377/5000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (1107987/4194304) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (1117999/4194304) := rpow_mid 10 (by norm_num) rp25 rp26 h1 h2
  have hx10r : (13197726977508608587/409600000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (132008354673946293009/4096000000000000000) := imul_nn (13197726977508608587/409600000000000000) (132008354673946293009/4096000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (422095/524288) (426289/524288) hx10r (by norm_num)
  have hd10 := dtrig _ (1657/2048) (2097/524288) (by norm_num) hx10
  have hc10r : (6872630887/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (3465287107/5000000000) := cos_encl2 _ (1657/2048) (isub (6872630887/10000000000) (3465287107/5000000000) (imul_nn (6901574947/10000000000) (3450815077/5000000000) pt24.1 hd10.1 (by norm_num)) (imul_px (-1447203/500000000) (1447203/500000000) pt24.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (1802219227/2500000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (7264143833/10000000000) := sin_encl2 _ (1657/2048) (iadd (1802219227/2500000000) (7264143833/10000000000) (imul_nn (1809120357/2500000000) (7236539313/10000000000) pt24.2 hd10.1 (by norm_num)) (imul_px (-690113/250000000) (690113/250000000) pt24.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (6872630887/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (3465287107/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (1802219227/2500000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (7264143833/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (1815506381/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (230919571/1250000000) := imul_nn (1815506381/10000000000) (230919571/1250000000) hp10 hc10 (by norm_num)
  have hi10 : (952165353/5000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (121016883/625000000) := imul_nn (952165353/5000000000) (121016883/625000000) hp10 hs10 (by norm_num)
  have hS10 : (2734266131/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (1501614099/5000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (345460519/5000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (476621687/5000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1048587/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4233825/16777216) := rpow_mid 11 (by norm_num) rp28 rp29 h1 h2
  have hx11r : (68720081675465262289/2048000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (274945069874436294843/8192000000000000000) := imul_nn (68720081675465262289/2048000000000000000) (274945069874436294843/8192000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (1121161/524288) (1125495/524288) hx11r (by norm_num)
  have hd11 := dtrig _ (1097/512) (2167/524288) (by norm_num) hx11
  have hc11r : (-5446070751/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1075301761/2000000000) := cos_encl2 _ (1097/512) (isub (-5446070751/10000000000) (-1075301761/2000000000) (imul_py (-541131289/1000000000) (-2705633333/5000000000) pt27.1 hd11.1 (by norm_num)) (imul_px (-34757861/10000000000) (34757861/10000000000) pt27.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (1677388647/2000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (843174741/1000000000) := sin_encl2 _ (1097/512) (iadd (1677388647/2000000000) (843174741/1000000000) (imul_nn (4204654703/5000000000) (8409381239/10000000000) pt27.2 hd11.1 (by norm_num)) (imul_nx (-22366171/10000000000) (22366171/10000000000) pt27.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-5446070751/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-1075301761/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (1677388647/2000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (843174741/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-343586661/2500000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-1344141301/10000000000) := imul_px (-343586661/2500000000) (-1344141301/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (524189451/2500000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (1063899487/5000000000) := imul_nn (524189451/2500000000) (1063899487/5000000000) hp11 hs11 (by norm_num)
  have hS11 : (1359919487/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (1659086897/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (1393839421/5000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (770260587/2500000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (3988577/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (2013743/8388608) := rpow_mid 12 (by norm_num) rp31 rp32 h1 h2
  have hx12r : (142427394445845089971/4096000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (284921881371444260273/8192000000000000000) := imul_nn (142427394445845089971/4096000000000000000) (284921881371444260273/8192000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (1759573/524288) (1764011/524288) hx12r (by norm_num)
  have hd12 := dtrig _ (3441/1024) (2219/524288) (by norm_num) hx12
  have hc12r : (-4885430251/5000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9752402877/10000000000) := cos_encl2 _ (3441/1024) (isub (-4885430251/5000000000) (-9752402877/10000000000) (imul_py (-4880837703/5000000000) (-9761587973/10000000000) pt30.1 hd12.1 (by norm_num)) (imul_nx (-1148137/1250000000) (1148137/1250000000) pt30.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-2211498157/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1064423979/5000000000) := sin_encl2 _ (3441/1024) (iadd (-2211498157/10000000000) (-1064423979/5000000000) (imul_py (-2170182777/10000000000) (-1085081669/5000000000) pt30.2 hd12.1 (by norm_num)) (imul_nx (-2065769/500000000) (2065769/500000000) pt30.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-4885430251/5000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-9752402877/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-2211498157/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-1064423979/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-2345562213/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-1159256989/5000000000) := imul_px (-2345562213/10000000000) (-1159256989/5000000000) hp12 hc12 (by norm_num)
  have hi12 : (-530885331/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-506107449/10000000000) := imul_px (-530885331/10000000000) (-506107449/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (-492821363/5000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-659427081/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (2256793511/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (2574934899/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (952053/4194304) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (961641/4194304) := rpow_mid 13 (by norm_num) rp34 rp35 h1 h2
  have hx13r : (147015202321569152883/4096000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (29409965827599968623/819200000000000000) := imul_nn (147015202321569152883/4096000000000000000) (29409965827599968623/819200000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (4693447/1048576) (4702777/1048576) hx13r (by norm_num)
  have hd13 := dtrig _ (1147/256) (4665/1048576) (by norm_num) hx13
  have hc13r : (-2341765457/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2255147113/10000000000) := cos_encl2 _ (1147/256) (isub (-2341765457/10000000000) (-2255147113/10000000000) (imul_py (-2298467659/10000000000) (-2298444911/10000000000) pt33.1 hd13.1 (by norm_num)) (imul_nx (-21648899/5000000000) (21648899/5000000000) pt33.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-9742493941/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4860973181/5000000000) := sin_encl2 _ (1147/256) (iadd (-9742493941/10000000000) (-4860973181/5000000000) (imul_py (-9732268309/10000000000) (-4866085997/5000000000) pt33.2 hd13.1 (by norm_num)) (imul_nx (-319551/312500000) (319551/312500000) pt33.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-2341765457/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-2255147113/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-9742493941/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-4860973181/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-536903781/10000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-127972339/2500000000) := imul_px (-536903781/10000000000) (-127972339/2500000000) hp13 hc13 (by norm_num)
  have hi13 : (-2233691601/10000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-2206756639/10000000000) := imul_px (-2233691601/10000000000) (-2206756639/10000000000) hp13 hs13 (by norm_num)
  have hS13 : (-1522546507/10000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-1171316437/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (2310191/1000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (18408913/500000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (912125/4194304) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (3686311/16777216) := rpow_mid 14 (by norm_num) rp37 rp38 h1 h2
  have hx14r : (1890785612018799743/51200000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (37824619058889700559/1024000000000000000) := imul_nn (1890785612018799743/51200000000000000) (37824619058889700559/1024000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (5781299/1048576) (5790925/1048576) hx14r (by norm_num)
  have hd14 := dtrig _ (11301/2048) (4813/1048576) (by norm_num) hx14
  have hc14r : (3590566241/5000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1448958343/2000000000) := cos_encl2 _ (11301/2048) (isub (3590566241/5000000000) (1448958343/2000000000) (imul_nn (3606462053/5000000000) (7213000091/10000000000) pt36.1 hd14.1 (by norm_num)) (imul_nx (-3973953/1250000000) (3973953/1250000000) pt36.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-1739833897/2500000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6731491/9765625) := sin_encl2 _ (11301/2048) (iadd (-1739833897/2500000000) (-6731491/9765625) (imul_py (-1731556917/2500000000) (-432884669/625000000) pt36.2 hd14.1 (by norm_num)) (imul_px (-413849/125000000) (413849/125000000) pt36.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (3590566241/5000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (1448958343/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-1739833897/2500000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-6731491/9765625) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (1561663261/10000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (397958687/2500000000) := imul_nn (1561663261/10000000000) (397958687/2500000000) hp14 hc14 (by norm_num)
  have hi14 : (-1529113969/10000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-1499013971/10000000000) := imul_px (-1529113969/10000000000) (-1499013971/10000000000) hp14 hs14 (by norm_num)
  have hS14 : (19558377/5000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (420518311/10000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-1506012059/10000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (-1130835711/10000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (1752919/8388608) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (1771563/8388608) := rpow_mid 15 (by norm_num) rp40 rp41 h1 h2
  have hx15r : (155217313376521549907/4096000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (1212920875424542999/32000000000000000) := imul_nn (155217313376521549907/4096000000000000000) (1212920875424542999/32000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 6 (25653/131072) (26827/131072) hx15r (by norm_num)
  have hd15 := dtrig _ (205/1024) (587/131072) (by norm_num) hx15
  have hc15r : (2447818349/2500000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1961836691/2000000000) := cos_encl2 _ (205/1024) (isub (2447818349/2500000000) (1961836691/2000000000) (imul_nn (1960035857/2000000000) (4900138783/5000000000) pt39.1 hd15.1 (by norm_num)) (imul_px (-8905889/10000000000) (8905889/10000000000) pt39.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (97234871/500000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1016248781/5000000000) := sin_encl2 _ (205/1024) (iadd (97234871/500000000) (1016248781/5000000000) (imul_nn (1988587519/10000000000) (1988607463/10000000000) pt39.2 hd15.1 (by norm_num)) (imul_px (-43890099/10000000000) (43890099/10000000000) pt39.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (2447818349/2500000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (1961836691/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (97234871/500000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (1016248781/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (511506473/2500000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (1035784869/5000000000) := imul_nn (511506473/2500000000) (1035784869/5000000000) hp15 hc15 (by norm_num)
  have hi15 : (101593049/2500000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (429236589/10000000000) := imul_nn (101593049/2500000000) (429236589/10000000000) hp15 hs15 (by norm_num)
  have hS15 : (1042571323/5000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (2492088049/10000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-1099639863/10000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-350799561/5000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (3377441/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (3414223/16777216) := rpow_mid 16 (by norm_num) rp43 rp44 h1 h2
  have hx16r : (79458233896281853457/2048000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (79476948870209537709/2048000000000000000) := imul_nn (79458233896281853457/2048000000000000000) (79476948870209537709/2048000000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (1152227/1048576) (1162013/1048576) hx16r (by norm_num)
  have hd16 := dtrig _ (565/512) (4893/1048576) (by norm_num) hx16
  have hc16r : (4462891877/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (4546262557/10000000000) := cos_encl2 _ (565/512) (isub (4462891877/10000000000) (4546262557/10000000000) (imul_nn (900910539/2000000000) (4504601739/10000000000) pt42.1 hd16.1 (by norm_num)) (imul_px (-20830409/5000000000) (20830409/5000000000) pt42.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (8906848077/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (279655787/312500000) := sin_encl2 _ (565/512) (iadd (8906848077/10000000000) (279655787/312500000) (imul_nn (8927868029/10000000000) (557997827/625000000) pt42.2 hd16.1 (by norm_num)) (imul_px (-1313747/625000000) (1313747/625000000) pt42.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (4462891877/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (4546262557/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (8906848077/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (279655787/312500000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (89842999/1000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (462590283/5000000000) := imul_nn (89842999/1000000000) (462590283/5000000000) hp16 hc16 (by norm_num)
  have hi16 : (112065501/625000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (910575123/5000000000) := imul_nn (112065501/625000000) (910575123/5000000000) hp16 hs16 (by norm_num)
  have hS16 : (745893159/2500000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (683453723/2000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (693408153/10000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (279887781/2500000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (815279/4194304) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (3297413/16777216) := rpow_mid 17 (by norm_num) rp46 rp47 h1 h2
  have hx17r : (40597822310304063623/1024000000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (324859075242932404371/8192000000000000000) := imul_nn (40597822310304063623/1024000000000000000) (324859075242932404371/8192000000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (1020671/524288) (1025793/524288) hx17r (by norm_num)
  have hd17 := dtrig _ (3997/2048) (2561/524288) (by norm_num) hx17
  have hc17r : (-1881286193/5000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3671834041/10000000000) := cos_encl2 _ (3997/2048) (isub (-1881286193/5000000000) (-3671834041/10000000000) (imul_py (-929306347/2500000000) (-3717181039/10000000000) pt45.1 hd17.1 (by norm_num)) (imul_px (-22673499/5000000000) (22673499/5000000000) pt45.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (2316292603/2500000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (9301596377/10000000000) := sin_encl2 _ (3997/2048) (iadd (2316292603/2500000000) (9301596377/10000000000) (imul_nn (9283328017/10000000000) (2320859693/2500000000) pt45.2 hd17.1 (by norm_num)) (imul_nx (-3631521/2000000000) (3631521/2000000000) pt45.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (-1881286193/5000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-3671834041/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (2316292603/2500000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (9301596377/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (-739500231/10000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-713722511/10000000000) := imul_px (-739500231/10000000000) (-713722511/10000000000) hp17 hc17 (by norm_num)
  have hi17 : (1800942151/10000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (457036567/2500000000) := imul_nn (1800942151/10000000000) (457036567/2500000000) hp17 hs17 (by norm_num)
  have hS17 : (448814481/2000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (337943263/1250000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (77948447/312500000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (184231087/625000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (3155115/16777216) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (99717/524288) := rpow_mid 18 (by norm_num) rp49 rp50 h1 h2
  have hx18r : (20708429755910069251/512000000000000000) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (16570645806611739833/409600000000000000) := imul_nn (20708429755910069251/512000000000000000) (16570645806611739833/409600000000000000) hT hL18 (by norm_num)
  have hx18 := ared 6 (2880475/1048576) (2890789/1048576) hx18r (by norm_num)
  have hd18 := dtrig _ (1409/512) (5157/1048576) (by norm_num) hx18
  have hc18r : (-289660691/312500000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9231666951/10000000000) := cos_encl2 _ (1409/512) (isub (-289660691/312500000) (-9231666951/10000000000) (imul_py (-9250460469/10000000000) (-4625174297/5000000000) pt48.1 hd18.1 (by norm_num)) (imul_px (-18681643/10000000000) (18681643/10000000000) pt48.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18r : (750601851/2000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (961011137/2500000000) := sin_encl2 _ (1409/512) (iadd (750601851/2000000000) (961011137/2500000000) (imul_nn (3798503931/10000000000) (237409367/625000000) pt48.2 hd18.1 (by norm_num)) (imul_nx (-11373669/2500000000) (11373669/2500000000) pt48.1 hd18.2 (by norm_num)) (by norm_num))
  have hc18 : (-289660691/312500000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-9231666951/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc18r; exact hc18r
  have hs18 : (750601851/2000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (961011137/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs18r; exact hs18r
  have hr18 : (-88147263/500000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-54253211/312500000) := imul_px (-88147263/500000000) (-54253211/312500000) hp18 hc18 (by norm_num)
  have hi18 : (705789077/10000000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (5848947/80000000) := imul_nn (705789077/10000000000) (5848947/80000000) hp18 hs18 (by norm_num)
  have hS18 : (96225429/2000000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (120930419/1250000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (3200139381/10000000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (3678815767/10000000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (3058019/16777216) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (3093399/16777216) := rpow_mid 19 (by norm_num) rp52 rp53 h1 h2
  have hx19r : (168766408968828906183/4096000000000000000) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (42201539723788239137/1024000000000000000) := imul_nn (168766408968828906183/4096000000000000000) (42201539723788239137/1024000000000000000) hT hL19 (by norm_num)
  have hx19 := ared 6 (1836719/524288) (1842001/524288) hx19r (by norm_num)
  have hd19 := dtrig _ (7185/2048) (2641/524288) (by norm_num) hx19
  have hc19r : (-4676593911/5000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1164618427/1250000000) := cos_encl2 _ (7185/2048) (isub (-4676593911/5000000000) (-1164618427/1250000000) (imul_py (-4667563419/5000000000) (-23337521/25000000) pt51.1 hd19.1 (by norm_num)) (imul_nx (-2257623/1250000000) (2257623/1250000000) pt51.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19r : (-227029229/625000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3538374359/10000000000) := sin_encl2 _ (7185/2048) (iadd (-227029229/625000000) (-3538374359/10000000000) (imul_py (-3585443757/10000000000) (-1792699133/5000000000) pt51.2 hd19.1 (by norm_num)) (imul_nx (-47023907/10000000000) (47023907/10000000000) pt51.1 hd19.2 (by norm_num)) (by norm_num))
  have hc19 : (-4676593911/5000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-1164618427/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc19r; exact hc19r
  have hs19 : (-227029229/625000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-3538374359/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs19r; exact hs19r
  have hr19 : (-1724549643/10000000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-424554977/2500000000) := imul_px (-1724549643/10000000000) (-424554977/2500000000) hp19 hc19 (by norm_num)
  have hi19 : (-334878917/5000000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-644947053/10000000000) := imul_px (-334878917/5000000000) (-644947053/10000000000) hp19 hs19 (by norm_num)
  have hS19 : (-621711249/5000000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (-182694139/2500000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (2530381547/10000000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (1516934357/5000000000) := SI_step 18 hI18 hi19 (by norm_num)
  have hL20 := logb20
  have hp20 : (742167/4194304) ≤ (((20:ℕ)):ℝ)^(-σ) ∧ (((20:ℕ)):ℝ)^(-σ) ≤ (93863/524288) := rpow_mid 20 (by norm_num) rp55 rp56 h1 h2
  have hx20r : (171706386723240109533/4096000000000000000) ≤ t * Real.log (((20:ℕ)):ℝ) ∧ t * Real.log (((20:ℕ)):ℝ) ≤ (343493658218076898307/8192000000000000000) := imul_nn (171706386723240109533/4096000000000000000) (343493658218076898307/8192000000000000000) hT hL20 (by norm_num)
  have hx20 := ared 6 (2213223/524288) (2218649/524288) hx20r (by norm_num)
  have hd20 := dtrig _ (541/128) (2713/524288) (by norm_num) hx20
  have hc20r : (-4715152429/10000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1155893097/2500000000) := cos_encl2 _ (541/128) (isub (-4715152429/10000000000) (-1155893097/2500000000) (imul_py (-4669393667/10000000000) (-93386623/200000000) pt54.1 hd20.1 (by norm_num)) (imul_nx (-22879381/5000000000) (22879381/5000000000) pt54.2 hd20.2 (by norm_num)) (by norm_num))
  have hs20r : (-8867055767/10000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8818612539/10000000000) := sin_encl2 _ (541/128) (iadd (-8867055767/10000000000) (-8818612539/10000000000) (imul_py (-176857867/200000000) (-2210693739/2500000000) pt54.2 hd20.1 (by norm_num)) (imul_nx (-24162417/10000000000) (24162417/10000000000) pt54.1 hd20.2 (by norm_num)) (by norm_num))
  have hc20 : (-4715152429/10000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ≤ (-1155893097/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc20r; exact hc20r
  have hs20 : (-8867055767/10000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ≤ (-8818612539/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs20r; exact hs20r
  have hr20 : (-52759451/625000000) ≤ rr 20 σ t ∧ rr 20 σ t ≤ (-51132781/625000000) := imul_px (-52759451/625000000) (-51132781/625000000) hp20 hc20 (by norm_num)
  have hi20 : (-198433031/1250000000) ≤ ii 20 σ t ∧ ii 20 σ t ≤ (-312084351/2000000000) := imul_px (-198433031/1250000000) (-312084351/2000000000) hp20 hs20 (by norm_num)
  have hS20 : (-1043786857/5000000000) ≤ SR 20 σ t ∧ SR 20 σ t ≤ (-387225263/2500000000) := SR_step 19 hS19 hr20 (by norm_num)
  have hI20 : (942917299/10000000000) ≤ SI 20 σ t ∧ SI 20 σ t ≤ (1473446959/10000000000) := SI_step 19 hI19 hi20 (by norm_num)
  have hL21 := logb21
  have hp21 : (2886101/16777216) ≤ (((21:ℕ)):ℝ)^(-σ) ∧ (((21:ℕ)):ℝ)^(-σ) ≤ (1460317/8388608) := rpow_mid 21 (by norm_num) rp58 rp59 h1 h2
  have hx21r : (174502892562939443477/4096000000000000000) ≤ t * Real.log (((21:ℕ)):ℝ) ∧ t * Real.log (((21:ℕ)):ℝ) ≤ (2181799920199426597/51200000000000000) := imul_nn (174502892562939443477/4096000000000000000) (2181799920199426597/51200000000000000) hT hL21 (by norm_num)
  have hx21 := ared 6 (321397/65536) (322059/65536) hx21r (by norm_num)
  have hd21 := dtrig _ (5027/1024) (331/65536) (by norm_num) hx21
  have hc21r : (1905673213/10000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (400952339/2000000000) := cos_encl2 _ (5027/1024) (isub (1905673213/10000000000) (400952339/2000000000) (imul_nn (244400623/1250000000) (488807481/2500000000) pt57.1 hd21.1 (by norm_num)) (imul_nx (-49531771/10000000000) (49531771/10000000000) pt57.2 hd21.2 (by norm_num)) (by norm_num))
  have hs21r : (-9816866377/10000000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9796990891/10000000000) := sin_encl2 _ (5027/1024) (iadd (-9816866377/10000000000) (-9796990891/10000000000) (imul_py (-9806991177/10000000000) (-9806866091/10000000000) pt57.2 hd21.1 (by norm_num)) (imul_px (-1543/1562500) (1543/1562500) pt57.1 hd21.2 (by norm_num)) (by norm_num))
  have hc21 : (1905673213/10000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ≤ (400952339/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc21r; exact hc21r
  have hs21 : (-9816866377/10000000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ≤ (-9796990891/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs21r; exact hs21r
  have hr21 : (327823481/10000000000) ≤ rr 21 σ t ∧ rr 21 σ t ≤ (348995637/10000000000) := imul_nn (327823481/10000000000) (348995637/10000000000) hp21 hc21 (by norm_num)
  have hi21 : (-854476503/5000000000) ≤ ii 21 σ t ∧ ii 21 σ t ≤ (-1685327601/10000000000) := imul_px (-854476503/5000000000) (-1685327601/10000000000) hp21 hs21 (by norm_num)
  have hS21 : (-1759750233/10000000000) ≤ SR 21 σ t ∧ SR 21 σ t ≤ (-239981083/2000000000) := SR_step 20 hS20 hr21 (by norm_num)
  have hI21 : (-766035707/10000000000) ≤ SI 21 σ t ∧ SI 21 σ t ≤ (-105940321/5000000000) := SI_step 20 hI20 hi21 (by norm_num)
  have hL22 := logb22
  have hp22 : (2809515/16777216) ≤ (((22:ℕ)):ℝ)^(-σ) ∧ (((22:ℕ)):ℝ)^(-σ) ≤ (2843649/16777216) := rpow_mid 22 (by norm_num) rp61 rp62 h1 h2
  have hx22r : (177169280299084548241/4096000000000000000) ≤ t * Real.log (((22:ℕ)):ℝ) ∧ t * Real.log (((22:ℕ)):ℝ) ≤ (354422018744620721793/8192000000000000000) := imul_nn (177169280299084548241/4096000000000000000) (354422018744620721793/8192000000000000000) hT hL22 (by norm_num)
  have hx22 := ared 6 (5824645/1048576) (5835643/1048576) hx22r (by norm_num)
  have hd22 := dtrig _ (11387/2048) (5499/1048576) (by norm_num) hx22
  have hc22r : (7462597487/10000000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1883026607/2500000000) := cos_encl2 _ (11387/2048) (isub (7462597487/10000000000) (1883026607/2500000000) (imul_nn (937162551/1250000000) (7497403507/10000000000) pt60.1 hd22.1 (by norm_num)) (imul_nx (-34702921/10000000000) (34702921/10000000000) pt60.2 hd22.2 (by norm_num)) (by norm_num))
  have hs22r : (-3328319779/5000000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6577911967/10000000000) := sin_encl2 _ (11387/2048) (iadd (-3328319779/5000000000) (-6577911967/10000000000) (imul_py (-6617321261/10000000000) (-827153783/1250000000) pt60.2 hd22.1 (by norm_num)) (imul_px (-39318297/10000000000) (39318297/10000000000) pt60.1 hd22.2 (by norm_num)) (by norm_num))
  have hc22 : (7462597487/10000000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ≤ (1883026607/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc22r; exact hc22r
  have hs22 : (-3328319779/5000000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ≤ (-6577911967/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs22r; exact hs22r
  have hr22 : (624843823/5000000000) ≤ rr 22 σ t ∧ rr 22 σ t ≤ (1276652033/10000000000) := imul_nn (624843823/5000000000) (1276652033/10000000000) hp22 hc22 (by norm_num)
  have hi22 : (-1128265049/10000000000) ≤ ii 22 σ t ∧ ii 22 σ t ≤ (-550769041/5000000000) := imul_px (-1128265049/10000000000) (-550769041/5000000000) hp22 hs22 (by norm_num)
  have hS22 : (-510062587/10000000000) ≤ SR 22 σ t ∧ SR 22 σ t ≤ (38373309/5000000000) := SR_step 21 hS21 hr22 (by norm_num)
  have hI22 : (-473575189/2500000000) ≤ SI 22 σ t ∧ SI 22 σ t ≤ (-328354681/2500000000) := SI_step 21 hI21 hi22 (by norm_num)
  have hL23 := logb23
  have hp23 : (1369117/8388608) ≤ (((23:ℕ)):ℝ)^(-σ) ∧ (((23:ℕ)):ℝ)^(-σ) ≤ (2771983/16777216) := rpow_mid 23 (by norm_num) rp64 rp65 h1 h2
  have hx23r : (89858560987178491651/2048000000000000000) ≤ t * Real.log (((23:ℕ)):ℝ) ∧ t * Real.log (((23:ℕ)):ℝ) ≤ (359518902292755119067/8192000000000000000) := imul_nn (89858560987178491651/2048000000000000000) (359518902292755119067/8192000000000000000) hT hL23 (by norm_num)
  have hx23 := ared 6 (1619205/262144) (1622011/262144) hx23r (by norm_num)
  have hd23 := dtrig _ (12661/2048) (1403/262144) (by norm_num) hx23
  have hc23r : (994343961/1000000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (9954380819/10000000000) := cos_encl2 _ (12661/2048) (isub (994343961/1000000000) (9954380819/10000000000) (imul_nn (9948838969/10000000000) (497449073/500000000) pt63.1 hd23.1 (by norm_num)) (imul_nx (-5399359/10000000000) (5399359/10000000000) pt63.2 hd23.2 (by norm_num)) (by norm_num))
  have hs23r : (-132761499/1250000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-23889581/250000000) := sin_encl2 _ (12661/2048) (iadd (-132761499/1250000000) (-23889581/250000000) (imul_py (-1008844841/10000000000) (-1008830391/10000000000) pt63.2 hd23.1 (by norm_num)) (imul_px (-53247151/10000000000) (53247151/10000000000) pt63.1 hd23.2 (by norm_num)) (by norm_num))
  have hc23 : (994343961/1000000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ≤ (9954380819/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc23r; exact hc23r
  have hs23 : (-132761499/1250000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ≤ (-23889581/250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs23r; exact hs23r
  have hr23 : (101430209/625000000) ≤ rr 23 σ t ∧ rr 23 σ t ≤ (10279333/62500000) := imul_nn (101430209/625000000) (10279333/62500000) hp23 hc23 (by norm_num)
  have hi23 : (-43870523/2500000000) ≤ ii 23 σ t ∧ ii 23 σ t ≤ (-7798107/500000000) := imul_px (-43870523/2500000000) (-7798107/500000000) hp23 hs23 (by norm_num)
  have hS23 : (1112820757/10000000000) ≤ SR 23 σ t ∧ SR 23 σ t ≤ (860719949/5000000000) := SR_step 22 hS22 hr23 (by norm_num)
  have hI23 : (-32340357/156250000) ≤ SI 23 σ t ∧ SI 23 σ t ≤ (-5739769/39062500) := SI_step 22 hI22 hi23 (by norm_num)
  have hL24 := logb24
  have hp24 : (2671683/16777216) ≤ (((24:ℕ)):ℝ)^(-σ) ∧ (((24:ℕ)):ℝ)^(-σ) ≤ (2705061/16777216) := rpow_mid 24 (by norm_num) rp67 rp68 h1 h2
  have hx24r : (182156511393999056317/4096000000000000000) ≤ t * Real.log (((24:ℕ)):ℝ) ∧ t * Real.log (((24:ℕ)):ℝ) ≤ (364398830241628687223/8192000000000000000) := imul_nn (182156511393999056317/4096000000000000000) (364398830241628687223/8192000000000000000) hT hL24 (by norm_num)
  have hx24 := ared 7 (513033/1048576) (524279/1048576) hx24r (by norm_num)
  have hd24 := dtrig _ (1013/2048) (5623/1048576) (by norm_num) hx24
  have hc24r : (1755173329/2000000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (1103363177/1250000000) := cos_encl2 _ (1013/2048) (isub (1755173329/2000000000) (1103363177/1250000000) (imul_nn (1760264551/2000000000) (4400724653/5000000000) pt66.1 hd24.1 (by norm_num)) (imul_px (-2545611/1000000000) (2545611/1000000000) pt66.2 hd24.2 (by norm_num)) (by norm_num))
  have hs24r : (939956911/2000000000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (4794248543/10000000000) := sin_encl2 _ (1013/2048) (iadd (939956911/2000000000) (4794248543/10000000000) (imul_nn (4746982421/10000000000) (4747050677/10000000000) pt66.2 hd24.1 (by norm_num)) (imul_px (-23598933/5000000000) (23598933/5000000000) pt66.1 hd24.2 (by norm_num)) (by norm_num))
  have hc24 : (1755173329/2000000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ≤ (1103363177/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc24r; exact hc24r
  have hs24 : (939956911/2000000000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ≤ (4794248543/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs24r; exact hs24r
  have hr24 : (1397510393/10000000000) ≤ rr 24 σ t ∧ rr 24 σ t ≤ (711599517/5000000000) := imul_nn (1397510393/10000000000) (711599517/5000000000) hp24 hc24 (by norm_num)
  have hi24 : (748415857/10000000000) ≤ ii 24 σ t ∧ ii 24 σ t ≤ (772996829/10000000000) := imul_nn (748415857/10000000000) (772996829/10000000000) hp24 hs24 (by norm_num)
  have hS24 : (50206623/200000000) ≤ SR 24 σ t ∧ SR 24 σ t ≤ (786159733/2500000000) := SR_step 23 hS23 hr24 (by norm_num)
  have hI24 : (-1321366991/10000000000) ≤ SI 24 σ t ∧ SI 24 σ t ≤ (-139276807/2000000000) := SI_step 23 hI23 hi24 (by norm_num)
  have e1 := imul_py (-167366037/1250000000) (-1059045953/10000000000) hM hS24 (by norm_num)
  have e2 := imul_px (-18494782783/10000000000) (-9744786067/10000000000) hT hI24 (by norm_num)
  have e3 := icmul (4192531179/1250000000) (2134798551/625000000) (((24:ℕ)):ℝ) (by positivity) hr24 (by norm_num)
  have hPR : (13706538353/10000000000) ≤ PRe 24 σ t ∧ PRe 24 σ t ≤ (5838236199/2500000000) := iadd (13706538353/10000000000) (5838236199/2500000000) (iadd (-19833711079/10000000000) (-540191601/500000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (17564044253/5000000000) (22007290319/5000000000) hT hS24 (by norm_num)
  have f2 := imul_nx (146893507/5000000000) (56261329/1000000000) hM hI24 (by norm_num)
  have f3 := icmul (2245247571/1250000000) (2318990487/1250000000) (((24:ℕ)):ℝ) (by positivity) hi24 (by norm_num)
  have hPI : (400338783/250000000) ≤ PIm 24 σ t ∧ PIm 24 σ t ≤ (201240727/78125000) := isub (400338783/250000000) (201240727/78125000) (isub (2160342201/625000000) (5465099203/1250000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (147/256) ≤ σ ∧ σ ≤ (37/64) := ⟨h1, h2⟩
  have h2s : (19/128) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (5/32) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-75746433/1250000000) (-589574697/10000000000) hM hr24 (by norm_num)
  have u2 := imul_nn (654555537/625000000) (10819407887/10000000000) hT hi24 (by norm_num)
  have hY := iadd (1233364641/1250000000) (1022983319/1000000000) u1 u2 (by norm_num)
  have v1 := imul_nn (19555933397/10000000000) (19920095757/10000000000) hT hr24 (by norm_num)
  have v2 := imul_py (-329127557/10000000000) (-315737939/10000000000) hM hi24 (by norm_num)
  have hYI := isub (2483958917/1250000000) (10124611657/5000000000) v1 v2 (by norm_num)
  have hm := imul_py (-615386963/2500000000) (-2422485351/10000000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-1961538804919/10000000000) (-1960577216743/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (20771465301/10000000000) (21869850159/10000000000) hT h2s (by norm_num)
  have g1 := imul_py (-17447875827/625000000) (-273992703667/10000000000) hw hr24 (by norm_num)
  have g2 := imul_nn (7772847/50000000) (1690532483/10000000000) hwi hi24 (by norm_num)
  have hZ := iadd (-34701430479/1250000000) (-17018885699/625000000) g1 g2 (by norm_num)
  have g3 := imul_nn (2902833863/10000000000) (3112514963/10000000000) hwi hr24 (by norm_num)
  have g4 := imul_py (-151626327617/10000000000) (-36683176947/2500000000) hw hi24 (by norm_num)
  have hZI := isub (149635541651/10000000000) (7736942129/500000000) g3 g4 (by norm_num)
  have hPR2 : (7627693133/10000000000) ≤ PRe2 24 σ t ∧ PRe2 24 σ t ≤ (17473992583/10000000000) := PRe2_encl 24 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (1281701503/2000000000) ≤ PIm2 24 σ t ∧ PIm2 24 σ t ≤ (4090066259/2500000000) := PIm2_encl 24 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (7627693133/10000000000)^2 ≤ PRe2 24 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (1281701503/2000000000)^2 ≤ PIm2 24 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 24 σ t (147/256) (37/64) (114661/8192) (2705061/16777216) (7627693133/10000000000) (1281701503/2000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp24.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile1 (σ t : ℝ) (h1 : (147/256) ≤ σ) (h2 : σ ≤ (37/64)) (h3 : (114661/8192) ≤ t) (h4 : t ≤ (14)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (114661/8192) ≤ t ∧ t ≤ (14) := ⟨h3, h4⟩
  have hM : (-109/256) ≤ σ - 1 ∧ σ - 1 ≤ (-27/64) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11237943/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11268417/16777216) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2r : (39738474435038552127/4096000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (2426015131962919/250000000000000) := imul_nn (39738474435038552127/4096000000000000000) (2426015131962919/250000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (3584651/1048576) (3587445/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (1751/512) (1397/1048576) (by norm_num) hx2
  have hc2r : (-9618818701/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4805744641/5000000000) := cos_encl2 _ (1751/512) (isub (-9618818701/10000000000) (-4805744641/5000000000) (imul_py (-9615158259/10000000000) (-2403787431/2500000000) pt69.1 hd2.1 (by norm_num)) (imul_nx (-1830221/5000000000) (1830221/5000000000) pt69.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-2760305641/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-109387319/400000000) := sin_encl2 _ (1751/512) (iadd (-2760305641/10000000000) (-109387319/400000000) (imul_py (-343436941/1250000000) (-85859159/312500000) pt69.2 hd2.1 (by norm_num)) (imul_nx (-12810113/10000000000) (12810113/10000000000) pt69.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-9618818701/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-4805744641/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-2760305641/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-109387319/400000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-6460479509/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-804762309/1250000000) := imul_px (-6460479509/10000000000) (-804762309/1250000000) hp2 hc2 (by norm_num)
  have hi2 : (-1853959263/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-1831782543/10000000000) := imul_px (-1853959263/10000000000) (-1831782543/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (3539520491/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (445237691/1250000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-1853959263/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-1831782543/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (8889637/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4463937/8388608) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3r : (62983991815433648329/4096000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (7690286020682993/500000000000000) := imul_nn (62983991815433648329/4096000000000000000) (7690286020682993/500000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (2947105/1048576) (2951135/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (45/16) (2015/1048576) (by norm_num) hx3
  have hc3r : (-4734785111/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2364282943/2500000000) := cos_encl2 _ (45/16) (isub (-4734785111/5000000000) (-2364282943/2500000000) (imul_py (-4731679867/5000000000) (-473167113/500000000) pt70.1 hd3.1 (by norm_num)) (imul_px (-776311/1250000000) (776311/1250000000) pt70.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (16068269/50000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (3250030371/10000000000) := sin_encl2 _ (45/16) (iadd (16068269/50000000) (3250030371/10000000000) (imul_nn (3231839101/10000000000) (323184507/1000000000) pt70.2 hd3.1 (by norm_num)) (imul_nx (-18185301/10000000000) (18185301/10000000000) pt70.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-4734785111/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-2364282943/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (16068269/50000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (3250030371/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-5039163219/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-5010990411/10000000000) := imul_px (-5039163219/10000000000) (-5010990411/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (34055967/200000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (1729480127/10000000000) := imul_nn (34055967/200000000) (1729480127/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (-187455341/1250000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-1449088883/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (-151160913/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (-6393901/625000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (7527553/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (473027/1048576) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4r : (79476948870130421619/4096000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (485203026392273/25000000000000) := imul_nn (79476948870130421619/4096000000000000000) (485203026392273/25000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (580633/1048576) (585703/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (1139/2048) (2535/1048576) (by norm_num) hx4
  have hc4r : (13250217/15625000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4252844713/5000000000) := cos_encl2 _ (1139/2048) (isub (13250217/15625000) (4252844713/5000000000) (imul_nn (8492901743/10000000000) (8492926563/10000000000) pt71.1 hd4.1 (by norm_num)) (imul_px (-12762863/10000000000) (12762863/10000000000) pt71.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (105173513/200000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (5299755473/10000000000) := sin_encl2 _ (1139/2048) (iadd (105173513/200000000) (5299755473/10000000000) (imul_nn (5279207847/10000000000) (1319805819/2500000000) pt71.2 hd4.1 (by norm_num)) (imul_px (-20532197/10000000000) (20532197/10000000000) pt71.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (13250217/15625000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (4252844713/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (105173513/200000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (5299755473/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (3804844311/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (959258259/2500000000) := imul_nn (3804844311/10000000000) (959258259/2500000000) hp4 hc4 (by norm_num)
  have hi4 : (2359447459/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (1195396153/5000000000) := imul_nn (2359447459/10000000000) (1195396153/5000000000) hp4 hs4 (by norm_num)
  have hS4 : (2305201583/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (2387944153/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (1104143273/5000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (228848989/1000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (6616491/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (416139/1048576) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5r : (184539760477499361387/8192000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1126606538704493/50000000000000) := imul_nn (184539760477499361387/8192000000000000000) (1126606538704493/50000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (481925/131072) (482683/131072) hx5r (by norm_num)
  have hd5 := dtrig _ (471/128) (379/131072) (by norm_num) hx5
  have hc5r : (-8601685497/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6857609/8000000) := cos_encl2 _ (471/128) (isub (-8601685497/10000000000) (-6857609/8000000) (imul_py (-8586866323/10000000000) (-1073353803/1250000000) pt72.1 hd5.1 (by norm_num)) (imul_nx (-7409587/5000000000) (7409587/5000000000) pt72.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-5149839201/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-510015923/1000000000) := sin_encl2 _ (471/128) (iadd (-5149839201/10000000000) (-510015923/1000000000) (imul_py (-5125009929/10000000000) (-2562494251/5000000000) pt72.2 hd5.1 (by norm_num)) (imul_nx (-3103659/1250000000) (3103659/1250000000) pt72.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-8601685497/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-6857609/8000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-5149839201/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-510015923/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-682734833/2000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-3380574899/10000000000) := imul_px (-682734833/2000000000) (-3380574899/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (-2043770729/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-1005684067/5000000000) := imul_px (-2043770729/10000000000) (-1005684067/5000000000) hp5 hs5 (by norm_num)
  have hS5 : (-554236291/5000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-496315373/5000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (164515817/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (69280439/2500000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (2977289/8388608) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (2998203/8388608) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6r : (205444932501050920981/8192000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (2508463256920523/100000000000000) := imul_nn (205444932501050920981/8192000000000000000) (2508463256920523/100000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (1632839/262144) (1634489/262144) hx6r (by norm_num)
  have hd6 := dtrig _ (12763/2048) (825/262144) (by norm_num) hx6
  have hc6r : (2496301869/2500000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4994240717/5000000000) := cos_encl2 _ (12763/2048) (isub (2496301869/2500000000) (4994240717/5000000000) (imul_nn (4993409863/5000000000) (156044831/156250000) pt73.1 hd6.1 (by norm_num)) (imul_nx (-6449/40000000) (6449/40000000) pt73.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-543722719/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-480860323/10000000000) := sin_encl2 _ (12763/2048) (iadd (-543722719/10000000000) (-480860323/10000000000) (imul_py (-51229279/1000000000) (-128072563/2500000000) pt73.2 hd6.1 (by norm_num)) (imul_px (-31429929/10000000000) (31429929/10000000000) pt73.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (2496301869/2500000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (4994240717/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-543722719/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-480860323/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (1771977447/5000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (3570019603/10000000000) := imul_nn (1771977447/5000000000) (3570019603/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (-97166961/5000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-170667189/10000000000) := imul_px (-97166961/5000000000) (-170667189/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (304435289/1250000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (2577388857/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (-5963621/2000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (106454567/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (5446875/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (686055/2097152) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7r : (223120003600724150519/8192000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (3405342760848357/125000000000000) := imul_nn (223120003600724150519/8192000000000000000) (3405342760848357/125000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (275721/131072) (276599/131072) hx7r (by norm_num)
  have hd7 := dtrig _ (4315/2048) (439/131072) (by norm_num) hx7
  have hc7r : (-5136984221/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2539684209/5000000000) := cos_encl2 _ (4315/2048) (isub (-5136984221/10000000000) (-2539684209/5000000000) (imul_py (-2554095323/5000000000) (-5108161993/10000000000) pt74.1 hd7.1 (by norm_num)) (imul_px (-1151743/400000000) (1151743/400000000) pt74.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (2144931343/2500000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (8613991363/10000000000) := sin_encl2 _ (4315/2048) (iadd (2144931343/2500000000) (8613991363/10000000000) (imul_nn (8596834257/10000000000) (4298441239/5000000000) pt74.2 hd7.1 (by norm_num)) (imul_nx (-3421777/2000000000) (3421777/2000000000) pt74.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-5136984221/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-2539684209/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (2144931343/2500000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (8613991363/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-420123781/2500000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-824531461/5000000000) := imul_px (-420123781/2500000000) (-824531461/5000000000) hp7 hc7 (by norm_num)
  have hi7 : (696371371/2500000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (2817951129/10000000000) := imul_nn (696371371/2500000000) (2817951129/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (188746797/2500000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (185665187/2000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (2755667379/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (45693839/156250000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (157569/524288) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (5083337/16777216) := rpow_mid 8 (by norm_num) rp19 rp20 h1 h2
  have hx8r : (238430846610444467561/8192000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (14556090791765089/500000000000000) := imul_nn (238430846610444467561/8192000000000000000) (14556090791765089/500000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (1041389/262144) (1043219/262144) hx8r (by norm_num)
  have hd8 := dtrig _ (8143/2048) (915/262144) (by norm_num) hx8
  have hc8r : (-1348296297/2000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6689715733/10000000000) := cos_encl2 _ (8143/2048) (isub (-1348296297/2000000000) (-6689715733/10000000000) (imul_py (-839452383/1250000000) (-3357789077/5000000000) pt75.1 hd8.1 (by norm_num)) (imul_nx (-25862421/10000000000) (25862421/10000000000) pt75.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-7432925023/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3692999423/5000000000) := sin_encl2 _ (8143/2048) (iadd (-7432925023/10000000000) (-3692999423/5000000000) (imul_py (-7409484503/10000000000) (-3704719683/5000000000) pt75.2 hd8.1 (by norm_num)) (imul_nx (-586013/250000000) (586013/250000000) pt75.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-1348296297/2000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-6689715733/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-7432925023/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-3692999423/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-102130241/500000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-502630147/2500000000) := imul_px (-102130241/500000000) (-502630147/2500000000) hp8 hc8 (by norm_num)
  have hi8 : (-2252105641/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-221978083/1000000000) := imul_px (-2252105641/10000000000) (-221978083/1000000000) hp8 hs8 (by norm_num)
  have hS8 : (-40238051/312500000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-1082194653/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (251780869/5000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (352312433/5000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (588787/2097152) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (4750903/16777216) := rpow_mid 9 (by norm_num) rp22 rp23 h1 h2
  have hx9r : (62983991815460249681/2048000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (15380572041359777/500000000000000) := imul_nn (62983991815460249681/2048000000000000000) (15380572041359777/500000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (5894211/1048576) (5902269/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (45/8) (4029/1048576) (by norm_num) hx9
  have hc9r : (1971868523/2500000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (3967269243/5000000000) := cos_encl2 _ (45/8) (isub (1971868523/2500000000) (3967269243/5000000000) (imul_nn (7910977089/10000000000) (7911035489/10000000000) pt76.1 hd9.1 (by norm_num)) (imul_nx (-23502997/10000000000) (23502997/10000000000) pt76.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-3073609749/5000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6086380347/10000000000) := sin_encl2 _ (45/8) (iadd (-3073609749/5000000000) (-6086380347/10000000000) (imul_py (-2446729/4000000) (-1223355469/2000000000) pt76.2 hd9.1 (by norm_num)) (imul_px (-15198499/5000000000) (15198499/5000000000) pt76.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (1971868523/2500000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (3967269243/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-3073609749/5000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-6086380347/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (2214451889/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (561717491/2500000000) := imul_nn (2214451889/10000000000) (561717491/2500000000) hp9 hc9 (by norm_num)
  have hi9 : (-870372163/5000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-854392439/5000000000) := imul_px (-870372163/5000000000) (-854392439/5000000000) hp9 hs9 (by norm_num)
  have hS9 : (926834257/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (1164675311/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-309295647/2500000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-251040003/2500000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (1107987/4194304) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (1117999/4194304) := rpow_mid 10 (by norm_num) rp25 rp26 h1 h2
  have hx10r : (26401670934768298571/819200000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (8059047825482283/250000000000000) := imul_nn (26401670934768298571/819200000000000000) (8059047825482283/250000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (852011/1048576) (860117/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (209/256) (4053/1048576) (by norm_num) hx10
  have hc10r : (6820226747/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (55012873/80000000) := cos_encl2 _ (209/256) (isub (6820226747/10000000000) (55012873/80000000) (imul_nn (1712098089/2500000000) (1712110879/2500000000) pt77.1 hd10.1 (by norm_num)) (imul_px (-28165609/10000000000) (28165609/10000000000) pt77.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (1452073697/2000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (228542647/312500000) := sin_encl2 _ (209/256) (iadd (1452073697/2000000000) (228542647/312500000) (imul_nn (7286839377/10000000000) (1821723453/2500000000) pt77.2 hd10.1 (by norm_num)) (imul_px (-6617723/2500000000) (6617723/2500000000) pt77.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (6820226747/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (55012873/80000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (1452073697/2000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (228542647/312500000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (900831529/5000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (22912151/125000000) := imul_nn (900831529/5000000000) (22912151/125000000) hp10 hc10 (by norm_num)
  have hi10 : (958966481/5000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (1949390037/10000000000) := imul_nn (958966481/5000000000) (1949390037/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (545699463/2000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (2997647391/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (340375187/5000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (37809201/400000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1048587/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4233825/16777216) := rpow_mid 11 (by norm_num) rp28 rp29 h1 h2
  have hx11r : (137472534937113289937/4096000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (16785266909594841/500000000000000) := imul_nn (137472534937113289937/4096000000000000000) (16785266909594841/500000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (1125489/524288) (1129871/524288) hx11r (by norm_num)
  have hd11 := dtrig _ (4405/2048) (2191/524288) (by norm_num) hx11
  have hc11r : (-2757941993/5000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1089185669/2000000000) := cos_encl2 _ (4405/2048) (isub (-2757941993/5000000000) (-1089185669/2000000000) (imul_py (-342558131/625000000) (-1096176447/2000000000) pt78.1 hd11.1 (by norm_num)) (imul_px (-3495389/1000000000) (3495389/1000000000) pt78.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (4170598033/5000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1048384841/1250000000) := sin_encl2 _ (4405/2048) (iadd (4170598033/5000000000) (1048384841/1250000000) (imul_nn (4182050439/5000000000) (2091043479/2500000000) pt78.2 hd11.1 (by norm_num)) (imul_nx (-5726203/2500000000) (5726203/2500000000) pt78.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-2757941993/5000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-1089185669/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (4170598033/5000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (1048384841/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-1391964407/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-85093523/625000000) := imul_px (-1391964407/10000000000) (-85093523/625000000) hp11 hc11 (by norm_num)
  have hi11 : (521330223/2500000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (105826329/500000000) := imul_nn (521330223/2500000000) (105826329/500000000) hp11 hs11 (by norm_num)
  have hS11 : (334133227/2500000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (1636151023/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (1383035633/5000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (612351321/2000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (3988577/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (2013743/8388608) := rpow_mid 12 (by norm_num) rp31 rp32 h1 h2
  have hx12r : (284921881371234430643/8192000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (17394346548522251/500000000000000) := imul_nn (284921881371234430643/8192000000000000000) (17394346548522251/500000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (3527967/1048576) (3536609/1048576) hx12r (by norm_num)
  have hd12 := dtrig _ (6899/2048) (4321/1048576) (by norm_num) hx12
  have hc12r : (-4876300821/5000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4866982913/5000000000) := cos_encl2 _ (6899/2048) (isub (-4876300821/5000000000) (-4866982913/5000000000) (imul_py (-4871662549/5000000000) (-974324237/1000000000) pt79.1 hd12.1 (by norm_num)) (imul_nx (-72473/78125000) (72473/78125000) pt79.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-17900681/78125000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2210966943/10000000000) := sin_encl2 _ (6899/2048) (iadd (-17900681/78125000) (-2210966943/10000000000) (imul_py (-2251136613/10000000000) (-1125558749/5000000000) pt79.2 hd12.1 (by norm_num)) (imul_nx (-8030111/2000000000) (8030111/2000000000) pt79.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-4876300821/5000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-4866982913/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-17900681/78125000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-2210966943/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-292647381/1250000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-462826159/2000000000) := imul_px (-292647381/1250000000) (-462826159/2000000000) hp12 hc12 (by norm_num)
  have hi12 : (-8594363/156250000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-525630229/10000000000) := imul_px (-8594363/156250000) (-525630229/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (-50232307/500000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-169494943/2500000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (1108016017/5000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (317015797/1250000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (952053/4194304) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (961641/4194304) := rpow_mid 13 (by norm_num) rp34 rp35 h1 h2
  have hx13r : (294099658275789741939/8192000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (1795464550223701/50000000000000) := imul_nn (294099658275789741939/8192000000000000000) (1795464550223701/50000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (2351383/524288) (2355945/524288) hx13r (by norm_num)
  have hd13 := dtrig _ (4597/1024) (2281/524288) (by norm_num) hx13
  have hc13r : (-281908817/1250000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1085196731/5000000000) := cos_encl2 _ (4597/1024) (isub (-281908817/1250000000) (-1085196731/5000000000) (imul_py (-2212842471/10000000000) (-2212821527/10000000000) pt80.1 hd13.1 (by norm_num)) (imul_nx (-8485613/2000000000) (8485613/2000000000) pt80.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-9761720861/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4871186951/5000000000) := sin_encl2 _ (4597/1024) (iadd (-9761720861/10000000000) (-4871186951/5000000000) (imul_py (-975209353/1000000000) (-9752001233/10000000000) pt80.2 hd13.1 (by norm_num)) (imul_nx (-9627331/10000000000) (9627331/10000000000) pt80.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-281908817/1250000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-1085196731/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-9761720861/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-4871186951/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-64634103/1250000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-61581421/1250000000) := imul_px (-64634103/1250000000) (-61581421/1250000000) hp13 hc13 (by norm_num)
  have hi13 : (-279762477/1250000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-2211393427/10000000000) := imul_px (-279762477/1250000000) (-2211393427/10000000000) hp13 hs13 (by norm_num)
  have hS13 : (-380429741/2500000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-58531557/500000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (-11033891/5000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (324732949/10000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (912125/4194304) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (3686311/16777216) := rpow_mid 14 (by norm_num) rp37 rp38 h1 h2
  have hx14r : (3782461905886344319/102400000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (2309175163414133/62500000000000) := imul_nn (3782461905886344319/102400000000000000) (2309175163414133/62500000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (5790081/1048576) (5799551/1048576) hx14r (by norm_num)
  have hd14 := dtrig _ (5659/1024) (4735/1048576) (by norm_num) hx14
  have hc14r : (452447809/625000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (3650624499/5000000000) := cos_encl2 _ (5659/1024) (isub (452447809/625000000) (3650624499/5000000000) (imul_nn (1817542477/2500000000) (3635122017/5000000000) pt81.1 hd14.1 (by norm_num)) (imul_nx (-7751241/2500000000) (7751241/2500000000) pt81.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-1379789213/2000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3416608167/5000000000) := sin_encl2 _ (5659/1024) (iadd (-1379789213/2000000000) (-3416608167/5000000000) (imul_py (-3433058101/5000000000) (-6866046197/10000000000) pt81.2 hd14.1 (by norm_num)) (imul_px (-32829863/10000000000) (32829863/10000000000) pt81.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (452447809/625000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (3650624499/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-1379789213/2000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-3416608167/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (787141719/5000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (1604239613/10000000000) := imul_nn (787141719/5000000000) (1604239613/10000000000) hp14 hc14 (by norm_num)
  have hi14 : (-1515845107/10000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-148600279/1000000000) := imul_px (-1515845107/10000000000) (-148600279/1000000000) hp14 hs14 (by norm_num)
  have hS14 : (26282237/5000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (433608473/10000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-1537912889/10000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (-1161269841/10000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (1752919/8388608) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (1771563/8388608) := rpow_mid 15 (by norm_num) rp40 rp41 h1 h2
  have hx15r : (310507744108472834131/8192000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (74048247686413/1953125000000) := imul_nn (310507744108472834131/8192000000000000000) (74048247686413/1953125000000) hT hL15 (by norm_num)
  have hx15 := ared 6 (214297/1048576) (223975/1048576) hx15r (by norm_num)
  have hd15 := dtrig _ (107/512) (4839/1048576) (by norm_num) hx15
  have hc15r : (61079643/62500000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (19583991/20000000) := cos_encl2 _ (107/512) (isub (61079643/62500000) (19583991/20000000) (imul_nn (4891158553/5000000000) (4891210637/5000000000) pt82.1 hd15.1 (by norm_num)) (imul_px (-4787113/5000000000) (4787113/5000000000) pt82.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (1014749247/5000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (2119809011/10000000000) := sin_encl2 _ (107/512) (iadd (1014749247/5000000000) (2119809011/10000000000) (imul_nn (1037321353/5000000000) (2074664799/10000000000) pt82.2 hd15.1 (by norm_num)) (imul_px (-11286053/2500000000) (11286053/2500000000) pt82.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (61079643/62500000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (19583991/20000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (1014749247/5000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (2119809011/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (2042153677/10000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (2067939869/10000000000) := imul_nn (2042153677/10000000000) (2067939869/10000000000) hp15 hc15 (by norm_num)
  have hi15 : (424092587/10000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (447675611/10000000000) := imul_nn (424092587/10000000000) (447675611/10000000000) hp15 hs15 (by norm_num)
  have hS15 : (2094718151/10000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (1250774171/5000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-556910151/5000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-71359423/1000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (3377441/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (3414223/16777216) := rpow_mid 16 (by norm_num) rp43 rp44 h1 h2
  have hx16r : (158953897740313931281/4096000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (4852030263921183/125000000000000) := imul_nn (158953897740313931281/4096000000000000000) (4852030263921183/125000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (1161809/1048576) (1171887/1048576) hx16r (by norm_num)
  have hd16 := dtrig _ (2279/2048) (5039/1048576) (by norm_num) hx16
  have hc16r : (4378427321/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (4464684169/10000000000) := cos_encl2 _ (2279/2048) (isub (4378427321/10000000000) (4464684169/10000000000) (imul_nn (4421530217/10000000000) (4421581273/10000000000) pt83.1 hd16.1 (by norm_num)) (imul_px (-2693931/625000000) (2693931/625000000) pt83.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (8948019399/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (8990619359/10000000000) := sin_encl2 _ (2279/2048) (iadd (8948019399/10000000000) (8990619359/10000000000) (imul_nn (1793853519/2000000000) (8969371163/10000000000) pt83.2 hd16.1 (by norm_num)) (imul_px (-5312049/2500000000) (5312049/2500000000) pt83.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (4378427321/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (4464684169/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (8948019399/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (8990619359/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (881426331/10000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (454289537/5000000000) := imul_nn (881426331/10000000000) (454289537/5000000000) hp16 hc16 (by norm_num)
  have hi16 : (1801336263/10000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (1829622949/10000000000) := imul_nn (1801336263/10000000000) (1829622949/10000000000) hp16 hs16 (by norm_num)
  have hS16 : (1488072241/5000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (426265927/1250000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (687515961/10000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (1116028719/10000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (815279/4194304) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (3297413/16777216) := rpow_mid 17 (by norm_num) rp46 rp47 h1 h2
  have hx17r : (81214768810680500359/2048000000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (19832493408399777/500000000000000) := imul_nn (81214768810680500359/2048000000000000000) (19832493408399777/500000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (2051573/1048576) (2061835/1048576) hx17r (by norm_num)
  have hd17 := dtrig _ (4017/2048) (5131/1048576) (by norm_num) hx17
  have hc17r : (-1926476081/5000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-470301601/1250000000) := cos_encl2 _ (4017/2048) (isub (-1926476081/5000000000) (-470301601/1250000000) (imul_py (-3807705279/10000000000) (-3807659691/10000000000) pt84.1 hd17.1 (by norm_num)) (imul_px (-45246883/10000000000) (45246883/10000000000) pt84.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (9227952693/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (926532791/1000000000) := sin_encl2 _ (4017/2048) (iadd (9227952693/10000000000) (926532791/1000000000) (imul_nn (9246584949/10000000000) (4623347827/5000000000) pt84.2 hd17.1 (by norm_num)) (imul_nx (-291129/156250000) (291129/156250000) pt84.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (-1926476081/5000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-470301601/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (9227952693/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (926532791/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (-378631787/5000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-731329/10000000) := imul_px (-378631787/5000000000) (-731329/10000000) hp17 hc17 (by norm_num)
  have hi17 : (1793707857/10000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (1821018023/10000000000) := imul_nn (1793707857/10000000000) (1821018023/10000000000) hp17 hs17 (by norm_num)
  have hS17 : (554720227/2500000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (167424901/625000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (1240611909/5000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (1468523371/5000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (3155115/16777216) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (99717/524288) := rpow_mid 18 (by norm_num) rp49 rp50 h1 h2
  have hx18r : (41426614516503034883/1024000000000000000) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (1011630115263971/25000000000000) := imul_nn (41426614516503034883/1024000000000000000) (1011630115263971/25000000000000) hT hL18 (by norm_num)
  have hx18 := ared 6 (2890253/1048576) (2900467/1048576) hx18r (by norm_num)
  have hd18 := dtrig _ (5655/2048) (5107/1048576) (by norm_num) hx18
  have hc18r : (-372135363/400000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9267110453/10000000000) := cos_encl2 _ (5655/2048) (isub (-372135363/400000000) (-9267110453/10000000000) (imul_py (-9285302329/10000000000) (-9285192199/10000000000) pt85.1 hd18.1 (by norm_num)) (imul_px (-9040873/5000000000) (9040873/5000000000) pt85.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18r : (1833650313/5000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (469723901/1250000000) := sin_encl2 _ (5655/2048) (iadd (1833650313/5000000000) (469723901/1250000000) (imul_nn (37125239/100000000) (1856283967/5000000000) pt85.2 hd18.1 (by norm_num)) (imul_nx (-22611637/5000000000) (22611637/5000000000) pt85.1 hd18.2 (by norm_num)) (by norm_num))
  have hc18 : (-372135363/400000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-9267110453/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc18r; exact hc18r
  have hs18 : (1833650313/5000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (469723901/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs18r; exact hs18r
  have hr18 : (-1769457913/10000000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-1742768239/10000000000) := imul_px (-1769457913/10000000000) (-1742768239/10000000000) hp18 hc18 (by norm_num)
  have hi18 : (344835377/5000000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (357356707/5000000000) := imul_nn (344835377/5000000000) (357356707/5000000000) hp18 hs18 (by norm_num)
  have hS18 : (89884599/2000000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (936030177/10000000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (792723643/2500000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (912940039/2500000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (3058019/16777216) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (3093399/16777216) := rpow_mid 19 (by norm_num) rp52 rp53 h1 h2
  have hx19r : (337612317790095280839/8192000000000000000) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (2576384106771419/62500000000000) := imul_nn (337612317790095280839/8192000000000000000) (2576384106771419/62500000000000) hT hL19 (by norm_num)
  have hx19 := ared 6 (3683743/1048576) (3694177/1048576) hx19r (by norm_num)
  have hd19 := dtrig _ (7205/2048) (5217/1048576) (by norm_num) hx19
  have hc19r : (-9317959601/10000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4640630813/5000000000) := cos_encl2 _ (7205/2048) (isub (-9317959601/10000000000) (-4640630813/5000000000) (imul_py (-1859933633/2000000000) (-4649776531/5000000000) pt86.1 hd19.1 (by norm_num)) (imul_nx (-4572859/2500000000) (4572859/2500000000) pt86.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19r : (-744540701/2000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3630120371/10000000000) := sin_encl2 _ (7205/2048) (iadd (-744540701/2000000000) (-3630120371/10000000000) (imul_py (-367643469/1000000000) (-1838194593/5000000000) pt86.2 hd19.1 (by norm_num)) (imul_nx (-9253763/2000000000) (9253763/2000000000) pt86.1 hd19.2 (by norm_num)) (by norm_num))
  have hc19 : (-9317959601/10000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-4640630813/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc19r; exact hc19r
  have hs19 : (-744540701/2000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-3630120371/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs19r; exact hs19r
  have hr19 : (-171805423/1000000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-1691715383/10000000000) := imul_px (-171805423/1000000000) (-1691715383/10000000000) hp19 hc19 (by norm_num)
  have hi19 : (-171598901/2500000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-330834897/5000000000) := imul_px (-171598901/2500000000) (-330834897/5000000000) hp19 hs19 (by norm_num)
  have hS19 : (-253726247/2000000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (-377842603/5000000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (310562371/1250000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (1495045181/5000000000) := SI_step 18 hI18 hi19 (by norm_num)
  have hL20 := logb20
  have hp20 : (742167/4194304) ≤ (((20:ℕ)):ℝ)^(-σ) ∧ (((20:ℕ)):ℝ)^(-σ) ≤ (93863/524288) := rpow_mid 20 (by norm_num) rp55 rp56 h1 h2
  have hx20r : (343493658217866151389/8192000000000000000) ≤ t * Real.log (((20:ℕ)):ℝ) ∧ t * Real.log (((20:ℕ)):ℝ) ≤ (20970125914884209/500000000000000) := imul_nn (343493658217866151389/8192000000000000000) (20970125914884209/500000000000000) hT hL20 (by norm_num)
  have hx20 := ared 6 (4436799/1048576) (4447425/1048576) hx20r (by norm_num)
  have hd20 := dtrig _ (2169/512) (5313/1048576) (by norm_num) hx20
  have hc20r : (-28924067/62500000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-907544493/2000000000) := cos_encl2 _ (2169/512) (isub (-28924067/62500000) (-907544493/2000000000) (imul_py (-4582816007/10000000000) (-2291378589/5000000000) pt87.1 hd20.1 (by norm_num)) (imul_nx (-45034713/10000000000) (45034713/10000000000) pt87.2 hd20.2 (by norm_num)) (by norm_num))
  have hs20r : (-1782258211/2000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8864735879/10000000000) := sin_encl2 _ (2169/512) (iadd (-1782258211/2000000000) (-8864735879/10000000000) (imul_py (-4444035257/5000000000) (-444397821/500000000) pt87.2 hd20.1 (by norm_num)) (imul_nx (-23220541/10000000000) (23220541/10000000000) pt87.1 hd20.2 (by norm_num)) (by norm_num))
  have hc20 : (-28924067/62500000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ≤ (-907544493/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc20r; exact hc20r
  have hs20 : (-1782258211/2000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ≤ (-8864735879/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs20r; exact hs20r
  have hr20 : (-414260819/5000000000) ≤ rr 20 σ t ∧ rr 20 σ t ≤ (-802933661/10000000000) := imul_px (-414260819/5000000000) (-802933661/10000000000) hp20 hc20 (by norm_num)
  have hi20 : (-398845917/2500000000) ≤ ii 20 σ t ∧ ii 20 σ t ≤ (-784291557/5000000000) := imul_px (-398845917/2500000000) (-784291557/5000000000) hp20 hs20 (by norm_num)
  have hS20 : (-2097152873/10000000000) ≤ SR 20 σ t ∧ SR 20 σ t ≤ (-1558618867/10000000000) := SR_step 19 hS19 hr20 (by norm_num)
  have hI20 : (8891153/100000000) ≤ SI 20 σ t ∧ SI 20 σ t ≤ (88844203/625000000) := SI_step 19 hI19 hi20 (by norm_num)
  have hL21 := logb21
  have hp21 : (2886101/16777216) ≤ (((21:ℕ)):ℝ)^(-σ) ∧ (((21:ℕ)):ℝ)^(-σ) ≤ (1460317/8388608) := rpow_mid 21 (by norm_num) rp58 rp59 h1 h2
  have hx21r : (349087987231697393941/8192000000000000000) ≤ t * Real.log (((21:ℕ)):ℝ) ∧ t * Real.log (((21:ℕ)):ℝ) ≤ (133197856650439/3125000000000) := imul_nn (349087987231697393941/8192000000000000000) (133197856650439/3125000000000) hT hL21 (by norm_num)
  have hx21 := ared 6 (5152367/1048576) (5163409/1048576) hx21r (by norm_num)
  have hd21 := dtrig _ (5037/1024) (5521/1048576) (by norm_num) hx21
  have hc21r : (499836253/2500000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (131402481/625000000) := cos_encl2 _ (5037/1024) (isub (499836253/2500000000) (131402481/625000000) (imul_nn (2050878139/10000000000) (2050906569/10000000000) pt88.1 hd21.1 (by norm_num)) (imul_nx (-51533127/10000000000) (51533127/10000000000) pt88.2 hd21.2 (by norm_num)) (by norm_num))
  have hs21r : (-2449557079/2500000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9776495633/10000000000) := sin_encl2 _ (5037/1024) (iadd (-2449557079/2500000000) (-9776495633/10000000000) (imul_py (-9787429809/10000000000) (-489364707/500000000) pt88.2 hd21.1 (by norm_num)) (imul_px (-10798507/10000000000) (10798507/10000000000) pt88.1 hd21.2 (by norm_num)) (by norm_num))
  have hc21 : (499836253/2500000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ≤ (131402481/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc21r; exact hc21r
  have hs21 : (-2449557079/2500000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ≤ (-9776495633/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs21r; exact hs21r
  have hr21 : (2751499/80000000) ≤ rr 21 σ t ∧ rr 21 σ t ≤ (1463999/40000000) := imul_nn (2751499/80000000) (1463999/40000000) hp21 hc21 (by norm_num)
  have hi21 : (-170570843/1000000000) ≤ ii 21 σ t ∧ ii 21 σ t ≤ (-105112619/625000000) := imul_px (-170570843/1000000000) (-105112619/625000000) hp21 hs21 (by norm_num)
  have hS21 : (-876607749/5000000000) ≤ SR 21 σ t ∧ SR 21 σ t ≤ (-1192619117/10000000000) := SR_step 20 hS20 hr21 (by norm_num)
  have hI21 : (-81659313/1000000000) ≤ SI 21 σ t ∧ SI 21 σ t ≤ (-254194/9765625) := SI_step 20 hI20 hi21 (by norm_num)
  have hL22 := logb22
  have hp22 : (2809515/16777216) ≤ (((22:ℕ)):ℝ)^(-σ) ∧ (((22:ℕ)):ℝ)^(-σ) ≤ (2843649/16777216) := rpow_mid 22 (by norm_num) rp61 rp62 h1 h2
  have hx22r : (354422018744409745553/8192000000000000000) ≤ t * Real.log (((22:ℕ)):ℝ) ∧ t * Real.log (((22:ℕ)):ℝ) ≤ (21637297173514491/500000000000000) := imul_nn (354422018744409745553/8192000000000000000) (21637297173514491/500000000000000) hT hL22 (by norm_num)
  have hx22 := ared 6 (2917733/524288) (2923163/524288) hx22r (by norm_num)
  have hd22 := dtrig _ (713/128) (2715/524288) (by norm_num) hx22
  have hc22r : (1882723139/2500000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (7598729141/10000000000) := cos_encl2 _ (713/128) (isub (1882723139/2500000000) (7598729141/10000000000) (imul_nn (1891190033/2500000000) (1512972313/2000000000) pt89.1 hd22.1 (by norm_num)) (imul_nx (-4233447/1250000000) (4233447/1250000000) pt89.2 hd22.2 (by norm_num)) (by norm_num))
  have hs22r : (-6579271327/10000000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1300167019/2000000000) := sin_encl2 _ (713/128) (iadd (-6579271327/10000000000) (-1300167019/2000000000) (imul_py (-6540097057/10000000000) (-1308001873/2000000000) pt89.2 hd22.1 (by norm_num)) (imul_px (-3917427/1000000000) (3917427/1000000000) pt89.1 hd22.2 (by norm_num)) (by norm_num))
  have hc22 : (1882723139/2500000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ≤ (7598729141/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc22r; exact hc22r
  have hs22 : (-6579271327/10000000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ≤ (-1300167019/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs22r; exact hs22r
  have hr22 : (315281087/2500000000) ≤ rr 22 σ t ∧ rr 22 σ t ≤ (1287944229/10000000000) := imul_nn (315281087/2500000000) (1287944229/10000000000) hp22 hc22 (by norm_num)
  have hi22 : (-223030309/2000000000) ≤ ii 22 σ t ∧ ii 22 σ t ≤ (-544315389/5000000000) := imul_px (-223030309/2000000000) (-544315389/5000000000) hp22 hs22 (by norm_num)
  have hS22 : (-9841823/200000000) ≤ SR 22 σ t ∧ SR 22 σ t ≤ (11915639/1250000000) := SR_step 21 hS21 hr22 (by norm_num)
  have hI22 : (-77269787/400000000) ≤ SI 22 σ t ∧ SI 22 σ t ≤ (-674462717/5000000000) := SI_step 21 hI21 hi22 (by norm_num)
  have hL23 := logb23
  have hp23 : (1369117/8388608) ≤ (((23:ℕ)):ℝ)^(-σ) ∧ (((23:ℕ)):ℝ)^(-σ) ≤ (2771983/16777216) := rpow_mid 23 (by norm_num) rp64 rp65 h1 h2
  have hx23r : (179759451146272014083/4096000000000000000) ≤ t * Real.log (((23:ℕ)):ℝ) ∧ t * Real.log (((23:ℕ)):ℝ) ≤ (21948459511510329/500000000000000) := imul_nn (179759451146272014083/4096000000000000000) (21948459511510329/500000000000000) hT hL23 (by norm_num)
  have hx23 := ared 6 (6488031/1048576) (6499361/1048576) hx23r (by norm_num)
  have hd23 := dtrig _ (12683/2048) (5665/1048576) (by norm_num) hx23
  have hc23r : (995422643/1000000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (9964117083/10000000000) := cos_encl2 _ (12683/2048) (isub (995422643/1000000000) (9964117083/10000000000) (imul_nn (2489774771/2500000000) (9959244429/10000000000) pt90.1 hd23.1 (by norm_num)) (imul_nx (-2436327/5000000000) (2436327/5000000000) pt90.2 hd23.2 (by norm_num)) (by norm_num))
  have hs23r : (-955720331/10000000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-169619247/2000000000) := sin_encl2 _ (12683/2048) (iadd (-955720331/10000000000) (-169619247/2000000000) (imul_py (-180382973/2000000000) (-901901701/10000000000) pt90.2 hd23.1 (by norm_num)) (imul_px (-26902733/5000000000) (26902733/5000000000) pt90.1 hd23.2 (by norm_num)) (by norm_num))
  have hc23 : (995422643/1000000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ≤ (9964117083/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc23r; exact hc23r
  have hs23 : (-955720331/10000000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ≤ (-169619247/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs23r; exact hs23r
  have hr23 : (1624643877/10000000000) ≤ rr 23 σ t ∧ rr 23 σ t ≤ (329260387/2000000000) := imul_nn (1624643877/10000000000) (329260387/2000000000) hp23 hc23 (by norm_num)
  have hi23 : (-986919/62500000) ≤ ii 23 σ t ∧ ii 23 σ t ≤ (-34604757/2500000000) := imul_px (-986919/62500000) (-34604757/2500000000) hp23 hs23 (by norm_num)
  have hS23 : (1132552727/10000000000) ≤ SR 23 σ t ∧ SR 23 σ t ≤ (1741627047/10000000000) := SR_step 22 hS22 hr23 (by norm_num)
  have hI23 : (-417930343/2000000000) ≤ SI 23 σ t ∧ SI 23 σ t ≤ (-743672231/5000000000) := SI_step 22 hI22 hi23 (by norm_num)
  have hL24 := logb24
  have hp24 : (2671683/16777216) ≤ (((24:ℕ)):ℝ)^(-σ) ∧ (((24:ℕ)):ℝ)^(-σ) ≤ (2705061/16777216) := rpow_mid 24 (by norm_num) rp67 rp68 h1 h2
  have hx24r : (364398830241417481661/8192000000000000000) ≤ t * Real.log (((24:ℕ)):ℝ) ∧ t * Real.log (((24:ℕ)):ℝ) ≤ (22246376812441901/500000000000000) := imul_nn (364398830241417481661/8192000000000000000) (22246376812441901/500000000000000) hT hL24 (by norm_num)
  have hx24 := ared 7 (524263/1048576) (535577/1048576) hx24r (by norm_num)
  have hd24 := dtrig _ (1035/2048) (5657/1048576) (by norm_num) hx24
  have hc24r : (4361851403/5000000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (8776067383/10000000000) := cos_encl2 _ (1035/2048) (isub (4361851403/5000000000) (8776067383/10000000000) (imul_nn (4374910713/5000000000) (8749948763/10000000000) pt91.1 hd24.1 (by norm_num)) (imul_px (-1305931/500000000) (1305931/500000000) pt91.2 hd24.2 (by norm_num)) (by norm_num))
  have hs24r : (4794045921/10000000000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (4888527199/10000000000) := sin_encl2 _ (1035/2048) (iadd (4794045921/10000000000) (4888527199/10000000000) (imul_nn (1210312833/2500000000) (1210330447/2500000000) pt91.2 hd24.1 (by norm_num)) (imul_px (-47205411/10000000000) (47205411/10000000000) pt91.1 hd24.2 (by norm_num)) (by norm_num))
  have hc24 : (4361851403/5000000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ≤ (8776067383/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc24r; exact hc24r
  have hs24 : (4794045921/10000000000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ≤ (4888527199/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs24r; exact hs24r
  have hr24 : (1389203577/10000000000) ≤ rr 24 σ t ∧ rr 24 σ t ≤ (353750551/2500000000) := imul_nn (1389203577/10000000000) (353750551/2500000000) hp24 hc24 (by norm_num)
  have hi24 : (763426481/10000000000) ≤ ii 24 σ t ∧ ii 24 σ t ≤ (788197773/10000000000) := imul_nn (763426481/10000000000) (788197773/10000000000) hp24 hs24 (by norm_num)
  have hS24 : (157609769/625000000) ≤ SR 24 σ t ∧ SR 24 σ t ≤ (3156629251/10000000000) := SR_step 23 hS23 hr24 (by norm_num)
  have hI24 : (-663112617/5000000000) ≤ SI 24 σ t ∧ SI 24 σ t ≤ (-699146689/10000000000) := SI_step 23 hI23 hi24 (by norm_num)
  have hL25 := logb25
  have hp25 : (326171/2097152) ≤ (((25:ℕ)):ℝ)^(-σ) ∧ (((25:ℕ)):ℝ)^(-σ) ≤ (1321195/8388608) := rpow_mid 25 (by norm_num) rp93 rp94 h1 h2
  have hx25r : (46134940119388055027/1024000000000000000) ≤ t * Real.log (((25:ℕ)):ℝ) ∧ t * Real.log (((25:ℕ)):ℝ) ≤ (22532130774083693/500000000000000) := imul_nn (46134940119388055027/1024000000000000000) (22532130774083693/500000000000000) hT hL25 (by norm_num)
  have hx25 := ared 7 (280847/262144) (283633/262144) hx25r (by norm_num)
  have hd25 := dtrig _ (2205/2048) (1393/262144) (by norm_num) hx25
  have hc25r : (234793207/500000000) ≤ Real.cos (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (1197373881/2500000000) := cos_encl2 _ (2205/2048) (isub (234793207/500000000) (1197373881/2500000000) (imul_nn (4742646351/10000000000) (4742713313/10000000000) pt92.1 hd25.1 (by norm_num)) (imul_px (-46782211/10000000000) (46782211/10000000000) pt92.2 hd25.2 (by norm_num)) (by norm_num))
  have hs25r : (4389230401/5000000000) ≤ Real.sin (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (8828989457/10000000000) := sin_encl2 _ (2205/2048) (iadd (4389230401/5000000000) (8828989457/10000000000) (imul_nn (440183149/500000000) (8803787279/10000000000) pt92.2 hd25.1 (by norm_num)) (imul_px (-12601089/5000000000) (12601089/5000000000) pt92.1 hd25.2 (by norm_num)) (by norm_num))
  have hc25 : (234793207/500000000) ≤ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ≤ (1197373881/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc25r; exact hc25r
  have hs25 : (4389230401/5000000000) ≤ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ≤ (8828989457/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs25r; exact hs25r
  have hr25 : (5842799/80000000) ≤ rr 25 σ t ∧ rr 25 σ t ≤ (377169701/5000000000) := imul_nn (5842799/80000000) (377169701/5000000000) hp25 hc25 (by norm_num)
  have hi25 : (682658991/5000000000) ≤ ii 25 σ t ∧ ii 25 σ t ≤ (278110903/2000000000) := imul_nn (682658991/5000000000) (278110903/2000000000) hp25 hs25 (by norm_num)
  have hS25 : (3252106179/10000000000) ≤ SR 25 σ t ∧ SR 25 σ t ≤ (3910968653/10000000000) := SR_step 24 hS24 hr25 (by norm_num)
  have hI25 : (9773187/2500000000) ≤ SI 25 σ t ∧ SI 25 σ t ≤ (345703913/5000000000) := SI_step 24 hI24 hi25 (by norm_num)
  have e1 := imul_py (-832608561/5000000000) (-685991147/5000000000) hM hS25 (by norm_num)
  have e2 := imul_nn (273584813/5000000000) (2419927391/2500000000) hT hI25 (by norm_num)
  have e3 := icmul (5842799/3200000) (377169701/200000000) (((25:ℕ)):ℝ) (by positivity) hr25 (by norm_num)
  have hPR : (17140699379/10000000000) ≤ PRe 25 σ t ∧ PRe 25 σ t ≤ (169788827/62500000) := iadd (17140699379/10000000000) (169788827/62500000) (iadd (-139755937/1250000000) (830772727/1000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (22759383947/5000000000) (27376780571/5000000000) hT hS25 (by norm_num)
  have f2 := imul_py (-294388489/10000000000) (-16492253/10000000000) hM hI25 (by norm_num)
  have f3 := icmul (682658991/200000000) (278110903/80000000) (((25:ℕ)):ℝ) (by positivity) hi25 (by norm_num)
  have hPI : (1346424659/1250000000) ≤ PIm 25 σ t ∧ PIm 25 σ t ≤ (20915000081/10000000000) := isub (1346424659/1250000000) (20915000081/10000000000) (isub (45535260147/10000000000) (55047949631/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (147/256) ≤ σ ∧ σ ≤ (37/64) := ⟨h1, h2⟩
  have h2s : (19/128) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (5/32) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-160591787/5000000000) (-308116353/10000000000) hM hr25 (by norm_num)
  have u2 := imul_nn (9554975899/5000000000) (1946776321/1000000000) hT hi25 (by norm_num)
  have hY := iadd (587149007/312500000) (19159646857/10000000000) u1 u2 (by norm_num)
  have v1 := imul_nn (1022249109/1000000000) (2640187907/2500000000) hT hr25 (by norm_num)
  have v2 := imul_py (-14801801/250000000) (-575993523/10000000000) hM hi25 (by norm_num)
  have hYI := isub (10798484613/10000000000) (2788205917/2500000000) v1 v2 (by norm_num)
  have hm := imul_py (-615386963/2500000000) (-2422485351/10000000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-490615386963/2500000000) (-1961499742417/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (415527153/200000000) (35/16) hT h2s (by norm_num)
  have g1 := imul_py (-74018103523/5000000000) (-8953631823/625000000) hw hr25 (by norm_num)
  have g2 := imul_nn (283663347/1000000000) (1520919001/5000000000) hwi hi25 (by norm_num)
  have hZ := iadd (-18149946697/1250000000) (-70108135583/5000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (1517401021/10000000000) (825058721/5000000000) hwi hr25 (by norm_num)
  have g4 := imul_py (-68222744147/2500000000) (-267807087001/10000000000) hw hi25 (by norm_num)
  have hZI := isub (134662244011/5000000000) (27454109403/1000000000) g3 g4 (by norm_num)
  have hPR2 : (7076877371/10000000000) ≤ PRe2 25 σ t ∧ PRe2 25 σ t ≤ (8652220319/5000000000) := PRe2_encl 25 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (6092733731/10000000000) ≤ PIm2 25 σ t ∧ PIm2 25 σ t ≤ (4107723689/2500000000) := PIm2_encl 25 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (7076877371/10000000000)^2 ≤ PRe2 25 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (6092733731/10000000000)^2 ≤ PIm2 25 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 25 σ t (147/256) (37/64) (14) (1321195/8388608) (7076877371/10000000000) (6092733731/10000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp25.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile2 (σ t : ℝ) (h1 : (37/64) ≤ σ) (h2 : σ ≤ (149/256)) (h3 : (14309/1024) ≤ t) (h4 : t ≤ (57263/4096)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (14309/1024) ≤ t ∧ t ≤ (57263/4096) := ⟨h3, h4⟩
  have hM : (-27/64) ≤ σ - 1 ∧ σ - 1 ≤ (-107/256) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2801889/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (2809487/4194304) := rpow_mid 2 (by norm_num) rp96 rp97 h1 h2
  have hx2r : (4959121503309465663/512000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (19845843500227518671/2048000000000000000) := imul_nn (4959121503309465663/512000000000000000) (19845843500227518671/2048000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (891919/262144) (893169/262144) hx2r (by norm_num)
  have hd2 := dtrig _ (6973/2048) (625/262144) (by norm_num) hx2
  have hc2r : (-9661846049/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9649412997/10000000000) := cos_encl2 _ (6973/2048) (isub (-9661846049/10000000000) (-9649412997/10000000000) (imul_py (-1931128649/2000000000) (-9655615801/10000000000) pt95.1 hd2.1 (by norm_num)) (imul_nx (-1550701/2500000000) (1550701/2500000000) pt95.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-65616631/250000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-644654037/2500000000) := sin_encl2 _ (6973/2048) (iadd (-65616631/250000000) (-644654037/2500000000) (imul_py (-325205549/1250000000) (-650409249/2500000000) pt95.2 hd2.1 (by norm_num)) (imul_nx (-1438803/625000000) (1438803/625000000) pt95.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-9661846049/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-9649412997/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-65616631/250000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-644654037/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-6471832007/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-1611505993/2500000000) := imul_px (-6471832007/10000000000) (-1611505993/2500000000) hp2 hc2 (by norm_num)
  have hi2 : (-1758089751/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-430643333/2500000000) := imul_px (-1758089751/10000000000) (-430643333/2500000000) hp2 hs2 (by norm_num)
  have hS2 : (3528167993/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (888494007/2500000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-1758089751/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-430643333/2500000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (4425785/8388608) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4444821/8388608) := rpow_mid 3 (by norm_num) rp99 rp100 h1 h2
  have hx3r : (7860021619269325001/512000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (62909835486052889737/4096000000000000000) := imul_nn (7860021619269325001/512000000000000000) (62909835486052889737/4096000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (182533/65536) (183035/65536) hx3r (by norm_num)
  have hd3 := dtrig _ (357/128) (251/65536) (by norm_num) hx3
  have hc3r : (-9398245051/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9371728573/10000000000) := cos_encl2 _ (357/128) (isub (-9398245051/10000000000) (-9371728573/10000000000) (imul_py (-9385021229/10000000000) (-1876990479/2000000000) pt98.1 hd3.1 (by norm_num)) (imul_px (-6611911/5000000000) (6611911/5000000000) pt98.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (3416765103/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (1744339433/5000000000) := sin_encl2 _ (357/128) (iadd (3416765103/10000000000) (1744339433/5000000000) (imul_nn (1726354661/5000000000) (3452734647/10000000000) pt98.2 hd3.1 (by norm_num)) (imul_nx (-35944219/10000000000) (35944219/10000000000) pt98.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-9398245051/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-9371728573/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (3416765103/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (1744339433/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-62247391/125000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-4944474189/10000000000) := imul_px (-62247391/125000000) (-4944474189/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (180266711/1000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (1848525177/10000000000) := imul_nn (180266711/1000000000) (1848525177/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (-1451623287/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-1390498161/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (44577359/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (25190369/2000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (1871725/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (3763779/8388608) := rpow_mid 4 (by norm_num) rp102 rp103 h1 h2
  have hx4r : (9918243006625585011/512000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (3969168700042961257/204800000000000000) := imul_nn (9918243006625585011/512000000000000000) (3969168700042961257/204800000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (136729/262144) (139239/262144) hx4r (by norm_num)
  have hd4 := dtrig _ (539/1024) (1255/262144) (by norm_num) hx4
  have hc4r : (8622227809/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (2167607681/2500000000) := cos_encl2 _ (539/1024) (isub (8622227809/10000000000) (2167607681/2500000000) (imul_nn (8646279723/10000000000) (864637881/1000000000) pt101.1 hd4.1 (by norm_num)) (imul_px (-12025957/5000000000) (12025957/5000000000) pt101.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (4982504321/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (633168753/1250000000) := sin_encl2 _ (539/1024) (iadd (4982504321/10000000000) (633168753/1250000000) (imul_nn (1004779677/2000000000) (125598899/250000000) pt101.2 hd4.1 (by norm_num)) (imul_px (-2587129/625000000) (2587129/625000000) pt101.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (8622227809/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (2167607681/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (4982504321/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (633168753/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (3847703777/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (3890226493/10000000000) := imul_nn (3847703777/10000000000) (3890226493/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (2223462557/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (284088523/1250000000) := imul_nn (2223462557/10000000000) (284088523/1250000000) hp4 hs4 (by norm_num)
  have hS4 : (239608049/1000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (624932083/2500000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (567009979/2500000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (2398660029/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (410939/1048576) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (413531/1048576) := rpow_mid 5 (by norm_num) rp105 rp106 h1 h2
  have hx5r : (23029447089006186603/1024000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (9216124317976483237/409600000000000000) := imul_nn (23029447089006186603/1024000000000000000) (9216124317976483237/409600000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3816959/1048576) (3828225/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (3733/1024) (5633/1048576) (by norm_num) hx5
  have hc5r : (-8782927483/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8730922429/10000000000) := cos_encl2 _ (3733/1024) (isub (-8782927483/10000000000) (-8730922429/10000000000) (imul_py (-1094623517/1250000000) (-547303861/625000000) pt104.1 hd5.1 (by norm_num)) (imul_nx (-25939347/10000000000) (25939347/10000000000) pt104.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-2437810131/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-191258587/400000000) := sin_encl2 _ (3733/1024) (iadd (-2437810131/5000000000) (-191258587/400000000) (imul_py (-2414288653/5000000000) (-4828507631/10000000000) pt104.2 hd5.1 (by norm_num)) (imul_nx (-11760739/2500000000) (11760739/2500000000) pt104.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-8782927483/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-8730922429/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-2437810131/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-191258587/400000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-346375731/1000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-3421665699/10000000000) := imul_px (-346375731/1000000000) (-3421665699/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (-480704337/2500000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-74954617/400000000) := imul_px (-480704337/2500000000) (-74954617/400000000) hp5 hs5 (by norm_num)
  have hS5 : (-53383841/500000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-921937367/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (43152821/1250000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (131198651/2500000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (5913047/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (5954583/16777216) := rpow_mid 6 (by norm_num) rp108 rp109 h1 h2
  have hx6r : (25638286245170874389/1024000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (20520304497291415507/819200000000000000) := imul_nn (25638286245170874389/1024000000000000000) (20520304497291415507/819200000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (3244205/524288) (3250515/524288) hx6r (by norm_num)
  have hd6 := dtrig _ (12685/2048) (3155/524288) (by norm_num) hx6
  have hc6r : (2488642801/2500000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4982744683/5000000000) := cos_encl2 _ (12685/2048) (isub (2488642801/2500000000) (4982744683/5000000000) (imul_nn (4979970057/5000000000) (1245015057/1250000000) pt107.1 hd6.1 (by norm_num)) (imul_nx (-536891/1000000000) (536891/1000000000) pt107.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-952125479/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-832235589/10000000000) := sin_encl2 _ (12685/2048) (iadd (-952125479/10000000000) (-832235589/10000000000) (imul_py (-223047153/2500000000) (-111521557/1250000000) pt107.2 hd6.1 (by norm_num)) (imul_px (-59936867/10000000000) (59936867/10000000000) pt107.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (2488642801/2500000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (4982744683/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-952125479/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-832235589/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (219277469/625000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (221059969/625000000) := imul_nn (219277469/625000000) (221059969/625000000) hp6 hc6 (by norm_num)
  have hi6 : (-337929141/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-293317327/10000000000) := imul_px (-337929141/10000000000) (-293317327/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (610190671/2500000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (2615022137/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (7293427/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (231477277/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (5405629/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (170215/524288) := rpow_mid 7 (by norm_num) rp111 rp112 h1 h2
  have hx7r : (27844028322819109111/1024000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (27857163216351352413/1024000000000000000) := imul_nn (27844028322819109111/1024000000000000000) (27857163216351352413/1024000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (269793/131072) (271519/131072) hx7r (by norm_num)
  have hd7 := dtrig _ (4229/2048) (863/131072) (by norm_num) hx7
  have hc7r : (-4800757077/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-585590451/1250000000) := cos_encl2 _ (4229/2048) (isub (-4800757077/10000000000) (-585590451/1250000000) (imul_py (-948558349/2000000000) (-237134447/500000000) pt110.1 hd7.1 (by norm_num)) (imul_px (-14491333/2500000000) (14491333/2500000000) pt110.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (4386163431/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (4417486181/5000000000) := sin_encl2 _ (4229/2048) (iadd (4386163431/5000000000) (4417486181/5000000000) (imul_nn (4401777099/5000000000) (4401872513/5000000000) pt110.2 hd7.1 (by norm_num)) (imul_nx (-3903417/1250000000) (3903417/1250000000) pt110.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-4800757077/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-585590451/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (4386163431/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (4417486181/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-1558610661/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-75471037/500000000) := imul_px (-1558610661/10000000000) (-75471037/500000000) hp7 hc7 (by norm_num)
  have hi7 : (1413224473/5000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (2868356363/10000000000) := imul_nn (1413224473/5000000000) (2868356363/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (882152023/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (1105601397/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (2833742373/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (77495841/250000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5001417/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (5042213/16777216) := rpow_mid 8 (by norm_num) rp114 rp115 h1 h2
  have hx8r : (29754729019883394409/1024000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (119075061001263470201/4096000000000000000) := imul_nn (29754729019883394409/1024000000000000000) (119075061001263470201/4096000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (2057625/524288) (2064999/524288) hx8r (by norm_num)
  have hd8 := dtrig _ (2013/512) (3687/524288) (by norm_num) hx8
  have hc8r : (-7088069601/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-873497641/1250000000) := cos_encl2 _ (2013/512) (isub (-7088069601/10000000000) (-873497641/1250000000) (imul_py (-3519056191/5000000000) (-7037938347/10000000000) pt113.1 hd8.1 (by norm_num)) (imul_nx (-49957219/10000000000) (49957219/10000000000) pt113.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-894170643/1250000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7054199917/10000000000) := sin_encl2 _ (2013/512) (iadd (-894170643/1250000000) (-7054199917/10000000000) (imul_py (-7103870361/10000000000) (-71036947/100000000) pt113.2 hd8.1 (by norm_num)) (imul_nx (-49494783/10000000000) (49494783/10000000000) pt113.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-7088069601/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-873497641/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-894170643/1250000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-7054199917/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-2130243581/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-2083170867/10000000000) := imul_px (-2130243581/10000000000) (-2083170867/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (-2149867459/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-2102911197/10000000000) := imul_px (-2149867459/10000000000) (-2102911197/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (-624045779/5000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-97756947/1000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (341937457/5000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (996922443/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (4670041/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (4710301/16777216) := rpow_mid 9 (by norm_num) rp117 rp118 h1 h2
  have hx9r : (7860021619272644689/256000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (125819670972054987193/4096000000000000000) := imul_nn (7860021619272644689/256000000000000000) (125819670972054987193/4096000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (1460225/262144) (1464063/262144) hx9r (by norm_num)
  have hd9 := dtrig _ (11423/2048) (1919/262144) (by norm_num) hx9
  have hc9r : (3782443043/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (119687947/156250000) := cos_encl2 _ (11423/2048) (isub (3782443043/5000000000) (119687947/156250000) (imul_nn (47577221/62500000) (3806279667/5000000000) pt116.1 hd9.1 (by norm_num)) (imul_nx (-23734637/5000000000) (23734637/5000000000) pt116.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-1635060611/2500000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6428614673/10000000000) := sin_encl2 _ (11423/2048) (iadd (-1635060611/2500000000) (-6428614673/10000000000) (imul_py (-6484515433/10000000000) (-1621085421/2500000000) pt116.2 hd9.1 (by norm_num)) (imul_px (-55727011/10000000000) (55727011/10000000000) pt116.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (3782443043/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (119687947/156250000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-1635060611/2500000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-6428614673/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (2105732451/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (2150597597/10000000000) := imul_nn (2105732451/10000000000) (2150597597/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (-1836211117/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-1789444333/10000000000) := imul_px (-1836211117/10000000000) (-1789444333/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (857640893/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (1173028127/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-1152336203/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-79252189/1000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (549033/2097152) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (4431953/16777216) := rpow_mid 10 (by norm_num) rp120 rp121 h1 h2
  have hx10r : (3294769009563841099/102400000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (65926465090084567347/2048000000000000000) := imul_nn (3294769009563841099/102400000000000000) (65926465090084567347/2048000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (796333/1048576) (812371/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (1571/2048) (8019/1048576) (by norm_num) hx10
  have hc10r : (3573023661/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (3626205967/5000000000) := cos_encl2 _ (1571/2048) (isub (3573023661/5000000000) (3626205967/5000000000) (imul_nn (1439824873/2000000000) (7199334891/10000000000) pt119.1 hd10.1 (by norm_num)) (imul_px (-53077043/10000000000) (53077043/10000000000) pt119.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (1721292661/2500000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (6995487633/10000000000) := sin_encl2 _ (1571/2048) (iadd (1721292661/2500000000) (6995487633/10000000000) (imul_nn (6940227661/10000000000) (867553827/1250000000) pt119.2 hd10.1 (by norm_num)) (imul_px (-55057017/10000000000) (55057017/10000000000) pt119.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (3573023661/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (3626205967/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (1721292661/2500000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (6995487633/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (46770761/250000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (383166657/2000000000) := imul_nn (46770761/250000000) (383166657/2000000000) hp10 hc10 (by norm_num)
  have hi10 : (1802533099/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (1847962881/10000000000) := imul_nn (1802533099/10000000000) (1847962881/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (2728471333/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (772215353/2500000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (20318653/312500000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (1055440991/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1038811/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4194353/16777216) := rpow_mid 11 (by norm_num) rp123 rp124 h1 h2
  have hx11r : (17155741729229241553/512000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (137310677006304197169/4096000000000000000) := imul_nn (17155741729229241553/512000000000000000) (137310677006304197169/4096000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (1096311/524288) (1104777/524288) hx11r (by norm_num)
  have hd11 := dtrig _ (4299/2048) (4233/524288) (by norm_num) hx11
  have hc11r : (-102212039/200000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2485489171/5000000000) := cos_encl2 _ (4299/2048) (isub (-102212039/200000000) (-2485489171/5000000000) (imul_py (-630109037/1250000000) (-1260176999/2500000000) pt122.1 hd11.1 (by norm_num)) (imul_px (-34864827/5000000000) (34864827/5000000000) pt122.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (4297773467/5000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1735445297/2000000000) := sin_encl2 _ (4299/2048) (iadd (4297773467/5000000000) (1735445297/2000000000) (imul_nn (8636245963/10000000000) (269891483/312500000) pt122.2 hd11.1 (by norm_num)) (imul_nx (-40699029/10000000000) (40699029/10000000000) pt122.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-102212039/200000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-2485489171/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (4297773467/5000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (1735445297/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-638832707/5000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-246234273/2000000000) := imul_px (-638832707/5000000000) (-246234273/2000000000) hp11 hc11 (by norm_num)
  have hi11 : (2128874947/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (433866393/2000000000) := imul_nn (2128874947/10000000000) (433866393/2000000000) hp11 hs11 (by norm_num)
  have hS11 : (1450805919/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (1857690047/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (2779071843/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (806193239/2500000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (123439/524288) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (1994291/8388608) := rpow_mid 12 (by norm_num) rp126 rp127 h1 h2
  have hx12r : (35556529251803084467/1024000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (142293209486861379859/4096000000000000000) := imul_nn (35556529251803084467/1024000000000000000) (142293209486861379859/4096000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (1733939/524288) (1742541/524288) hx12r (by norm_num)
  have hd12 := dtrig _ (3395/1024) (4301/524288) (by norm_num) hx12
  have hc12r : (-1972694513/2000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1966952623/2000000000) := cos_encl2 _ (3395/1024) (isub (-1972694513/2000000000) (-1966952623/2000000000) (imul_py (-9849283549/10000000000) (-9848952131/10000000000) pt125.1 hd12.1 (by norm_num)) (imul_nx (-1773627/1250000000) (1773627/1250000000) pt125.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-452606707/2500000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1648771303/10000000000) := sin_encl2 _ (3395/1024) (iadd (-452606707/2500000000) (-1648771303/10000000000) (imul_py (-864814083/5000000000) (-345913993/2000000000) pt125.2 hd12.1 (by norm_num)) (imul_nx (-40399331/5000000000) (40399331/5000000000) pt125.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-1972694513/2000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-1966952623/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-452606707/2500000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-1648771303/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-586230593/2500000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-2315508507/10000000000) := imul_px (-586230593/2500000000) (-2315508507/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (-215203639/5000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-388188707/10000000000) := imul_px (-215203639/5000000000) (-388188707/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (-894116453/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-22890923/500000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (469732913/2000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (2836584249/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (3770247/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (3808217/16777216) := rpow_mid 13 (by norm_num) rp129 rp130 h1 h2
  have hx13r : (36701860355903711091/1024000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (14687669505637112909/409600000000000000) := imul_nn (36701860355903711091/1024000000000000000) (14687669505637112909/409600000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (4640489/1048576) (4658455/1048576) hx13r (by norm_num)
  have hd13 := dtrig _ (9081/2048) (8983/1048576) (by norm_num) hx13
  have hc13r : (-2829653581/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2664808357/10000000000) := cos_encl2 _ (9081/2048) (isub (-2829653581/10000000000) (-2664808357/10000000000) (imul_py (-85852543/312500000) (-1373590281/5000000000) pt128.1 hd13.1 (by norm_num)) (imul_nx (-16474441/2000000000) (16474441/2000000000) pt128.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-4819377507/5000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9591331047/10000000000) := sin_encl2 _ (9081/2048) (iadd (-4819377507/5000000000) (-9591331047/10000000000) (imul_py (-9615219449/10000000000) (-2403716653/2500000000) pt128.2 hd13.1 (by norm_num)) (imul_nx (-4707113/2000000000) (4707113/2000000000) pt128.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-2829653581/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-2664808357/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-4819377507/5000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-9591331047/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-642295771/10000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-299423507/5000000000) := imul_px (-642295771/10000000000) (-299423507/5000000000) hp13 hc13 (by norm_num)
  have hi13 : (-546969037/2500000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-1077702257/5000000000) := imul_px (-546969037/2500000000) (-1077702257/5000000000) hp13 hs13 (by norm_num)
  have hS13 : (-24006441/156250000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-528332737/5000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (160788417/10000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (136235947/2000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (3611081/16777216) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (3648505/16777216) := rpow_mid 14 (by norm_num) rp132 rp133 h1 h2
  have hx14r : (472028391618141311/12800000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (18890042483226213997/512000000000000000) := imul_nn (472028391618141311/12800000000000000) (18890042483226213997/512000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (5726575/1048576) (5745297/1048576) hx14r (by norm_num)
  have hd14 := dtrig _ (11203/2048) (9361/1048576) (by norm_num) hx14
  have hc14r : (6808323183/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (867285179/1250000000) := cos_encl2 _ (11203/2048) (isub (6808323183/10000000000) (867285179/1250000000) (imul_nn (3436582679/5000000000) (6873439257/10000000000) pt131.1 hd14.1 (by norm_num)) (imul_nx (-2593687/400000000) (2593687/400000000) pt131.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-58597461/80000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7201670057/10000000000) := sin_encl2 _ (11203/2048) (iadd (-58597461/80000000) (-7201670057/10000000000) (imul_py (-7263321059/10000000000) (-7263031623/10000000000) pt131.2 hd14.1 (by norm_num)) (imul_px (-30680783/5000000000) (30680783/5000000000) pt131.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (6808323183/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (867285179/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-58597461/80000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-7201670057/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (73270221/500000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (377213277/2500000000) := imul_nn (73270221/500000000) (377213277/2500000000) hp14 hc14 (by norm_num)
  have hi14 : (-1592882943/10000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-15500673/100000000) := imul_px (-1592882943/10000000000) (-15500673/100000000) hp14 hs14 (by norm_num)
  have hS14 : (-17751951/2500000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (226093817/5000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-716047263/5000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (-173777513/2000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (3468947/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (3505843/16777216) := rpow_mid 15 (by norm_num) rp135 rp136 h1 h2
  have hx15r : (38749490327558086739/1024000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (605746401038152517/16000000000000000) := imul_nn (38749490327558086739/1024000000000000000) (605746401038152517/16000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 6 (148595/1048576) (167821/1048576) hx15r (by norm_num)
  have hd15 := dtrig _ (309/2048) (9613/1048576) (by norm_num) hx15
  have hc15r : (493609921/500000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (4950086601/5000000000) := cos_encl2 _ (309/2048) (isub (493609921/500000000) (4950086601/5000000000) (imul_nn (4942989041/5000000000) (494319677/500000000) pt134.1 hd15.1 (by norm_num)) (imul_px (-6889831/5000000000) (6889831/5000000000) pt134.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (1412372747/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (398426581/2500000000) := sin_encl2 _ (309/2048) (iadd (1412372747/10000000000) (398426581/2500000000) (imul_nn (1503007953/10000000000) (751535559/5000000000) pt134.2 hd15.1 (by norm_num)) (imul_px (-45317603/5000000000) (45317603/5000000000) pt134.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (493609921/500000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (4950086601/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (1412372747/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (398426581/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (2041228597/10000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (2068785007/10000000000) := imul_nn (2041228597/10000000000) (2068785007/10000000000) hp15 hc15 (by norm_num)
  have hi15 : (1168119/40000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (41628511/1250000000) := imul_nn (1168119/40000000) (41628511/1250000000) hp15 hs15 (by norm_num)
  have hS15 : (1970220793/10000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (2520972641/10000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-142508097/1250000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-535859477/10000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (3341059/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (1688723/8388608) := rpow_mid 16 (by norm_num) rp138 rp139 h1 h2
  have hx16r : (19836486013257795089/512000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (39691687000416957447/1024000000000000000) := imul_nn (19836486013257795089/512000000000000000) (39691687000416957447/1024000000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (1094735/1048576) (1114033/1048576) hx16r (by norm_num)
  have hd16 := dtrig _ (2157/2048) (9649/1048576) (by norm_num) hx16
  have hc16r : (973510737/2000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1256924519/2500000000) := cos_encl2 _ (2157/2048) (isub (973510737/2000000000) (1256924519/2500000000) (imul_nn (247376057/500000000) (4947730621/10000000000) pt137.1 hd16.1 (by norm_num)) (imul_px (-15993491/2000000000) (15993491/2000000000) pt137.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (8644325223/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (349430049/400000000) := sin_encl2 _ (2157/2048) (iadd (8644325223/10000000000) (349430049/400000000) (imul_nn (4344927129/5000000000) (869022219/1000000000) pt137.2 hd16.1 (by norm_num)) (imul_px (-9105807/2000000000) (9105807/2000000000) pt137.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (973510737/2000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (1256924519/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (8644325223/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (349430049/400000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (484668733/5000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (506066643/5000000000) := imul_nn (484668733/5000000000) (506066643/5000000000) hp16 hc16 (by norm_num)
  have hi16 : (1721453701/10000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (1758606913/10000000000) := imul_nn (1721453701/10000000000) (1758606913/10000000000) hp16 hs16 (by norm_num)
  have hS16 : (2939558259/10000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (3533105927/10000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (23255557/400000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (305686859/2500000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (403153/2097152) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (3261121/16777216) := rpow_mid 17 (by norm_num) rp141 rp142 h1 h2
  have hx17r : (10135112435021736071/256000000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (162238295720742347193/4096000000000000000) := imul_nn (10135112435021736071/256000000000000000) (162238295720742347193/4096000000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (1982779/1048576) (2002629/1048576) hx17r (by norm_num)
  have hd17 := dtrig _ (973/512) (9925/1048576) (by norm_num) hx17
  have hc17r : (-332614931/1000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3146889519/10000000000) := cos_encl2 _ (973/512) (isub (-332614931/1000000000) (-3146889519/10000000000) (imul_py (-3236591907/10000000000) (-1618223461/5000000000) pt140.1 hd17.1 (by norm_num)) (imul_px (-89557403/10000000000) (89557403/10000000000) pt140.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (9430678417/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (9492372353/10000000000) := sin_encl2 _ (973/512) (iadd (9430678417/10000000000) (9492372353/10000000000) (imul_nn (1182664183/1250000000) (4730868653/5000000000) pt140.2 hd17.1 (by norm_num)) (imul_nx (-30635047/10000000000) (30635047/10000000000) pt140.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (-332614931/1000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-3146889519/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (9430678417/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (9492372353/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (-323265057/5000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-151238197/2500000000) := imul_px (-323265057/5000000000) (-151238197/2500000000) hp17 hc17 (by norm_num)
  have hi17 : (1812937877/10000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (922553981/5000000000) := imul_nn (1812937877/10000000000) (922553981/5000000000) hp17 hs17 (by norm_num)
  have hS17 : (458605629/2000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (2928153139/10000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (1197163401/5000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (1533927699/5000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (779923/4194304) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (197195/1048576) := rpow_mid 18 (by norm_num) rp144 rp145 h1 h2
  have hx18r : (5169791185465345027/128000000000000000) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (8275567898622967339/204800000000000000) := imul_nn (5169791185465345027/128000000000000000) (8275567898622967339/204800000000000000) hT hL18 (by norm_num)
  have hx18 := ared 6 (705035/262144) (710133/262144) hx18r (by norm_num)
  have hd18 := dtrig _ (691/256) (2549/262144) (by norm_num) hx18
  have hc18r : (-2269751351/2500000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2248831717/2500000000) := cos_encl2 _ (691/256) (isub (-2269751351/2500000000) (-2248831717/2500000000) (imul_py (-9037379757/10000000000) (-1807390503/2000000000) pt143.1 hd18.1 (by norm_num)) (imul_px (-41625647/10000000000) (41625647/10000000000) pt143.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18r : (262048859/625000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (4368737/10000000) := sin_encl2 _ (691/256) (iadd (262048859/625000000) (4368737/10000000) (imul_nn (4280658183/10000000000) (4280860561/10000000000) pt143.2 hd18.1 (by norm_num)) (imul_nx (-87876439/10000000000) (87876439/10000000000) pt143.1 hd18.2 (by norm_num)) (by norm_num))
  have hc18 : (-2269751351/2500000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-2248831717/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc18r; exact hc18r
  have hs18 : (262048859/625000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (4368737/10000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs18r; exact hs18r
  have hr18 : (-1707396003/10000000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-1672664241/10000000000) := imul_px (-1707396003/10000000000) (-1672664241/10000000000) hp18 hc18 (by norm_num)
  have hi18 : (779639939/10000000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (821583837/10000000000) := imul_nn (779639939/10000000000) (821583837/10000000000) hp18 hs18 (by norm_num)
  have hS18 : (292816071/5000000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (627744449/5000000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (3173966741/10000000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (777887847/2000000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (377881/2097152) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (382253/2097152) := rpow_mid 19 (by norm_num) rp147 rp148 h1 h2
  have hx19r : (42131977352879125191/1024000000000000000) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (21075926158007395171/512000000000000000) := imul_nn (42131977352879125191/1024000000000000000) (21075926158007395171/512000000000000000) hT hL19 (by norm_num)
  have hx19 := ared 6 (1806351/524288) (1816561/524288) hx19r (by norm_num)
  have hd19 := dtrig _ (1769/512) (5105/524288) (by norm_num) hx19
  have hc19r : (-954267177/1000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-592635473/625000000) := cos_encl2 _ (1769/512) (isub (-954267177/1000000000) (-592635473/625000000) (imul_py (-4756322571/5000000000) (-2378048549/2500000000) pt146.1 hd19.1 (by norm_num)) (imul_nx (-7506657/2500000000) (7506657/2500000000) pt146.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19r : (-3176385849/10000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2990990129/10000000000) := sin_encl2 _ (1769/512) (iadd (-3176385849/10000000000) (-2990990129/10000000000) (imul_py (-1541880541/5000000000) (-192725931/625000000) pt146.2 hd19.1 (by norm_num)) (imul_nx (-92624767/10000000000) (92624767/10000000000) pt146.1 hd19.2 (by norm_num)) (by norm_num))
  have hc19 : (-954267177/1000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-592635473/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc19r; exact hc19r
  have hs19 : (-3176385849/10000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-2990990129/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs19r; exact hs19r
  have hr19 : (-1739366013/10000000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-341713997/2000000000) := imul_px (-1739366013/10000000000) (-341713997/2000000000) hp19 hc19 (by norm_num)
  have hi19 : (-578967581/10000000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-269469819/5000000000) := imul_px (-578967581/10000000000) (-269469819/5000000000) hp19 hs19 (by norm_num)
  have hS19 : (-1153733871/10000000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (-453081087/10000000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (64874979/250000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (3350499597/10000000000) := SI_step 18 hI18 hi19 (by norm_num)
  have hL20 := logb20
  have hp20 : (1467065/8388608) ≤ (((20:ℕ)):ℝ)^(-σ) ∧ (((20:ℕ)):ℝ)^(-σ) ≤ (2968673/16777216) := rpow_mid 20 (by norm_num) rp150 rp151 h1 h2
  have hx20r : (42865933102270578141/1024000000000000000) ≤ t * Real.log (((20:ℕ)):ℝ) ∧ t * Real.log (((20:ℕ)):ℝ) ≤ (171544617180573494281/4096000000000000000) := imul_nn (42865933102270578141/1024000000000000000) (171544617180573494281/4096000000000000000) hT hL20 (by norm_num)
  have hx20 := ared 6 (4364009/1048576) (4385047/1048576) hx20r (by norm_num)
  have hd20 := dtrig _ (267/64) (10519/1048576) (by norm_num) hx20
  have hc20r : (-1046356787/2000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-202379701/400000000) := cos_encl2 _ (267/64) (isub (-1046356787/2000000000) (-202379701/400000000) (imul_py (-1286441923/2500000000) (-160797149/312500000) pt149.1 hd20.1 (by norm_num)) (imul_nx (-86016243/10000000000) (86016243/10000000000) pt149.2 hd20.2 (by norm_num)) (by norm_num))
  have hs20r : (-4313031961/5000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4261195439/5000000000) := sin_encl2 _ (267/64) (iadd (-4313031961/5000000000) (-4261195439/5000000000) (imul_py (-8574443123/10000000000) (-8574011677/10000000000) pt149.2 hd20.1 (by norm_num)) (imul_nx (-51620799/10000000000) (51620799/10000000000) pt149.1 hd20.2 (by norm_num)) (by norm_num))
  have hc20 : (-1046356787/2000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ≤ (-202379701/400000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc20r; exact hc20r
  have hs20 : (-4313031961/5000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ≤ (-4261195439/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs20r; exact hs20r
  have hr20 : (-925746901/10000000000) ≤ rr 20 σ t ∧ rr 20 σ t ≤ (-884843397/10000000000) := imul_px (-925746901/10000000000) (-884843397/10000000000) hp20 hc20 (by norm_num)
  have hi20 : (-763176771/5000000000) ≤ ii 20 σ t ∧ ii 20 σ t ≤ (-149046199/1000000000) := imul_px (-763176771/5000000000) (-149046199/1000000000) hp20 hs20 (by norm_num)
  have hS20 : (-519870193/2500000000) ≤ SR 20 σ t ∧ SR 20 σ t ≤ (-334481121/2500000000) := SR_step 19 hS19 hr20 (by norm_num)
  have hI20 : (534322809/5000000000) ≤ SI 20 σ t ∧ SI 20 σ t ≤ (1860037607/10000000000) := SI_step 19 hI19 hi20 (by norm_num)
  have hL21 := logb21
  have hp21 : (2851981/16777216) ≤ (((21:ℕ)):ℝ)^(-σ) ∧ (((21:ℕ)):ℝ)^(-σ) ≤ (1443053/8388608) := rpow_mid 21 (by norm_num) rp153 rp154 h1 h2
  have hx21r : (43564071561370980629/1024000000000000000) ≤ t * Real.log (((21:ℕ)):ℝ) ∧ t * Real.log (((21:ℕ)):ℝ) ≤ (1089615552196298351/25600000000000000) := imul_nn (43564071561370980629/1024000000000000000) (1089615552196298351/25600000000000000) hT hL21 (by norm_num)
  have hx21 := ared 6 (5079221/1048576) (5100363/1048576) hx21r (by norm_num)
  have hd21 := dtrig _ (9941/2048) (10571/1048576) (by norm_num) hx21
  have hc21r : (65577257/500000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (302244857/2000000000) := cos_encl2 _ (9941/2048) (isub (65577257/500000000) (302244857/2000000000) (imul_nn (28226977/200000000) (56456823/400000000) pt152.1 hd21.1 (by norm_num)) (imul_nx (-9980371/1000000000) (9980371/1000000000) pt152.2 hd21.2 (by norm_num)) (by norm_num))
  have hs21r : (-396564899/400000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4942580757/5000000000) := sin_encl2 _ (9941/2048) (iadd (-396564899/400000000) (-4942580757/5000000000) (imul_py (-9899893533/10000000000) (-1237423807/1250000000) pt152.2 hd21.1 (by norm_num)) (imul_px (-7114471/5000000000) (7114471/5000000000) pt152.1 hd21.2 (by norm_num)) (by norm_num))
  have hc21 : (65577257/500000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ≤ (302244857/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc21r; exact hc21r
  have hs21 : (-396564899/400000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ≤ (-4942580757/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs21r; exact hs21r
  have hr21 : (111475641/5000000000) ≤ rr 21 σ t ∧ rr 21 σ t ≤ (129984423/5000000000) := imul_nn (111475641/5000000000) (129984423/5000000000) hp21 hc21 (by norm_num)
  have hi21 : (-1705480121/10000000000) ≤ ii 21 σ t ∧ ii 21 σ t ≤ (-840195799/5000000000) := imul_px (-1705480121/10000000000) (-840195799/5000000000) hp21 hs21 (by norm_num)
  have hS21 : (-185652949/1000000000) ≤ SR 21 σ t ∧ SR 21 σ t ≤ (-538977819/5000000000) := SR_step 20 hS20 hr21 (by norm_num)
  have hI21 : (-636834503/10000000000) ≤ SI 21 σ t ∧ SI 21 σ t ≤ (179646009/10000000000) := SI_step 20 hI20 hi21 (by norm_num)
  have hL22 := logb22
  have hp22 : (693949/4194304) ≤ (((22:ℕ)):ℝ)^(-σ) ∧ (((22:ℕ)):ℝ)^(-σ) ≤ (175595/1048576) := rpow_mid 22 (by norm_num) rp156 rp157 h1 h2
  have hx22r : (44229726465090650257/1024000000000000000) ≤ t * Real.log (((22:ℕ)):ℝ) ∧ t * Real.log (((22:ℕ)):ℝ) ≤ (177002364006708614019/4096000000000000000) := imul_nn (44229726465090650257/1024000000000000000) (177002364006708614019/4096000000000000000) hT hL22 (by norm_num)
  have hx22 := ared 6 (5760851/1048576) (5782701/1048576) hx22r (by norm_num)
  have hd22 := dtrig _ (11273/2048) (10925/1048576) (by norm_num) hx22
  have hc22r : (7044063779/10000000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1797704677/2500000000) := cos_encl2 _ (11273/2048) (isub (7044063779/10000000000) (1797704677/2500000000) (imul_nn (3558624041/5000000000) (1423526881/2000000000) pt155.1 hd22.1 (by norm_num)) (imul_nx (-73184303/10000000000) (73184303/10000000000) pt155.2 hd22.2 (by norm_num)) (by norm_num))
  have hs22r : (-7098350379/10000000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-34748267/50000000) := sin_encl2 _ (11273/2048) (iadd (-7098350379/10000000000) (-34748267/50000000) (imul_py (-1404838503/2000000000) (-109747051/156250000) pt155.2 hd22.1 (by norm_num)) (imul_px (-9269733/1250000000) (9269733/1250000000) pt155.1 hd22.2 (by norm_num)) (by norm_num))
  have hc22 : (7044063779/10000000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ≤ (1797704677/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc22r; exact hc22r
  have hs22 : (-7098350379/10000000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ≤ (-34748267/50000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs22r; exact hs22r
  have hr22 : (291360677/2500000000) ≤ rr 22 σ t ∧ rr 22 σ t ≤ (1204177677/10000000000) := imul_nn (291360677/2500000000) (1204177677/10000000000) hp22 hc22 (by norm_num)
  have hi22 : (-118869289/1000000000) ≤ ii 22 σ t ∧ ii 22 σ t ≤ (-14372781/125000000) := imul_px (-118869289/1000000000) (-14372781/125000000) hp22 hs22 (by norm_num)
  have hS22 : (-345543391/5000000000) ≤ SR 22 σ t ∧ SR 22 σ t ≤ (126222039/10000000000) := SR_step 21 hS21 hr22 (by norm_num)
  have hI22 : (-1825527393/10000000000) ≤ SI 22 σ t ∧ SI 22 σ t ≤ (-970176471/10000000000) := SI_step 21 hI21 hi22 (by norm_num)
  have hL23 := logb23
  have hp23 : (2704901/16777216) ≤ (((23:ℕ)):ℝ)^(-σ) ∧ (((23:ℕ)):ℝ)^(-σ) ≤ (2738239/16777216) := rpow_mid 23 (by norm_num) rp159 rp160 h1 h2
  have hx23r : (22432893367858349827/512000000000000000) ≤ t * Real.log (((23:ℕ)):ℝ) ∧ t * Real.log (((23:ℕ)):ℝ) ≤ (179547805286802281361/4096000000000000000) := imul_nn (22432893367858349827/512000000000000000) (179547805286802281361/4096000000000000000) hT hL23 (by norm_num)
  have hx23 := ared 6 (6412177/1048576) (6433903/1048576) hx23r (by norm_num)
  have hd23 := dtrig _ (12545/2048) (10863/1048576) (by norm_num) hx23
  have hc23r : (985911633/1000000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (61826157/62500000) := cos_encl2 _ (12545/2048) (isub (985911633/1000000000) (61826157/62500000) (imul_nn (4937692871/5000000000) (2468978927/2500000000) pt158.1 hd23.1 (by norm_num)) (imul_nx (-4067353/2500000000) (4067353/2500000000) pt158.2 hd23.2 (by norm_num)) (by norm_num))
  have hs23r : (-1672754431/10000000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-734022921/5000000000) := sin_encl2 _ (12545/2048) (iadd (-1672754431/10000000000) (-734022921/5000000000) (imul_py (-785221137/5000000000) (-1570357999/10000000000) pt158.2 hd23.1 (by norm_num)) (imul_px (-102312157/10000000000) (102312157/10000000000) pt158.1 hd23.2 (by norm_num)) (by norm_num))
  have hc23 : (985911633/1000000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ≤ (61826157/62500000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc23r; exact hc23r
  have hs23 : (-1672754431/10000000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ≤ (-734022921/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs23r; exact hs23r
  have hr23 : (158953271/1000000000) ≤ rr 23 σ t ∧ rr 23 σ t ≤ (1614520973/10000000000) := imul_nn (158953271/1000000000) (1614520973/10000000000) hp23 hc23 (by norm_num)
  have hi23 : (-682533/25000000) ≤ ii 23 σ t ∧ ii 23 σ t ≤ (-59171299/2500000000) := imul_px (-682533/25000000) (-59171299/2500000000) hp23 hs23 (by norm_num)
  have hS23 : (112305741/1250000000) ≤ SR 23 σ t ∧ SR 23 σ t ≤ (435185753/2500000000) := SR_step 22 hS22 hr23 (by norm_num)
  have hI23 : (-2098540593/10000000000) ≤ SI 23 σ t ∧ SI 23 σ t ≤ (-1206861667/10000000000) := SI_step 22 hI22 hi23 (by norm_num)
  have hL24 := logb24
  have hp24 : (2638721/16777216) ≤ (((24:ℕ)):ℝ)^(-σ) ∧ (((24:ℕ)):ℝ)^(-σ) ≤ (333961/2097152) := rpow_mid 24 (by norm_num) rp162 rp163 h1 h2
  have hx24r : (45474772258435237309/1024000000000000000) ≤ t * Real.log (((24:ℕ)):ℝ) ∧ t * Real.log (((24:ℕ)):ℝ) ≤ (181984896487265796709/4096000000000000000) := imul_nn (45474772258435237309/1024000000000000000) (181984896487265796709/4096000000000000000) hT hL24 (by norm_num)
  have hx24 := ared 7 (223559/524288) (234681/524288) hx24r (by norm_num)
  have hd24 := dtrig _ (895/2048) (5561/524288) (by norm_num) hx24
  have hc24r : (9014803403/10000000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (9105095917/10000000000) := cos_encl2 _ (895/2048) (isub (9014803403/10000000000) (9105095917/10000000000) (imul_nn (9059694833/10000000000) (9060204487/10000000000) pt161.1 hd24.1 (by norm_num)) (imul_px (-4489143/1000000000) (4489143/1000000000) pt161.2 hd24.2 (by norm_num)) (by norm_num))
  have hs24r : (1034000401/2500000000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (541054827/1250000000) := sin_encl2 _ (895/2048) (iadd (1034000401/2500000000) (541054827/1250000000) (imul_nn (4232101071/10000000000) (4232339149/10000000000) pt161.2 hd24.1 (by norm_num)) (imul_px (-96099467/10000000000) (96099467/10000000000) pt161.1 hd24.2 (by norm_num)) (by norm_num))
  have hc24 : (9014803403/10000000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ≤ (9105095917/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc24r; exact hc24r
  have hs24 : (1034000401/2500000000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ≤ (541054827/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs24r; exact hs24r
  have hr24 : (141784853/1000000000) ≤ rr 24 σ t ∧ rr 24 σ t ≤ (1449941129/10000000000) := imul_nn (141784853/1000000000) (1449941129/10000000000) hp24 hc24 (by norm_num)
  have hi24 : (650510447/10000000000) ≤ ii 24 σ t ∧ ii 24 σ t ≤ (689282269/10000000000) := imul_nn (650510447/10000000000) (689282269/10000000000) hp24 hs24 (by norm_num)
  have hS24 : (1158147229/5000000000) ≤ SR 24 σ t ∧ SR 24 σ t ≤ (3190684141/10000000000) := SR_step 23 hS23 hr24 (by norm_num)
  have hI24 : (-724015073/5000000000) ≤ SI 24 σ t ∧ SI 24 σ t ≤ (-258789699/5000000000) := SI_step 23 hI23 hi24 (by norm_num)
  have hL25 := logb25
  have hp25 : (644191/4194304) ≤ (((25:ℕ)):ℝ)^(-σ) ∧ (((25:ℕ)):ℝ)^(-σ) ≤ (2609373/16777216) := rpow_mid 25 (by norm_num) rp165 rp166 h1 h2
  have hx25r : (5757361772253195763/128000000000000000) ≤ t * Real.log (((25:ℕ)):ℝ) ∧ t * Real.log (((25:ℕ)):ℝ) ≤ (184322486359479216037/4096000000000000000) := imul_nn (5757361772253195763/128000000000000000) (184322486359479216037/4096000000000000000) hT hL25 (by norm_num)
  have hx25 := ared 7 (1045521/1048576) (1068015/1048576) hx25r (by norm_num)
  have hd25 := dtrig _ (129/128) (11247/1048576) (by norm_num) hx25
  have hc25r : (2623052973/5000000000) ≤ Real.cos (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (2713912443/5000000000) := cos_encl2 _ (129/128) (isub (2623052973/5000000000) (2713912443/5000000000) (imul_nn (5336811911/10000000000) (5337118921/10000000000) pt164.1 hd25.1 (by norm_num)) (imul_px (-18141193/2000000000) (18141193/2000000000) pt164.2 hd25.2 (by norm_num)) (by norm_num))
  have hs25r : (8398931481/10000000000) ≤ Real.sin (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (8513909547/10000000000) := sin_encl2 _ (129/128) (iadd (8398931481/10000000000) (8513909547/10000000000) (imul_nn (4228088643/5000000000) (4228331871/5000000000) pt164.2 hd25.1 (by norm_num)) (imul_px (-11449161/2000000000) (11449161/2000000000) pt164.1 hd25.2 (by norm_num)) (by norm_num))
  have hc25 : (2623052973/5000000000) ≤ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ≤ (2713912443/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc25r; exact hc25r
  have hs25 : (8398931481/10000000000) ≤ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ≤ (8513909547/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs25r; exact hs25r
  have hr25 : (805734213/10000000000) ≤ rr 25 σ t ∧ rr 25 σ t ≤ (10552421/125000000) := imul_nn (805734213/10000000000) (10552421/125000000) hp25 hc25 (by norm_num)
  have hi25 : (1289967553/10000000000) ≤ ii 25 σ t ∧ ii 25 σ t ≤ (165521843/1250000000) := imul_nn (1289967553/10000000000) (165521843/1250000000) hp25 hs25 (by norm_num)
  have hS25 : (3122028671/10000000000) ≤ SR 25 σ t ∧ SR 25 σ t ≤ (4034877821/10000000000) := SR_step 24 hS24 hr25 (by norm_num)
  have hI25 : (-158062593/10000000000) ≤ SI 25 σ t ∧ SI 25 σ t ≤ (403297673/5000000000) := SI_step 24 hI24 hi25 (by norm_num)
  have hL26 := logb26
  have hp26 : (2518609/16777216) ≤ (((26:ℕ)):ℝ)^(-σ) ∧ (((26:ℕ)):ℝ)^(-σ) ≤ (2550873/16777216) := rpow_mid 26 (by norm_num) rp168 rp169 h1 h2
  have hx26r : (46620103362535863933/1024000000000000000) ≤ t * Real.log (((26:ℕ)):ℝ) ∧ t * Real.log (((26:ℕ)):ℝ) ≤ (186568382056775603203/4096000000000000000) := imul_nn (46620103362535863933/1024000000000000000) (186568382056775603203/4096000000000000000) hT hL26 (by norm_num)
  have hx26 := ared 7 (1619729/1048576) (1642735/1048576) hx26r (by norm_num)
  have hd26 := dtrig _ (1593/1024) (11503/1048576) (by norm_num) hx26
  have hc26r : (8323833/2000000000) ≤ Real.cos (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (52201093/2000000000) := cos_encl2 _ (1593/1024) (isub (8323833/2000000000) (52201093/2000000000) (imul_nn (75653881/5000000000) (37829217/2500000000) pt167.1 hd26.1 (by norm_num)) (imul_px (-109688597/10000000000) (109688597/10000000000) pt167.2 hd26.2 (by norm_num)) (by norm_num))
  have hs26r : (9996593481/10000000000) ≤ Real.sin (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (10000515059/10000000000) := sin_encl2 _ (1593/1024) (iadd (9996593481/10000000000) (10000515059/10000000000) (imul_nn (1999650689/2000000000) (1999771019/2000000000) pt167.2 hd26.1 (by norm_num)) (imul_px (-414991/2500000000) (414991/2500000000) pt167.1 hd26.2 (by norm_num)) (by norm_num))
  have hc26 : (8323833/2000000000) ≤ Real.cos (t * Real.log (((26:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((26:ℕ)):ℝ)) ≤ (52201093/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc26r; exact hc26r
  have hs26 : (9996593481/10000000000) ≤ Real.sin (t * Real.log (((26:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((26:ℕ)):ℝ)) ≤ (10000515059/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs26r; exact hs26r
  have hr26 : (3123951/5000000000) ≤ rr 26 σ t ∧ rr 26 σ t ≤ (9921071/2500000000) := imul_nn (3123951/5000000000) (9921071/2500000000) hp26 hc26 (by norm_num)
  have hi26 : (750348279/5000000000) ≤ ii 26 σ t ∧ ii 26 σ t ≤ (760258551/5000000000) := imul_nn (750348279/5000000000) (760258551/5000000000) hp26 hs26 (by norm_num)
  have hS26 : (3128276573/10000000000) ≤ SR 26 σ t ∧ SR 26 σ t ≤ (814912421/2000000000) := SR_step 25 hS25 hr26 (by norm_num)
  have hI26 : (268526793/2000000000) ≤ SI 26 σ t ∧ SI 26 σ t ≤ (9090283/39062500) := SI_step 25 hI25 hi26 (by norm_num)
  have hL27 := logb27
  have hp27 : (153993/1048576) ≤ (((27:ℕ)):ℝ)^(-σ) ∧ (((27:ℕ)):ℝ)^(-σ) ≤ (2495819/16777216) := rpow_mid 27 (by norm_num) rp171 rp172 h1 h2
  have hx27r : (5895016214455302707/128000000000000000) ≤ t * Real.log (((27:ℕ)):ℝ) ∧ t * Real.log (((27:ℕ)):ℝ) ≤ (188729506458057428227/4096000000000000000) := imul_nn (5895016214455302707/128000000000000000) (188729506458057428227/4096000000000000000) hT hL27 (by norm_num)
  have hx27 := ared 7 (1086593/524288) (1098111/524288) hx27r (by norm_num)
  have hd27 := dtrig _ (4267/2048) (5759/524288) (by norm_num) hx27
  have hc27r : (-625129691/1250000000) ≤ Real.cos (t * Real.log (((27:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((27:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-192371999/400000000) := cos_encl2 _ (4267/2048) (isub (-625129691/1250000000) (-192371999/400000000) (imul_py (-2452658359/5000000000) (-981004157/2000000000) pt170.1 hd27.1 (by norm_num)) (imul_px (-9572081/1000000000) (9572081/1000000000) pt170.2 hd27.2 (by norm_num)) (by norm_num))
  have hs27r : (135309779/156250000) ≤ Real.sin (t * Real.log (((27:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((27:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (4384057851/5000000000) := sin_encl2 _ (4267/2048) (iadd (135309779/156250000) (4384057851/5000000000) (imul_nn (8713707919/10000000000) (8714233639/10000000000) pt170.2 hd27.1 (by norm_num)) (imul_nx (-53882063/10000000000) (53882063/10000000000) pt170.1 hd27.2 (by norm_num)) (by norm_num))
  have hc27 : (-625129691/1250000000) ≤ Real.cos (t * Real.log (((27:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((27:ℕ)):ℝ)) ≤ (-192371999/400000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc27r; exact hc27r
  have hs27 : (135309779/156250000) ≤ Real.sin (t * Real.log (((27:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((27:ℕ)):ℝ)) ≤ (4384057851/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs27r; exact hs27r
  have hr27 : (-74396637/1000000000) ≤ rr 27 σ t ∧ rr 27 σ t ≤ (-706289797/10000000000) := imul_px (-74396637/1000000000) (-706289797/10000000000) hp27 hc27 (by norm_num)
  have hi27 : (317943707/2500000000) ≤ ii 27 σ t ∧ ii 27 σ t ≤ (1304365979/10000000000) := imul_nn (317943707/2500000000) (1304365979/10000000000) hp27 hs27 (by norm_num)
  have hS27 : (2384310203/10000000000) ≤ SR 27 σ t ∧ SR 27 σ t ≤ (842068077/2500000000) := SR_step 26 hS26 hr27 (by norm_num)
  have hI27 : (2614408793/10000000000) ≤ SI 27 σ t ∧ SI 27 σ t ≤ (3631478427/10000000000) := SI_step 26 hI26 hi27 (by norm_num)
  have hL28 := logb28
  have hp28 : (2412283/16777216) ≤ (((28:ℕ)):ℝ)^(-σ) ∧ (((28:ℕ)):ℝ)^(-σ) ≤ (2443893/16777216) := rpow_mid 28 (by norm_num) rp174 rp175 h1 h2
  have hx28r : (23840257168041728861/512000000000000000) ≤ t * Real.log (((28:ℕ)):ℝ) ∧ t * Real.log (((28:ℕ)):ℝ) ≤ (23851503358276780419/512000000000000000) := imul_nn (23840257168041728861/512000000000000000) (23851503358276780419/512000000000000000) hT hL28 (by norm_num)
  have hx28 := ared 7 (676515/262144) (682333/262144) hx28r (by norm_num)
  have hd28 := dtrig _ (1327/512) (2909/262144) (by norm_num) hx28
  have hc28r : (-343371821/400000000) ≤ Real.cos (t * Real.log (((28:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((28:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-529237779/625000000) := cos_encl2 _ (1327/512) (isub (-343371821/400000000) (-529237779/625000000) (imul_py (-8526312483/10000000000) (-4262893753/5000000000) pt173.1 hd28.1 (by norm_num)) (imul_px (-28991521/5000000000) (28991521/5000000000) pt173.2 hd28.2 (by norm_num)) (by norm_num))
  have hs28r : (5130193323/10000000000) ≤ Real.sin (t * Real.log (((28:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((28:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (1329936811/2500000000) := sin_encl2 _ (1327/512) (iadd (5130193323/10000000000) (1329936811/2500000000) (imul_nn (326550589/625000000) (5225131143/10000000000) pt173.2 hd28.1 (by norm_num)) (imul_nx (-94616101/10000000000) (94616101/10000000000) pt173.1 hd28.2 (by norm_num)) (by norm_num))
  have hc28 : (-343371821/400000000) ≤ Real.cos (t * Real.log (((28:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((28:ℕ)):ℝ)) ≤ (-529237779/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc28r; exact hc28r
  have hs28 : (5130193323/10000000000) ≤ Real.sin (t * Real.log (((28:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((28:ℕ)):ℝ)) ≤ (1329936811/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs28r; exact hs28r
  have hr28 : (-312612947/2500000000) ≤ rr 28 σ t ∧ rr 28 σ t ≤ (-608764313/5000000000) := imul_px (-312612947/2500000000) (-608764313/5000000000) hp28 hc28 (by norm_num)
  have hi28 : (368817989/5000000000) ≤ ii 28 σ t ∧ ii 28 σ t ≤ (774913613/10000000000) := imul_nn (368817989/5000000000) (774913613/10000000000) hp28 hs28 (by norm_num)
  have hS28 : (226771683/2000000000) ≤ SR 28 σ t ∧ SR 28 σ t ≤ (1075371841/5000000000) := SR_step 27 hS27 hr28 (by norm_num)
  have hI28 : (3352044771/10000000000) ≤ SI 28 σ t ∧ SI 28 σ t ≤ (110159801/250000000) := SI_step 27 hI27 hi28 (by norm_num)
  have hL29 := logb29
  have hp29 : (1181757/8388608) ≤ (((29:ℕ)):ℝ)^(-σ) ∧ (((29:ℕ)):ℝ)^(-σ) ≤ (598703/4194304) := rpow_mid 29 (by norm_num) rp177 rp178 h1 h2
  have hx29r : (6022829503907865019/128000000000000000) ≤ t * Real.log (((29:ℕ)):ℝ) ∧ t * Real.log (((29:ℕ)):ℝ) ≤ (1542571688900536437/32768000000000000) := imul_nn (6022829503907865019/128000000000000000) (1542571688900536437/32768000000000000) hT hL29 (by norm_num)
  have hx29 := ared 7 (3219965/1048576) (3243523/1048576) hx29r (by norm_num)
  have hd29 := dtrig _ (789/256) (11779/1048576) (by norm_num) hx29
  have hc29r : (-4994477107/5000000000) ≤ Real.cos (t * Real.log (((29:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((29:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1994990169/2000000000) := cos_encl2 _ (789/256) (isub (-4994477107/5000000000) (-1994990169/2000000000) (imul_py (-124778343/125000000) (-9981637619/10000000000) pt176.1 hd29.1 (by norm_num)) (imul_px (-3343387/5000000000) (3343387/5000000000) pt176.2 hd29.2 (by norm_num)) (by norm_num))
  have hs29r : (241545137/5000000000) ≤ Real.sin (t * Real.log (((29:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((29:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (707396039/10000000000) := sin_encl2 _ (789/256) (iadd (241545137/5000000000) (707396039/10000000000) (imul_nn (595224377/10000000000) (37203871/625000000) pt176.2 hd29.1 (by norm_num)) (imul_nx (-112134103/10000000000) (112134103/10000000000) pt176.1 hd29.2 (by norm_num)) (by norm_num))
  have hc29 : (-4994477107/5000000000) ≤ Real.cos (t * Real.log (((29:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((29:ℕ)):ℝ)) ≤ (-1994990169/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc29r; exact hc29r
  have hs29 : (241545137/5000000000) ≤ Real.sin (t * Real.log (((29:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((29:ℕ)):ℝ)) ≤ (707396039/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs29r; exact hs29r
  have hr29 : (-1425842489/10000000000) ≤ rr 29 σ t ∧ rr 29 σ t ≤ (-175654411/1250000000) := imul_px (-1425842489/10000000000) (-175654411/1250000000) hp29 hc29 (by norm_num)
  have hi29 : (8507003/1250000000) ≤ ii 29 σ t ∧ ii 29 σ t ≤ (25243767/2500000000) := imul_nn (8507003/1250000000) (25243767/2500000000) hp29 hs29 (by norm_num)
  have hS29 : (-145992037/5000000000) ≤ SR 29 σ t ∧ SR 29 σ t ≤ (372754197/5000000000) := SR_step 28 hS28 hr29 (by norm_num)
  have hI29 : (684020159/2000000000) ≤ SI 29 σ t ∧ SI 29 σ t ≤ (1126841777/2500000000) := SI_step 28 hI28 hi29 (by norm_num)
  have e1 := imul_nx (-157255677/5000000000) (61590391/5000000000) hM hS29 (by norm_num)
  have e2 := imul_nn (47791232691/10000000000) (63014004567/10000000000) hT hI29 (by norm_num)
  have e3 := icmul (-41349432181/10000000000) (-5093977919/1250000000) (((29:ℕ)):ℝ) (by positivity) hr29 (by norm_num)
  have hPR : (1531822289/2500000000) ≤ PRe 29 σ t ∧ PRe 29 σ t ≤ (22385361997/10000000000) := iadd (1531822289/2500000000) (22385361997/10000000000) (iadd (47476721337/10000000000) (63137185349/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-4082002937/10000000000) (10422374797/10000000000) hT hS29 (by norm_num)
  have f2 := imul_py (-1901545499/10000000000) (-714747627/5000000000) hM hI29 (by norm_num)
  have f3 := icmul (246703087/1250000000) (732069243/2500000000) (((29:ℕ)):ℝ) (by positivity) hi29 (by norm_num)
  have hPI : (-1116156931/2000000000) ≤ PIm 29 σ t ∧ PIm 29 σ t ≤ (25875739/25000000) := isub (-1116156931/2000000000) (25875739/25000000) (isub (-2652507683/10000000000) (1540490037/1250000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (37/64) ≤ σ ∧ σ ≤ (149/256) := ⟨h1, h2⟩
  have h2s : (5/32) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (21/128) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (146836109/2500000000) (601527301/10000000000) hM hr29 (by norm_num)
  have u2 := imul_nn (95098989/1000000000) (1411654131/10000000000) hT hi29 (by norm_num)
  have hY := iadd (769167163/5000000000) (251647679/1250000000) u1 u2 (by norm_num)
  have v1 := imul_px (-9966799127/5000000000) (-19636241929/10000000000) hT hr29 (by norm_num)
  have v2 := imul_py (-42598857/10000000000) (-28445291/10000000000) hM hi29 (by norm_num)
  have hYI := isub (-19905152963/10000000000) (-306150673/156250000) v1 v2 (by norm_num)
  have hm := imul_py (-153465271/625000000) (-483276367/2000000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-978461122811/5000000000) (-97752026081/500000000) hm hsq (by norm_num)
  have hwi := imul_nn (21833801269/10000000000) (11468153/5000000) hT h2s (by norm_num)
  have g1 := imul_nx (54945838609/2000000000) (69756572137/2500000000) hw hr29 (by norm_num)
  have g2 := imul_nn (14859217/1000000000) (115799753/5000000000) hwi hi29 (by norm_num)
  have hZ := iadd (54975557043/2000000000) (139628944027/5000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-817588991/2500000000) (-3068162801/10000000000) hwi hr29 (by norm_num)
  have g4 := imul_py (-19760035683/10000000000) (-6652614233/5000000000) hw hi29 (by norm_num)
  have hZI := isub (5017436251/5000000000) (8345936441/5000000000) g3 g4 (by norm_num)
  have hPR2 : (5910577133/10000000000) ≤ PRe2 29 σ t ∧ PRe2 29 σ t ≤ (2241866003/1000000000) := PRe2_encl 29 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (4244872721/10000000000) ≤ PIm2 29 σ t ∧ PIm2 29 σ t ≤ (10175418617/5000000000) := PIm2_encl 29 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (5910577133/10000000000)^2 ≤ PRe2 29 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (4244872721/10000000000)^2 ≤ PIm2 29 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 29 σ t (37/64) (149/256) (57263/4096) (598703/4194304) (5910577133/10000000000) (4244872721/10000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp29.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile3 (σ t : ℝ) (h1 : (149/256) ≤ σ) (h2 : σ ≤ (75/128)) (h3 : (14309/1024) ≤ t) (h4 : t ≤ (57263/4096)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (14309/1024) ≤ t ∧ t ≤ (57263/4096) := ⟨h3, h4⟩
  have hM : (-107/256) ≤ σ - 1 ∧ σ - 1 ≤ (-53/128) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2794313/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11207561/16777216) := rpow_mid 2 (by norm_num) rp179 rp180 h1 h2
  have hx2r : (4959121503309465663/512000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (19845843500227518671/2048000000000000000) := imul_nn (4959121503309465663/512000000000000000) (19845843500227518671/2048000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (891919/262144) (893169/262144) hx2r (by norm_num)
  have hd2 := dtrig _ (6973/2048) (625/262144) (by norm_num) hx2
  have hc2r : (-9661846049/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9649412997/10000000000) := cos_encl2 _ (6973/2048) (isub (-9661846049/10000000000) (-9649412997/10000000000) (imul_py (-1931128649/2000000000) (-9655615801/10000000000) pt95.1 hd2.1 (by norm_num)) (imul_nx (-1550701/2500000000) (1550701/2500000000) pt95.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-65616631/250000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-644654037/2500000000) := sin_encl2 _ (6973/2048) (iadd (-65616631/250000000) (-644654037/2500000000) (imul_py (-325205549/1250000000) (-650409249/2500000000) pt95.2 hd2.1 (by norm_num)) (imul_nx (-1438803/625000000) (1438803/625000000) pt95.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-9661846049/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-9649412997/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-65616631/250000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-644654037/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-645433241/1000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-803574329/1250000000) := imul_px (-645433241/1000000000) (-803574329/1250000000) hp2 hc2 (by norm_num)
  have hi2 : (-87666797/500000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-1717915683/10000000000) := imul_px (-87666797/500000000) (-1717915683/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (354566759/1000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (446425671/1250000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-87666797/500000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-1717915683/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (8813665/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (8851575/16777216) := rpow_mid 3 (by norm_num) rp181 rp182 h1 h2
  have hx3r : (7860021619269325001/512000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (62909835486052889737/4096000000000000000) := imul_nn (7860021619269325001/512000000000000000) (62909835486052889737/4096000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (182533/65536) (183035/65536) hx3r (by norm_num)
  have hd3 := dtrig _ (357/128) (251/65536) (by norm_num) hx3
  have hc3r : (-9398245051/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9371728573/10000000000) := cos_encl2 _ (357/128) (isub (-9398245051/10000000000) (-9371728573/10000000000) (imul_py (-9385021229/10000000000) (-1876990479/2000000000) pt98.1 hd3.1 (by norm_num)) (imul_px (-6611911/5000000000) (6611911/5000000000) pt98.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (3416765103/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (1744339433/5000000000) := sin_encl2 _ (357/128) (iadd (3416765103/10000000000) (1744339433/5000000000) (imul_nn (1726354661/5000000000) (3452734647/10000000000) pt98.2 hd3.1 (by norm_num)) (imul_nx (-35944219/10000000000) (35944219/10000000000) pt98.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-9398245051/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-9371728573/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (3416765103/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (1744339433/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-38738023/78125000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-4923300511/10000000000) := imul_px (-38738023/78125000) (-4923300511/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (448736891/2500000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (184060947/1000000000) := imul_nn (448736891/2500000000) (184060947/1000000000) hp3 hs3 (by norm_num)
  have hS3 : (-706399677/5000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-1351895143/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (5201453/1250000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (122693787/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (3723233/8388608) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (7486905/16777216) := rpow_mid 4 (by norm_num) rp183 rp184 h1 h2
  have hx4r : (9918243006625585011/512000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (3969168700042961257/204800000000000000) := imul_nn (9918243006625585011/512000000000000000) (3969168700042961257/204800000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (136729/262144) (139239/262144) hx4r (by norm_num)
  have hd4 := dtrig _ (539/1024) (1255/262144) (by norm_num) hx4
  have hc4r : (8622227809/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (2167607681/2500000000) := cos_encl2 _ (539/1024) (isub (8622227809/10000000000) (2167607681/2500000000) (imul_nn (8646279723/10000000000) (864637881/1000000000) pt101.1 hd4.1 (by norm_num)) (imul_px (-12025957/5000000000) (12025957/5000000000) pt101.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (4982504321/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (633168753/1250000000) := sin_encl2 _ (539/1024) (iadd (4982504321/10000000000) (633168753/1250000000) (imul_nn (1004779677/2000000000) (125598899/250000000) pt101.2 hd4.1 (by norm_num)) (imul_px (-2587129/625000000) (2587129/625000000) pt101.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (8622227809/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (2167607681/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (4982504321/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (633168753/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (3826923741/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (3869217107/10000000000) := imul_nn (3826923741/10000000000) (3869217107/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (552863613/2500000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (282554287/1250000000) := imul_nn (552863613/2500000000) (282554287/1250000000) hp4 hs4 (by norm_num)
  have hS4 : (2414124387/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (629330491/2500000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (563266519/2500000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (2383128083/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (6533817/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (6575029/16777216) := rpow_mid 5 (by norm_num) rp185 rp186 h1 h2
  have hx5r : (23029447089006186603/1024000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (9216124317976483237/409600000000000000) := imul_nn (23029447089006186603/1024000000000000000) (9216124317976483237/409600000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3816959/1048576) (3828225/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (3733/1024) (5633/1048576) (by norm_num) hx5
  have hc5r : (-8782927483/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8730922429/10000000000) := cos_encl2 _ (3733/1024) (isub (-8782927483/10000000000) (-8730922429/10000000000) (imul_py (-1094623517/1250000000) (-547303861/625000000) pt104.1 hd5.1 (by norm_num)) (imul_nx (-25939347/10000000000) (25939347/10000000000) pt104.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-2437810131/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-191258587/400000000) := sin_encl2 _ (3733/1024) (iadd (-2437810131/5000000000) (-191258587/400000000) (imul_py (-2414288653/5000000000) (-4828507631/10000000000) pt104.2 hd5.1 (by norm_num)) (imul_nx (-11760739/2500000000) (11760739/2500000000) pt104.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-8782927483/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-8730922429/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-2437810131/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-191258587/400000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-8605123/25000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-340022143/1000000000) := imul_px (-8605123/25000000) (-340022143/1000000000) hp5 hc5 (by norm_num)
  have hi5 : (-1910766639/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-1862121533/10000000000) := imul_px (-1910766639/10000000000) (-1862121533/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (-1027924813/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-441449733/5000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (342299437/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (10420131/200000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (2935903/8388608) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (1478263/4194304) := rpow_mid 6 (by norm_num) rp187 rp188 h1 h2
  have hx6r : (25638286245170874389/1024000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (20520304497291415507/819200000000000000) := imul_nn (25638286245170874389/1024000000000000000) (20520304497291415507/819200000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (3244205/524288) (3250515/524288) hx6r (by norm_num)
  have hd6 := dtrig _ (12685/2048) (3155/524288) (by norm_num) hx6
  have hc6r : (2488642801/2500000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4982744683/5000000000) := cos_encl2 _ (12685/2048) (isub (2488642801/2500000000) (4982744683/5000000000) (imul_nn (4979970057/5000000000) (1245015057/1250000000) pt107.1 hd6.1 (by norm_num)) (imul_nx (-536891/1000000000) (536891/1000000000) pt107.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-952125479/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-832235589/10000000000) := sin_encl2 _ (12685/2048) (iadd (-952125479/10000000000) (-832235589/10000000000) (imul_py (-223047153/2500000000) (-111521557/1250000000) pt107.2 hd6.1 (by norm_num)) (imul_px (-59936867/10000000000) (59936867/10000000000) pt107.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (2488642801/2500000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (4982744683/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-952125479/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-832235589/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (435496203/1250000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (109759079/312500000) := imul_nn (435496203/1250000000) (109759079/312500000) hp6 hc6 (by norm_num)
  have hi6 : (-83893053/2500000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-145635781/5000000000) := imul_px (-83893053/2500000000) (-145635781/5000000000) hp6 hs6 (by norm_num)
  have hS6 : (2456044811/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (1314695531/5000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (269089/400000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (57433747/2500000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (5364695/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (2702817/8388608) := rpow_mid 7 (by norm_num) rp189 rp190 h1 h2
  have hx7r : (27844028322819109111/1024000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (27857163216351352413/1024000000000000000) := imul_nn (27844028322819109111/1024000000000000000) (27857163216351352413/1024000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (269793/131072) (271519/131072) hx7r (by norm_num)
  have hd7 := dtrig _ (4229/2048) (863/131072) (by norm_num) hx7
  have hc7r : (-4800757077/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-585590451/1250000000) := cos_encl2 _ (4229/2048) (isub (-4800757077/10000000000) (-585590451/1250000000) (imul_py (-948558349/2000000000) (-237134447/500000000) pt110.1 hd7.1 (by norm_num)) (imul_px (-14491333/2500000000) (14491333/2500000000) pt110.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (4386163431/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (4417486181/5000000000) := sin_encl2 _ (4229/2048) (iadd (4386163431/5000000000) (4417486181/5000000000) (imul_nn (4401777099/5000000000) (4401872513/5000000000) pt110.2 hd7.1 (by norm_num)) (imul_nx (-3903417/1250000000) (3903417/1250000000) pt110.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-4800757077/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-585590451/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (4386163431/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (4417486181/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-48337757/312500000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-748995343/5000000000) := imul_px (-48337757/312500000) (-748995343/5000000000) hp7 hc7 (by norm_num)
  have hi7 : (2805045727/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (2846635997/10000000000) := imul_nn (2805045727/10000000000) (2846635997/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (909236587/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (141425047/1250000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (351471619/1250000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (615274197/2000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (1240239/4194304) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (2500711/8388608) := rpow_mid 8 (by norm_num) rp191 rp192 h1 h2
  have hx8r : (29754729019883394409/1024000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (119075061001263470201/4096000000000000000) := imul_nn (29754729019883394409/1024000000000000000) (119075061001263470201/4096000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (2057625/524288) (2064999/524288) hx8r (by norm_num)
  have hd8 := dtrig _ (2013/512) (3687/524288) (by norm_num) hx8
  have hc8r : (-7088069601/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-873497641/1250000000) := cos_encl2 _ (2013/512) (isub (-7088069601/10000000000) (-873497641/1250000000) (imul_py (-3519056191/5000000000) (-7037938347/10000000000) pt113.1 hd8.1 (by norm_num)) (imul_nx (-49957219/10000000000) (49957219/10000000000) pt113.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-894170643/1250000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7054199917/10000000000) := sin_encl2 _ (2013/512) (iadd (-894170643/1250000000) (-7054199917/10000000000) (imul_py (-7103870361/10000000000) (-71036947/100000000) pt113.2 hd8.1 (by norm_num)) (imul_nx (-49494783/10000000000) (49494783/10000000000) pt113.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-7088069601/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-873497641/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-894170643/1250000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-7054199917/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-2113010123/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-16143111/78125000) := imul_px (-2113010123/10000000000) (-16143111/78125000) hp8 hc8 (by norm_num)
  have hi8 : (-1066237623/5000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-52147471/250000000) := imul_px (-1066237623/5000000000) (-52147471/250000000) hp8 hs8 (by norm_num)
  have hS8 : (-37617923/312500000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-116864729/1250000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (339648853/5000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (198094429/2000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (2315065/8388608) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (2335023/8388608) := rpow_mid 9 (by norm_num) rp193 rp194 h1 h2
  have hx9r : (7860021619272644689/256000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (125819670972054987193/4096000000000000000) := imul_nn (7860021619272644689/256000000000000000) (125819670972054987193/4096000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (1460225/262144) (1464063/262144) hx9r (by norm_num)
  have hd9 := dtrig _ (11423/2048) (1919/262144) (by norm_num) hx9
  have hc9r : (3782443043/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (119687947/156250000) := cos_encl2 _ (11423/2048) (isub (3782443043/5000000000) (119687947/156250000) (imul_nn (47577221/62500000) (3806279667/5000000000) pt116.1 hd9.1 (by norm_num)) (imul_nx (-23734637/5000000000) (23734637/5000000000) pt116.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-1635060611/2500000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6428614673/10000000000) := sin_encl2 _ (11423/2048) (iadd (-1635060611/2500000000) (-6428614673/10000000000) (imul_py (-6484515433/10000000000) (-1621085421/2500000000) pt116.2 hd9.1 (by norm_num)) (imul_px (-55727011/10000000000) (55727011/10000000000) pt116.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (3782443043/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (119687947/156250000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-1635060611/2500000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-6428614673/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (260967061/1250000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (3331591/15625000) := imul_nn (260967061/1250000000) (3331591/15625000) hp9 hc9 (by norm_num)
  have hi9 : (-910259279/5000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-1774151423/10000000000) := imul_px (-910259279/5000000000) (-1774151423/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (110495369/1250000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (149662551/1250000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-285305213/2500000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-391839639/5000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (4352935/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (4392269/16777216) := rpow_mid 10 (by norm_num) rp195 rp196 h1 h2
  have hx10r : (3294769009563841099/102400000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (65926465090084567347/2048000000000000000) := imul_nn (3294769009563841099/102400000000000000) (65926465090084567347/2048000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (796333/1048576) (812371/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (1571/2048) (8019/1048576) (by norm_num) hx10
  have hc10r : (3573023661/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (3626205967/5000000000) := cos_encl2 _ (1571/2048) (isub (3573023661/5000000000) (3626205967/5000000000) (imul_nn (1439824873/2000000000) (7199334891/10000000000) pt119.1 hd10.1 (by norm_num)) (imul_px (-53077043/10000000000) (53077043/10000000000) pt119.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (1721292661/2500000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (6995487633/10000000000) := sin_encl2 _ (1571/2048) (iadd (1721292661/2500000000) (6995487633/10000000000) (imul_nn (6940227661/10000000000) (867553827/1250000000) pt119.2 hd10.1 (by norm_num)) (imul_px (-55057017/10000000000) (55057017/10000000000) pt119.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (3573023661/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (3626205967/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (1721292661/2500000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (6995487633/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (1854078739/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (1898678787/10000000000) := imul_nn (1854078739/10000000000) (1898678787/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (1786392943/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (1831416099/10000000000) := imul_nn (1786392943/10000000000) (1831416099/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (2738041691/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (619195839/2000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (645172091/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (1047736821/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (4116505/16777216) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4155249/16777216) := rpow_mid 11 (by norm_num) rp197 rp198 h1 h2
  have hx11r : (17155741729229241553/512000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (137310677006304197169/4096000000000000000) := imul_nn (17155741729229241553/512000000000000000) (137310677006304197169/4096000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (1096311/524288) (1104777/524288) hx11r (by norm_num)
  have hd11 := dtrig _ (4299/2048) (4233/524288) (by norm_num) hx11
  have hc11r : (-102212039/200000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2485489171/5000000000) := cos_encl2 _ (4299/2048) (isub (-102212039/200000000) (-2485489171/5000000000) (imul_py (-630109037/1250000000) (-1260176999/2500000000) pt122.1 hd11.1 (by norm_num)) (imul_px (-34864827/5000000000) (34864827/5000000000) pt122.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (4297773467/5000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1735445297/2000000000) := sin_encl2 _ (4299/2048) (iadd (4297773467/5000000000) (1735445297/2000000000) (imul_nn (8636245963/10000000000) (269891483/312500000) pt122.2 hd11.1 (by norm_num)) (imul_nx (-40699029/10000000000) (40699029/10000000000) pt122.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-102212039/200000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-2485489171/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (4297773467/5000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (1735445297/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-50630149/400000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-243938651/2000000000) := imul_px (-50630149/400000000) (-243938651/2000000000) hp11 hc11 (by norm_num)
  have hi11 : (105451381/500000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (1074553629/5000000000) := imul_nn (105451381/500000000) (1074553629/5000000000) hp11 hs11 (by norm_num)
  have hS11 : (736143983/5000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (93814297/500000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (2754199711/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (3196844079/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (977973/4194304) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (3950053/16777216) := rpow_mid 12 (by norm_num) rp199 rp200 h1 h2
  have hx12r : (35556529251803084467/1024000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (142293209486861379859/4096000000000000000) := imul_nn (35556529251803084467/1024000000000000000) (142293209486861379859/4096000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (1733939/524288) (1742541/524288) hx12r (by norm_num)
  have hd12 := dtrig _ (3395/1024) (4301/524288) (by norm_num) hx12
  have hc12r : (-1972694513/2000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1966952623/2000000000) := cos_encl2 _ (3395/1024) (isub (-1972694513/2000000000) (-1966952623/2000000000) (imul_py (-9849283549/10000000000) (-9848952131/10000000000) pt125.1 hd12.1 (by norm_num)) (imul_nx (-1773627/1250000000) (1773627/1250000000) pt125.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-452606707/2500000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1648771303/10000000000) := sin_encl2 _ (3395/1024) (iadd (-452606707/2500000000) (-1648771303/10000000000) (imul_py (-864814083/5000000000) (-345913993/2000000000) pt125.2 hd12.1 (by norm_num)) (imul_nx (-40399331/5000000000) (40399331/5000000000) pt125.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-1972694513/2000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-1966952623/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-452606707/2500000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-1648771303/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-464454167/2000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-143321347/625000000) := imul_px (-464454167/2000000000) (-143321347/625000000) hp12 hc12 (by norm_num)
  have hi12 : (-426249619/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-96109737/2500000000) := imul_px (-426249619/10000000000) (-96109737/2500000000) hp12 hs12 (by norm_num)
  have hS12 : (-849982869/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-104213903/2500000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (581987523/2500000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (2812405131/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (933165/4194304) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (942563/4194304) := rpow_mid 13 (by norm_num) rp201 rp202 h1 h2
  have hx13r : (36701860355903711091/1024000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (14687669505637112909/409600000000000000) := imul_nn (36701860355903711091/1024000000000000000) (14687669505637112909/409600000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (4640489/1048576) (4658455/1048576) hx13r (by norm_num)
  have hd13 := dtrig _ (9081/2048) (8983/1048576) (by norm_num) hx13
  have hc13r : (-2829653581/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2664808357/10000000000) := cos_encl2 _ (9081/2048) (isub (-2829653581/10000000000) (-2664808357/10000000000) (imul_py (-85852543/312500000) (-1373590281/5000000000) pt128.1 hd13.1 (by norm_num)) (imul_nx (-16474441/2000000000) (16474441/2000000000) pt128.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-4819377507/5000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9591331047/10000000000) := sin_encl2 _ (9081/2048) (iadd (-4819377507/5000000000) (-9591331047/10000000000) (imul_py (-9615219449/10000000000) (-2403716653/2500000000) pt128.2 hd13.1 (by norm_num)) (imul_nx (-4707113/2000000000) (4707113/2000000000) pt128.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-2829653581/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-2664808357/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-4819377507/5000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-9591331047/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-25435703/400000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-118575377/2000000000) := imul_px (-25435703/400000000) (-118575377/2000000000) hp13 hc13 (by norm_num)
  have hi13 : (-1083032351/5000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-1066958241/5000000000) := imul_px (-1083032351/5000000000) (-1066958241/5000000000) hp13 hs13 (by norm_num)
  have hS13 : (-371468861/2500000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-1009732497/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (16188539/1000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (678488649/10000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (1787023/8388608) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (1805543/8388608) := rpow_mid 14 (by norm_num) rp203 rp204 h1 h2
  have hx14r : (472028391618141311/12800000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (18890042483226213997/512000000000000000) := imul_nn (472028391618141311/12800000000000000) (18890042483226213997/512000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (5726575/1048576) (5745297/1048576) hx14r (by norm_num)
  have hd14 := dtrig _ (11203/2048) (9361/1048576) (by norm_num) hx14
  have hc14r : (6808323183/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (867285179/1250000000) := cos_encl2 _ (11203/2048) (isub (6808323183/10000000000) (867285179/1250000000) (imul_nn (3436582679/5000000000) (6873439257/10000000000) pt131.1 hd14.1 (by norm_num)) (imul_nx (-2593687/400000000) (2593687/400000000) pt131.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-58597461/80000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7201670057/10000000000) := sin_encl2 _ (11203/2048) (iadd (-58597461/80000000) (-7201670057/10000000000) (imul_py (-7263321059/10000000000) (-7263031623/10000000000) pt131.2 hd14.1 (by norm_num)) (imul_px (-30680783/5000000000) (30680783/5000000000) pt131.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (6808323183/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (867285179/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-58597461/80000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-7201670057/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (362593833/2500000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (746689169/5000000000) := imul_nn (362593833/2500000000) (746689169/5000000000) hp14 hc14 (by norm_num)
  have hi14 : (-394136591/2500000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-306833983/2000000000) := imul_px (-394136591/2500000000) (-306833983/2000000000) hp14 hs14 (by norm_num)
  have hS14 : (-2218757/625000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (483645841/10000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-707330487/5000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (-427840633/5000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (3432445/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (433619/2097152) := rpow_mid 15 (by norm_num) rp205 rp206 h1 h2
  have hx15r : (38749490327558086739/1024000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (605746401038152517/16000000000000000) := imul_nn (38749490327558086739/1024000000000000000) (605746401038152517/16000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 6 (148595/1048576) (167821/1048576) hx15r (by norm_num)
  have hd15 := dtrig _ (309/2048) (9613/1048576) (by norm_num) hx15
  have hc15r : (493609921/500000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (4950086601/5000000000) := cos_encl2 _ (309/2048) (isub (493609921/500000000) (4950086601/5000000000) (imul_nn (4942989041/5000000000) (494319677/500000000) pt134.1 hd15.1 (by norm_num)) (imul_px (-6889831/5000000000) (6889831/5000000000) pt134.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (1412372747/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (398426581/2500000000) := sin_encl2 _ (309/2048) (iadd (1412372747/10000000000) (398426581/2500000000) (imul_nn (1503007953/10000000000) (751535559/5000000000) pt134.2 hd15.1 (by norm_num)) (imul_px (-45317603/5000000000) (45317603/5000000000) pt134.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (493609921/500000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (4950086601/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (1412372747/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (398426581/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (1009874883/5000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (409403153/2000000000) := imul_nn (1009874883/5000000000) (409403153/2000000000) hp15 hc15 (by norm_num)
  have hi15 : (288956867/10000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (329523727/10000000000) := imul_nn (288956867/10000000000) (329523727/10000000000) hp15 hs15 (by norm_num)
  have hS15 : (992124827/5000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (1265330803/5000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-1125704107/10000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-526157539/10000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (3305069/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (417633/2097152) := rpow_mid 16 (by norm_num) rp207 rp208 h1 h2
  have hx16r : (19836486013257795089/512000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (39691687000416957447/1024000000000000000) := imul_nn (19836486013257795089/512000000000000000) (39691687000416957447/1024000000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (1094735/1048576) (1114033/1048576) hx16r (by norm_num)
  have hd16 := dtrig _ (2157/2048) (9649/1048576) (by norm_num) hx16
  have hc16r : (973510737/2000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1256924519/2500000000) := cos_encl2 _ (2157/2048) (isub (973510737/2000000000) (1256924519/2500000000) (imul_nn (247376057/500000000) (4947730621/10000000000) pt137.1 hd16.1 (by norm_num)) (imul_px (-15993491/2000000000) (15993491/2000000000) pt137.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (8644325223/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (349430049/400000000) := sin_encl2 _ (2157/2048) (iadd (8644325223/10000000000) (349430049/400000000) (imul_nn (4344927129/5000000000) (869022219/1000000000) pt137.2 hd16.1 (by norm_num)) (imul_px (-9105807/2000000000) (9105807/2000000000) pt137.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (973510737/2000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (1256924519/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (8644325223/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (349430049/400000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (95889573/1000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (1001230541/10000000000) := imul_nn (95889573/1000000000) (1001230541/10000000000) hp16 hc16 (by norm_num)
  have hi16 : (26607971/156250000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (21745789/125000000) := imul_nn (26607971/156250000) (21745789/125000000) hp16 hs16 (by norm_num)
  have hS16 : (367893173/1250000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (3531892147/10000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (577206037/10000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (1213505581/10000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (1594863/8388608) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (3225229/16777216) := rpow_mid 17 (by norm_num) rp209 rp210 h1 h2
  have hx17r : (10135112435021736071/256000000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (162238295720742347193/4096000000000000000) := imul_nn (10135112435021736071/256000000000000000) (162238295720742347193/4096000000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (1982779/1048576) (2002629/1048576) hx17r (by norm_num)
  have hd17 := dtrig _ (973/512) (9925/1048576) (by norm_num) hx17
  have hc17r : (-332614931/1000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3146889519/10000000000) := cos_encl2 _ (973/512) (isub (-332614931/1000000000) (-3146889519/10000000000) (imul_py (-3236591907/10000000000) (-1618223461/5000000000) pt140.1 hd17.1 (by norm_num)) (imul_px (-89557403/10000000000) (89557403/10000000000) pt140.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (9430678417/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (9492372353/10000000000) := sin_encl2 _ (973/512) (iadd (9430678417/10000000000) (9492372353/10000000000) (imul_nn (1182664183/1250000000) (4730868653/5000000000) pt140.2 hd17.1 (by norm_num)) (imul_nx (-30635047/10000000000) (30635047/10000000000) pt140.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (-332614931/1000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-3146889519/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (9430678417/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (9492372353/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (-639414383/10000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-119658891/2000000000) := imul_px (-639414383/10000000000) (-119658891/2000000000) hp17 hc17 (by norm_num)
  have hi17 : (1792984017/10000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (912400323/5000000000) := imul_nn (1792984017/10000000000) (912400323/5000000000) hp17 hs17 (by norm_num)
  have hS17 : (2303731001/10000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (733399423/2500000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (1185095027/5000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (3038306227/10000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (3084667/16777216) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (3119697/16777216) := rpow_mid 18 (by norm_num) rp211 rp212 h1 h2
  have hx18r : (5169791185465345027/128000000000000000) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (8275567898622967339/204800000000000000) := imul_nn (5169791185465345027/128000000000000000) (8275567898622967339/204800000000000000) hT hL18 (by norm_num)
  have hx18 := ared 6 (705035/262144) (710133/262144) hx18r (by norm_num)
  have hd18 := dtrig _ (691/256) (2549/262144) (by norm_num) hx18
  have hc18r : (-2269751351/2500000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2248831717/2500000000) := cos_encl2 _ (691/256) (isub (-2269751351/2500000000) (-2248831717/2500000000) (imul_py (-9037379757/10000000000) (-1807390503/2000000000) pt143.1 hd18.1 (by norm_num)) (imul_px (-41625647/10000000000) (41625647/10000000000) pt143.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18r : (262048859/625000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (4368737/10000000) := sin_encl2 _ (691/256) (iadd (262048859/625000000) (4368737/10000000) (imul_nn (4280658183/10000000000) (4280860561/10000000000) pt143.2 hd18.1 (by norm_num)) (imul_nx (-87876439/10000000000) (87876439/10000000000) pt143.1 hd18.2 (by norm_num)) (by norm_num))
  have hc18 : (-2269751351/2500000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-2248831717/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc18r; exact hc18r
  have hs18 : (262048859/625000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (4368737/10000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs18r; exact hs18r
  have hr18 : (-337645363/2000000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-826942561/5000000000) := imul_px (-337645363/2000000000) (-826942561/5000000000) hp18 hc18 (by norm_num)
  have hi18 : (770886867/10000000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (812359793/10000000000) := imul_nn (770886867/10000000000) (812359793/10000000000) hp18 hs18 (by norm_num)
  have hS18 : (307752093/5000000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (127971257/1000000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (3141076921/10000000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (192533301/500000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (747119/4194304) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (3023053/16777216) := rpow_mid 19 (by norm_num) rp213 rp214 h1 h2
  have hx19r : (42131977352879125191/1024000000000000000) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (21075926158007395171/512000000000000000) := imul_nn (42131977352879125191/1024000000000000000) (21075926158007395171/512000000000000000) hT hL19 (by norm_num)
  have hx19 := ared 6 (1806351/524288) (1816561/524288) hx19r (by norm_num)
  have hd19 := dtrig _ (1769/512) (5105/524288) (by norm_num) hx19
  have hc19r : (-954267177/1000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-592635473/625000000) := cos_encl2 _ (1769/512) (isub (-954267177/1000000000) (-592635473/625000000) (imul_py (-4756322571/5000000000) (-2378048549/2500000000) pt146.1 hd19.1 (by norm_num)) (imul_nx (-7506657/2500000000) (7506657/2500000000) pt146.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19r : (-3176385849/10000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2990990129/10000000000) := sin_encl2 _ (1769/512) (iadd (-3176385849/10000000000) (-2990990129/10000000000) (imul_py (-1541880541/5000000000) (-192725931/625000000) pt146.2 hd19.1 (by norm_num)) (imul_nx (-92624767/10000000000) (92624767/10000000000) pt146.1 hd19.2 (by norm_num)) (by norm_num))
  have hc19 : (-954267177/1000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-592635473/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc19r; exact hc19r
  have hs19 : (-3176385849/10000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-2990990129/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs19r; exact hs19r
  have hr19 : (-1719474943/10000000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-84451527/500000000) := imul_px (-1719474943/10000000000) (-84451527/500000000) hp19 hc19 (by norm_num)
  have hi19 : (-114469323/2000000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-532776249/10000000000) := imul_px (-114469323/2000000000) (-532776249/10000000000) hp19 hs19 (by norm_num)
  have hS19 : (-1103970757/10000000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (-40931797/1000000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (1284365153/5000000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (3317889771/10000000000) := SI_step 18 hI18 hi19 (by norm_num)
  have hL20 := logb20
  have hp20 : (2899995/16777216) ≤ (((20:ℕ)):ℝ)^(-σ) ∧ (((20:ℕ)):ℝ)^(-σ) ≤ (2934135/16777216) := rpow_mid 20 (by norm_num) rp215 rp216 h1 h2
  have hx20r : (42865933102270578141/1024000000000000000) ≤ t * Real.log (((20:ℕ)):ℝ) ∧ t * Real.log (((20:ℕ)):ℝ) ≤ (171544617180573494281/4096000000000000000) := imul_nn (42865933102270578141/1024000000000000000) (171544617180573494281/4096000000000000000) hT hL20 (by norm_num)
  have hx20 := ared 6 (4364009/1048576) (4385047/1048576) hx20r (by norm_num)
  have hd20 := dtrig _ (267/64) (10519/1048576) (by norm_num) hx20
  have hc20r : (-1046356787/2000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-202379701/400000000) := cos_encl2 _ (267/64) (isub (-1046356787/2000000000) (-202379701/400000000) (imul_py (-1286441923/2500000000) (-160797149/312500000) pt149.1 hd20.1 (by norm_num)) (imul_nx (-86016243/10000000000) (86016243/10000000000) pt149.2 hd20.2 (by norm_num)) (by norm_num))
  have hs20r : (-4313031961/5000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4261195439/5000000000) := sin_encl2 _ (267/64) (iadd (-4313031961/5000000000) (-4261195439/5000000000) (imul_py (-8574443123/10000000000) (-8574011677/10000000000) pt149.2 hd20.1 (by norm_num)) (imul_nx (-51620799/10000000000) (51620799/10000000000) pt149.1 hd20.2 (by norm_num)) (by norm_num))
  have hc20 : (-1046356787/2000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ≤ (-202379701/400000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc20r; exact hc20r
  have hs20 : (-4313031961/5000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ≤ (-4261195439/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs20r; exact hs20r
  have hr20 : (-914976619/10000000000) ≤ rr 20 σ t ∧ rr 20 σ t ≤ (-87454933/1000000000) := imul_px (-914976619/10000000000) (-87454933/1000000000) hp20 hc20 (by norm_num)
  have hi20 : (-1508595709/10000000000) ≤ ii 20 σ t ∧ ii 20 σ t ≤ (-736561147/5000000000) := imul_px (-1508595709/10000000000) (-736561147/5000000000) hp20 hs20 (by norm_num)
  have hS20 : (-126184211/625000000) ≤ SR 20 σ t ∧ SR 20 σ t ≤ (-12838673/100000000) := SR_step 19 hS19 hr20 (by norm_num)
  have hI20 : (1060134597/10000000000) ≤ SI 20 σ t ∧ SI 20 σ t ≤ (1844767477/10000000000) := SI_step 19 hI19 hi20 (by norm_num)
  have hL21 := logb21
  have hp21 : (352283/2097152) ≤ (((21:ℕ)):ℝ)^(-σ) ∧ (((21:ℕ)):ℝ)^(-σ) ≤ (1425993/8388608) := rpow_mid 21 (by norm_num) rp217 rp218 h1 h2
  have hx21r : (43564071561370980629/1024000000000000000) ≤ t * Real.log (((21:ℕ)):ℝ) ∧ t * Real.log (((21:ℕ)):ℝ) ≤ (1089615552196298351/25600000000000000) := imul_nn (43564071561370980629/1024000000000000000) (1089615552196298351/25600000000000000) hT hL21 (by norm_num)
  have hx21 := ared 6 (5079221/1048576) (5100363/1048576) hx21r (by norm_num)
  have hd21 := dtrig _ (9941/2048) (10571/1048576) (by norm_num) hx21
  have hc21r : (65577257/500000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (302244857/2000000000) := cos_encl2 _ (9941/2048) (isub (65577257/500000000) (302244857/2000000000) (imul_nn (28226977/200000000) (56456823/400000000) pt152.1 hd21.1 (by norm_num)) (imul_nx (-9980371/1000000000) (9980371/1000000000) pt152.2 hd21.2 (by norm_num)) (by norm_num))
  have hs21r : (-396564899/400000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4942580757/5000000000) := sin_encl2 _ (9941/2048) (iadd (-396564899/400000000) (-4942580757/5000000000) (imul_py (-9899893533/10000000000) (-1237423807/1250000000) pt152.2 hd21.1 (by norm_num)) (imul_px (-7114471/5000000000) (7114471/5000000000) pt152.1 hd21.2 (by norm_num)) (by norm_num))
  have hc21 : (65577257/500000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ≤ (302244857/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc21r; exact hc21r
  have hs21 : (-396564899/400000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ≤ (-4942580757/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs21r; exact hs21r
  have hr21 : (220315483/10000000000) ≤ rr 21 σ t ∧ rr 21 σ t ≤ (256895453/10000000000) := imul_nn (220315483/10000000000) (256895453/10000000000) hp21 hc21 (by norm_num)
  have hi21 : (-842658833/5000000000) ≤ ii 21 σ t ∧ ii 21 σ t ≤ (-166052549/1000000000) := imul_px (-842658833/5000000000) (-166052549/1000000000) hp21 hs21 (by norm_num)
  have hS21 : (-1798631893/10000000000) ≤ SR 21 σ t ∧ SR 21 σ t ≤ (-1026971847/10000000000) := SR_step 20 hS20 hr21 (by norm_num)
  have hI21 : (-625183069/10000000000) ≤ SI 21 σ t ∧ SI 21 σ t ≤ (184241987/10000000000) := SI_step 20 hI20 hi21 (by norm_num)
  have hL22 := logb22
  have hp22 : (1371241/8388608) ≤ (((22:ℕ)):ℝ)^(-σ) ∧ (((22:ℕ)):ℝ)^(-σ) ≤ (2775801/16777216) := rpow_mid 22 (by norm_num) rp219 rp220 h1 h2
  have hx22r : (44229726465090650257/1024000000000000000) ≤ t * Real.log (((22:ℕ)):ℝ) ∧ t * Real.log (((22:ℕ)):ℝ) ≤ (177002364006708614019/4096000000000000000) := imul_nn (44229726465090650257/1024000000000000000) (177002364006708614019/4096000000000000000) hT hL22 (by norm_num)
  have hx22 := ared 6 (5760851/1048576) (5782701/1048576) hx22r (by norm_num)
  have hd22 := dtrig _ (11273/2048) (10925/1048576) (by norm_num) hx22
  have hc22r : (7044063779/10000000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1797704677/2500000000) := cos_encl2 _ (11273/2048) (isub (7044063779/10000000000) (1797704677/2500000000) (imul_nn (3558624041/5000000000) (1423526881/2000000000) pt155.1 hd22.1 (by norm_num)) (imul_nx (-73184303/10000000000) (73184303/10000000000) pt155.2 hd22.2 (by norm_num)) (by norm_num))
  have hs22r : (-7098350379/10000000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-34748267/50000000) := sin_encl2 _ (11273/2048) (iadd (-7098350379/10000000000) (-34748267/50000000) (imul_py (-1404838503/2000000000) (-109747051/156250000) pt155.2 hd22.1 (by norm_num)) (imul_px (-9269733/1250000000) (9269733/1250000000) pt155.1 hd22.2 (by norm_num)) (by norm_num))
  have hc22 : (7044063779/10000000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ≤ (1797704677/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc22r; exact hc22r
  have hs22 : (-7098350379/10000000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ≤ (-34748267/50000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs22r; exact hs22r
  have hr22 : (143931941/1250000000) ≤ rr 22 σ t ∧ rr 22 σ t ≤ (18589461/156250000) := imul_nn (143931941/1250000000) (18589461/156250000) hp22 hc22 (by norm_num)
  have hi22 : (-1174426561/10000000000) ≤ ii 22 σ t ∧ ii 22 σ t ≤ (-1136022767/10000000000) := imul_px (-1174426561/10000000000) (-1136022767/10000000000) hp22 hs22 (by norm_num)
  have hS22 : (-129435273/2000000000) ≤ SR 22 σ t ∧ SR 22 σ t ≤ (162753657/10000000000) := SR_step 21 hS21 hr22 (by norm_num)
  have hI22 : (-179960963/1000000000) ≤ SI 22 σ t ∧ SI 22 σ t ≤ (-47589039/500000000) := SI_step 21 hI21 hi22 (by norm_num)
  have hL23 := logb23
  have hp23 : (2671973/16777216) ≤ (((23:ℕ)):ℝ)^(-σ) ∧ (((23:ℕ)):ℝ)^(-σ) ≤ (1352453/8388608) := rpow_mid 23 (by norm_num) rp221 rp222 h1 h2
  have hx23r : (22432893367858349827/512000000000000000) ≤ t * Real.log (((23:ℕ)):ℝ) ∧ t * Real.log (((23:ℕ)):ℝ) ≤ (179547805286802281361/4096000000000000000) := imul_nn (22432893367858349827/512000000000000000) (179547805286802281361/4096000000000000000) hT hL23 (by norm_num)
  have hx23 := ared 6 (6412177/1048576) (6433903/1048576) hx23r (by norm_num)
  have hd23 := dtrig _ (12545/2048) (10863/1048576) (by norm_num) hx23
  have hc23r : (985911633/1000000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (61826157/62500000) := cos_encl2 _ (12545/2048) (isub (985911633/1000000000) (61826157/62500000) (imul_nn (4937692871/5000000000) (2468978927/2500000000) pt158.1 hd23.1 (by norm_num)) (imul_nx (-4067353/2500000000) (4067353/2500000000) pt158.2 hd23.2 (by norm_num)) (by norm_num))
  have hs23r : (-1672754431/10000000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-734022921/5000000000) := sin_encl2 _ (12545/2048) (iadd (-1672754431/10000000000) (-734022921/5000000000) (imul_py (-785221137/5000000000) (-1570357999/10000000000) pt158.2 hd23.1 (by norm_num)) (imul_px (-102312157/10000000000) (102312157/10000000000) pt158.1 hd23.2 (by norm_num)) (by norm_num))
  have hc23 : (985911633/1000000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ≤ (61826157/62500000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc23r; exact hc23r
  have hs23 : (-1672754431/10000000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ≤ (-734022921/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs23r; exact hs23r
  have hr23 : (1570182599/10000000000) ≤ rr 23 σ t ∧ rr 23 σ t ≤ (1594867163/10000000000) := imul_nn (1570182599/10000000000) (1594867163/10000000000) hp23 hc23 (by norm_num)
  have hi23 : (-269689769/10000000000) ≤ ii 23 σ t ∧ ii 23 σ t ≤ (-233803919/10000000000) := imul_px (-269689769/10000000000) (-233803919/10000000000) hp23 hs23 (by norm_num)
  have hS23 : (461503117/5000000000) ≤ SR 23 σ t ∧ SR 23 σ t ≤ (87881041/500000000) := SR_step 22 hS22 hr23 (by norm_num)
  have hI23 : (-2069299399/10000000000) ≤ SI 23 σ t ∧ SI 23 σ t ≤ (-1185584699/10000000000) := SI_step 22 hI22 hi23 (by norm_num)
  have hL24 := logb24
  have hp24 : (2606165/16777216) ≤ (((24:ℕ)):ℝ)^(-σ) ∧ (((24:ℕ)):ℝ)^(-σ) ≤ (1319363/8388608) := rpow_mid 24 (by norm_num) rp223 rp224 h1 h2
  have hx24r : (45474772258435237309/1024000000000000000) ≤ t * Real.log (((24:ℕ)):ℝ) ∧ t * Real.log (((24:ℕ)):ℝ) ≤ (181984896487265796709/4096000000000000000) := imul_nn (45474772258435237309/1024000000000000000) (181984896487265796709/4096000000000000000) hT hL24 (by norm_num)
  have hx24 := ared 7 (223559/524288) (234681/524288) hx24r (by norm_num)
  have hd24 := dtrig _ (895/2048) (5561/524288) (by norm_num) hx24
  have hc24r : (9014803403/10000000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (9105095917/10000000000) := cos_encl2 _ (895/2048) (isub (9014803403/10000000000) (9105095917/10000000000) (imul_nn (9059694833/10000000000) (9060204487/10000000000) pt161.1 hd24.1 (by norm_num)) (imul_px (-4489143/1000000000) (4489143/1000000000) pt161.2 hd24.2 (by norm_num)) (by norm_num))
  have hs24r : (1034000401/2500000000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (541054827/1250000000) := sin_encl2 _ (895/2048) (iadd (1034000401/2500000000) (541054827/1250000000) (imul_nn (4232101071/10000000000) (4232339149/10000000000) pt161.2 hd24.1 (by norm_num)) (imul_px (-96099467/10000000000) (96099467/10000000000) pt161.1 hd24.2 (by norm_num)) (by norm_num))
  have hc24 : (9014803403/10000000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ≤ (9105095917/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc24r; exact hc24r
  have hs24 : (1034000401/2500000000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ≤ (541054827/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs24r; exact hs24r
  have hr24 : (280071081/2000000000) ≤ rr 24 σ t ∧ rr 24 σ t ≤ (716026227/5000000000) := imul_nn (280071081/2000000000) (716026227/5000000000) hp24 hc24 (by norm_num)
  have hi24 : (321242291/5000000000) ≤ ii 24 σ t ∧ ii 24 σ t ≤ (680778237/10000000000) := imul_nn (321242291/5000000000) (680778237/10000000000) hp24 hs24 (by norm_num)
  have hS24 : (2323361639/10000000000) ≤ SR 24 σ t ∧ SR 24 σ t ≤ (1594836637/5000000000) := SR_step 23 hS23 hr24 (by norm_num)
  have hI24 : (-1426814817/10000000000) ≤ SI 24 σ t ∧ SI 24 σ t ≤ (-252403231/5000000000) := SI_step 23 hI23 hi24 (by norm_num)
  have hL25 := logb25
  have hp25 : (318071/2097152) ≤ (((25:ℕ)):ℝ)^(-σ) ∧ (((25:ℕ)):ℝ)^(-σ) ≤ (2576769/16777216) := rpow_mid 25 (by norm_num) rp225 rp226 h1 h2
  have hx25r : (5757361772253195763/128000000000000000) ≤ t * Real.log (((25:ℕ)):ℝ) ∧ t * Real.log (((25:ℕ)):ℝ) ≤ (184322486359479216037/4096000000000000000) := imul_nn (5757361772253195763/128000000000000000) (184322486359479216037/4096000000000000000) hT hL25 (by norm_num)
  have hx25 := ared 7 (1045521/1048576) (1068015/1048576) hx25r (by norm_num)
  have hd25 := dtrig _ (129/128) (11247/1048576) (by norm_num) hx25
  have hc25r : (2623052973/5000000000) ≤ Real.cos (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (2713912443/5000000000) := cos_encl2 _ (129/128) (isub (2623052973/5000000000) (2713912443/5000000000) (imul_nn (5336811911/10000000000) (5337118921/10000000000) pt164.1 hd25.1 (by norm_num)) (imul_px (-18141193/2000000000) (18141193/2000000000) pt164.2 hd25.2 (by norm_num)) (by norm_num))
  have hs25r : (8398931481/10000000000) ≤ Real.sin (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (8513909547/10000000000) := sin_encl2 _ (129/128) (iadd (8398931481/10000000000) (8513909547/10000000000) (imul_nn (4228088643/5000000000) (4228331871/5000000000) pt164.2 hd25.1 (by norm_num)) (imul_px (-11449161/2000000000) (11449161/2000000000) pt164.1 hd25.2 (by norm_num)) (by norm_num))
  have hc25 : (2623052973/5000000000) ≤ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ≤ (2713912443/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc25r; exact hc25r
  have hs25 : (8398931481/10000000000) ≤ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ≤ (8513909547/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs25r; exact hs25r
  have hr25 : (795666773/10000000000) ≤ rr 25 σ t ∧ rr 25 σ t ≤ (833645517/10000000000) := imul_nn (795666773/10000000000) (833645517/10000000000) hp25 hc25 (by norm_num)
  have hi25 : (636924871/5000000000) ≤ ii 25 σ t ∧ ii 25 σ t ≤ (1307629239/10000000000) := imul_nn (636924871/5000000000) (1307629239/10000000000) hp25 hs25 (by norm_num)
  have hS25 : (779757103/2500000000) ≤ SR 25 σ t ∧ SR 25 σ t ≤ (4023318791/10000000000) := SR_step 24 hS24 hr25 (by norm_num)
  have hI25 : (-6118603/400000000) ≤ SI 25 σ t ∧ SI 25 σ t ≤ (802822777/10000000000) := SI_step 24 hI24 hi25 (by norm_num)
  have hL26 := logb26
  have hp26 : (1243379/8388608) ≤ (((26:ℕ)):ℝ)^(-σ) ∧ (((26:ℕ)):ℝ)^(-σ) ≤ (1259307/8388608) := rpow_mid 26 (by norm_num) rp227 rp228 h1 h2
  have hx26r : (46620103362535863933/1024000000000000000) ≤ t * Real.log (((26:ℕ)):ℝ) ∧ t * Real.log (((26:ℕ)):ℝ) ≤ (186568382056775603203/4096000000000000000) := imul_nn (46620103362535863933/1024000000000000000) (186568382056775603203/4096000000000000000) hT hL26 (by norm_num)
  have hx26 := ared 7 (1619729/1048576) (1642735/1048576) hx26r (by norm_num)
  have hd26 := dtrig _ (1593/1024) (11503/1048576) (by norm_num) hx26
  have hc26r : (8323833/2000000000) ≤ Real.cos (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (52201093/2000000000) := cos_encl2 _ (1593/1024) (isub (8323833/2000000000) (52201093/2000000000) (imul_nn (75653881/5000000000) (37829217/2500000000) pt167.1 hd26.1 (by norm_num)) (imul_px (-109688597/10000000000) (109688597/10000000000) pt167.2 hd26.2 (by norm_num)) (by norm_num))
  have hs26r : (9996593481/10000000000) ≤ Real.sin (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (10000515059/10000000000) := sin_encl2 _ (1593/1024) (iadd (9996593481/10000000000) (10000515059/10000000000) (imul_nn (1999650689/2000000000) (1999771019/2000000000) pt167.2 hd26.1 (by norm_num)) (imul_px (-414991/2500000000) (414991/2500000000) pt167.1 hd26.2 (by norm_num)) (by norm_num))
  have hc26 : (8323833/2000000000) ≤ Real.cos (t * Real.log (((26:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((26:ℕ)):ℝ)) ≤ (52201093/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc26r; exact hc26r
  have hs26 : (9996593481/10000000000) ≤ Real.sin (t * Real.log (((26:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((26:ℕ)):ℝ)) ≤ (10000515059/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs26r; exact hs26r
  have hr26 : (6168889/10000000000) ≤ rr 26 σ t ∧ rr 26 σ t ≤ (19591213/5000000000) := imul_nn (6168889/10000000000) (19591213/5000000000) hp26 hc26 (by norm_num)
  have hi26 : (29634367/200000000) ≤ ii 26 σ t ∧ ii 26 σ t ≤ (6005153/40000000) := imul_nn (29634367/200000000) (6005153/40000000) hp26 hs26 (by norm_num)
  have hS26 : (3125197301/10000000000) ≤ SR 26 σ t ∧ SR 26 σ t ≤ (4062501217/10000000000) := SR_step 25 hS25 hr26 (by norm_num)
  have hI26 : (53150131/400000000) ≤ SI 26 σ t ∧ SI 26 σ t ≤ (2304111027/10000000000) := SI_step 25 hI25 hi26 (by norm_num)
  have e1 := imul_py (-424499639/2500000000) (-1294027007/10000000000) hM hS26 (by norm_num)
  have e2 := imul_nn (18567510363/10000000000) (32211989683/10000000000) hT hI26 (by norm_num)
  have e3 := icmul (80195557/5000000000) (254685769/2500000000) (((26:ℕ)):ℝ) (by positivity) hr26 (by norm_num)
  have hPR : (17029902921/10000000000) ≤ PRe 26 σ t ∧ PRe 26 σ t ≤ (3992088219/1250000000) := iadd (17029902921/10000000000) (3992088219/1250000000) (iadd (16869511807/10000000000) (7729490669/2500000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (873407191/200000000) (5679467949/1000000000) hT hS26 (by norm_num)
  have f2 := imul_py (-481523203/5000000000) (-275093451/5000000000) hM hI26 (by norm_num)
  have f3 := icmul (385246771/100000000) (78066989/20000000) (((26:ℕ)):ℝ) (by positivity) hi26 (by norm_num)
  have hPI : (324190747/625000000) ≤ PIm 26 σ t ∧ PIm 26 σ t ≤ (4808262199/2500000000) := isub (324190747/625000000) (4808262199/2500000000) (isub (11055136613/2500000000) (7219715737/1250000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (149/256) ≤ σ ∧ σ ≤ (75/128) := ⟨h1, h2⟩
  have h2s : (21/128) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (11/64) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-1637703/1000000000) (-510861/2000000000) hM hr26 (by norm_num)
  have u2 := imul_nn (10352494077/5000000000) (20988346939/10000000000) hT hi26 (by norm_num)
  have hY := iadd (5172152781/2500000000) (10492896317/5000000000) u1 u2 (by norm_num)
  have v1 := imul_nn (86201789/10000000000) (547779117/10000000000) hT hr26 (by norm_num)
  have v2 := imul_py (-313745787/5000000000) (-153381001/2500000000) hM hi26 (by norm_num)
  have hYI := isub (699725793/10000000000) (1175270691/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-489807129/2000000000) (-301246643/1250000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-1956915836931/10000000000) (-1955034112929/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (22925491333/10000000000) (3003563881/1250000000) hT h2s (by norm_num)
  have g1 := imul_py (-7667670997/10000000000) (-1206038843/10000000000) hw hr26 (by norm_num)
  have g2 := imul_nn (3396912119/10000000000) (3607372131/10000000000) hwi hi26 (by norm_num)
  have hZ := iadd (-2135379439/5000000000) (300166661/1250000000) g1 g2 (by norm_num)
  have g3 := imul_nn (14142481/10000000000) (2942173/312500000) hwi hr26 (by norm_num)
  have g4 := imul_py (-293789475223/10000000000) (-9052531/312500) hw hi26 (by norm_num)
  have hZI := isub (289695134481/10000000000) (293883624759/10000000000) g3 g4 (by norm_num)
  have hPR2 : (3261659137/5000000000) ≤ PRe2 26 σ t ∧ PRe2 26 σ t ≤ (5400024193/2500000000) := PRe2_encl 26 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (1381981663/2500000000) ≤ PIm2 26 σ t ∧ PIm2 26 σ t ≤ (3965024119/2000000000) := PIm2_encl 26 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (3261659137/5000000000)^2 ≤ PRe2 26 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (1381981663/2500000000)^2 ≤ PIm2 26 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 26 σ t (149/256) (75/128) (57263/4096) (1259307/8388608) (3261659137/5000000000) (1381981663/2500000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp26.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile4 (σ t : ℝ) (h1 : (37/64) ≤ σ) (h2 : σ ≤ (149/256)) (h3 : (57263/4096) ≤ t) (h4 : t ≤ (114553/8192)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (57263/4096) ≤ t ∧ t ≤ (114553/8192) := ⟨h3, h4⟩
  have hM : (-27/64) ≤ σ - 1 ∧ σ - 1 ≤ (-107/256) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2801889/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (2809487/4194304) := rpow_mid 2 (by norm_num) rp96 rp97 h1 h2
  have hx2r : (19845843500175409341/2048000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (39701044487392608601/4096000000000000000) := imul_nn (19845843500175409341/2048000000000000000) (39701044487392608601/4096000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (111639/32768) (111721/32768) hx2r (by norm_num)
  have hd2 := dtrig _ (1745/512) (41/32768) (by norm_num) hx2
  have hc2r : (-2412497757/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9643390463/10000000000) := cos_encl2 _ (1745/512) (isub (-2412497757/2500000000) (-9643390463/10000000000) (imul_py (-4823347261/5000000000) (-9646686969/10000000000) pt229.1 hd2.1 (by norm_num)) (imul_nx (-1648253/5000000000) (1648253/5000000000) pt229.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-1323350981/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-262255961/1000000000) := sin_encl2 _ (1745/512) (iadd (-1323350981/5000000000) (-262255961/1000000000) (imul_py (-1317315909/5000000000) (-1317314877/5000000000) pt229.2 hd2.1 (by norm_num)) (imul_nx (-47149/39062500) (47149/39062500) pt229.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-2412497757/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-9643390463/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-1323350981/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-262255961/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-807986389/1250000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-1288400157/2000000000) := imul_px (-807986389/1250000000) (-1288400157/2000000000) hp2 hc2 (by norm_num)
  have hi2 : (-886425347/5000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-1751928549/10000000000) := imul_px (-886425347/5000000000) (-1751928549/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (442013611/1250000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (711599843/2000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-886425347/5000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-1751928549/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (4425785/8388608) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4444821/8388608) := rpow_mid 3 (by norm_num) rp99 rp100 h1 h2
  have hx3r : (31454917742974306907/2048000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (125849333503899842447/8192000000000000000) := imul_nn (31454917742974306907/2048000000000000000) (125849333503899842447/8192000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (2928121/1048576) (2932231/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (5723/2048) (2055/1048576) (by norm_num) hx3
  have hc3r : (-1882019703/2000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9396744883/10000000000) := cos_encl2 _ (5723/2048) (isub (-1882019703/2000000000) (-9396744883/10000000000) (imul_py (-9403430729/10000000000) (-9403412669/10000000000) pt230.1 hd3.1 (by norm_num)) (imul_px (-3333893/5000000000) (3333893/5000000000) pt230.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (3383841871/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (855176527/2500000000) := sin_encl2 _ (5723/2048) (iadd (3383841871/10000000000) (855176527/2500000000) (imul_nn (1701135361/5000000000) (3402277257/10000000000) pt230.2 hd3.1 (by norm_num)) (imul_nx (-18428851/10000000000) (18428851/10000000000) pt230.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-1882019703/2000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-9396744883/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (3383841871/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (855176527/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-4986072003/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-4957672661/10000000000) := imul_px (-4986072003/10000000000) (-4957672661/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (1785296987/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (1812508863/10000000000) := imul_nn (1785296987/10000000000) (1812508863/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (-289992623/2000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-699836723/5000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (12446293/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (30290157/5000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (1871725/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (3763779/8388608) := rpow_mid 4 (by norm_num) rp102 rp103 h1 h2
  have hx4r : (39691687000377445977/2048000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (7940208897473435567/409600000000000000) := imul_nn (39691687000377445977/2048000000000000000) (7940208897473435567/409600000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (556461/1048576) (561747/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (273/512) (2643/1048576) (by norm_num) hx4
  have hc4r : (13758391/16000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (8624645479/10000000000) := cos_encl2 _ (273/512) (isub (13758391/16000000) (8624645479/10000000000) (imul_nn (1076475781/1250000000) (4305916803/5000000000) pt231.1 hd4.1 (by norm_num)) (imul_px (-12811873/10000000000) (12811873/10000000000) pt231.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (2530610709/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (2552325437/5000000000) := sin_encl2 _ (273/512) (iadd (2530610709/5000000000) (2552325437/5000000000) (imul_nn (635366009/1250000000) (254147211/500000000) pt231.2 hd4.1 (by norm_num)) (imul_px (-10853327/5000000000) (10853327/5000000000) pt231.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (13758391/16000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (8624645479/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (2530610709/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (2552325437/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (959333941/2500000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (483710461/1250000000) := imul_nn (959333941/2500000000) (483710461/1250000000) hp4 hc4 (by norm_num)
  have hi4 : (1129295189/5000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (572585397/2500000000) := imul_nn (1129295189/5000000000) (572585397/2500000000) hp4 hs4 (by norm_num)
  have hS4 : (2387372649/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (1235005121/5000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (2271036671/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (1175460951/5000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (410939/1048576) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (413531/1048576) := rpow_mid 5 (by norm_num) rp105 rp106 h1 h2
  have hx5r : (92161243179660441921/4096000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (18436594118316540947/819200000000000000) := imul_nn (92161243179660441921/4096000000000000000) (18436594118316540947/819200000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3827915/1048576) (3833653/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (3741/1024) (2869/1048576) (by norm_num) hx5
  have hc5r : (-8732396231/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8705567169/10000000000) := cos_encl2 _ (3741/1024) (isub (-8732396231/10000000000) (-8705567169/10000000000) (imul_py (-8718998019/10000000000) (-8718965381/10000000000) pt232.1 hd5.1 (by norm_num)) (imul_nx (-3349553/2500000000) (3349553/2500000000) pt232.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-4920699203/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1218242229/2500000000) := sin_encl2 _ (3741/1024) (iadd (-4920699203/10000000000) (-1218242229/2500000000) (imul_py (-195873729/400000000) (-2448412447/5000000000) pt232.2 hd5.1 (by norm_num)) (imul_nx (-11927989/5000000000) (11927989/5000000000) pt232.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-8732396231/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-8705567169/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-4920699203/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-1218242229/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-215239319/625000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-1705864461/5000000000) := imul_px (-215239319/625000000) (-1705864461/5000000000) hp5 hc5 (by norm_num)
  have hi5 : (-388119061/2000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-1909726117/10000000000) := imul_px (-388119061/2000000000) (-1909726117/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (-211291291/2000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-23542967/250000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (165220683/5000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (88239157/2000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (5913047/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (5954583/16777216) := rpow_mid 6 (by norm_num) rp108 rp109 h1 h2
  have hx6r : (102601522486352629823/4096000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (41050284495716667317/1638400000000000000) := imul_nn (102601522486352629823/4096000000000000000) (41050284495716667317/1638400000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (6500795/1048576) (6507077/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (12703/2048) (3141/1048576) (by norm_num) hx6
  have hc6r : (4982561111/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9969987379/10000000000) := cos_encl2 _ (12703/2048) (isub (4982561111/5000000000) (9969987379/10000000000) (imul_nn (249188311/250000000) (9967577161/10000000000) pt233.1 hd6.1 (by norm_num)) (imul_nx (-1205109/5000000000) (1205109/5000000000) pt233.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-417236473/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-774753759/10000000000) := sin_encl2 _ (12703/2048) (iadd (-417236473/5000000000) (-774753759/10000000000) (imul_py (-402307579/5000000000) (-804611547/10000000000) pt233.2 hd6.1 (by norm_num)) (imul_px (-7464447/2500000000) (7464447/2500000000) pt233.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (4982561111/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (9969987379/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-417236473/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-774753759/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (1756079079/5000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (1769277971/5000000000) := imul_nn (1756079079/5000000000) (1769277971/5000000000) hp6 hc6 (by norm_num)
  have hi6 : (-29617181/1000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-273058139/10000000000) := imul_px (-29617181/1000000000) (-273058139/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (2455701703/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (1298418631/5000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (8567389/2500000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (84068823/5000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (5405629/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (170215/524288) := rpow_mid 7 (by norm_num) rp111 rp112 h1 h2
  have hx7r : (111428652865300904677/4096000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (55727461326208834203/2048000000000000000) := imul_nn (111428652865300904677/4096000000000000000) (55727461326208834203/2048000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (2172099/1048576) (2178877/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (4249/2048) (3389/1048576) (by norm_num) hx7
  have hc7r : (-2428420487/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4800210403/10000000000) := cos_encl2 _ (4249/2048) (isub (-2428420487/5000000000) (-4800210403/10000000000) (imul_py (-4828538299/10000000000) (-2414256539/5000000000) pt234.1 hd7.1 (by norm_num)) (imul_px (-1132107/400000000) (1132107/400000000) pt234.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (4370679029/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (8772615491/10000000000) := sin_encl2 _ (4249/2048) (iadd (4370679029/5000000000) (8772615491/10000000000) (imul_nn (1751392781/2000000000) (2189252411/2500000000) pt234.2 hd7.1 (by norm_num)) (imul_nx (-15605847/10000000000) (15605847/10000000000) pt234.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-2428420487/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-4800210403/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (4370679029/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (8772615491/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-788409411/5000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-773315327/5000000000) := imul_px (-788409411/5000000000) (-773315327/5000000000) hp7 hc7 (by norm_num)
  have hi7 : (2816470779/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (1424055811/5000000000) := imul_nn (2816470779/10000000000) (1424055811/5000000000) hp7 hs7 (by norm_num)
  have hS7 : (878882881/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (65637913/625000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (570148067/2000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (754062317/2500000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5001417/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (5042213/16777216) := rpow_mid 8 (by norm_num) rp114 rp115 h1 h2
  have hx8r : (119075061001158907963/4096000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (238206266924152320031/8192000000000000000) := imul_nn (119075061001158907963/4096000000000000000) (238206266924152320031/8192000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (4129623/1048576) (4137129/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (8073/2048) (3753/1048576) (by norm_num) hx8
  have hc8r : (-6990583943/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3469586961/5000000000) := cos_encl2 _ (8073/2048) (isub (-6990583943/10000000000) (-3469586961/5000000000) (imul_py (-6964901239/10000000000) (-3482428313/5000000000) pt235.1 hd8.1 (by norm_num)) (imul_nx (-1605169/625000000) (1605169/625000000) pt235.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-360029607/500000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1787672367/2500000000) := sin_encl2 _ (8073/2048) (iadd (-360029607/500000000) (-1787672367/2500000000) (imul_py (-1435132757/2000000000) (-7175617823/10000000000) pt235.2 hd8.1 (by norm_num)) (imul_nx (-4985671/2000000000) (4985671/2000000000) pt235.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-6990583943/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-3469586961/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-360029607/500000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-1787672367/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-525236327/2500000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-258577633/1250000000) := imul_px (-525236327/2500000000) (-258577633/1250000000) hp8 hc8 (by norm_num)
  have hi8 : (-541015257/2500000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-2131675473/10000000000) := imul_px (-541015257/2500000000) (-2131675473/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (-1222062427/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-127301807/1250000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (686679307/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (176914759/2000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (4670041/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (4710301/16777216) := rpow_mid 9 (by norm_num) rp117 rp118 h1 h2
  have hx9r : (31454917742987591923/1024000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (251698667007698076383/8192000000000000000) := imul_nn (31454917742987591923/1024000000000000000) (251698667007698076383/8192000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (2927917/524288) (2931923/524288) hx9r (by norm_num)
  have hd9 := dtrig _ (11445/2048) (2003/524288) (by norm_num) hx9
  have hc9r : (1531452173/2000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (7706236383/10000000000) := cos_encl2 _ (11445/2048) (isub (1531452173/2000000000) (7706236383/10000000000) (imul_nn (7681720593/10000000000) (1536355331/2000000000) pt236.1 hd9.1 (by norm_num)) (imul_nx (-1528733/625000000) (1528733/625000000) pt236.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-6431714939/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3186486499/5000000000) := sin_encl2 _ (11445/2048) (iadd (-6431714939/10000000000) (-3186486499/5000000000) (imul_py (-6402367331/10000000000) (-3201160303/5000000000) pt236.2 hd9.1 (by norm_num)) (imul_px (-3668451/1250000000) (3668451/1250000000) pt236.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (1531452173/2000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (7706236383/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-6431714939/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-3186486499/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (1065722769/5000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (2163570699/10000000000) := imul_nn (1065722769/5000000000) (2163570699/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (-1805741389/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-1773956131/10000000000) := imul_px (-1805741389/10000000000) (-1773956131/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (909383111/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (1145156243/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-559531041/5000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-13896599/156250000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (549033/2097152) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (4431953/16777216) := rpow_mid 10 (by norm_num) rp120 rp121 h1 h2
  have hx10r : (13185293018006445793/409600000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (131884015078924566357/4096000000000000000) := imul_nn (13185293018006445793/409600000000000000) (131884015078924566357/4096000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (811927/1048576) (820329/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (797/1024) (4201/1048576) (by norm_num) hx10
  have hc10r : (1418550577/2000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (142981329/200000000) := cos_encl2 _ (797/1024) (isub (1418550577/2000000000) (142981329/200000000) (imul_nn (1780220273/2500000000) (7120938243/10000000000) pt237.1 hd10.1 (by norm_num)) (imul_px (-28128207/10000000000) (28128207/10000000000) pt237.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (6992257577/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (7049372377/10000000000) := sin_encl2 _ (797/1024) (iadd (6992257577/10000000000) (7049372377/10000000000) (imul_nn (7020786803/10000000000) (7020843151/10000000000) pt237.2 hd10.1 (by norm_num)) (imul_px (-14264613/5000000000) (14264613/5000000000) pt237.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (1418550577/2000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (142981329/200000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (6992257577/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (7049372377/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (232109749/1250000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (944266513/5000000000) := imul_nn (232109749/1250000000) (944266513/5000000000) hp10 hc10 (by norm_num)
  have hi10 : (1830568387/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (1862197343/10000000000) := imul_nn (1830568387/10000000000) (1862197343/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (2766261103/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (3033689269/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (142301261/2000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (972815007/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1038811/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4194353/16777216) := rpow_mid 11 (by norm_num) rp123 rp124 h1 h2
  have hx11r : (68655338503099731571/2048000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (274686097184973974439/8192000000000000000) := imul_nn (68655338503099731571/2048000000000000000) (274686097184973974439/8192000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (2209543/1048576) (2218233/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (1081/512) (4345/1048576) (by norm_num) hx11
  have hc11r : (-5181450137/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-5110346621/10000000000) := cos_encl2 _ (1081/512) (isub (-5181450137/10000000000) (-5110346621/10000000000) (imul_py (-5145920469/10000000000) (-5145876289/10000000000) pt238.1 hd11.1 (by norm_num)) (imul_px (-8882417/2500000000) (8882417/2500000000) pt238.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (8552954593/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (8595674663/10000000000) := sin_encl2 _ (1081/512) (iadd (8552954593/10000000000) (8595674663/10000000000) (imul_nn (8574277821/10000000000) (1714870287/2000000000) pt238.2 hd11.1 (by norm_num)) (imul_nx (-5330807/2500000000) (5330807/2500000000) pt238.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-5181450137/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-5110346621/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (8552954593/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (8595674663/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-323844417/2500000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-1265688963/10000000000) := imul_px (-323844417/2500000000) (-1265688963/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (2118326023/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (2148943771/10000000000) := imul_nn (2118326023/10000000000) (2148943771/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (294176687/2000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (884000153/5000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (353729041/1250000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (1560879389/5000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (123439/524288) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (1994291/8388608) := rpow_mid 12 (by norm_num) rp126 rp127 h1 h2
  have hx12r : (142293209486756588569/4096000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (284653511453267059829/8192000000000000000) := imul_nn (142293209486756588569/4096000000000000000) (284653511453267059829/8192000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (1742445/524288) (1746835/524288) hx12r (by norm_num)
  have hd12 := dtrig _ (6815/2048) (2195/524288) (by norm_num) hx12
  have hc12r : (-9835180751/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1227450797/1250000000) := cos_encl2 _ (6815/2048) (isub (-9835180751/10000000000) (-1227450797/1250000000) (imul_py (-2456859157/2500000000) (-9827350499/10000000000) pt239.1 hd12.1 (by norm_num)) (imul_nx (-7744123/10000000000) (7744123/10000000000) pt239.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-189087067/1000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-180856677/1000000000) := sin_encl2 _ (6815/2048) (iadd (-189087067/1000000000) (-180856677/1000000000) (imul_py (-924863413/5000000000) (-924855307/5000000000) pt239.2 hd12.1 (by norm_num)) (imul_nx (-10285961/2500000000) (10285961/2500000000) pt239.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-9835180751/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-1227450797/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-189087067/1000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-180856677/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-584549083/2500000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-1155969993/5000000000) := imul_px (-584549083/2500000000) (-1155969993/5000000000) hp12 hc12 (by norm_num)
  have hi12 : (-449531837/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-53226393/1250000000) := imul_px (-449531837/10000000000) (-53226393/1250000000) hp12 hs12 (by norm_num)
  have hS12 : (-867312897/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-3399623/62500000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (2380300491/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (1347973817/5000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (3770247/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (3808217/16777216) := rpow_mid 13 (by norm_num) rp129 rp130 h1 h2
  have hx13r : (146876695056266280537/4096000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (29382264374539374379/819200000000000000) := imul_nn (146876695056266280537/4096000000000000000) (29382264374539374379/819200000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (4658249/1048576) (4667319/1048576) hx13r (by norm_num)
  have hd13 := dtrig _ (9107/2048) (4535/1048576) (by norm_num) hx13
  have hc13r : (-2666727527/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2583238023/10000000000) := cos_encl2 _ (9107/2048) (isub (-2666727527/10000000000) (-2583238023/10000000000) (imul_py (-2624995051/10000000000) (-2624970499/10000000000) pt240.1 hd13.1 (by norm_num)) (imul_nx (-10433119/2500000000) (10433119/2500000000) pt240.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-9660674147/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9637878149/10000000000) := sin_encl2 _ (9107/2048) (iadd (-9660674147/10000000000) (-9637878149/10000000000) (imul_py (-9649321271/10000000000) (-385969241/400000000) pt240.2 hd13.1 (by norm_num)) (imul_nx (-2838219/2500000000) (2838219/2500000000) pt240.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-2666727527/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-2583238023/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-9660674147/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-9637878149/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-302656803/5000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-580516183/10000000000) := imul_px (-302656803/5000000000) (-580516183/10000000000) hp13 hc13 (by norm_num)
  have hi13 : (-438570303/2000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-270733097/1250000000) := imul_px (-438570303/2000000000) (-270733097/1250000000) hp13 hs13 (by norm_num)
  have hS13 : (-1472626503/10000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-1124455863/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (11715561/625000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (265041429/5000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (3611081/16777216) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (3648505/16777216) := rpow_mid 14 (by norm_num) rp132 rp133 h1 h2
  have hx14r : (1889004248321310077/51200000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (37788991784939882507/1024000000000000000) := imul_nn (1889004248321310077/51200000000000000) (37788991784939882507/1024000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (1436137/262144) (1438487/262144) hx14r (by norm_num)
  have hd14 := dtrig _ (11229/2048) (1175/262144) (by norm_num) hx14
  have hc14r : (3466430313/5000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (3498627721/5000000000) := cos_encl2 _ (11229/2048) (isub (3466430313/5000000000) (3498627721/5000000000) (imul_nn (139300461/200000000) (3482546509/5000000000) pt241.1 hd14.1 (by norm_num)) (imul_nx (-4020303/1250000000) (4020303/1250000000) pt241.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-225209283/312500000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-446511633/625000000) := sin_encl2 _ (11229/2048) (iadd (-225209283/312500000) (-446511633/625000000) (imul_py (-7175477633/10000000000) (-7175405551/10000000000) pt241.2 hd14.1 (by norm_num)) (imul_px (-31219423/10000000000) (31219423/10000000000) pt241.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (3466430313/5000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (3498627721/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-225209283/312500000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-446511633/625000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (149220951/1000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (1521678059/10000000000) := imul_nn (149220951/1000000000) (1521678059/10000000000) hp14 hc14 (by norm_num)
  have hi14 : (-12537799/80000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-76884731/500000000) := imul_px (-12537799/80000000) (-76884731/500000000) hp14 hs14 (by norm_num)
  have hS14 : (19583007/10000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (99305549/2500000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-1379775899/10000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (-503805881/5000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (3468947/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (3505843/16777216) := rpow_mid 15 (by norm_num) rp135 rp136 h1 h2
  have hx15r : (155071078665662081273/4096000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (1211778416745952627/32000000000000000) := imul_nn (155071078665662081273/4096000000000000000) (1211778416745952627/32000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 6 (167807/1048576) (177281/1048576) hx15r (by norm_num)
  have hd15 := dtrig _ (337/2048) (4737/1048576) (by norm_num) hx15
  have hc15r : (394296783/400000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (4936160291/5000000000) := cos_encl2 _ (337/2048) (isub (394296783/400000000) (4936160291/5000000000) (imul_nn (4932409873/5000000000) (9864920411/10000000000) pt242.1 hd15.1 (by norm_num)) (imul_px (-7400171/10000000000) (7400171/10000000000) pt242.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (1593509929/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (420664323/2500000000) := sin_encl2 _ (337/2048) (iadd (1593509929/10000000000) (420664323/2500000000) (imul_nn (409518813/2500000000) (1638091969/10000000000) pt242.2 hd15.1 (by norm_num)) (imul_px (-44565323/10000000000) (44565323/10000000000) pt242.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (394296783/400000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (4936160291/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (1593509929/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (420664323/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (509543211/2500000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (1031482399/5000000000) := imul_nn (509543211/2500000000) (1031482399/5000000000) hp15 hc15 (by norm_num)
  have hi15 : (82370661/2500000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (70323137/2000000000) := imul_nn (82370661/2500000000) (70323137/2000000000) hp15 hs15 (by norm_num)
  have hS15 : (2057755851/10000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (1230093497/5000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-210058651/2000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-655996077/10000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (3341059/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (1688723/8388608) := rpow_mid 16 (by norm_num) rp138 rp139 h1 h2
  have hx16r : (79383374000781404723/2048000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (79402088974709039457/2048000000000000000) := imul_nn (79383374000781404723/2048000000000000000) (79402088974709039457/2048000000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (1113899/1048576) (1123541/1048576) hx16r (by norm_num)
  have hd16 := dtrig _ (2185/2048) (4821/1048576) (by norm_num) hx16
  have hc16r : (4788147263/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1217180567/2500000000) := cos_encl2 _ (2185/2048) (isub (4788147263/10000000000) (1217180567/2500000000) (imul_nn (150887789/312500000) (4828460283/10000000000) pt243.1 hd16.1 (by norm_num)) (imul_px (-8052397/2000000000) (8052397/2000000000) pt243.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (4367380233/5000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (8779252299/10000000000) := sin_encl2 _ (2185/2048) (iadd (4367380233/5000000000) (8779252299/10000000000) (imul_nn (1094620013/1250000000) (8757052661/10000000000) pt243.2 hd16.1 (by norm_num)) (imul_px (-11099819/5000000000) (11099819/5000000000) pt243.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (4788147263/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (1217180567/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (4367380233/5000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (8779252299/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (476762131/5000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (980129633/10000000000) := imul_nn (476762131/5000000000) (980129633/10000000000) hp16 hc16 (by norm_num)
  have hi16 : (869731607/5000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (883682089/5000000000) := imul_nn (869731607/5000000000) (883682089/5000000000) hp16 hs16 (by norm_num)
  have hS16 : (3011280113/10000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (3440316627/10000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (689169959/10000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (1111368101/10000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (403153/2097152) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (3261121/16777216) := rpow_mid 17 (by norm_num) rp141 rp142 h1 h2
  have hx17r : (40559573930159317397/1024000000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (324553088201774236383/8192000000000000000) := imul_nn (40559573930159317397/1024000000000000000) (324553088201774236383/8192000000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (2002615/1048576) (2012489/1048576) hx17r (by norm_num)
  have hd17 := dtrig _ (3921/2048) (4937/1048576) (by norm_num) hx17
  have hc17r : (-3414570991/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-332587691/1000000000) := cos_encl2 _ (3921/2048) (isub (-3414570991/10000000000) (-332587691/1000000000) (imul_py (-3370242629/10000000000) (-421275659/1250000000) pt244.1 hd17.1 (by norm_num)) (imul_px (-22164181/5000000000) (22164181/5000000000) pt244.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (9398987181/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (94308277/100000000) := sin_encl2 _ (3921/2048) (iadd (9398987181/10000000000) (94308277/100000000) (imul_nn (4707427631/5000000000) (9414959619/10000000000) pt244.2 hd17.1 (by norm_num)) (imul_nx (-15868081/10000000000) (15868081/10000000000) pt244.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (-3414570991/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-332587691/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (9398987181/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (94308277/100000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (-33185867/500000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-25574441/400000000) := imul_px (-33185867/500000000) (-25574441/400000000) hp17 hc17 (by norm_num)
  have hi17 : (1806845607/10000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (916572519/5000000000) := imul_nn (1806845607/10000000000) (916572519/5000000000) hp17 hs17 (by norm_num)
  have hS17 : (2347562773/10000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (1400477801/5000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (1248007783/5000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (2944513139/10000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (779923/4194304) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (197195/1048576) := rpow_mid 18 (by norm_num) rp144 rp145 h1 h2
  have hx18r : (20688919746544276489/512000000000000000) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (16555037799119095709/409600000000000000) := imul_nn (20688919746544276489/512000000000000000) (16555037799119095709/409600000000000000) hT hL18 (by norm_num)
  have hx18 := ared 6 (2840519/1048576) (2850873/1048576) hx18r (by norm_num)
  have hd18 := dtrig _ (2779/1024) (5177/1048576) (by norm_num) hx18
  have hc18r : (-1823919069/2000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9078525443/10000000000) := cos_encl2 _ (2779/1024) (isub (-1823919069/2000000000) (-9078525443/10000000000) (imul_py (-2274778961/2500000000) (-568687809/625000000) pt245.1 hd18.1 (by norm_num)) (imul_px (-20479501/10000000000) (20479501/10000000000) pt245.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18r : (1025762017/2500000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (167717857/400000000) := sin_encl2 _ (2779/1024) (iadd (1025762017/2500000000) (167717857/400000000) (imul_nn (32406031/78125000) (165920901/400000000) pt245.2 hd18.1 (by norm_num)) (imul_nx (-449239/100000000) (449239/100000000) pt245.1 hd18.2 (by norm_num)) (by norm_num))
  have hc18 : (-1823919069/2000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-9078525443/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc18r; exact hc18r
  have hs18 : (1025762017/2500000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (167717857/400000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs18r; exact hs18r
  have hr18 : (-1715029339/10000000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-84406743/500000000) := imul_px (-1715029339/10000000000) (-84406743/500000000) hp18 hc18 (by norm_num)
  have hi18 : (762954129/10000000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (157704939/2000000000) := imul_nn (762954129/10000000000) (157704939/2000000000) hp18 hs18 (by norm_num)
  have hS18 : (316266717/5000000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (556410371/5000000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (651793939/2000000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (1866518917/5000000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (377881/2097152) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (382253/2097152) := rpow_mid 19 (by norm_num) rp147 rp148 h1 h2
  have hx19r : (168607409263953969237/4096000000000000000) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (42161789797569480101/1024000000000000000) := imul_nn (168607409263953969237/4096000000000000000) (42161789797569480101/1024000000000000000) hT hL19 (by norm_num)
  have hx19 := ared 6 (908277/262144) (910859/262144) hx19r (by norm_num)
  have hd19 := dtrig _ (3553/1024) (1291/262144) (by norm_num) hx19
  have hc19r : (-2370581329/2500000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4725233841/5000000000) := cos_encl2 _ (3553/1024) (isub (-2370581329/2500000000) (-4725233841/5000000000) (imul_py (-4733226949/5000000000) (-94663391/100000000) pt246.1 hd19.1 (by norm_num)) (imul_nx (-7935709/5000000000) (7935709/5000000000) pt246.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19r : (-3269390789/10000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-317611141/1000000000) := sin_encl2 _ (3553/1024) (iadd (-3269390789/10000000000) (-317611141/1000000000) (imul_py (-3222770641/10000000000) (-1611365779/5000000000) pt246.2 hd19.1 (by norm_num)) (imul_nx (-11655037/2500000000) (11655037/2500000000) pt246.1 hd19.2 (by norm_num)) (by norm_num))
  have hc19 : (-2370581329/2500000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-4725233841/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc19r; exact hc19r
  have hs19 : (-3269390789/10000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-317611141/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs19r; exact hs19r
  have hr19 : (-864183259/5000000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-212857257/1250000000) := imul_px (-864183259/5000000000) (-212857257/1250000000) hp19 hc19 (by norm_num)
  have hi19 : (-297959909/5000000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-71537027/1250000000) := imul_px (-297959909/5000000000) (-71537027/1250000000) hp19 hs19 (by norm_num)
  have hS19 : (-273958271/2500000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (-295018657/5000000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (2663049877/10000000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (1580370809/5000000000) := SI_step 18 hI18 hi19 (by norm_num)
  have hL20 := logb20
  have hp20 : (1467065/8388608) ≤ (((20:ℕ)):ℝ)^(-σ) ∧ (((20:ℕ)):ℝ)^(-σ) ≤ (2968673/16777216) := rpow_mid 20 (by norm_num) rp150 rp151 h1 h2
  have hx20r : (171544617180468244887/4096000000000000000) ≤ t * Real.log (((20:ℕ)):ℝ) ∧ t * Real.log (((20:ℕ)):ℝ) ≤ (343170119132532970511/8192000000000000000) := imul_nn (171544617180468244887/4096000000000000000) (343170119132532970511/8192000000000000000) hT hL20 (by norm_num)
  have hx20 := ared 6 (4385033/1048576) (4395767/1048576) hx20r (by norm_num)
  have hd20 := dtrig _ (8575/2048) (5367/1048576) (by norm_num) hx20
  have hc20r : (-5059675027/10000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-310690483/625000000) := cos_encl2 _ (8575/2048) (isub (-5059675027/10000000000) (-310690483/625000000) (imul_py (-2507697113/5000000000) (-5015328529/10000000000) pt247.1 hd20.1 (by norm_num)) (imul_nx (-44280801/10000000000) (44280801/10000000000) pt247.2 hd20.2 (by norm_num)) (by norm_num))
  have hs20r : (-8677018561/10000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8625563949/10000000000) := sin_encl2 _ (8575/2048) (iadd (-8677018561/10000000000) (-8625563949/10000000000) (imul_py (-8651347917/10000000000) (-8651234593/10000000000) pt247.2 hd20.1 (by norm_num)) (imul_nx (-6417661/2500000000) (6417661/2500000000) pt247.1 hd20.2 (by norm_num)) (by norm_num))
  have hc20 : (-5059675027/10000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ≤ (-310690483/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc20r; exact hc20r
  have hs20 : (-8677018561/10000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ≤ (-8625563949/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs20r; exact hs20r
  have hr20 : (-447646399/5000000000) ≤ rr 20 σ t ∧ rr 20 σ t ≤ (-869375483/10000000000) := imul_px (-447646399/5000000000) (-869375483/10000000000) hp20 hc20 (by norm_num)
  have hi20 : (-1535369797/10000000000) ≤ ii 20 σ t ∧ ii 20 σ t ≤ (-1508505699/10000000000) := imul_px (-1535369797/10000000000) (-1508505699/10000000000) hp20 hs20 (by norm_num)
  have hS20 : (-995562941/5000000000) ≤ SR 20 σ t ∧ SR 20 σ t ≤ (-1459412797/10000000000) := SR_step 19 hS19 hr20 (by norm_num)
  have hI20 : (14096001/125000000) ≤ SI 20 σ t ∧ SI 20 σ t ≤ (1652235919/10000000000) := SI_step 19 hI19 hi20 (by norm_num)
  have hL21 := logb21
  have hp21 : (2851981/16777216) ≤ (((21:ℕ)):ℝ)^(-σ) ∧ (((21:ℕ)):ℝ)^(-σ) ≤ (1443053/8388608) := rpow_mid 21 (by norm_num) rp153 rp154 h1 h2
  have hx21r : (174338488351302429503/4096000000000000000) ≤ t * Real.log (((21:ℕ)):ℝ) ∧ t * Real.log (((21:ℕ)):ℝ) ≤ (2179744867553962681/51200000000000000) := imul_nn (174338488351302429503/4096000000000000000) (2179744867553962681/51200000000000000) hT hL21 (by norm_num)
  have hx21 := ared 6 (637533/131072) (638883/131072) hx21r (by norm_num)
  have hd21 := dtrig _ (2493/512) (675/131072) (by norm_num) hx21
  have hc21r : (1510217343/10000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1611972089/10000000000) := cos_encl2 _ (2493/512) (isub (1510217343/10000000000) (1611972089/10000000000) (imul_nn (312216873/2000000000) (1561105067/10000000000) pt248.1 hd21.1 (by norm_num)) (imul_nx (-25433511/5000000000) (25433511/5000000000) pt248.2 hd21.2 (by norm_num)) (by norm_num))
  have hs21r : (-4942717703/5000000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4934612769/5000000000) := sin_encl2 _ (2493/512) (iadd (-4942717703/5000000000) (-4934612769/5000000000) (imul_py (-4938697981/5000000000) (-4938632491/5000000000) pt248.2 hd21.1 (by norm_num)) (imul_px (-2009861/2500000000) (2009861/2500000000) pt248.1 hd21.2 (by norm_num)) (by norm_num))
  have hc21 : (1510217343/10000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ≤ (1611972089/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc21r; exact hc21r
  have hs21 : (-4942717703/5000000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ≤ (-4934612769/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs21r; exact hs21r
  have hr21 : (256723831/10000000000) ≤ rr 21 σ t ∧ rr 21 σ t ≤ (13865001/500000000) := imul_nn (256723831/10000000000) (13865001/500000000) hp21 hc21 (by norm_num)
  have hi21 : (-850272609/5000000000) ≤ ii 21 σ t ∧ ii 21 σ t ≤ (-1677682621/10000000000) := imul_px (-850272609/5000000000) (-1677682621/10000000000) hp21 hs21 (by norm_num)
  have hS21 : (-1734402051/10000000000) ≤ SR 21 σ t ∧ SR 21 σ t ≤ (-1182112777/10000000000) := SR_step 20 hS20 hr21 (by norm_num)
  have hI21 : (-286432569/5000000000) ≤ SI 21 σ t ∧ SI 21 σ t ≤ (-12723351/5000000000) := SI_step 20 hI20 hi21 (by norm_num)
  have e1 := imul_nx (494086199/10000000000) (365850433/5000000000) hM hS21 (by norm_num)
  have e2 := imul_px (-4005335703/5000000000) (-355750609/10000000000) hT hI21 (by norm_num)
  have e3 := icmul (5391200451/10000000000) (291165021/500000000) (((21:ℕ)):ℝ) (by positivity) hr21 (by norm_num)
  have hPR : (-531346189/2500000000) ≤ PRe 21 σ t ∧ PRe 21 σ t ≤ (6199250677/10000000000) := iadd (-531346189/2500000000) (6199250677/10000000000) (iadd (-7516585207/10000000000) (375950257/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-24253046649/10000000000) (-2065775267/1250000000) hT hS21 (by norm_num)
  have f2 := imul_nx (5317963/5000000000) (241677481/10000000000) hM hI21 (by norm_num)
  have f3 := icmul (-17855724789/5000000000) (-35231335041/10000000000) (((21:ℕ)):ℝ) (by positivity) hi21 (by norm_num)
  have hPI : (10736610911/10000000000) ≤ PIm 21 σ t ∧ PIm 21 σ t ≤ (4793652879/2500000000) := isub (10736610911/10000000000) (4793652879/2500000000) (isub (-2449472413/1000000000) (-8268419031/5000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (37/64) ≤ σ ∧ σ ≤ (149/256) := ⟨h1, h2⟩
  have h2s : (5/32) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (21/128) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-58492973/5000000000) (-53651269/5000000000) hM hr21 (by norm_num)
  have u2 := imul_px (-23779608931/10000000000) (-2931797483/1250000000) hT hi21 (by norm_num)
  have hY := iadd (-23896594877/10000000000) (-11780841201/5000000000) u1 u2 (by norm_num)
  have v1 := imul_nn (3589056819/10000000000) (3877630517/10000000000) hT hr21 (by norm_num)
  have v2 := imul_nx (701218907/10000000000) (358708757/5000000000) hM hi21 (by norm_num)
  have hYI := isub (574327861/2000000000) (317641161/1000000000) v1 v2 (by norm_num)
  have hm := imul_py (-153465271/625000000) (-483276367/2000000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-1957843902261/10000000000) (-24461039789/125000000) hm hsq (by norm_num)
  have hwi := imul_nn (2730512619/1250000000) (11470856667/5000000000) hT h2s (by norm_num)
  have g1 := imul_py (-27145507663/5000000000) (-50237854759/10000000000) hw hr21 (by norm_num)
  have g2 := imul_px (-3901342091/10000000000) (-3664746853/10000000000) hwi hi21 (by norm_num)
  have hZ := iadd (-58192357417/10000000000) (-13475650403/2500000000) g1 g2 (by norm_num)
  have g3 := imul_nn (35049383/625000000) (636173757/10000000000) hwi hr21 (by norm_num)
  have g4 := imul_nx (82075722691/2500000000) (332940208559/10000000000) hw hi21 (by norm_num)
  have hZI := isub (-332379418431/10000000000) (-327666717007/10000000000) g3 g4 (by norm_num)
  have hPR2 : (9424534391/10000000000) ≤ PRe2 21 σ t ∧ PRe2 21 σ t ≤ (2241706113/1250000000) := PRe2_encl 21 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (7829439159/10000000000) ≤ PIm2 21 σ t ∧ PIm2 21 σ t ≤ (8219263557/5000000000) := PIm2_encl 21 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (9424534391/10000000000)^2 ≤ PRe2 21 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (7829439159/10000000000)^2 ≤ PIm2 21 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 21 σ t (37/64) (149/256) (114553/8192) (1443053/8388608) (9424534391/10000000000) (7829439159/10000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp21.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile5 (σ t : ℝ) (h1 : (37/64) ≤ σ) (h2 : σ ≤ (149/256)) (h3 : (114553/8192) ≤ t) (h4 : t ≤ (28645/2048)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (114553/8192) ≤ t ∧ t ≤ (28645/2048) := ⟨h3, h4⟩
  have hM : (-27/64) ≤ σ - 1 ∧ σ - 1 ≤ (-107/256) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2801889/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (2809487/4194304) := rpow_mid 2 (by norm_num) rp96 rp97 h1 h2
  have hx2r : (39701044487288365371/4096000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (1985520098716508993/204800000000000000) := imul_nn (39701044487288365371/4096000000000000000) (1985520098716508993/204800000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (3575069/1048576) (3577571/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (6985/2048) (1251/1048576) (by norm_num) hx2
  have hc2r : (-96434049/100000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4818527691/5000000000) := cos_encl2 _ (6985/2048) (isub (-96434049/100000000) (-4818527691/5000000000) (imul_py (-2410058393/2500000000) (-964022671/1000000000) pt249.1 hd2.1 (by norm_num)) (imul_nx (-3097/9765625) (3097/9765625) pt249.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-2669676691/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1323336151/5000000000) := sin_encl2 _ (6985/2048) (iadd (-2669676691/10000000000) (-1323336151/5000000000) (imul_py (-2658175443/10000000000) (-53163471/200000000) pt249.2 hd2.1 (by norm_num)) (imul_nx (-179707/156250000) (179707/156250000) pt249.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-96434049/100000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-4818527691/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-2669676691/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-1323336151/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-12918959/20000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-6437768809/10000000000) := imul_px (-12918959/20000000) (-6437768809/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (-894119973/5000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-1768036367/10000000000) := imul_px (-894119973/5000000000) (-1768036367/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (7081041/20000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (3562231191/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-894119973/5000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-1768036367/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (4425785/8388608) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4444821/8388608) := rpow_mid 3 (by norm_num) rp99 rp100 h1 h2
  have hx3r : (62924666751845620717/4096000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (6293949801784695271/409600000000000000) := imul_nn (62924666751845620717/4096000000000000000) (6293949801784695271/409600000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (366475/131072) (366965/131072) hx3r (by norm_num)
  have hd3 := dtrig _ (2865/1024) (245/131072) (by norm_num) hx3
  have hc3r : (-2355326021/2500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9408688779/10000000000) := cos_encl2 _ (2865/1024) (isub (-2355326021/2500000000) (-9408688779/10000000000) (imul_py (-588437791/625000000) (-9414988207/10000000000) pt250.1 hd3.1 (by norm_num)) (imul_px (-1574857/2500000000) (1574857/2500000000) pt250.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (3352512381/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (846928839/2500000000) := sin_encl2 _ (2865/1024) (iadd (3352512381/10000000000) (846928839/2500000000) (imul_nn (842527731/2500000000) (3370116813/10000000000) pt250.2 hd3.1 (by norm_num)) (imul_nx (-17598543/10000000000) (17598543/10000000000) pt250.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-2355326021/2500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-9408688779/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (3352512381/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (846928839/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-499200943/1000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-4963974197/10000000000) := imul_px (-499200943/1000000000) (-4963974197/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (353753543/2000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (1795028253/10000000000) := imul_nn (353753543/2000000000) (1795028253/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (-145148893/1000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-700871503/5000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (-19472231/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (13495943/5000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (1871725/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (3763779/8388608) := rpow_mid 4 (by norm_num) rp102 rp103 h1 h2
  have hx4r : (79402088974629997887/4096000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (397104019743047431/20480000000000000) := imul_nn (79402088974629997887/4096000000000000000) (397104019743047431/20480000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (140435/262144) (141677/262144) hx4r (by norm_num)
  have hd4 := dtrig _ (551/1024) (621/262144) (by norm_num) hx4
  have hc4r : (8574747291/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (343962103/400000000) := cos_encl2 _ (551/1024) (isub (8574747291/10000000000) (343962103/400000000) (imul_nn (1717377577/2000000000) (8586911981/10000000000) pt251.1 hd4.1 (by norm_num)) (imul_px (-6070297/5000000000) (6070297/5000000000) pt251.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (5104577279/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (5145275197/10000000000) := sin_encl2 _ (551/1024) (iadd (5104577279/10000000000) (5145275197/10000000000) (imul_nn (5124919047/10000000000) (5124933429/10000000000) pt251.2 hd4.1 (by norm_num)) (imul_px (-2542721/1250000000) (2542721/1250000000) pt251.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (8574747291/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (343962103/400000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (5104577279/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (5145275197/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (765303081/2000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (385820073/1000000000) := imul_nn (765303081/2000000000) (385820073/1000000000) hp4 hc4 (by norm_num)
  have hi4 : (455587621/2000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (577142201/2500000000) := imul_nn (455587621/2000000000) (577142201/2500000000) hp4 hs4 (by norm_num)
  have hS4 : (95001059/400000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (614114431/2500000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (1129232937/5000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (233556069/1000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (410939/1048576) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (413531/1048576) := rpow_mid 5 (by norm_num) rp105 rp106 h1 h2
  have hx5r : (184365941182956579351/8192000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (922046980034005771/40960000000000000) := imul_nn (184365941182956579351/8192000000000000000) (922046980034005771/40960000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3833617/1048576) (3839215/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (7493/2048) (2799/1048576) (by norm_num) hx5
  have hc5r : (-4352883553/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2169835969/2500000000) := cos_encl2 _ (7493/2048) (isub (-4352883553/5000000000) (-2169835969/2500000000) (imul_py (-271642843/312500000) (-4346270003/5000000000) pt252.1 hd5.1 (by norm_num)) (imul_nx (-1319613/1000000000) (1319613/1000000000) pt252.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-4966806301/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4920381929/10000000000) := sin_encl2 _ (7493/2048) (iadd (-4966806301/10000000000) (-4920381929/10000000000) (imul_py (-2471801461/5000000000) (-1235896327/2500000000) pt252.2 hd5.1 (by norm_num)) (imul_nx (-23203379/10000000000) (23203379/10000000000) pt252.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-4352883553/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-2169835969/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-4966806301/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-4920381929/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-429165909/1250000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-1700725981/5000000000) := imul_px (-429165909/1250000000) (-1700725981/5000000000) hp5 hc5 (by norm_num)
  have hi5 : (-1958778741/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-192830737/1000000000) := imul_px (-1958778741/10000000000) (-192830737/1000000000) hp5 hs5 (by norm_num)
  have hS5 : (-1058300797/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-472497119/5000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (299687133/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (10181333/250000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (5913047/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (5954583/16777216) := rpow_mid 6 (by norm_num) rp108 rp109 h1 h2
  have hx6r : (205251422478374391913/8192000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (2052997999842525181/81920000000000000) := imul_nn (205251422478374391913/8192000000000000000) (2052997999842525181/81920000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (6506973/1048576) (6513187/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (12715/2048) (3107/1048576) (by norm_num) hx6
  have hc6r : (62311661/62500000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4987165803/5000000000) := cos_encl2 _ (12715/2048) (isub (62311661/62500000) (4987165803/5000000000) (imul_nn (4986038397/5000000000) (2493030143/2500000000) pt253.1 hd6.1 (by norm_num)) (imul_nx (-1105517/5000000000) (1105517/5000000000) pt253.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-775745961/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-358323289/5000000000) := sin_encl2 _ (12715/2048) (iadd (-775745961/10000000000) (-358323289/5000000000) (imul_py (-186549477/2500000000) (-746194631/10000000000) pt253.2 hd6.1 (by norm_num)) (imul_px (-29548053/10000000000) (29548053/10000000000) pt253.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (62311661/62500000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (4987165803/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-775745961/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-358323289/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (702765999/2000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (1770048899/5000000000) := imul_nn (702765999/2000000000) (1770048899/5000000000) hp6 hc6 (by norm_num)
  have hi6 : (-275328381/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-5051571/200000000) := imul_px (-275328381/10000000000) (-5051571/200000000) hp6 hs6 (by norm_num)
  have hS6 : (1227764599/5000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (64877589/250000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (761211/312500000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (15467477/1000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (5405629/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (170215/524288) := rpow_mid 7 (by norm_num) rp111 rp112 h1 h2
  have hx7r : (222909845304626277587/8192000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (2787029810985748179/102400000000000000) := imul_nn (222909845304626277587/8192000000000000000) (2787029810985748179/102400000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (1089343/524288) (1092801/524288) hx7r (by norm_num)
  have hd7 := dtrig _ (2131/1024) (1729/524288) (by norm_num) hx7
  have hc7r : (-2456402197/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1213805829/2500000000) := cos_encl2 _ (2131/1024) (isub (-2456402197/5000000000) (-1213805829/2500000000) (imul_py (-976805427/2000000000) (-195360023/400000000) pt254.1 hd7.1 (by norm_num)) (imul_px (-28777259/10000000000) (28777259/10000000000) pt254.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (8710029503/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (8742290101/10000000000) := sin_encl2 _ (2131/1024) (iadd (8710029503/10000000000) (8742290101/10000000000) (imul_nn (2181534019/2500000000) (1090772941/1250000000) pt254.2 hd7.1 (by norm_num)) (imul_nx (-16106573/10000000000) (16106573/10000000000) pt254.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-2456402197/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-1213805829/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (8710029503/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (8742290101/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-159498787/1000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-1564355847/10000000000) := imul_px (-159498787/1000000000) (-1564355847/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (2806376699/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (2838266201/10000000000) := imul_nn (2806376699/10000000000) (2838266201/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (53783833/625000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (1030747713/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (2830735451/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (2992940971/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5001417/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (5042213/16777216) := rpow_mid 8 (by norm_num) rp114 rp115 h1 h2
  have hx8r : (238206266923943146253/8192000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (11913120592288884983/409600000000000000) := imul_nn (238206266923943146253/8192000000000000000) (11913120592288884983/409600000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (4136809/1048576) (4144279/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (8087/2048) (3735/1048576) (by norm_num) hx8
  have hc8r : (-1388283003/2000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3444957053/5000000000) := cos_encl2 _ (8087/2048) (isub (-1388283003/2000000000) (-3444957053/5000000000) (imul_py (-6915686497/10000000000) (-27014229/39062500) pt255.1 hd8.1 (by norm_num)) (imul_nx (-12864259/5000000000) (12864259/5000000000) pt255.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-7247740877/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7198428067/10000000000) := sin_encl2 _ (8087/2048) (iadd (-7247740877/10000000000) (-7198428067/10000000000) (imul_py (-902888423/1250000000) (-180576539/250000000) pt255.2 hd8.1 (by norm_num)) (imul_nx (-24633493/10000000000) (24633493/10000000000) pt255.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-1388283003/2000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-3444957053/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-7247740877/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-7198428067/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-130385507/625000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-1026968167/5000000000) := imul_px (-130385507/625000000) (-1026968167/5000000000) hp8 hc8 (by norm_num)
  have hi8 : (-2178231077/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-2145906717/10000000000) := imul_px (-2178231077/10000000000) (-2145906717/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (-38300837/312500000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-1023188621/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (326252187/5000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (423517127/5000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (4670041/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (4710301/16777216) := rpow_mid 9 (by norm_num) rp117 rp118 h1 h2
  have hx9r : (62924666751872197013/2048000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (12587899603564308919/409600000000000000) := imul_nn (62924666751872197013/2048000000000000000) (12587899603564308919/409600000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (366475/65536) (366965/65536) hx9r (by norm_num)
  have hd9 := dtrig _ (2865/512) (245/65536) (by norm_num) hx9
  have hc9r : (7704684869/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (484511637/625000000) := cos_encl2 _ (2865/512) (isub (7704684869/10000000000) (484511637/625000000) (imul_nn (7728408527/10000000000) (3864231267/5000000000) pt256.1 hd9.1 (by norm_num)) (imul_nx (-11861829/5000000000) (11861829/5000000000) pt256.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-6374825207/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6316996641/10000000000) := sin_encl2 _ (2865/512) (iadd (-6374825207/10000000000) (-6316996641/10000000000) (imul_py (-6345933097/10000000000) (-6345888751/10000000000) pt256.2 hd9.1 (by norm_num)) (imul_px (-2889211/1000000000) (2889211/1000000000) pt256.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (7704684869/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (484511637/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-6374825207/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-6316996641/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (21446463/100000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (17411771/80000000) := imul_nn (21446463/100000000) (17411771/80000000) hp9 hc9 (by norm_num)
  have hi9 : (-357953853/2000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-1758374769/10000000000) := imul_px (-357953853/2000000000) (-1758374769/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (229754879/2500000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (576641377/5000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-1137264891/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-182268103/2000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (549033/2097152) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (4431953/16777216) := rpow_mid 10 (by norm_num) rp120 rp121 h1 h2
  have hx10r : (26376803015763972983/819200000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (6595754998883999901/204800000000000000) := imul_nn (26376803015763972983/819200000000000000) (6595754998883999901/204800000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (820317/1048576) (828323/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (805/1024) (4003/1048576) (by norm_num) hx10
  have hc10r : (7038805623/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (7092885189/10000000000) := cos_encl2 _ (805/1024) (isub (7038805623/10000000000) (7092885189/10000000000) (imul_nn (7065819661/10000000000) (7065871151/10000000000) pt257.1 hd10.1 (by norm_num)) (imul_px (-13507019/5000000000) (13507019/5000000000) pt257.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (7049234717/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (887904379/1250000000) := sin_encl2 _ (805/1024) (iadd (7049234717/10000000000) (887904379/1250000000) (imul_nn (1769052273/2500000000) (7076260657/10000000000) pt257.2 hd10.1 (by norm_num)) (imul_px (-43159/16000000) (43159/16000000) pt257.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (7038805623/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (7092885189/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (7049234717/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (887904379/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (921377317/5000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (374738381/2000000000) := imul_nn (921377317/5000000000) (374738381/2000000000) hp10 hc10 (by norm_num)
  have hi10 : (461371241/2500000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (1876425971/10000000000) := imul_nn (461371241/2500000000) (1876425971/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (55235483/200000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (3026974659/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (708220073/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (60317841/625000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1038811/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4194353/16777216) := rpow_mid 11 (by norm_num) rp123 rp124 h1 h2
  have hx11r : (137343048592382228501/4096000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (13737542017866977727/409600000000000000) := imul_nn (137343048592382228501/4096000000000000000) (13737542017866977727/409600000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (1108915/524288) (1113165/524288) hx11r (by norm_num)
  have hd11 := dtrig _ (1085/512) (2125/524288) (by norm_num) hx11
  have hc11r : (-327958669/625000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2589059107/5000000000) := cos_encl2 _ (1085/512) (isub (-327958669/625000000) (-2589059107/5000000000) (imul_py (-1303187467/2500000000) (-104254141/200000000) pt258.1 hd11.1 (by norm_num)) (imul_px (-8647209/2500000000) (8647209/2500000000) pt258.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (266021553/312500000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (4277507777/5000000000) := sin_encl2 _ (1085/512) (iadd (266021553/312500000) (4277507777/5000000000) (imul_nn (1066727197/1250000000) (4266943837/5000000000) pt258.2 hd11.1 (by norm_num)) (imul_nx (-528197/250000000) (528197/250000000) pt258.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-327958669/625000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-2589059107/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (266021553/312500000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (4277507777/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-655925001/5000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-1282474079/10000000000) := imul_px (-655925001/5000000000) (-1282474079/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (1054176771/5000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (17110231/80000000) := imul_nn (1054176771/5000000000) (17110231/80000000) hp11 hs11 (by norm_num)
  have hS11 : (362481037/2500000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (87225029/500000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (563314723/2000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (3103864331/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (123439/524288) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (1994291/8388608) := rpow_mid 12 (by norm_num) rp126 rp127 h1 h2
  have hx12r : (284653511453057427839/8192000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (14236030196640567997/409600000000000000) := imul_nn (284653511453057427839/8192000000000000000) (14236030196640567997/409600000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (3493659/1048576) (3502309/1048576) hx12r (by norm_num)
  have hd12 := dtrig _ (427/128) (4325/1048576) (by norm_num) hx12
  have hc12r : (-4909854861/5000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9803694933/10000000000) := cos_encl2 _ (427/128) (isub (-4909854861/5000000000) (-9803694933/10000000000) (imul_py (-9811744059/10000000000) (-2452915149/2500000000) pt259.1 hd12.1 (by norm_num)) (imul_nx (-7965663/10000000000) (7965663/10000000000) pt259.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-492926873/2500000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1890751211/10000000000) := sin_encl2 _ (427/128) (iadd (-492926873/2500000000) (-1890751211/10000000000) (imul_py (-965618783/5000000000) (-1931221137/10000000000) pt259.2 hd12.1 (by norm_num)) (imul_nx (-20234963/5000000000) (20234963/5000000000) pt259.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-4909854861/5000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-9803694933/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-492926873/2500000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-1890751211/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-2334518281/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-144262111/625000000) := imul_px (-2334518281/10000000000) (-144262111/625000000) hp12 hc12 (by norm_num)
  have hi12 : (-234374911/5000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-111290187/2500000000) := imul_px (-234374911/5000000000) (-111290187/2500000000) hp12 hs12 (by norm_num)
  have hS12 : (-884594133/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-140923299/2500000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (2347823793/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (2658703583/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (3770247/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (3808217/16777216) := rpow_mid 13 (by norm_num) rp129 rp130 h1 h2
  have hx13r : (293822643745183997247/8192000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (1469459486890226147/40960000000000000) := imul_nn (293822643745183997247/8192000000000000000) (1469459486890226147/40960000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (1166827/262144) (1169173/262144) hx13r (by norm_num)
  have hd13 := dtrig _ (9125/2048) (1173/262144) (by norm_num) hx13
  have hc13r : (-1291682537/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2496782033/10000000000) := cos_encl2 _ (9125/2048) (isub (-1291682537/5000000000) (-2496782033/10000000000) (imul_py (-2540086269/10000000000) (-1270030419/5000000000) pt260.1 hd13.1 (by norm_num)) (imul_nx (-8655761/2000000000) (8655761/2000000000) pt260.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-9683385501/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9660556727/10000000000) := sin_encl2 _ (9125/2048) (iadd (-9683385501/10000000000) (-9660556727/10000000000) (imul_py (-9672019529/10000000000) (-9671922699/10000000000) pt260.2 hd13.1 (by norm_num)) (imul_nx (-2841493/2500000000) (2841493/2500000000) pt260.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-1291682537/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-2496782033/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-9683385501/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-9660556727/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-586391377/10000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-561087427/10000000000) := imul_px (-586391377/10000000000) (-561087427/10000000000) hp13 hc13 (by norm_num)
  have hi13 : (-2198006707/10000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-1085480601/5000000000) := imul_px (-2198006707/10000000000) (-1085480601/5000000000) hp13 hs13 (by norm_num)
  have hS13 : (-147098551/1000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-1124780623/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (74908543/5000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (487742381/10000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (3611081/16777216) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (3648505/16777216) := rpow_mid 14 (by norm_num) rp132 rp133 h1 h2
  have hx14r : (3778899178491364987/102400000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (1889894930171366851/51200000000000000) := imul_nn (3778899178491364987/102400000000000000) (1889894930171366851/51200000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (5753859/1048576) (5763069/1048576) hx14r (by norm_num)
  have hd14 := dtrig _ (11247/2048) (4605/1048576) (by norm_num) hx14
  have hc14r : (3498289431/5000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (3529565593/5000000000) := cos_encl2 _ (11247/2048) (isub (3498289431/5000000000) (3529565593/5000000000) (imul_nn (7027821137/10000000000) (7027888911/10000000000) pt261.1 hd14.1 (by norm_num)) (imul_nx (-1249691/400000000) (1249691/400000000) pt261.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-1786212203/2500000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3541525933/5000000000) := sin_encl2 _ (11247/2048) (iadd (-1786212203/2500000000) (-3541525933/5000000000) (imul_py (-7113984641/10000000000) (-7113916037/10000000000) pt261.2 hd14.1 (by norm_num)) (imul_px (-30864171/10000000000) (30864171/10000000000) pt261.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (3498289431/5000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (3529565593/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-1786212203/2500000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-3541525933/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (301184809/2000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (1535134043/10000000000) := imul_nn (301184809/2000000000) (1535134043/10000000000) hp14 hc14 (by norm_num)
  have hi14 : (-1553774871/10000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-381134063/2500000000) := imul_px (-1553774871/10000000000) (-381134063/2500000000) hp14 hs14 (by norm_num)
  have hS14 : (6987707/2000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (20517671/500000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-280791557/2000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (-1036793871/10000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (3468947/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (3505843/16777216) := rpow_mid 15 (by norm_num) rp135 rp136 h1 h2
  have hx15r : (310215274686753896863/8192000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (60603201570780011/1600000000000000) := imul_nn (310215274686753896863/8192000000000000000) (60603201570780011/1600000000000000) hT hL15 (by norm_num)
  have hx15 := ared 6 (176981/1048576) (186539/1048576) hx15r (by norm_num)
  have hd15 := dtrig _ (355/2048) (4779/1048576) (by norm_num) hx15
  have hc15r : (984217933/1000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1232250367/1250000000) := cos_encl2 _ (355/2048) (isub (984217933/1000000000) (1232250367/1250000000) (imul_nn (9850039981/10000000000) (1970028457/2000000000) pt262.1 hd15.1 (by norm_num)) (imul_px (-7860651/10000000000) (7860651/10000000000) pt262.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (26247187/156250000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (221203011/1250000000) := sin_encl2 _ (355/2048) (iadd (26247187/156250000) (221203011/1250000000) (imul_nn (1724713071/10000000000) (344946197/2000000000) pt262.2 hd15.1 (by norm_num)) (imul_px (-44893103/10000000000) (44893103/10000000000) pt262.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (984217933/1000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (1232250367/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (26247187/156250000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (221203011/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (203502169/1000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (1029986459/5000000000) := imul_nn (203502169/1000000000) (1029986459/5000000000) hp15 hc15 (by norm_num)
  have hi15 : (347328569/10000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (18489433/500000000) := imul_nn (347328569/10000000000) (18489433/500000000) hp15 hs15 (by norm_num)
  have hS15 : (82798409/400000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (1235163169/5000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-33019663/312500000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-667005211/10000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (3341059/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (1688723/8388608) := rpow_mid 16 (by norm_num) rp138 rp139 h1 h2
  have hx16r : (158804177949313033813/4096000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (3971040197429208201/102400000000000000) := imul_nn (158804177949313033813/4096000000000000000) (3971040197429208201/102400000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (1123481/1048576) (1133415/1048576) hx16r (by norm_num)
  have hd16 := dtrig _ (551/512) (4967/1048576) (by norm_num) hx16
  have hc16r : (1176316631/2500000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (4788703161/10000000000) := cos_encl2 _ (551/512) (isub (1176316631/2500000000) (4788703161/10000000000) (imul_nn (4746958213/10000000000) (296688217/625000000) pt263.1 hd16.1 (by norm_num)) (imul_px (-41691689/10000000000) (41691689/10000000000) pt263.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (548680349/625000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (2205989143/2500000000) := sin_encl2 _ (551/512) (iadd (548680349/625000000) (2205989143/2500000000) (imul_nn (1760274341/2000000000) (8801470451/10000000000) pt263.2 hd16.1 (by norm_num)) (imul_px (-22486121/10000000000) (22486121/10000000000) pt263.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (1176316631/2500000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (4788703161/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (548680349/625000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (2205989143/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (937019173/10000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (964020869/10000000000) := imul_nn (937019173/10000000000) (964020869/10000000000) hp16 hc16 (by norm_num)
  have hi16 : (874125203/5000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (1776363661/10000000000) := imul_nn (874125203/5000000000) (1776363661/10000000000) hp16 hs16 (by norm_num)
  have hS16 : (1503489699/5000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (3434347207/10000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (69162119/1000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (22187169/200000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (403153/2097152) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (3261121/16777216) := rpow_mid 17 (by norm_num) rp141 rp142 h1 h2
  have hx17r : (81138272050391007907/2048000000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (16231479248103188919/409600000000000000) := imul_nn (81138272050391007907/2048000000000000000) (16231479248103188919/409600000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (503087/262144) (505553/262144) hx17r (by norm_num)
  have hd17 := dtrig _ (985/512) (1233/262144) (by norm_num) hx17
  have hc17r : (-3501576657/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3413269411/10000000000) := cos_encl2 _ (985/512) (isub (-3501576657/10000000000) (-3413269411/10000000000) (imul_py (-3457442157/10000000000) (-3457403911/10000000000) pt264.1 hd17.1 (by norm_num)) (imul_px (-88269/20000000) (88269/20000000) pt264.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (9366922053/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (4699775079/5000000000) := sin_encl2 _ (985/512) (iadd (9366922053/10000000000) (4699775079/5000000000) (imul_nn (586449013/625000000) (9383288003/10000000000) pt264.2 hd17.1 (by norm_num)) (imul_nx (-3252431/2000000000) (3252431/2000000000) pt264.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (-3501576657/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-3413269411/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (9366922053/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (4699775079/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (-170157331/2500000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-328080607/5000000000) := imul_px (-170157331/2500000000) (-328080607/5000000000) hp17 hc17 (by norm_num)
  have hi17 : (90034073/500000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (913532687/5000000000) := imul_nn (90034073/500000000) (913532687/5000000000) hp17 hs17 (by norm_num)
  have hS17 : (1163175037/5000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (2778185993/10000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (49846053/200000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (183526489/625000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (779923/4194304) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (197195/1048576) := rpow_mid 18 (by norm_num) rp144 rp145 h1 h2
  have hx18r : (41387594497771449359/1024000000000000000) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (827946990049612837/20480000000000000) := imul_nn (41387594497771449359/1024000000000000000) (827946990049612837/20480000000000000) hT hL18 (by norm_num)
  have hx18 := ared 6 (2850337/1048576) (2860511/1048576) hx18r (by norm_num)
  have hd18 := dtrig _ (5577/2048) (5087/1048576) (by norm_num) hx18
  have hc18r : (-9156919433/10000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9117385739/10000000000) := cos_encl2 _ (5577/2048) (isub (-9156919433/10000000000) (-9117385739/10000000000) (imul_py (-9137206349/10000000000) (-9137098823/10000000000) pt265.1 hd18.1 (by norm_num)) (imul_px (-4928271/2500000000) (4928271/2500000000) pt265.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18r : (4019054077/10000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (410775731/1000000000) := sin_encl2 _ (5577/2048) (iadd (4019054077/10000000000) (410775731/1000000000) (imul_nn (507922723/1250000000) (4063429603/10000000000) pt265.2 hd18.1 (by norm_num)) (imul_nx (-44327707/10000000000) (44327707/10000000000) pt265.1 hd18.2 (by norm_num)) (by norm_num))
  have hc18 : (-9156919433/10000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-9117385739/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc18r; exact hc18r
  have hs18 : (4019054077/10000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (410775731/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs18r; exact hs18r
  have hr18 : (-3444097/20000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-84768043/500000000) := imul_px (-3444097/20000000) (-84768043/500000000) hp18 hc18 (by norm_num)
  have hi18 : (747335603/10000000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (772504047/10000000000) := imul_nn (747335603/10000000000) (772504047/10000000000) hp18 hs18 (by norm_num)
  have hS18 : (302150787/5000000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (1082825133/10000000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (3239638253/10000000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (3708927871/10000000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (377881/2097152) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (382253/2097152) := rpow_mid 19 (by norm_num) rp147 rp148 h1 h2
  have hx19r : (337294318380345406947/8192000000000000000) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (2108586363956208493/51200000000000000) := imul_nn (337294318380345406947/8192000000000000000) (2108586363956208493/51200000000000000) hT hL19 (by norm_num)
  have hx19 := ared 6 (910821/262144) (913435/262144) hx19r (by norm_num)
  have hd19 := dtrig _ (3563/1024) (1307/262144) (by norm_num) hx19
  have hc19r : (-9451058901/10000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2354471277/2500000000) := cos_encl2 _ (3563/1024) (isub (-9451058901/10000000000) (-2354471277/2500000000) (imul_py (-9434530637/10000000000) (-2358603343/2500000000) pt266.1 hd19.1 (by norm_num)) (imul_nx (-2066033/1250000000) (2066033/1250000000) pt266.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19r : (-3362100109/10000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1633990681/5000000000) := sin_encl2 _ (3563/1024) (iadd (-3362100109/10000000000) (-1633990681/5000000000) (imul_py (-1657530669/5000000000) (-3315020133/10000000000) pt266.2 hd19.1 (by norm_num)) (imul_nx (-47038771/10000000000) (47038771/10000000000) pt266.1 hd19.2 (by norm_num)) (by norm_num))
  have hc19 : (-9451058901/10000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-2354471277/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc19r; exact hc19r
  have hs19 : (-3362100109/10000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-1633990681/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs19r; exact hs19r
  have hr19 : (-215333439/1250000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-424246769/2500000000) := imul_px (-215333439/1250000000) (-424246769/2500000000) hp19 hc19 (by norm_num)
  have hi19 : (-153204543/2500000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-147212513/2500000000) := imul_px (-153204543/2500000000) (-147212513/2500000000) hp19 hs19 (by norm_num)
  have hS19 : (-559182969/5000000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (-614161943/10000000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (2626820081/10000000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (3120077819/10000000000) := SI_step 18 hI18 hi19 (by norm_num)
  have hL20 := logb20
  have hp20 : (1467065/8388608) ≤ (((20:ℕ)):ℝ)^(-σ) ∧ (((20:ℕ)):ℝ)^(-σ) ≤ (2968673/16777216) := rpow_mid 20 (by norm_num) rp150 rp151 h1 h2
  have hx20r : (343170119132322422097/8192000000000000000) ≤ t * Real.log (((20:ℕ)):ℝ) ∧ t * Real.log (((20:ℕ)):ℝ) ≤ (17162550195195947623/409600000000000000) := imul_nn (343170119132322422097/8192000000000000000) (17162550195195947623/409600000000000000) hT hL20 (by norm_num)
  have hx20 := ared 6 (2197693/524288) (2202947/524288) hx20r (by norm_num)
  have hd20 := dtrig _ (8595/2048) (2627/524288) (by norm_num) hx20
  have hc20r : (-198970497/400000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2443508437/5000000000) := cos_encl2 _ (8595/2048) (isub (-198970497/400000000) (-2443508437/5000000000) (imul_py (-2465335299/5000000000) (-4930608701/10000000000) pt267.1 hd20.1 (by norm_num)) (imul_nx (-43591827/10000000000) (43591827/10000000000) pt267.2 hd20.2 (by norm_num)) (by norm_num))
  have hs20r : (-1744923743/2000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8675098217/10000000000) := sin_encl2 _ (8595/2048) (iadd (-1744923743/2000000000) (-8675098217/10000000000) (imul_py (-543744567/625000000) (-434990193/500000000) pt267.2 hd20.1 (by norm_num)) (imul_nx (-24705643/10000000000) (24705643/10000000000) pt267.1 hd20.2 (by norm_num)) (by norm_num))
  have hc20 : (-198970497/400000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ≤ (-2443508437/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc20r; exact hc20r
  have hs20 : (-1744923743/2000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ≤ (-8675098217/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs20r; exact hs20r
  have hr20 : (-22004483/250000000) ≤ rr 20 σ t ∧ rr 20 σ t ≤ (-427339757/5000000000) := imul_px (-22004483/250000000) (-427339757/5000000000) hp20 hc20 (by norm_num)
  have hi20 : (-192974061/1250000000) ≤ ii 20 σ t ∧ ii 20 σ t ≤ (-1517168637/10000000000) := imul_px (-192974061/1250000000) (-1517168637/10000000000) hp20 hs20 (by norm_num)
  have hS20 : (-999272629/5000000000) ≤ SR 20 σ t ∧ SR 20 σ t ≤ (-1468841457/10000000000) := SR_step 19 hS19 hr20 (by norm_num)
  have hI20 : (1083027593/10000000000) ≤ SI 20 σ t ∧ SI 20 σ t ≤ (801454591/5000000000) := SI_step 19 hI19 hi20 (by norm_num)
  have hL21 := logb21
  have hp21 : (2851981/16777216) ≤ (((21:ℕ)):ℝ)^(-σ) ∧ (((21:ℕ)):ℝ)^(-σ) ≤ (1443053/8388608) := rpow_mid 21 (by norm_num) rp153 rp154 h1 h2
  have hx21r : (348759178808423365993/8192000000000000000) ≤ t * Real.log (((21:ℕ)):ℝ) ∧ t * Real.log (((21:ℕ)):ℝ) ≤ (109012931535766433/2560000000000000) := imul_nn (348759178808423365993/8192000000000000000) (109012931535766433/2560000000000000) hT hL21 (by norm_num)
  have hx21 := ared 6 (2555243/524288) (2560661/524288) hx21r (by norm_num)
  have hd21 := dtrig _ (1249/256) (2709/524288) (by norm_num) hx21
  have hc21r : (803255269/5000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (341688683/2000000000) := cos_encl2 _ (1249/256) (isub (803255269/5000000000) (341688683/2000000000) (imul_nn (1657465913/10000000000) (41437201/250000000) pt268.1 hd21.1 (by norm_num)) (imul_nx (-407643/80000000) (407643/80000000) pt268.2 hd21.2 (by norm_num)) (by norm_num))
  have hs21r : (-616890269/625000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9852984151/10000000000) := sin_encl2 _ (1249/256) (iadd (-616890269/625000000) (-9852984151/10000000000) (imul_py (-197233601/200000000) (-1972309681/2000000000) pt268.2 hd21.1 (by norm_num)) (imul_px (-4282127/5000000000) (4282127/5000000000) pt268.1 hd21.2 (by norm_num)) (by norm_num))
  have hc21 : (803255269/5000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ≤ (341688683/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc21r; exact hc21r
  have hs21 : (-616890269/625000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ≤ (-9852984151/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs21r; exact hs21r
  have hr21 : (273092837/10000000000) ≤ rr 21 σ t ∧ rr 21 σ t ≤ (293895531/10000000000) := imul_nn (273092837/10000000000) (293895531/10000000000) hp21 hc21 (by norm_num)
  have hi21 : (-424482991/2500000000) ≤ ii 21 σ t ∧ ii 21 σ t ≤ (-837460863/5000000000) := imul_px (-424482991/2500000000) (-837460863/5000000000) hp21 hs21 (by norm_num)
  have hS21 : (-1725452421/10000000000) ≤ SR 21 σ t ∧ SR 21 σ t ≤ (-587472963/5000000000) := SR_step 20 hS20 hr21 (by norm_num)
  have hI21 : (-614904371/10000000000) ≤ SI 21 σ t ∧ SI 21 σ t ≤ (-281299/39062500) := SI_step 20 hI20 hi21 (by norm_num)
  have e1 := imul_nx (12277267/250000000) (727925241/10000000000) hM hS21 (by norm_num)
  have e2 := imul_px (-1720110909/2000000000) (-201397777/2000000000) hT hI21 (by norm_num)
  have e3 := icmul (5734949577/10000000000) (6171806151/10000000000) (((21:ℕ)):ℝ) (by positivity) hr21 (by norm_num)
  have hPR : (-148407143/625000000) ≤ PRe 21 σ t ∧ PRe 21 σ t ≤ (5892742507/10000000000) := iadd (-148407143/625000000) (5892742507/10000000000) (iadd (-1621892773/2000000000) (-69765911/2500000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-24133586231/10000000000) (-16429880451/10000000000) hT hS21 (by norm_num)
  have f2 := imul_nx (30098993/10000000000) (129706391/5000000000) hM hI21 (by norm_num)
  have f3 := icmul (-8914142811/2500000000) (-17586678123/5000000000) (((21:ℕ)):ℝ) (by positivity) hi21 (by norm_num)
  have hPI : (10780357233/10000000000) ≤ PIm 21 σ t ∧ PIm 21 σ t ≤ (95982959/50000000) := isub (10780357233/10000000000) (95982959/50000000) (isub (-24392999013/10000000000) (-4114994861/2500000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (37/64) ≤ σ ∧ σ ≤ (149/256) := ⟨h1, h2⟩
  have h2s : (5/32) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (21/128) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-61993589/5000000000) (-114144271/10000000000) hM hr21 (by norm_num)
  have u2 := imul_px (-23748662651/10000000000) (-731915697/312500000) hT hi21 (by norm_num)
  have hY := iadd (-23872649829/10000000000) (-941417863/400000000) u1 u2 (by norm_num)
  have v1 := imul_nn (1909399643/5000000000) (822132567/2000000000) hT hr21 (by norm_num)
  have v2 := imul_nx (35003247/500000000) (89539381/1250000000) hM hi21 (by norm_num)
  have hYI := isub (1551242119/5000000000) (682119579/2000000000) v1 v2 (by norm_num)
  have hm := imul_py (-153465271/625000000) (-483276367/2000000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-979382888079/5000000000) (-1957804839759/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (21849250793/10000000000) (22947120667/10000000000) hT h2s (by norm_num)
  have g1 := imul_py (-57567250789/10000000000) (-26733123899/5000000000) hw hr21 (by norm_num)
  have g2 := imul_px (-3896264967/10000000000) (-731915697/2000000000) hwi hi21 (by norm_num)
  have hZ := iadd (-15365878939/2500000000) (-57125826283/10000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (149171847/2500000000) (337202811/5000000000) hwi hr21 (by norm_num)
  have g4 := imul_nx (163958493069/5000000000) (332585102133/10000000000) hw hi21 (by norm_num)
  have hZI := isub (-66397682949/2000000000) (-81810645129/2500000000) g3 g4 (by norm_num)
  have hPR2 : (4574653079/5000000000) ≤ PRe2 21 σ t ∧ PRe2 21 σ t ≤ (4400594409/2500000000) := PRe2_encl 21 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (387882197/500000000) ≤ PIm2 21 σ t ∧ PIm2 21 σ t ≤ (16346768013/10000000000) := PIm2_encl 21 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (4574653079/5000000000)^2 ≤ PRe2 21 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (387882197/500000000)^2 ≤ PIm2 21 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 21 σ t (37/64) (149/256) (28645/2048) (1443053/8388608) (4574653079/5000000000) (387882197/500000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp21.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile6 (σ t : ℝ) (h1 : (149/256) ≤ σ) (h2 : σ ≤ (75/128)) (h3 : (57263/4096) ≤ t) (h4 : t ≤ (114553/8192)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (57263/4096) ≤ t ∧ t ≤ (114553/8192) := ⟨h3, h4⟩
  have hM : (-107/256) ≤ σ - 1 ∧ σ - 1 ≤ (-53/128) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2794313/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11207561/16777216) := rpow_mid 2 (by norm_num) rp179 rp180 h1 h2
  have hx2r : (19845843500175409341/2048000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (39701044487392608601/4096000000000000000) := imul_nn (19845843500175409341/2048000000000000000) (39701044487392608601/4096000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (111639/32768) (111721/32768) hx2r (by norm_num)
  have hd2 := dtrig _ (1745/512) (41/32768) (by norm_num) hx2
  have hc2r : (-2412497757/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9643390463/10000000000) := cos_encl2 _ (1745/512) (isub (-2412497757/2500000000) (-9643390463/10000000000) (imul_py (-4823347261/5000000000) (-9646686969/10000000000) pt229.1 hd2.1 (by norm_num)) (imul_nx (-1648253/5000000000) (1648253/5000000000) pt229.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-1323350981/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-262255961/1000000000) := sin_encl2 _ (1745/512) (iadd (-1323350981/5000000000) (-262255961/1000000000) (imul_py (-1317315909/5000000000) (-1317314877/5000000000) pt229.2 hd2.1 (by norm_num)) (imul_nx (-47149/39062500) (47149/39062500) pt229.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-2412497757/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-9643390463/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-1323350981/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-262255961/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-6446412987/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-3212291161/5000000000) := imul_px (-6446412987/10000000000) (-3212291161/5000000000) hp2 hc2 (by norm_num)
  have hi2 : (-1768056971/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-1747191527/10000000000) := imul_px (-1768056971/10000000000) (-1747191527/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (3553587013/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (1787708839/5000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-1768056971/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-1747191527/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (8813665/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (8851575/16777216) := rpow_mid 3 (by norm_num) rp181 rp182 h1 h2
  have hx3r : (31454917742974306907/2048000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (125849333503899842447/8192000000000000000) := imul_nn (31454917742974306907/2048000000000000000) (125849333503899842447/8192000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (2928121/1048576) (2932231/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (5723/2048) (2055/1048576) (by norm_num) hx3
  have hc3r : (-1882019703/2000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9396744883/10000000000) := cos_encl2 _ (5723/2048) (isub (-1882019703/2000000000) (-9396744883/10000000000) (imul_py (-9403430729/10000000000) (-9403412669/10000000000) pt230.1 hd3.1 (by norm_num)) (imul_px (-3333893/5000000000) (3333893/5000000000) pt230.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (3383841871/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (855176527/2500000000) := sin_encl2 _ (5723/2048) (iadd (3383841871/10000000000) (855176527/2500000000) (imul_nn (1701135361/5000000000) (3402277257/10000000000) pt230.2 hd3.1 (by norm_num)) (imul_nx (-18428851/10000000000) (18428851/10000000000) pt230.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-1882019703/2000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-9396744883/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (3383841871/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (855176527/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-1241180193/2500000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-4936442463/10000000000) := imul_px (-1241180193/2500000000) (-4936442463/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (888825913/5000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (1804747383/10000000000) := imul_nn (888825913/5000000000) (1804747383/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (-1411133759/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-272204957/2000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (1918971/2000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (3597241/625000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (3723233/8388608) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (7486905/16777216) := rpow_mid 4 (by norm_num) rp183 rp184 h1 h2
  have hx4r : (39691687000377445977/2048000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (7940208897473435567/409600000000000000) := imul_nn (39691687000377445977/2048000000000000000) (7940208897473435567/409600000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (556461/1048576) (561747/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (273/512) (2643/1048576) (by norm_num) hx4
  have hc4r : (13758391/16000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (8624645479/10000000000) := cos_encl2 _ (273/512) (isub (13758391/16000000) (8624645479/10000000000) (imul_nn (1076475781/1250000000) (4305916803/5000000000) pt231.1 hd4.1 (by norm_num)) (imul_px (-12811873/10000000000) (12811873/10000000000) pt231.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (2530610709/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (2552325437/5000000000) := sin_encl2 _ (273/512) (iadd (2530610709/5000000000) (2552325437/5000000000) (imul_nn (635366009/1250000000) (254147211/500000000) pt231.2 hd4.1 (by norm_num)) (imul_px (-10853327/5000000000) (10853327/5000000000) pt231.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (13758391/16000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (8624645479/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (2530610709/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (2552325437/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (3816611721/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (962196311/2500000000) := imul_nn (3816611721/10000000000) (962196311/2500000000) hp4 hc4 (by norm_num)
  have hi4 : (28079907/125000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (2277972469/10000000000) := imul_nn (28079907/125000000) (2277972469/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (1202738981/5000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (2487760459/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (451197483/2000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (93421133/400000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (6533817/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (6575029/16777216) := rpow_mid 5 (by norm_num) rp185 rp186 h1 h2
  have hx5r : (92161243179660441921/4096000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (18436594118316540947/819200000000000000) := imul_nn (92161243179660441921/4096000000000000000) (18436594118316540947/819200000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3827915/1048576) (3833653/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (3741/1024) (2869/1048576) (by norm_num) hx5
  have hc5r : (-8732396231/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8705567169/10000000000) := cos_encl2 _ (3741/1024) (isub (-8732396231/10000000000) (-8705567169/10000000000) (imul_py (-8718998019/10000000000) (-8718965381/10000000000) pt232.1 hd5.1 (by norm_num)) (imul_nx (-3349553/2500000000) (3349553/2500000000) pt232.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-4920699203/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1218242229/2500000000) := sin_encl2 _ (3741/1024) (iadd (-4920699203/10000000000) (-1218242229/2500000000) (imul_py (-195873729/400000000) (-2448412447/5000000000) pt232.2 hd5.1 (by norm_num)) (imul_nx (-11927989/5000000000) (11927989/5000000000) pt232.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-8732396231/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-8705567169/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-4920699203/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-1218242229/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-3342037/9765625) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-339034693/1000000000) := imul_px (-3342037/9765625) (-339034693/1000000000) hp5 hc5 (by norm_num)
  have hi5 : (-964216589/5000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-1897757479/10000000000) := imul_px (-964216589/5000000000) (-1897757479/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (-508383963/5000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-902586471/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (327554237/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (218885423/5000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (2935903/8388608) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (1478263/4194304) := rpow_mid 6 (by norm_num) rp187 rp188 h1 h2
  have hx6r : (102601522486352629823/4096000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (41050284495716667317/1638400000000000000) := imul_nn (102601522486352629823/4096000000000000000) (41050284495716667317/1638400000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (6500795/1048576) (6507077/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (12703/2048) (3141/1048576) (by norm_num) hx6
  have hc6r : (4982561111/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9969987379/10000000000) := cos_encl2 _ (12703/2048) (isub (4982561111/5000000000) (9969987379/10000000000) (imul_nn (249188311/250000000) (9967577161/10000000000) pt233.1 hd6.1 (by norm_num)) (imul_nx (-1205109/5000000000) (1205109/5000000000) pt233.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-417236473/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-774753759/10000000000) := sin_encl2 _ (12703/2048) (iadd (-417236473/5000000000) (-774753759/10000000000) (imul_py (-402307579/5000000000) (-804611547/10000000000) pt233.2 hd6.1 (by norm_num)) (imul_px (-7464447/2500000000) (7464447/2500000000) pt233.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (4982561111/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (9969987379/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-417236473/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-774753759/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (1743831171/5000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (3513875831/10000000000) := imul_nn (1743831171/5000000000) (3513875831/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (-147053061/5000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-135576837/5000000000) := imul_px (-147053061/5000000000) (-135576837/5000000000) hp6 hs6 (by norm_num)
  have hS6 : (154430901/625000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (32641117/125000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (6689623/2000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (41654293/2500000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (5364695/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (2702817/8388608) := rpow_mid 7 (by norm_num) rp189 rp190 h1 h2
  have hx7r : (111428652865300904677/4096000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (55727461326208834203/2048000000000000000) := imul_nn (111428652865300904677/4096000000000000000) (55727461326208834203/2048000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (2172099/1048576) (2178877/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (4249/2048) (3389/1048576) (by norm_num) hx7
  have hc7r : (-2428420487/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4800210403/10000000000) := cos_encl2 _ (4249/2048) (isub (-2428420487/5000000000) (-4800210403/10000000000) (imul_py (-4828538299/10000000000) (-2414256539/5000000000) pt234.1 hd7.1 (by norm_num)) (imul_px (-1132107/400000000) (1132107/400000000) pt234.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (4370679029/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (8772615491/10000000000) := sin_encl2 _ (4249/2048) (iadd (4370679029/5000000000) (8772615491/10000000000) (imul_nn (1751392781/2000000000) (2189252411/2500000000) pt234.2 hd7.1 (by norm_num)) (imul_nx (-15605847/10000000000) (15605847/10000000000) pt234.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-2428420487/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-4800210403/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (4370679029/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (8772615491/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-782439253/5000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-1534918829/10000000000) := imul_px (-782439253/5000000000) (-1534918829/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (2795143119/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (1413272279/5000000000) := imul_nn (2795143119/10000000000) (1413272279/5000000000) hp7 hs7 (by norm_num)
  have hS7 : (90601591/1000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (1076370531/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (1414295617/5000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (299316173/1000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (1240239/4194304) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (2500711/8388608) := rpow_mid 8 (by norm_num) rp191 rp192 h1 h2
  have hx8r : (119075061001158907963/4096000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (238206266924152320031/8192000000000000000) := imul_nn (119075061001158907963/4096000000000000000) (238206266924152320031/8192000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (4129623/1048576) (4137129/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (8073/2048) (3753/1048576) (by norm_num) hx8
  have hc8r : (-6990583943/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3469586961/5000000000) := cos_encl2 _ (8073/2048) (isub (-6990583943/10000000000) (-3469586961/5000000000) (imul_py (-6964901239/10000000000) (-3482428313/5000000000) pt235.1 hd8.1 (by norm_num)) (imul_nx (-1605169/625000000) (1605169/625000000) pt235.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-360029607/500000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1787672367/2500000000) := sin_encl2 _ (8073/2048) (iadd (-360029607/500000000) (-1787672367/2500000000) (imul_py (-1435132757/2000000000) (-7175617823/10000000000) pt235.2 hd8.1 (by norm_num)) (imul_nx (-4985671/2000000000) (4985671/2000000000) pt235.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-6990583943/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-3469586961/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-360029607/500000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-1787672367/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-2083948871/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-2051886111/10000000000) := imul_px (-2083948871/10000000000) (-2051886111/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (-214655399/1000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-132151901/625000000) := imul_px (-214655399/1000000000) (-132151901/625000000) hp8 hs8 (by norm_num)
  have hS8 : (-1177932961/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-48775779/500000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (170509311/2500000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (439365657/5000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (2315065/8388608) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (2335023/8388608) := rpow_mid 9 (by norm_num) rp193 rp194 h1 h2
  have hx9r : (31454917742987591923/1024000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (251698667007698076383/8192000000000000000) := imul_nn (31454917742987591923/1024000000000000000) (251698667007698076383/8192000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (2927917/524288) (2931923/524288) hx9r (by norm_num)
  have hd9 := dtrig _ (11445/2048) (2003/524288) (by norm_num) hx9
  have hc9r : (1531452173/2000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (7706236383/10000000000) := cos_encl2 _ (11445/2048) (isub (1531452173/2000000000) (7706236383/10000000000) (imul_nn (7681720593/10000000000) (1536355331/2000000000) pt236.1 hd9.1 (by norm_num)) (imul_nx (-1528733/625000000) (1528733/625000000) pt236.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-6431714939/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3186486499/5000000000) := sin_encl2 _ (11445/2048) (iadd (-6431714939/10000000000) (-3186486499/5000000000) (imul_py (-6402367331/10000000000) (-3201160303/5000000000) pt236.2 hd9.1 (by norm_num)) (imul_px (-3668451/1250000000) (3668451/1250000000) pt236.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (1531452173/2000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (7706236383/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-6431714939/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-3186486499/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (1056614913/5000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (2145080471/10000000000) := imul_nn (1056614913/5000000000) (2145080471/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (-447577307/2500000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-1758795587/10000000000) := imul_px (-447577307/2500000000) (-1758795587/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (187059373/2000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (1169564891/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-69266999/625000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-880064273/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (4352935/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (4392269/16777216) := rpow_mid 10 (by norm_num) rp195 rp196 h1 h2
  have hx10r : (13185293018006445793/409600000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (131884015078924566357/4096000000000000000) := imul_nn (13185293018006445793/409600000000000000) (131884015078924566357/4096000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (811927/1048576) (820329/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (797/1024) (4201/1048576) (by norm_num) hx10
  have hc10r : (1418550577/2000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (142981329/200000000) := cos_encl2 _ (797/1024) (isub (1418550577/2000000000) (142981329/200000000) (imul_nn (1780220273/2500000000) (7120938243/10000000000) pt237.1 hd10.1 (by norm_num)) (imul_px (-28128207/10000000000) (28128207/10000000000) pt237.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (6992257577/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (7049372377/10000000000) := sin_encl2 _ (797/1024) (iadd (6992257577/10000000000) (7049372377/10000000000) (imul_nn (7020786803/10000000000) (7020843151/10000000000) pt237.2 hd10.1 (by norm_num)) (imul_px (-14264613/5000000000) (14264613/5000000000) pt237.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (1418550577/2000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (142981329/200000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (6992257577/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (7049372377/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (230031403/1250000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (1871622977/10000000000) := imul_nn (230031403/1250000000) (1871622977/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (1814177199/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (369104621/2000000000) := imul_nn (1814177199/10000000000) (369104621/2000000000) hp10 hs10 (by norm_num)
  have hS10 : (2775548089/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (760296967/2500000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (141181043/2000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (60341177/625000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (4116505/16777216) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4155249/16777216) := rpow_mid 11 (by norm_num) rp197 rp198 h1 h2
  have hx11r : (68655338503099731571/2048000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (274686097184973974439/8192000000000000000) := imul_nn (68655338503099731571/2048000000000000000) (274686097184973974439/8192000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (2209543/1048576) (2218233/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (1081/512) (4345/1048576) (by norm_num) hx11
  have hc11r : (-5181450137/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-5110346621/10000000000) := cos_encl2 _ (1081/512) (isub (-5181450137/10000000000) (-5110346621/10000000000) (imul_py (-5145920469/10000000000) (-5145876289/10000000000) pt238.1 hd11.1 (by norm_num)) (imul_px (-8882417/2500000000) (8882417/2500000000) pt238.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (8552954593/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (8595674663/10000000000) := sin_encl2 _ (1081/512) (iadd (8552954593/10000000000) (8595674663/10000000000) (imul_nn (8574277821/10000000000) (1714870287/2000000000) pt238.2 hd11.1 (by norm_num)) (imul_nx (-5330807/2500000000) (5330807/2500000000) pt238.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-5181450137/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-5110346621/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (8552954593/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (8595674663/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-1283300847/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-1253889049/10000000000) := imul_px (-1283300847/10000000000) (-1253889049/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (2098577043/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (266113643/1250000000) := imul_nn (2098577043/10000000000) (266113643/1250000000) hp11 hs11 (by norm_num)
  have hS11 : (746123621/5000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (1787298819/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (1402241129/5000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (386795997/1250000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (977973/4194304) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (3950053/16777216) := rpow_mid 12 (by norm_num) rp199 rp200 h1 h2
  have hx12r : (142293209486756588569/4096000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (284653511453267059829/8192000000000000000) := imul_nn (142293209486756588569/4096000000000000000) (284653511453267059829/8192000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (1742445/524288) (1746835/524288) hx12r (by norm_num)
  have hd12 := dtrig _ (6815/2048) (2195/524288) (by norm_num) hx12
  have hc12r : (-9835180751/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1227450797/1250000000) := cos_encl2 _ (6815/2048) (isub (-9835180751/10000000000) (-1227450797/1250000000) (imul_py (-2456859157/2500000000) (-9827350499/10000000000) pt239.1 hd12.1 (by norm_num)) (imul_nx (-7744123/10000000000) (7744123/10000000000) pt239.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-189087067/1000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-180856677/1000000000) := sin_encl2 _ (6815/2048) (iadd (-189087067/1000000000) (-180856677/1000000000) (imul_py (-924863413/5000000000) (-924855307/5000000000) pt239.2 hd12.1 (by norm_num)) (imul_nx (-10285961/2500000000) (10285961/2500000000) pt239.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-9835180751/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-1227450797/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-189087067/1000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-180856677/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-2315609767/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-1144803751/5000000000) := imul_px (-2315609767/10000000000) (-1144803751/5000000000) hp12 hc12 (by norm_num)
  have hi12 : (-445189439/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-210848983/5000000000) := imul_px (-445189439/10000000000) (-210848983/5000000000) hp12 hs12 (by norm_num)
  have hS12 : (-32934501/400000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-502308683/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (2359292819/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (267267001/1000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (933165/4194304) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (942563/4194304) := rpow_mid 13 (by norm_num) rp201 rp202 h1 h2
  have hx13r : (146876695056266280537/4096000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (29382264374539374379/819200000000000000) := imul_nn (146876695056266280537/4096000000000000000) (29382264374539374379/819200000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (4658249/1048576) (4667319/1048576) hx13r (by norm_num)
  have hd13 := dtrig _ (9107/2048) (4535/1048576) (by norm_num) hx13
  have hc13r : (-2666727527/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2583238023/10000000000) := cos_encl2 _ (9107/2048) (isub (-2666727527/10000000000) (-2583238023/10000000000) (imul_py (-2624995051/10000000000) (-2624970499/10000000000) pt240.1 hd13.1 (by norm_num)) (imul_nx (-10433119/2500000000) (10433119/2500000000) pt240.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-9660674147/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9637878149/10000000000) := sin_encl2 _ (9107/2048) (iadd (-9660674147/10000000000) (-9637878149/10000000000) (imul_py (-9649321271/10000000000) (-385969241/400000000) pt240.2 hd13.1 (by norm_num)) (imul_nx (-2838219/2500000000) (2838219/2500000000) pt240.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-2666727527/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-2583238023/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-9660674147/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-9637878149/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-299639547/5000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-574728801/10000000000) := imul_px (-299639547/5000000000) (-574728801/10000000000) hp13 hc13 (by norm_num)
  have hi13 : (-2170990469/10000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-2144272461/10000000000) := imul_px (-2170990469/10000000000) (-2144272461/10000000000) hp13 hs13 (by norm_num)
  have hS13 : (-1422641619/10000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-269259371/2500000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (3766047/200000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (528397549/10000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (1787023/8388608) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (1805543/8388608) := rpow_mid 14 (by norm_num) rp203 rp204 h1 h2
  have hx14r : (1889004248321310077/51200000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (37788991784939882507/1024000000000000000) := imul_nn (1889004248321310077/51200000000000000) (37788991784939882507/1024000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (1436137/262144) (1438487/262144) hx14r (by norm_num)
  have hd14 := dtrig _ (11229/2048) (1175/262144) (by norm_num) hx14
  have hc14r : (3466430313/5000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (3498627721/5000000000) := cos_encl2 _ (11229/2048) (isub (3466430313/5000000000) (3498627721/5000000000) (imul_nn (139300461/200000000) (3482546509/5000000000) pt241.1 hd14.1 (by norm_num)) (imul_nx (-4020303/1250000000) (4020303/1250000000) pt241.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-225209283/312500000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-446511633/625000000) := sin_encl2 _ (11229/2048) (iadd (-225209283/312500000) (-446511633/625000000) (imul_py (-7175477633/10000000000) (-7175405551/10000000000) pt241.2 hd14.1 (by norm_num)) (imul_px (-31219423/10000000000) (31219423/10000000000) pt241.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (3466430313/5000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (3498627721/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-225209283/312500000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-446511633/625000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (184613189/1250000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (1506071757/10000000000) := imul_nn (184613189/1250000000) (1506071757/10000000000) hp14 hc14 (by norm_num)
  have hi14 : (-775575723/5000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-1521924129/10000000000) := imul_px (-775575723/5000000000) (-1521924129/10000000000) hp14 hs14 (by norm_num)
  have hS14 : (54263893/10000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (429034273/10000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-170356137/1250000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (-49676329/500000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (3432445/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (433619/2097152) := rpow_mid 15 (by norm_num) rp205 rp206 h1 h2
  have hx15r : (155071078665662081273/4096000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (1211778416745952627/32000000000000000) := imul_nn (155071078665662081273/4096000000000000000) (1211778416745952627/32000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 6 (167807/1048576) (177281/1048576) hx15r (by norm_num)
  have hd15 := dtrig _ (337/2048) (4737/1048576) (by norm_num) hx15
  have hc15r : (394296783/400000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (4936160291/5000000000) := cos_encl2 _ (337/2048) (isub (394296783/400000000) (4936160291/5000000000) (imul_nn (4932409873/5000000000) (9864920411/10000000000) pt242.1 hd15.1 (by norm_num)) (imul_px (-7400171/10000000000) (7400171/10000000000) pt242.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (1593509929/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (420664323/2500000000) := sin_encl2 _ (337/2048) (iadd (1593509929/10000000000) (420664323/2500000000) (imul_nn (409518813/2500000000) (1638091969/10000000000) pt242.2 hd15.1 (by norm_num)) (imul_px (-44565323/10000000000) (44565323/10000000000) pt242.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (394296783/400000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (4936160291/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (1593509929/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (420664323/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (2016726167/10000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (2041256799/10000000000) := imul_nn (2016726167/10000000000) (2041256799/10000000000) hp15 hc15 (by norm_num)
  have hi15 : (163007831/5000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (86978933/2500000000) := imul_nn (163007831/5000000000) (86978933/2500000000) hp15 hs15 (by norm_num)
  have hS15 : (103549503/500000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (19299149/78125000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-518416717/5000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-20175339/312500000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (3305069/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (417633/2097152) := rpow_mid 16 (by norm_num) rp207 rp208 h1 h2
  have hx16r : (79383374000781404723/2048000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (79402088974709039457/2048000000000000000) := imul_nn (79383374000781404723/2048000000000000000) (79402088974709039457/2048000000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (1113899/1048576) (1123541/1048576) hx16r (by norm_num)
  have hd16 := dtrig _ (2185/2048) (4821/1048576) (by norm_num) hx16
  have hc16r : (4788147263/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1217180567/2500000000) := cos_encl2 _ (2185/2048) (isub (4788147263/10000000000) (1217180567/2500000000) (imul_nn (150887789/312500000) (4828460283/10000000000) pt243.1 hd16.1 (by norm_num)) (imul_px (-8052397/2000000000) (8052397/2000000000) pt243.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (4367380233/5000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (8779252299/10000000000) := sin_encl2 _ (2185/2048) (iadd (4367380233/5000000000) (8779252299/10000000000) (imul_nn (1094620013/1250000000) (8757052661/10000000000) pt243.2 hd16.1 (by norm_num)) (imul_px (-11099819/5000000000) (11099819/5000000000) pt243.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (4788147263/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (1217180567/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (4367380233/5000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (8779252299/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (471626433/5000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (60598227/625000000) := imul_nn (471626433/5000000000) (60598227/625000000) hp16 hc16 (by norm_num)
  have hi16 : (1720725657/10000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (437081513/2500000000) := imul_nn (1720725657/10000000000) (437081513/2500000000) hp16 hs16 (by norm_num)
  have hS16 : (1507121463/5000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (214991419/625000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (683892223/10000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (275678801/2500000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (1594863/8388608) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (3225229/16777216) := rpow_mid 17 (by norm_num) rp209 rp210 h1 h2
  have hx17r : (40559573930159317397/1024000000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (324553088201774236383/8192000000000000000) := imul_nn (40559573930159317397/1024000000000000000) (324553088201774236383/8192000000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (2002615/1048576) (2012489/1048576) hx17r (by norm_num)
  have hd17 := dtrig _ (3921/2048) (4937/1048576) (by norm_num) hx17
  have hc17r : (-3414570991/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-332587691/1000000000) := cos_encl2 _ (3921/2048) (isub (-3414570991/10000000000) (-332587691/1000000000) (imul_py (-3370242629/10000000000) (-421275659/1250000000) pt244.1 hd17.1 (by norm_num)) (imul_px (-22164181/5000000000) (22164181/5000000000) pt244.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (9398987181/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (94308277/100000000) := sin_encl2 _ (3921/2048) (iadd (9398987181/10000000000) (94308277/100000000) (imul_nn (4707427631/5000000000) (9414959619/10000000000) pt244.2 hd17.1 (by norm_num)) (imul_nx (-15868081/10000000000) (15868081/10000000000) pt244.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (-3414570991/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-332587691/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (9398987181/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (94308277/100000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (-328206223/5000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-632323983/10000000000) := imul_px (-328206223/5000000000) (-632323983/10000000000) hp17 hc17 (by norm_num)
  have hi17 : (4467397/25000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (1812969387/10000000000) := imul_nn (4467397/25000000) (1812969387/10000000000) hp17 hs17 (by norm_num)
  have hS17 : (29472881/125000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (2807538721/10000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (2470851023/10000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (2915684591/10000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (3084667/16777216) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (3119697/16777216) := rpow_mid 18 (by norm_num) rp211 rp212 h1 h2
  have hx18r : (20688919746544276489/512000000000000000) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (16555037799119095709/409600000000000000) := imul_nn (20688919746544276489/512000000000000000) (16555037799119095709/409600000000000000) hT hL18 (by norm_num)
  have hx18 := ared 6 (2840519/1048576) (2850873/1048576) hx18r (by norm_num)
  have hd18 := dtrig _ (2779/1024) (5177/1048576) (by norm_num) hx18
  have hc18r : (-1823919069/2000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9078525443/10000000000) := cos_encl2 _ (2779/1024) (isub (-1823919069/2000000000) (-9078525443/10000000000) (imul_py (-2274778961/2500000000) (-568687809/625000000) pt245.1 hd18.1 (by norm_num)) (imul_px (-20479501/10000000000) (20479501/10000000000) pt245.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18r : (1025762017/2500000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (167717857/400000000) := sin_encl2 _ (2779/1024) (iadd (1025762017/2500000000) (167717857/400000000) (imul_nn (32406031/78125000) (165920901/400000000) pt245.2 hd18.1 (by norm_num)) (imul_nx (-449239/100000000) (449239/100000000) pt245.1 hd18.2 (by norm_num)) (by norm_num))
  have hc18 : (-1823919069/2000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-9078525443/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc18r; exact hc18r
  have hs18 : (1025762017/2500000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (167717857/400000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs18r; exact hs18r
  have hr18 : (-1695774451/10000000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-417295513/2500000000) := imul_px (-1695774451/10000000000) (-417295513/2500000000) hp18 hc18 (by norm_num)
  have hi18 : (75438839/1000000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (194917953/2500000000) := imul_nn (75438839/1000000000) (194917953/2500000000) hp18 hs18 (by norm_num)
  have hS18 : (662056029/10000000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (1138356669/10000000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (3225239413/10000000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (3695356403/10000000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (747119/4194304) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (3023053/16777216) := rpow_mid 19 (by norm_num) rp213 rp214 h1 h2
  have hx19r : (168607409263953969237/4096000000000000000) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (42161789797569480101/1024000000000000000) := imul_nn (168607409263953969237/4096000000000000000) (42161789797569480101/1024000000000000000) hT hL19 (by norm_num)
  have hx19 := ared 6 (908277/262144) (910859/262144) hx19r (by norm_num)
  have hd19 := dtrig _ (3553/1024) (1291/262144) (by norm_num) hx19
  have hc19r : (-2370581329/2500000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4725233841/5000000000) := cos_encl2 _ (3553/1024) (isub (-2370581329/2500000000) (-4725233841/5000000000) (imul_py (-4733226949/5000000000) (-94663391/100000000) pt246.1 hd19.1 (by norm_num)) (imul_nx (-7935709/5000000000) (7935709/5000000000) pt246.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19r : (-3269390789/10000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-317611141/1000000000) := sin_encl2 _ (3553/1024) (iadd (-3269390789/10000000000) (-317611141/1000000000) (imul_py (-3222770641/10000000000) (-1611365779/5000000000) pt246.2 hd19.1 (by norm_num)) (imul_nx (-11655037/2500000000) (11655037/2500000000) pt246.1 hd19.2 (by norm_num)) (by norm_num))
  have hc19 : (-2370581329/2500000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-4725233841/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc19r; exact hc19r
  have hs19 : (-3269390789/10000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-317611141/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs19r; exact hs19r
  have hr19 : (-427150309/2500000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-1683383933/10000000000) := imul_px (-427150309/2500000000) (-1683383933/10000000000) hp19 hc19 (by norm_num)
  have hi19 : (-589104989/10000000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-565751357/10000000000) := imul_px (-589104989/10000000000) (-565751357/10000000000) hp19 hs19 (by norm_num)
  have hS19 : (-1046545207/10000000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (-8516051/156250000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (329516803/1250000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (1564802523/5000000000) := SI_step 18 hI18 hi19 (by norm_num)
  have hL20 := logb20
  have hp20 : (2899995/16777216) ≤ (((20:ℕ)):ℝ)^(-σ) ∧ (((20:ℕ)):ℝ)^(-σ) ≤ (2934135/16777216) := rpow_mid 20 (by norm_num) rp215 rp216 h1 h2
  have hx20r : (171544617180468244887/4096000000000000000) ≤ t * Real.log (((20:ℕ)):ℝ) ∧ t * Real.log (((20:ℕ)):ℝ) ≤ (343170119132532970511/8192000000000000000) := imul_nn (171544617180468244887/4096000000000000000) (343170119132532970511/8192000000000000000) hT hL20 (by norm_num)
  have hx20 := ared 6 (4385033/1048576) (4395767/1048576) hx20r (by norm_num)
  have hd20 := dtrig _ (8575/2048) (5367/1048576) (by norm_num) hx20
  have hc20r : (-5059675027/10000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-310690483/625000000) := cos_encl2 _ (8575/2048) (isub (-5059675027/10000000000) (-310690483/625000000) (imul_py (-2507697113/5000000000) (-5015328529/10000000000) pt247.1 hd20.1 (by norm_num)) (imul_nx (-44280801/10000000000) (44280801/10000000000) pt247.2 hd20.2 (by norm_num)) (by norm_num))
  have hs20r : (-8677018561/10000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8625563949/10000000000) := sin_encl2 _ (8575/2048) (iadd (-8677018561/10000000000) (-8625563949/10000000000) (imul_py (-8651347917/10000000000) (-8651234593/10000000000) pt247.2 hd20.1 (by norm_num)) (imul_nx (-6417661/2500000000) (6417661/2500000000) pt247.1 hd20.2 (by norm_num)) (by norm_num))
  have hc20 : (-5059675027/10000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ≤ (-310690483/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc20r; exact hc20r
  have hs20 : (-8677018561/10000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ≤ (-8625563949/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs20r; exact hs20r
  have hr20 : (-884876823/10000000000) ≤ rr 20 σ t ∧ rr 20 σ t ≤ (-859261367/10000000000) := imul_px (-884876823/10000000000) (-859261367/10000000000) hp20 hc20 (by norm_num)
  have hi20 : (-379376767/2500000000) ≤ ii 20 σ t ∧ ii 20 σ t ≤ (-1490956087/10000000000) := imul_px (-379376767/2500000000) (-1490956087/10000000000) hp20 hs20 (by norm_num)
  have hS20 : (-193142203/1000000000) ≤ SR 20 σ t ∧ SR 20 σ t ≤ (-1404288631/10000000000) := SR_step 19 hS19 hr20 (by norm_num)
  have hI20 : (279656839/2500000000) ≤ SI 20 σ t ∧ SI 20 σ t ≤ (1638648959/10000000000) := SI_step 19 hI19 hi20 (by norm_num)
  have hL21 := logb21
  have hp21 : (352283/2097152) ≤ (((21:ℕ)):ℝ)^(-σ) ∧ (((21:ℕ)):ℝ)^(-σ) ≤ (1425993/8388608) := rpow_mid 21 (by norm_num) rp217 rp218 h1 h2
  have hx21r : (174338488351302429503/4096000000000000000) ≤ t * Real.log (((21:ℕ)):ℝ) ∧ t * Real.log (((21:ℕ)):ℝ) ≤ (2179744867553962681/51200000000000000) := imul_nn (174338488351302429503/4096000000000000000) (2179744867553962681/51200000000000000) hT hL21 (by norm_num)
  have hx21 := ared 6 (637533/131072) (638883/131072) hx21r (by norm_num)
  have hd21 := dtrig _ (2493/512) (675/131072) (by norm_num) hx21
  have hc21r : (1510217343/10000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1611972089/10000000000) := cos_encl2 _ (2493/512) (isub (1510217343/10000000000) (1611972089/10000000000) (imul_nn (312216873/2000000000) (1561105067/10000000000) pt248.1 hd21.1 (by norm_num)) (imul_nx (-25433511/5000000000) (25433511/5000000000) pt248.2 hd21.2 (by norm_num)) (by norm_num))
  have hs21r : (-4942717703/5000000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4934612769/5000000000) := sin_encl2 _ (2493/512) (iadd (-4942717703/5000000000) (-4934612769/5000000000) (imul_py (-4938697981/5000000000) (-4938632491/5000000000) pt248.2 hd21.1 (by norm_num)) (imul_px (-2009861/2500000000) (2009861/2500000000) pt248.1 hd21.2 (by norm_num)) (by norm_num))
  have hc21 : (1510217343/10000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ≤ (1611972089/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc21r; exact hc21r
  have hs21 : (-4942717703/5000000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ≤ (-4934612769/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs21r; exact hs21r
  have hr21 : (126844381/5000000000) ≤ rr 21 σ t ∧ rr 21 σ t ≤ (54804347/2000000000) := imul_nn (126844381/5000000000) (54804347/2000000000) hp21 hc21 (by norm_num)
  have hi21 : (-336088221/2000000000) ≤ ii 21 σ t ∧ ii 21 σ t ≤ (-1657848539/10000000000) := imul_px (-336088221/2000000000) (-1657848539/10000000000) hp21 hs21 (by norm_num)
  have hS21 : (-419433317/2500000000) ≤ SR 21 σ t ∧ SR 21 σ t ≤ (-70641681/625000000) := SR_step 20 hS20 hr21 (by norm_num)
  have hI21 : (-561813749/10000000000) ≤ SI 21 σ t ∧ SI 21 σ t ≤ (-959979/500000000) := SI_step 20 hI20 hi21 (by norm_num)
  have e1 := imul_nx (29250071/625000000) (701240077/10000000000) hM hS21 (by norm_num)
  have e2 := imul_px (-7856134081/10000000000) (-6710361/250000000) hT hI21 (by norm_num)
  have e3 := icmul (2663732001/5000000000) (1150891287/2000000000) (((21:ℕ)):ℝ) (by positivity) hr21 (by norm_num)
  have hPR : (-2060668943/10000000000) ≤ PRe 21 σ t ∧ PRe 21 σ t ≤ (773410259/1250000000) := iadd (-2060668943/10000000000) (773410259/1250000000) (iadd (-1477626589/2000000000) (432825637/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-586515439/250000000) (-7900692537/5000000000) hT hS21 (by norm_num)
  have f2 := imul_nx (3974913/5000000000) (234820591/10000000000) hM hI21 (by norm_num)
  have f3 := icmul (-7057852641/2000000000) (-34814819319/10000000000) (((21:ℕ)):ℝ) (by positivity) hi21 (by norm_num)
  have hPI : (694961323/625000000) ≤ PIm 21 σ t ∧ PIm 21 σ t ≤ (3895985661/2000000000) := isub (694961323/625000000) (3895985661/2000000000) (isub (-23695438151/10000000000) (-158093349/100000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (149/256) ≤ σ ∧ σ ≤ (75/128) := ⟨h1, h2⟩
  have h2s : (21/128) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (11/64) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-114532523/10000000000) (-105043003/10000000000) hM hr21 (by norm_num)
  have u2 := imul_px (-11749241327/5000000000) (-23177094943/10000000000) hT hi21 (by norm_num)
  have hY := iadd (-23613015177/10000000000) (-11641068973/5000000000) u1 u2 (by norm_num)
  have v1 := imul_nn (3546625873/10000000000) (3831788551/10000000000) hT hr21 (by norm_num)
  have v2 := imul_nx (68645291/1000000000) (702371869/10000000000) hM hi21 (by norm_num)
  have hYI := isub (711063501/2500000000) (3145335641/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-489807129/2000000000) (-301246643/1250000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-195783749357/1000000000) (-1956876774429/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (22936305999/10000000000) (24034175873/10000000000) hT h2s (by norm_num)
  have g1 := imul_py (-13412250671/2500000000) (-49643764629/10000000000) hw hr21 (by norm_num)
  have g2 := imul_px (-4038801707/10000000000) (-3802492139/10000000000) hwi hi21 (by norm_num)
  have hZ := iadd (-57687804391/10000000000) (-417548881/78125000) g1 g2 (by norm_num)
  have g3 := imul_nn (581868307/10000000000) (329294329/5000000000) hwi hr21 (by norm_num)
  have g4 := imul_nx (324420530149/10000000000) (329003060111/10000000000) hw hi21 (by norm_num)
  have hZI := isub (-82105297951/2500000000) (-323761941491/10000000000) g3 g4 (by norm_num)
  have hPR2 : (9351480171/10000000000) ≤ PRe2 21 σ t ∧ PRe2 21 σ t ≤ (17781701341/10000000000) := PRe2_encl 21 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (8243454649/10000000000) ≤ PIm2 21 σ t ∧ PIm2 21 σ t ≤ (8386515847/5000000000) := PIm2_encl 21 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (9351480171/10000000000)^2 ≤ PRe2 21 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (8243454649/10000000000)^2 ≤ PIm2 21 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 21 σ t (149/256) (75/128) (114553/8192) (1425993/8388608) (9351480171/10000000000) (8243454649/10000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp21.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile7 (σ t : ℝ) (h1 : (149/256) ≤ σ) (h2 : σ ≤ (75/128)) (h3 : (114553/8192) ≤ t) (h4 : t ≤ (28645/2048)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (114553/8192) ≤ t ∧ t ≤ (28645/2048) := ⟨h3, h4⟩
  have hM : (-107/256) ≤ σ - 1 ∧ σ - 1 ≤ (-53/128) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2794313/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11207561/16777216) := rpow_mid 2 (by norm_num) rp179 rp180 h1 h2
  have hx2r : (39701044487288365371/4096000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (1985520098716508993/204800000000000000) := imul_nn (39701044487288365371/4096000000000000000) (1985520098716508993/204800000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (3575069/1048576) (3577571/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (6985/2048) (1251/1048576) (by norm_num) hx2
  have hc2r : (-96434049/100000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4818527691/5000000000) := cos_encl2 _ (6985/2048) (isub (-96434049/100000000) (-4818527691/5000000000) (imul_py (-2410058393/2500000000) (-964022671/1000000000) pt249.1 hd2.1 (by norm_num)) (imul_nx (-3097/9765625) (3097/9765625) pt249.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-2669676691/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1323336151/5000000000) := sin_encl2 _ (6985/2048) (iadd (-2669676691/10000000000) (-1323336151/5000000000) (imul_py (-2658175443/10000000000) (-53163471/200000000) pt249.2 hd2.1 (by norm_num)) (imul_nx (-179707/156250000) (179707/156250000) pt249.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-96434049/100000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-4818527691/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-2669676691/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-1323336151/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-805251663/1250000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-6420361789/10000000000) := imul_px (-805251663/1250000000) (-6420361789/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (-1783404611/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-1763255791/10000000000) := imul_px (-1783404611/10000000000) (-1763255791/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (444748337/1250000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (3579638211/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-1783404611/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-1763255791/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (8813665/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (8851575/16777216) := rpow_mid 3 (by norm_num) rp181 rp182 h1 h2
  have hx3r : (62924666751845620717/4096000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (6293949801784695271/409600000000000000) := imul_nn (62924666751845620717/4096000000000000000) (6293949801784695271/409600000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (366475/131072) (366965/131072) hx3r (by norm_num)
  have hd3 := dtrig _ (2865/1024) (245/131072) (by norm_num) hx3
  have hc3r : (-2355326021/2500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9408688779/10000000000) := cos_encl2 _ (2865/1024) (isub (-2355326021/2500000000) (-9408688779/10000000000) (imul_py (-588437791/625000000) (-9414988207/10000000000) pt250.1 hd3.1 (by norm_num)) (imul_px (-1574857/2500000000) (1574857/2500000000) pt250.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (3352512381/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (846928839/2500000000) := sin_encl2 _ (2865/1024) (iadd (3352512381/10000000000) (846928839/2500000000) (imul_nn (842527731/2500000000) (3370116813/10000000000) pt250.2 hd3.1 (by norm_num)) (imul_nx (-17598543/10000000000) (17598543/10000000000) pt250.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-2355326021/2500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-9408688779/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (3352512381/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (846928839/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-2485316387/5000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-2471358507/5000000000) := imul_px (-2485316387/5000000000) (-2471358507/5000000000) hp3 hc3 (by norm_num)
  have hi3 : (1761193337/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (446835407/2500000000) := imul_nn (1761193337/10000000000) (446835407/2500000000) hp3 hs3 (by norm_num)
  have hS3 : (-706323039/5000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-1363078803/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (-11105637/5000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (24085837/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (3723233/8388608) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (7486905/16777216) := rpow_mid 4 (by norm_num) rp183 rp184 h1 h2
  have hx4r : (79402088974629997887/4096000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (397104019743047431/20480000000000000) := imul_nn (79402088974629997887/4096000000000000000) (397104019743047431/20480000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (140435/262144) (141677/262144) hx4r (by norm_num)
  have hd4 := dtrig _ (551/1024) (621/262144) (by norm_num) hx4
  have hc4r : (8574747291/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (343962103/400000000) := cos_encl2 _ (551/1024) (isub (8574747291/10000000000) (343962103/400000000) (imul_nn (1717377577/2000000000) (8586911981/10000000000) pt251.1 hd4.1 (by norm_num)) (imul_px (-6070297/5000000000) (6070297/5000000000) pt251.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (5104577279/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (5145275197/10000000000) := sin_encl2 _ (551/1024) (iadd (5104577279/10000000000) (5145275197/10000000000) (imul_nn (5124919047/10000000000) (5124933429/10000000000) pt251.2 hd4.1 (by norm_num)) (imul_px (-2542721/1250000000) (2542721/1250000000) pt251.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (8574747291/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (343962103/400000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (5104577279/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (5145275197/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (19029249/50000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (38373643/100000000) := imul_nn (19029249/50000000) (38373643/100000000) hp4 hc4 (by norm_num)
  have hi4 : (2265635797/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (2296101249/10000000000) := imul_nn (2265635797/10000000000) (2296101249/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (1196601861/5000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (2474285497/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (2243424523/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (1160093543/5000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (6533817/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (6575029/16777216) := rpow_mid 5 (by norm_num) rp185 rp186 h1 h2
  have hx5r : (184365941182956579351/8192000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (922046980034005771/40960000000000000) := imul_nn (184365941182956579351/8192000000000000000) (922046980034005771/40960000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3833617/1048576) (3839215/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (7493/2048) (2799/1048576) (by norm_num) hx5
  have hc5r : (-4352883553/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2169835969/2500000000) := cos_encl2 _ (7493/2048) (isub (-4352883553/5000000000) (-2169835969/2500000000) (imul_py (-271642843/312500000) (-4346270003/5000000000) pt252.1 hd5.1 (by norm_num)) (imul_nx (-1319613/1000000000) (1319613/1000000000) pt252.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-4966806301/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4920381929/10000000000) := sin_encl2 _ (7493/2048) (iadd (-4966806301/10000000000) (-4920381929/10000000000) (imul_py (-2471801461/5000000000) (-1235896327/2500000000) pt252.2 hd5.1 (by norm_num)) (imul_nx (-23203379/10000000000) (23203379/10000000000) pt252.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-4352883553/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-2169835969/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-4966806301/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-4920381929/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-3411809873/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-3380134377/10000000000) := imul_px (-3411809873/10000000000) (-3380134377/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (-973251327/5000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-1916222279/10000000000) := imul_px (-973251327/5000000000) (-1916222279/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (-1018606151/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-11323111/125000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (296921869/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (403964807/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (2935903/8388608) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (1478263/4194304) := rpow_mid 6 (by norm_num) rp187 rp188 h1 h2
  have hx6r : (205251422478374391913/8192000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (2052997999842525181/81920000000000000) := imul_nn (205251422478374391913/8192000000000000000) (2052997999842525181/81920000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (6506973/1048576) (6513187/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (12715/2048) (3107/1048576) (by norm_num) hx6
  have hc6r : (62311661/62500000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4987165803/5000000000) := cos_encl2 _ (12715/2048) (isub (62311661/62500000) (4987165803/5000000000) (imul_nn (4986038397/5000000000) (2493030143/2500000000) pt253.1 hd6.1 (by norm_num)) (imul_nx (-1105517/5000000000) (1105517/5000000000) pt253.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-775745961/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-358323289/5000000000) := sin_encl2 _ (12715/2048) (iadd (-775745961/10000000000) (-358323289/5000000000) (imul_py (-186549477/2500000000) (-746194631/10000000000) pt253.2 hd6.1 (by norm_num)) (imul_px (-29548053/10000000000) (29548053/10000000000) pt253.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (62311661/62500000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (4987165803/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-775745961/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-358323289/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (1744661259/5000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (1757703467/5000000000) := imul_nn (1744661259/5000000000) (1757703467/5000000000) hp6 hc6 (by norm_num)
  have hi6 : (-68352017/2500000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-250816921/10000000000) := imul_px (-68352017/2500000000) (-250816921/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (2470716367/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (1304779027/5000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (23513801/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (76573943/5000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (5364695/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (2702817/8388608) := rpow_mid 7 (by norm_num) rp189 rp190 h1 h2
  have hx7r : (222909845304626277587/8192000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (2787029810985748179/102400000000000000) := imul_nn (222909845304626277587/8192000000000000000) (2787029810985748179/102400000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (1089343/524288) (1092801/524288) hx7r (by norm_num)
  have hd7 := dtrig _ (2131/1024) (1729/524288) (by norm_num) hx7
  have hc7r : (-2456402197/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1213805829/2500000000) := cos_encl2 _ (2131/1024) (isub (-2456402197/5000000000) (-1213805829/2500000000) (imul_py (-976805427/2000000000) (-195360023/400000000) pt254.1 hd7.1 (by norm_num)) (imul_px (-28777259/10000000000) (28777259/10000000000) pt254.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (8710029503/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (8742290101/10000000000) := sin_encl2 _ (2131/1024) (iadd (8710029503/10000000000) (8742290101/10000000000) (imul_nn (2181534019/2500000000) (1090772941/1250000000) pt254.2 hd7.1 (by norm_num)) (imul_nx (-16106573/10000000000) (16106573/10000000000) pt254.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-2456402197/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-1213805829/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (8710029503/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (8742290101/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-158290997/1000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-1552509799/10000000000) := imul_px (-158290997/1000000000) (-1552509799/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (2785125477/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (281677369/1000000000) := imul_nn (2785125477/10000000000) (281677369/1000000000) hp7 hs7 (by norm_num)
  have hS7 : (887806397/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (211409651/2000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (1404319639/5000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (371240197/1250000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (1240239/4194304) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (2500711/8388608) := rpow_mid 8 (by norm_num) rp191 rp192 h1 h2
  have hx8r : (238206266923943146253/8192000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (11913120592288884983/409600000000000000) := imul_nn (238206266923943146253/8192000000000000000) (11913120592288884983/409600000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (4136809/1048576) (4144279/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (8087/2048) (3735/1048576) (by norm_num) hx8
  have hc8r : (-1388283003/2000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3444957053/5000000000) := cos_encl2 _ (8087/2048) (isub (-1388283003/2000000000) (-3444957053/5000000000) (imul_py (-6915686497/10000000000) (-27014229/39062500) pt255.1 hd8.1 (by norm_num)) (imul_nx (-12864259/5000000000) (12864259/5000000000) pt255.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-7247740877/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7198428067/10000000000) := sin_encl2 _ (8087/2048) (iadd (-7247740877/10000000000) (-7198428067/10000000000) (imul_py (-902888423/1250000000) (-180576539/250000000) pt255.2 hd8.1 (by norm_num)) (imul_nx (-24633493/10000000000) (24633493/10000000000) pt255.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-1388283003/2000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-3444957053/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-7247740877/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-7198428067/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-2069291221/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-101866009/500000000) := imul_px (-2069291221/10000000000) (-101866009/500000000) hp8 hc8 (by norm_num)
  have hi8 : (-432121881/2000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-212854653/1000000000) := imul_px (-432121881/2000000000) (-212854653/1000000000) hp8 hs8 (by norm_num)
  have hS8 : (-147685603/1250000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-39210877/400000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (648029873/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (420687523/5000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (2315065/8388608) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (2335023/8388608) := rpow_mid 9 (by norm_num) rp193 rp194 h1 h2
  have hx9r : (62924666751872197013/2048000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (12587899603564308919/409600000000000000) := imul_nn (62924666751872197013/2048000000000000000) (12587899603564308919/409600000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (366475/65536) (366965/65536) hx9r (by norm_num)
  have hd9 := dtrig _ (2865/512) (245/65536) (by norm_num) hx9
  have hc9r : (7704684869/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (484511637/625000000) := cos_encl2 _ (2865/512) (isub (7704684869/10000000000) (484511637/625000000) (imul_nn (7728408527/10000000000) (3864231267/5000000000) pt256.1 hd9.1 (by norm_num)) (imul_nx (-11861829/5000000000) (11861829/5000000000) pt256.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-6374825207/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6316996641/10000000000) := sin_encl2 _ (2865/512) (iadd (-6374825207/10000000000) (-6316996641/10000000000) (imul_py (-6345933097/10000000000) (-6345888751/10000000000) pt256.2 hd9.1 (by norm_num)) (imul_px (-2889211/1000000000) (2889211/1000000000) pt256.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (7704684869/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (484511637/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-6374825207/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-6316996641/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (531579443/2500000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (134866931/625000000) := imul_nn (531579443/2500000000) (134866931/625000000) hp9 hc9 (by norm_num)
  have hi9 : (-887236803/5000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-348669477/2000000000) := imul_px (-887236803/5000000000) (-348669477/2000000000) hp9 hs9 (by norm_num)
  have hS9 : (236208237/2500000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (1177598971/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-1126443733/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-901972339/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (4352935/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (4392269/16777216) := rpow_mid 10 (by norm_num) rp195 rp196 h1 h2
  have hx10r : (26376803015763972983/819200000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (6595754998883999901/204800000000000000) := imul_nn (26376803015763972983/819200000000000000) (6595754998883999901/204800000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (820317/1048576) (828323/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (805/1024) (4003/1048576) (by norm_num) hx10
  have hc10r : (7038805623/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (7092885189/10000000000) := cos_encl2 _ (805/1024) (isub (7038805623/10000000000) (7092885189/10000000000) (imul_nn (7065819661/10000000000) (7065871151/10000000000) pt257.1 hd10.1 (by norm_num)) (imul_px (-13507019/5000000000) (13507019/5000000000) pt257.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (7049234717/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (887904379/1250000000) := sin_encl2 _ (805/1024) (iadd (7049234717/10000000000) (887904379/1250000000) (imul_nn (1769052273/2500000000) (7076260657/10000000000) pt257.2 hd10.1 (by norm_num)) (imul_px (-43159/16000000) (43159/16000000) pt257.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (7038805623/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (7092885189/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (7049234717/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (887904379/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (1826254329/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (1856914743/10000000000) := imul_nn (1826254329/10000000000) (1856914743/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (1828960211/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (1859624329/10000000000) := imul_nn (1828960211/10000000000) (1859624329/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (2771087277/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (1517256857/5000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (351258239/5000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (95765199/1000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (4116505/16777216) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4155249/16777216) := rpow_mid 11 (by norm_num) rp197 rp198 h1 h2
  have hx11r : (137343048592382228501/4096000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (13737542017866977727/409600000000000000) := imul_nn (137343048592382228501/4096000000000000000) (13737542017866977727/409600000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (1108915/524288) (1113165/524288) hx11r (by norm_num)
  have hd11 := dtrig _ (1085/512) (2125/524288) (by norm_num) hx11
  have hc11r : (-327958669/625000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2589059107/5000000000) := cos_encl2 _ (1085/512) (isub (-327958669/625000000) (-2589059107/5000000000) (imul_py (-1303187467/2500000000) (-104254141/200000000) pt258.1 hd11.1 (by norm_num)) (imul_px (-8647209/2500000000) (8647209/2500000000) pt258.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (266021553/312500000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (4277507777/5000000000) := sin_encl2 _ (1085/512) (iadd (266021553/312500000) (4277507777/5000000000) (imul_nn (1066727197/1250000000) (4266943837/5000000000) pt258.2 hd11.1 (by norm_num)) (imul_nx (-528197/250000000) (528197/250000000) pt258.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-327958669/625000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-2589059107/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (266021553/312500000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (4277507777/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-129961961/1000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-635258839/5000000000) := imul_px (-129961961/1000000000) (-635258839/5000000000) hp11 hc11 (by norm_num)
  have hi11 : (1044348767/5000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (264854877/1250000000) := imul_nn (1044348767/5000000000) (264854877/1250000000) hp11 hs11 (by norm_num)
  have hS11 : (1471467667/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (440999009/2500000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (697803503/2500000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (1538245503/5000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (977973/4194304) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (3950053/16777216) := rpow_mid 12 (by norm_num) rp199 rp200 h1 h2
  have hx12r : (284653511453057427839/8192000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (14236030196640567997/409600000000000000) := imul_nn (284653511453057427839/8192000000000000000) (14236030196640567997/409600000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (3493659/1048576) (3502309/1048576) hx12r (by norm_num)
  have hd12 := dtrig _ (427/128) (4325/1048576) (by norm_num) hx12
  have hc12r : (-4909854861/5000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9803694933/10000000000) := cos_encl2 _ (427/128) (isub (-4909854861/5000000000) (-9803694933/10000000000) (imul_py (-9811744059/10000000000) (-2452915149/2500000000) pt259.1 hd12.1 (by norm_num)) (imul_nx (-7965663/10000000000) (7965663/10000000000) pt259.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-492926873/2500000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1890751211/10000000000) := sin_encl2 _ (427/128) (iadd (-492926873/2500000000) (-1890751211/10000000000) (imul_py (-965618783/5000000000) (-1931221137/10000000000) pt259.2 hd12.1 (by norm_num)) (imul_nx (-20234963/5000000000) (20234963/5000000000) pt259.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-4909854861/5000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-9803694933/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-492926873/2500000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-1890751211/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-462393449/2000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-57147437/250000000) := imul_px (-462393449/2000000000) (-57147437/250000000) hp12 hc12 (by norm_num)
  have hi12 : (-232110891/5000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-440860661/10000000000) := imul_px (-232110891/5000000000) (-440860661/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (-420249789/5000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-130475361/2500000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (232699223/1000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (527126069/2000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (933165/4194304) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (942563/4194304) := rpow_mid 13 (by norm_num) rp201 rp202 h1 h2
  have hx13r : (293822643745183997247/8192000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (1469459486890226147/40960000000000000) := imul_nn (293822643745183997247/8192000000000000000) (1469459486890226147/40960000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (1166827/262144) (1169173/262144) hx13r (by norm_num)
  have hd13 := dtrig _ (9125/2048) (1173/262144) (by norm_num) hx13
  have hc13r : (-1291682537/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2496782033/10000000000) := cos_encl2 _ (9125/2048) (isub (-1291682537/5000000000) (-2496782033/10000000000) (imul_py (-2540086269/10000000000) (-1270030419/5000000000) pt260.1 hd13.1 (by norm_num)) (imul_nx (-8655761/2000000000) (8655761/2000000000) pt260.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-9683385501/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9660556727/10000000000) := sin_encl2 _ (9125/2048) (iadd (-9683385501/10000000000) (-9660556727/10000000000) (imul_py (-9672019529/10000000000) (-9671922699/10000000000) pt260.2 hd13.1 (by norm_num)) (imul_nx (-2841493/2500000000) (2841493/2500000000) pt260.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-1291682537/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-2496782033/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-9683385501/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-9660556727/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-290272753/5000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-555493737/10000000000) := imul_px (-290272753/5000000000) (-555493737/10000000000) hp13 hc13 (by norm_num)
  have hi13 : (-2176094267/10000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-2149318079/10000000000) := imul_px (-2176094267/10000000000) (-2149318079/10000000000) hp13 hs13 (by norm_num)
  have hS13 : (-355261271/2500000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-1077395181/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (150897963/10000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (243156133/5000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (1787023/8388608) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (1805543/8388608) := rpow_mid 14 (by norm_num) rp203 rp204 h1 h2
  have hx14r : (3778899178491364987/102400000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (1889894930171366851/51200000000000000) := imul_nn (3778899178491364987/102400000000000000) (1889894930171366851/51200000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (5753859/1048576) (5763069/1048576) hx14r (by norm_num)
  have hd14 := dtrig _ (11247/2048) (4605/1048576) (by norm_num) hx14
  have hc14r : (3498289431/5000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (3529565593/5000000000) := cos_encl2 _ (11247/2048) (isub (3498289431/5000000000) (3529565593/5000000000) (imul_nn (7027821137/10000000000) (7027888911/10000000000) pt261.1 hd14.1 (by norm_num)) (imul_nx (-1249691/400000000) (1249691/400000000) pt261.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-1786212203/2500000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3541525933/5000000000) := sin_encl2 _ (11247/2048) (iadd (-1786212203/2500000000) (-3541525933/5000000000) (imul_py (-7113984641/10000000000) (-7113916037/10000000000) pt261.2 hd14.1 (by norm_num)) (imul_px (-30864171/10000000000) (30864171/10000000000) pt261.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (3498289431/5000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (3529565593/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-1786212203/2500000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-3541525933/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (1490479391/10000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (1519389737/10000000000) := imul_nn (1490479391/10000000000) (1519389737/10000000000) hp14 hc14 (by norm_num)
  have hi14 : (-192229923/1250000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-1508900713/10000000000) := imul_px (-192229923/1250000000) (-1508900713/10000000000) hp14 hs14 (by norm_num)
  have hS14 : (69434307/10000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (110498639/2500000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-1386941421/10000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (-1022588447/10000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (3432445/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (433619/2097152) := rpow_mid 15 (by norm_num) rp205 rp206 h1 h2
  have hx15r : (310215274686753896863/8192000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (60603201570780011/1600000000000000) := imul_nn (310215274686753896863/8192000000000000000) (60603201570780011/1600000000000000) hT hL15 (by norm_num)
  have hx15 := ared 6 (176981/1048576) (186539/1048576) hx15r (by norm_num)
  have hd15 := dtrig _ (355/2048) (4779/1048576) (by norm_num) hx15
  have hc15r : (984217933/1000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1232250367/1250000000) := cos_encl2 _ (355/2048) (isub (984217933/1000000000) (1232250367/1250000000) (imul_nn (9850039981/10000000000) (1970028457/2000000000) pt262.1 hd15.1 (by norm_num)) (imul_px (-7860651/10000000000) (7860651/10000000000) pt262.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (26247187/156250000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (221203011/1250000000) := sin_encl2 _ (355/2048) (iadd (26247187/156250000) (221203011/1250000000) (imul_nn (1724713071/10000000000) (344946197/2000000000) pt262.2 hd15.1 (by norm_num)) (imul_px (-44893103/10000000000) (44893103/10000000000) pt262.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (984217933/1000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (1232250367/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (26247187/156250000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (221203011/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (2013608171/10000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (1019148201/5000000000) := imul_nn (2013608171/10000000000) (1019148201/5000000000) hp15 hc15 (by norm_num)
  have hi15 : (85918451/2500000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (182948739/5000000000) := imul_nn (85918451/2500000000) (182948739/5000000000) hp15 hs15 (by norm_num)
  have hS15 : (1041521239/5000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (1240145479/5000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-1043267617/10000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-656690969/10000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (3305069/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (417633/2097152) := rpow_mid 16 (by norm_num) rp207 rp208 h1 h2
  have hx16r : (158804177949313033813/4096000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (3971040197429208201/102400000000000000) := imul_nn (158804177949313033813/4096000000000000000) (3971040197429208201/102400000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (1123481/1048576) (1133415/1048576) hx16r (by norm_num)
  have hd16 := dtrig _ (551/512) (4967/1048576) (by norm_num) hx16
  have hc16r : (1176316631/2500000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (4788703161/10000000000) := cos_encl2 _ (551/512) (isub (1176316631/2500000000) (4788703161/10000000000) (imul_nn (4746958213/10000000000) (296688217/625000000) pt263.1 hd16.1 (by norm_num)) (imul_px (-41691689/10000000000) (41691689/10000000000) pt263.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (548680349/625000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (2205989143/2500000000) := sin_encl2 _ (551/512) (iadd (548680349/625000000) (2205989143/2500000000) (imul_nn (1760274341/2000000000) (8801470451/10000000000) pt263.2 hd16.1 (by norm_num)) (imul_px (-22486121/10000000000) (22486121/10000000000) pt263.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (1176316631/2500000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (4788703161/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (548680349/625000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (2205989143/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (926925571/10000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (953636393/10000000000) := imul_nn (926925571/10000000000) (953636393/10000000000) hp16 hc16 (by norm_num)
  have hi16 : (864709097/5000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (109826787/625000000) := imul_nn (864709097/5000000000) (109826787/625000000) hp16 hs16 (by norm_num)
  have hS16 : (3009968049/10000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (3433927351/10000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (686150577/10000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (1100537623/10000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (1594863/8388608) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (3225229/16777216) := rpow_mid 17 (by norm_num) rp209 rp210 h1 h2
  have hx17r : (81138272050391007907/2048000000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (16231479248103188919/409600000000000000) := imul_nn (81138272050391007907/2048000000000000000) (16231479248103188919/409600000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (503087/262144) (505553/262144) hx17r (by norm_num)
  have hd17 := dtrig _ (985/512) (1233/262144) (by norm_num) hx17
  have hc17r : (-3501576657/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3413269411/10000000000) := cos_encl2 _ (985/512) (isub (-3501576657/10000000000) (-3413269411/10000000000) (imul_py (-3457442157/10000000000) (-3457403911/10000000000) pt264.1 hd17.1 (by norm_num)) (imul_px (-88269/20000000) (88269/20000000) pt264.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (9366922053/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (4699775079/5000000000) := sin_encl2 _ (985/512) (iadd (9366922053/10000000000) (4699775079/5000000000) (imul_nn (586449013/625000000) (9383288003/10000000000) pt264.2 hd17.1 (by norm_num)) (imul_nx (-3252431/2000000000) (3252431/2000000000) pt264.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (-3501576657/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-3413269411/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (9366922053/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (4699775079/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (-84142287/1250000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-324469631/5000000000) := imul_px (-84142287/1250000000) (-324469631/5000000000) hp17 hc17 (by norm_num)
  have hi17 : (1780862499/10000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (361391327/2000000000) := imul_nn (1780862499/10000000000) (361391327/2000000000) hp17 hs17 (by norm_num)
  have hS17 : (2336829753/10000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (2784988089/10000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (616753269/2500000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (1453747129/5000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (3084667/16777216) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (3119697/16777216) := rpow_mid 18 (by norm_num) rp211 rp212 h1 h2
  have hx18r : (41387594497771449359/1024000000000000000) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (827946990049612837/20480000000000000) := imul_nn (41387594497771449359/1024000000000000000) (827946990049612837/20480000000000000) hT hL18 (by norm_num)
  have hx18 := ared 6 (2850337/1048576) (2860511/1048576) hx18r (by norm_num)
  have hd18 := dtrig _ (5577/2048) (5087/1048576) (by norm_num) hx18
  have hc18r : (-9156919433/10000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9117385739/10000000000) := cos_encl2 _ (5577/2048) (isub (-9156919433/10000000000) (-9117385739/10000000000) (imul_py (-9137206349/10000000000) (-9137098823/10000000000) pt265.1 hd18.1 (by norm_num)) (imul_px (-4928271/2500000000) (4928271/2500000000) pt265.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18r : (4019054077/10000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (410775731/1000000000) := sin_encl2 _ (5577/2048) (iadd (4019054077/10000000000) (410775731/1000000000) (imul_nn (507922723/1250000000) (4063429603/10000000000) pt265.2 hd18.1 (by norm_num)) (imul_nx (-44327707/10000000000) (44327707/10000000000) pt265.1 hd18.2 (by norm_num)) (by norm_num))
  have hc18 : (-9156919433/10000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-9117385739/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc18r; exact hc18r
  have hs18 : (4019054077/10000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (410775731/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs18r; exact hs18r
  have hr18 : (-851357403/5000000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-67053077/400000000) := imul_px (-851357403/5000000000) (-67053077/400000000) hp18 hc18 (by norm_num)
  have hi18 : (369472607/5000000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (763831029/10000000000) := imul_nn (369472607/5000000000) (763831029/10000000000) hp18 hs18 (by norm_num)
  have hS18 : (634114947/10000000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (277165291/2500000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (320595829/1000000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (3671325287/10000000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (747119/4194304) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (3023053/16777216) := rpow_mid 19 (by norm_num) rp213 rp214 h1 h2
  have hx19r : (337294318380345406947/8192000000000000000) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (2108586363956208493/51200000000000000) := imul_nn (337294318380345406947/8192000000000000000) (2108586363956208493/51200000000000000) hT hL19 (by norm_num)
  have hx19 := ared 6 (910821/262144) (913435/262144) hx19r (by norm_num)
  have hd19 := dtrig _ (3563/1024) (1307/262144) (by norm_num) hx19
  have hc19r : (-9451058901/10000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2354471277/2500000000) := cos_encl2 _ (3563/1024) (isub (-9451058901/10000000000) (-2354471277/2500000000) (imul_py (-9434530637/10000000000) (-2358603343/2500000000) pt266.1 hd19.1 (by norm_num)) (imul_nx (-2066033/1250000000) (2066033/1250000000) pt266.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19r : (-3362100109/10000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1633990681/5000000000) := sin_encl2 _ (3563/1024) (iadd (-3362100109/10000000000) (-1633990681/5000000000) (imul_py (-1657530669/5000000000) (-3315020133/10000000000) pt266.2 hd19.1 (by norm_num)) (imul_nx (-47038771/10000000000) (47038771/10000000000) pt266.1 hd19.2 (by norm_num)) (by norm_num))
  have hc19 : (-9451058901/10000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-2354471277/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc19r; exact hc19r
  have hs19 : (-3362100109/10000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-1633990681/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs19r; exact hs19r
  have hr19 : (-425741851/2500000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-335516019/2000000000) := imul_px (-425741851/2500000000) (-335516019/2000000000) hp19 hc19 (by norm_num)
  have hi19 : (-37863131/625000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-14552897/250000000) := imul_px (-37863131/625000000) (-14552897/250000000) hp19 hs19 (by norm_num)
  have hS19 : (-1068852457/10000000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (-568918931/10000000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (1300074097/5000000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (3089209407/10000000000) := SI_step 18 hI18 hi19 (by norm_num)
  have hL20 := logb20
  have hp20 : (2899995/16777216) ≤ (((20:ℕ)):ℝ)^(-σ) ∧ (((20:ℕ)):ℝ)^(-σ) ≤ (2934135/16777216) := rpow_mid 20 (by norm_num) rp215 rp216 h1 h2
  have hx20r : (343170119132322422097/8192000000000000000) ≤ t * Real.log (((20:ℕ)):ℝ) ∧ t * Real.log (((20:ℕ)):ℝ) ≤ (17162550195195947623/409600000000000000) := imul_nn (343170119132322422097/8192000000000000000) (17162550195195947623/409600000000000000) hT hL20 (by norm_num)
  have hx20 := ared 6 (2197693/524288) (2202947/524288) hx20r (by norm_num)
  have hd20 := dtrig _ (8595/2048) (2627/524288) (by norm_num) hx20
  have hc20r : (-198970497/400000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2443508437/5000000000) := cos_encl2 _ (8595/2048) (isub (-198970497/400000000) (-2443508437/5000000000) (imul_py (-2465335299/5000000000) (-4930608701/10000000000) pt267.1 hd20.1 (by norm_num)) (imul_nx (-43591827/10000000000) (43591827/10000000000) pt267.2 hd20.2 (by norm_num)) (by norm_num))
  have hs20r : (-1744923743/2000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8675098217/10000000000) := sin_encl2 _ (8595/2048) (iadd (-1744923743/2000000000) (-8675098217/10000000000) (imul_py (-543744567/625000000) (-434990193/500000000) pt267.2 hd20.1 (by norm_num)) (imul_nx (-24705643/10000000000) (24705643/10000000000) pt267.1 hd20.2 (by norm_num)) (by norm_num))
  have hc20 : (-198970497/400000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ≤ (-2443508437/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc20r; exact hc20r
  have hs20 : (-1744923743/2000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ≤ (-8675098217/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs20r; exact hs20r
  have hr20 : (-434969589/5000000000) ≤ rr 20 σ t ∧ rr 20 σ t ≤ (-844736367/10000000000) := imul_px (-434969589/5000000000) (-844736367/10000000000) hp20 hc20 (by norm_num)
  have hi20 : (-1525831767/10000000000) ≤ ii 20 σ t ∧ ii 20 σ t ≤ (-749759121/5000000000) := imul_px (-1525831767/10000000000) (-749759121/5000000000) hp20 hs20 (by norm_num)
  have hS20 : (-387758327/2000000000) ≤ SR 20 σ t ∧ SR 20 σ t ≤ (-706827649/5000000000) := SR_step 19 hS19 hr20 (by norm_num)
  have hI20 : (1074316427/10000000000) ≤ SI 20 σ t ∧ SI 20 σ t ≤ (317938233/2000000000) := SI_step 19 hI19 hi20 (by norm_num)
  have hL21 := logb21
  have hp21 : (352283/2097152) ≤ (((21:ℕ)):ℝ)^(-σ) ∧ (((21:ℕ)):ℝ)^(-σ) ≤ (1425993/8388608) := rpow_mid 21 (by norm_num) rp217 rp218 h1 h2
  have hx21r : (348759178808423365993/8192000000000000000) ≤ t * Real.log (((21:ℕ)):ℝ) ∧ t * Real.log (((21:ℕ)):ℝ) ≤ (109012931535766433/2560000000000000) := imul_nn (348759178808423365993/8192000000000000000) (109012931535766433/2560000000000000) hT hL21 (by norm_num)
  have hx21 := ared 6 (2555243/524288) (2560661/524288) hx21r (by norm_num)
  have hd21 := dtrig _ (1249/256) (2709/524288) (by norm_num) hx21
  have hc21r : (803255269/5000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (341688683/2000000000) := cos_encl2 _ (1249/256) (isub (803255269/5000000000) (341688683/2000000000) (imul_nn (1657465913/10000000000) (41437201/250000000) pt268.1 hd21.1 (by norm_num)) (imul_nx (-407643/80000000) (407643/80000000) pt268.2 hd21.2 (by norm_num)) (by norm_num))
  have hs21r : (-616890269/625000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9852984151/10000000000) := sin_encl2 _ (1249/256) (iadd (-616890269/625000000) (-9852984151/10000000000) (imul_py (-197233601/200000000) (-1972309681/2000000000) pt268.2 hd21.1 (by norm_num)) (imul_px (-4282127/5000000000) (4282127/5000000000) pt268.1 hd21.2 (by norm_num)) (by norm_num))
  have hc21 : (803255269/5000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ≤ (341688683/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc21r; exact hc21r
  have hs21 : (-616890269/625000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ≤ (-9852984151/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs21r; exact hs21r
  have hr21 : (1079457/40000000) ≤ rr 21 σ t ∧ rr 21 σ t ≤ (290421051/10000000000) := imul_nn (1079457/40000000) (290421051/10000000000) hp21 hc21 (by norm_num)
  have hi21 : (-335571749/2000000000) ≤ ii 21 σ t ∧ ii 21 σ t ≤ (-413780071/2500000000) := imul_px (-335571749/2000000000) (-413780071/2500000000) hp21 hs21 (by norm_num)
  have hS21 : (-333785477/2000000000) ≤ SR 21 σ t ∧ SR 21 σ t ≤ (-1123234247/10000000000) := SR_step 20 hS20 hr21 (by norm_num)
  have hI21 : (-301771159/5000000000) ≤ SI 21 σ t ∧ SI 21 σ t ≤ (-65429119/10000000000) := SI_step 20 hI20 hi21 (by norm_num)
  have e1 := imul_nx (23254459/500000000) (697559493/10000000000) hM hS21 (by norm_num)
  have e2 := imul_px (-2110408899/2500000000) (-914929427/10000000000) hT hI21 (by norm_num)
  have e3 := icmul (22668597/40000000) (6098842071/10000000000) (((21:ℕ)):ℝ) (by positivity) hr21 (by norm_num)
  have hPR : (-1154698583/5000000000) ≤ PRe 21 σ t ∧ PRe 21 σ t ≤ (5881472137/10000000000) := iadd (-1154698583/5000000000) (5881472137/10000000000) (iadd (-498534151/625000000) (-108684967/5000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-2334298093/1000000000) (-1963346141/1250000000) hT hS21 (by norm_num)
  have f2 := imul_nx (846617/312500000) (252261829/10000000000) hM hI21 (by norm_num)
  have f3 := icmul (-7047006729/2000000000) (-8689381491/2500000000) (((21:ℕ)):ℝ) (by positivity) hi21 (by norm_num)
  have hPI : (2232456641/2000000000) ≤ PIm 21 σ t ∧ PIm 21 σ t ≤ (19501172773/10000000000) := isub (2232456641/2000000000) (19501172773/10000000000) (isub (-23595242759/10000000000) (-1966732609/1250000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (149/256) ≤ σ ∧ σ ≤ (75/128) := ⟨h1, h2⟩
  have h2s : (21/128) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (11/64) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-30346731/2500000000) (-55870333/5000000000) hM hr21 (by norm_num)
  have u2 := imul_px (-11733951111/5000000000) (-11572204217/5000000000) hT hi21 (by norm_num)
  have hY := iadd (-11794644573/5000000000) (-232561491/100000000) u1 u2 (by norm_num)
  have v1 := imul_nn (1886826137/5000000000) (4062065921/10000000000) hT hr21 (by norm_num)
  have v2 := imul_nx (342661621/5000000000) (701292523/10000000000) hM hi21 (by norm_num)
  have hYI := isub (3072359751/10000000000) (3376742679/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-489807129/2000000000) (-301246643/1250000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-1958759367467/10000000000) (-489449607767/2500000000) hm hsq (by norm_num)
  have hwi := imul_nn (22941713333/10000000000) (24039840699/10000000000) hT h2s (by norm_num)
  have g1 := imul_py (-7110811927/1250000000) (-2113359221/400000000) hw hr21 (by norm_num)
  have g2 := imul_px (-806709139/2000000000) (-949282377/2500000000) hwi hi21 (by norm_num)
  have hZ := iadd (-60920041111/10000000000) (-56631110033/10000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (309557413/5000000000) (698167581/10000000000) hwi hr21 (by norm_num)
  have g4 := imul_nx (81009797381/2500000000) (164326076703/5000000000) hw hi21 (by norm_num)
  have hZI := isub (-16401651929/500000000) (-323341021943/10000000000) g3 g4 (by norm_num)
  have hPR2 : (9076931189/10000000000) ≤ PRe2 21 σ t ∧ PRe2 21 σ t ≤ (17451390083/10000000000) := PRe2_encl 21 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (8172193457/10000000000) ≤ PIm2 21 σ t ∧ PIm2 21 σ t ≤ (3336378721/2000000000) := PIm2_encl 21 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (9076931189/10000000000)^2 ≤ PRe2 21 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (8172193457/10000000000)^2 ≤ PIm2 21 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 21 σ t (149/256) (75/128) (28645/2048) (1425993/8388608) (9076931189/10000000000) (8172193457/10000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp21.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile8 (σ t : ℝ) (h1 : (75/128) ≤ σ) (h2 : σ ≤ (151/256)) (h3 : (14309/1024) ≤ t) (h4 : t ≤ (57263/4096)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (14309/1024) ≤ t ∧ t ≤ (57263/4096) := ⟨h3, h4⟩
  have hM : (-53/128) ≤ σ - 1 ∧ σ - 1 ≤ (-105/256) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11147029/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11177257/16777216) := rpow_mid 2 (by norm_num) rp269 rp270 h1 h2
  have hx2r : (4959121503309465663/512000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (19845843500227518671/2048000000000000000) := imul_nn (4959121503309465663/512000000000000000) (19845843500227518671/2048000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (891919/262144) (893169/262144) hx2r (by norm_num)
  have hd2 := dtrig _ (6973/2048) (625/262144) (by norm_num) hx2
  have hc2r : (-9661846049/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9649412997/10000000000) := cos_encl2 _ (6973/2048) (isub (-9661846049/10000000000) (-9649412997/10000000000) (imul_py (-1931128649/2000000000) (-9655615801/10000000000) pt95.1 hd2.1 (by norm_num)) (imul_nx (-1550701/2500000000) (1550701/2500000000) pt95.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-65616631/250000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-644654037/2500000000) := sin_encl2 _ (6973/2048) (iadd (-65616631/250000000) (-644654037/2500000000) (imul_py (-325205549/1250000000) (-650409249/2500000000) pt95.2 hd2.1 (by norm_num)) (imul_nx (-1438803/625000000) (1438803/625000000) pt95.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-9661846049/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-9649412997/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-65616631/250000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-644654037/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-1609220153/2500000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-3205605939/5000000000) := imul_px (-1609220153/2500000000) (-3205605939/5000000000) hp2 hc2 (by norm_num)
  have hi2 : (-349719023/2000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-428317621/2500000000) := imul_px (-349719023/2000000000) (-428317621/2500000000) hp2 hs2 (by norm_num)
  have hS2 : (890779847/2500000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (1794394061/5000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-349719023/2000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-428317621/2500000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (8775923/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4406835/8388608) := rpow_mid 3 (by norm_num) rp271 rp272 h1 h2
  have hx3r : (7860021619269325001/512000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (62909835486052889737/4096000000000000000) := imul_nn (7860021619269325001/512000000000000000) (62909835486052889737/4096000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (182533/65536) (183035/65536) hx3r (by norm_num)
  have hd3 := dtrig _ (357/128) (251/65536) (by norm_num) hx3
  have hc3r : (-9398245051/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9371728573/10000000000) := cos_encl2 _ (357/128) (isub (-9398245051/10000000000) (-9371728573/10000000000) (imul_py (-9385021229/10000000000) (-1876990479/2000000000) pt98.1 hd3.1 (by norm_num)) (imul_px (-6611911/5000000000) (6611911/5000000000) pt98.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (3416765103/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (1744339433/5000000000) := sin_encl2 _ (357/128) (iadd (3416765103/10000000000) (1744339433/5000000000) (imul_nn (1726354661/5000000000) (3452734647/10000000000) pt98.2 hd3.1 (by norm_num)) (imul_nx (-35944219/10000000000) (35944219/10000000000) pt98.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-9398245051/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-9371728573/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (3416765103/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (1744339433/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-4937233357/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-1225554471/2500000000) := imul_px (-4937233357/10000000000) (-1225554471/2500000000) hp3 hc3 (by norm_num)
  have hi3 : (357452243/2000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (229090931/1250000000) := imul_nn (357452243/2000000000) (229090931/1250000000) hp3 hs3 (by norm_num)
  have hS3 : (-1374113969/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-656714881/5000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (386661/100000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (29864241/2500000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (7406251/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (7446471/16777216) := rpow_mid 4 (by norm_num) rp273 rp274 h1 h2
  have hx4r : (9918243006625585011/512000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (3969168700042961257/204800000000000000) := imul_nn (9918243006625585011/512000000000000000) (3969168700042961257/204800000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (136729/262144) (139239/262144) hx4r (by norm_num)
  have hd4 := dtrig _ (539/1024) (1255/262144) (by norm_num) hx4
  have hc4r : (8622227809/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (2167607681/2500000000) := cos_encl2 _ (539/1024) (isub (8622227809/10000000000) (2167607681/2500000000) (imul_nn (8646279723/10000000000) (864637881/1000000000) pt101.1 hd4.1 (by norm_num)) (imul_px (-12025957/5000000000) (12025957/5000000000) pt101.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (4982504321/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (633168753/1250000000) := sin_encl2 _ (539/1024) (iadd (4982504321/10000000000) (633168753/1250000000) (imul_nn (1004779677/2000000000) (125598899/250000000) pt101.2 hd4.1 (by norm_num)) (imul_px (-2587129/625000000) (2587129/625000000) pt101.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (8622227809/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (2167607681/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (4982504321/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (633168753/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (1903128127/5000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (3848320899/10000000000) := imul_nn (1903128127/5000000000) (3848320899/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (439902277/2000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (2248226527/10000000000) := imul_nn (439902277/2000000000) (2248226527/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (486428457/2000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (2534891137/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (447635497/2000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (2367683491/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (6492869/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3266911/8388608) := rpow_mid 5 (by norm_num) rp275 rp276 h1 h2
  have hx5r : (23029447089006186603/1024000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (9216124317976483237/409600000000000000) := imul_nn (23029447089006186603/1024000000000000000) (9216124317976483237/409600000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3816959/1048576) (3828225/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (3733/1024) (5633/1048576) (by norm_num) hx5
  have hc5r : (-8782927483/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8730922429/10000000000) := cos_encl2 _ (3733/1024) (isub (-8782927483/10000000000) (-8730922429/10000000000) (imul_py (-1094623517/1250000000) (-547303861/625000000) pt104.1 hd5.1 (by norm_num)) (imul_nx (-25939347/10000000000) (25939347/10000000000) pt104.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-2437810131/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-191258587/400000000) := sin_encl2 _ (3733/1024) (iadd (-2437810131/5000000000) (-191258587/400000000) (imul_py (-2414288653/5000000000) (-4828507631/10000000000) pt104.2 hd5.1 (by norm_num)) (imul_nx (-11760739/2500000000) (11760739/2500000000) pt104.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-8782927483/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-8730922429/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-2437810131/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-191258587/400000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-3420477201/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-3378911947/10000000000) := imul_px (-3420477201/10000000000) (-3378911947/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (-29668617/156250000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-370090291/2000000000) := imul_px (-29668617/156250000) (-370090291/2000000000) hp5 hs5 (by norm_num)
  have hS5 : (-247083729/2500000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-84402081/1000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (339385997/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (129308009/2500000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (5830853/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (5871811/16777216) := rpow_mid 6 (by norm_num) rp277 rp278 h1 h2
  have hx6r : (25638286245170874389/1024000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (20520304497291415507/819200000000000000) := imul_nn (25638286245170874389/1024000000000000000) (20520304497291415507/819200000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (3244205/524288) (3250515/524288) hx6r (by norm_num)
  have hd6 := dtrig _ (12685/2048) (3155/524288) (by norm_num) hx6
  have hc6r : (2488642801/2500000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4982744683/5000000000) := cos_encl2 _ (12685/2048) (isub (2488642801/2500000000) (4982744683/5000000000) (imul_nn (4979970057/5000000000) (1245015057/1250000000) pt107.1 hd6.1 (by norm_num)) (imul_nx (-536891/1000000000) (536891/1000000000) pt107.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-952125479/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-832235589/10000000000) := sin_encl2 _ (12685/2048) (iadd (-952125479/10000000000) (-832235589/10000000000) (imul_py (-223047153/2500000000) (-111521557/1250000000) pt107.2 hd6.1 (by norm_num)) (imul_px (-59936867/10000000000) (59936867/10000000000) pt107.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (2488642801/2500000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (4982744683/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-952125479/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-832235589/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (5535473/16000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (217987113/625000000) := imul_nn (5535473/16000000) (217987113/625000000) hp6 hc6 (by norm_num)
  have hi6 : (-333231739/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-72310021/2500000000) := imul_px (-333231739/10000000000) (-72310021/2500000000) hp6 hs6 (by norm_num)
  have hS6 : (2471335709/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (1321886499/5000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (3077129/5000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (14249497/625000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (665509/2097152) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (1341175/4194304) := rpow_mid 7 (by norm_num) rp279 rp280 h1 h2
  have hx7r : (27844028322819109111/1024000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (27857163216351352413/1024000000000000000) := imul_nn (27844028322819109111/1024000000000000000) (27857163216351352413/1024000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (269793/131072) (271519/131072) hx7r (by norm_num)
  have hd7 := dtrig _ (4229/2048) (863/131072) (by norm_num) hx7
  have hc7r : (-4800757077/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-585590451/1250000000) := cos_encl2 _ (4229/2048) (isub (-4800757077/10000000000) (-585590451/1250000000) (imul_py (-948558349/2000000000) (-237134447/500000000) pt110.1 hd7.1 (by norm_num)) (imul_px (-14491333/2500000000) (14491333/2500000000) pt110.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (4386163431/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (4417486181/5000000000) := sin_encl2 _ (4229/2048) (iadd (4386163431/5000000000) (4417486181/5000000000) (imul_nn (4401777099/5000000000) (4401872513/5000000000) pt110.2 hd7.1 (by norm_num)) (imul_nx (-3903417/1250000000) (3903417/1250000000) pt110.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-4800757077/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-585590451/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (4386163431/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (4417486181/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-767547533/5000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-743323737/5000000000) := imul_px (-767547533/5000000000) (-743323737/5000000000) hp7 hc7 (by norm_num)
  have hi7 : (2783805121/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (706269983/2500000000) := imul_nn (2783805121/10000000000) (706269983/2500000000) hp7 hs7 (by norm_num)
  have hS7 : (936240643/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (289281381/2500000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (2789959379/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (763267971/2500000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (2460411/8388608) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (4960961/16777216) := rpow_mid 8 (by norm_num) rp281 rp282 h1 h2
  have hx8r : (29754729019883394409/1024000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (119075061001263470201/4096000000000000000) := imul_nn (29754729019883394409/1024000000000000000) (119075061001263470201/4096000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (2057625/524288) (2064999/524288) hx8r (by norm_num)
  have hd8 := dtrig _ (2013/512) (3687/524288) (by norm_num) hx8
  have hc8r : (-7088069601/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-873497641/1250000000) := cos_encl2 _ (2013/512) (isub (-7088069601/10000000000) (-873497641/1250000000) (imul_py (-3519056191/5000000000) (-7037938347/10000000000) pt113.1 hd8.1 (by norm_num)) (imul_nx (-49957219/10000000000) (49957219/10000000000) pt113.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-894170643/1250000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7054199917/10000000000) := sin_encl2 _ (2013/512) (iadd (-894170643/1250000000) (-7054199917/10000000000) (imul_py (-7103870361/10000000000) (-71036947/100000000) pt113.2 hd8.1 (by norm_num)) (imul_nx (-49494783/10000000000) (49494783/10000000000) pt113.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-7088069601/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-873497641/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-894170643/1250000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-7054199917/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-523979021/2500000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-2049601749/10000000000) := imul_px (-523979021/2500000000) (-2049601749/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (-264402967/1250000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-82760959/400000000) := imul_px (-264402967/1250000000) (-82760959/400000000) hp8 hs8 (by norm_num)
  have hS8 : (-1159675441/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-35699049/400000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (674735643/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (984047909/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (143455/524288) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (4630135/16777216) := rpow_mid 9 (by norm_num) rp283 rp284 h1 h2
  have hx9r : (7860021619272644689/256000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (125819670972054987193/4096000000000000000) := imul_nn (7860021619272644689/256000000000000000) (125819670972054987193/4096000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (1460225/262144) (1464063/262144) hx9r (by norm_num)
  have hd9 := dtrig _ (11423/2048) (1919/262144) (by norm_num) hx9
  have hc9r : (3782443043/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (119687947/156250000) := cos_encl2 _ (11423/2048) (isub (3782443043/5000000000) (119687947/156250000) (imul_nn (47577221/62500000) (3806279667/5000000000) pt116.1 hd9.1 (by norm_num)) (imul_nx (-23734637/5000000000) (23734637/5000000000) pt116.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-1635060611/2500000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6428614673/10000000000) := sin_encl2 _ (11423/2048) (iadd (-1635060611/2500000000) (-6428614673/10000000000) (imul_py (-6484515433/10000000000) (-1621085421/2500000000) pt116.2 hd9.1 (by norm_num)) (imul_px (-55727011/10000000000) (55727011/10000000000) pt116.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (3782443043/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (119687947/156250000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-1635060611/2500000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-6428614673/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (1034947141/5000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (264249493/1250000000) := imul_nn (1034947141/5000000000) (264249493/1250000000) hp9 hc9 (by norm_num)
  have hi9 : (-1804960099/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-1758989177/10000000000) := imul_px (-1804960099/10000000000) (-1758989177/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (910218841/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (1221519719/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-141278057/1250000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-193735317/2500000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2156979/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (1088235/4194304) := rpow_mid 10 (by norm_num) rp285 rp286 h1 h2
  have hx10r : (3294769009563841099/102400000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (65926465090084567347/2048000000000000000) := imul_nn (3294769009563841099/102400000000000000) (65926465090084567347/2048000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (796333/1048576) (812371/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (1571/2048) (8019/1048576) (by norm_num) hx10
  have hc10r : (3573023661/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (3626205967/5000000000) := cos_encl2 _ (1571/2048) (isub (3573023661/5000000000) (3626205967/5000000000) (imul_nn (1439824873/2000000000) (7199334891/10000000000) pt119.1 hd10.1 (by norm_num)) (imul_px (-53077043/10000000000) (53077043/10000000000) pt119.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (1721292661/2500000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (6995487633/10000000000) := sin_encl2 _ (1571/2048) (iadd (1721292661/2500000000) (6995487633/10000000000) (imul_nn (6940227661/10000000000) (867553827/1250000000) pt119.2 hd10.1 (by norm_num)) (imul_px (-55057017/10000000000) (55057017/10000000000) pt119.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (3573023661/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (3626205967/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (1721292661/2500000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (6995487633/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (1837476969/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (470419437/2500000000) := imul_nn (1837476969/10000000000) (470419437/2500000000) hp10 hc10 (by norm_num)
  have hi10 : (442599311/2500000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (1815017339/10000000000) := imul_nn (442599311/2500000000) (1815017339/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (274769581/1000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (3103197467/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (160043197/2500000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (1040076071/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (2039063/8388608) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (2058255/8388608) := rpow_mid 11 (by norm_num) rp287 rp288 h1 h2
  have hx11r : (17155741729229241553/512000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (137310677006304197169/4096000000000000000) := imul_nn (17155741729229241553/512000000000000000) (137310677006304197169/4096000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (1096311/524288) (1104777/524288) hx11r (by norm_num)
  have hd11 := dtrig _ (4299/2048) (4233/524288) (by norm_num) hx11
  have hc11r : (-102212039/200000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2485489171/5000000000) := cos_encl2 _ (4299/2048) (isub (-102212039/200000000) (-2485489171/5000000000) (imul_py (-630109037/1250000000) (-1260176999/2500000000) pt122.1 hd11.1 (by norm_num)) (imul_px (-34864827/5000000000) (34864827/5000000000) pt122.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (4297773467/5000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1735445297/2000000000) := sin_encl2 _ (4299/2048) (iadd (4297773467/5000000000) (1735445297/2000000000) (imul_nn (8636245963/10000000000) (269891483/312500000) pt122.2 hd11.1 (by norm_num)) (imul_nx (-40699029/10000000000) (40699029/10000000000) pt122.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-102212039/200000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-2485489171/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (4297773467/5000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (1735445297/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-1253953221/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-1208321811/10000000000) := imul_px (-1253953221/10000000000) (-1208321811/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (2089364733/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (2129071331/10000000000) := imul_nn (2089364733/10000000000) (2129071331/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (1493742589/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (236859457/1250000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (2729537521/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (1584573701/5000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (484263/2097152) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (3911897/16777216) := rpow_mid 12 (by norm_num) rp289 rp290 h1 h2
  have hx12r : (35556529251803084467/1024000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (142293209486861379859/4096000000000000000) := imul_nn (35556529251803084467/1024000000000000000) (142293209486861379859/4096000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (1733939/524288) (1742541/524288) hx12r (by norm_num)
  have hd12 := dtrig _ (3395/1024) (4301/524288) (by norm_num) hx12
  have hc12r : (-1972694513/2000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1966952623/2000000000) := cos_encl2 _ (3395/1024) (isub (-1972694513/2000000000) (-1966952623/2000000000) (imul_py (-9849283549/10000000000) (-9848952131/10000000000) pt125.1 hd12.1 (by norm_num)) (imul_nx (-1773627/1250000000) (1773627/1250000000) pt125.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-452606707/2500000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1648771303/10000000000) := sin_encl2 _ (3395/1024) (iadd (-452606707/2500000000) (-1648771303/10000000000) (imul_py (-864814083/5000000000) (-345913993/2000000000) pt125.2 hd12.1 (by norm_num)) (imul_nx (-40399331/5000000000) (40399331/5000000000) pt125.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-1972694513/2000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-1966952623/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-452606707/2500000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-1648771303/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-2299838587/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-2270990319/10000000000) := imul_px (-2299838587/10000000000) (-2270990319/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (-422132211/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-380725353/10000000000) := imul_px (-422132211/10000000000) (-380725353/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (-403047999/5000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-376114663/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (230740531/1000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (2788422049/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (461931/2097152) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (3732665/16777216) := rpow_mid 13 (by norm_num) rp291 rp292 h1 h2
  have hx13r : (36701860355903711091/1024000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (14687669505637112909/409600000000000000) := imul_nn (36701860355903711091/1024000000000000000) (14687669505637112909/409600000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (4640489/1048576) (4658455/1048576) hx13r (by norm_num)
  have hd13 := dtrig _ (9081/2048) (8983/1048576) (by norm_num) hx13
  have hc13r : (-2829653581/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2664808357/10000000000) := cos_encl2 _ (9081/2048) (isub (-2829653581/10000000000) (-2664808357/10000000000) (imul_py (-85852543/312500000) (-1373590281/5000000000) pt128.1 hd13.1 (by norm_num)) (imul_nx (-16474441/2000000000) (16474441/2000000000) pt128.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-4819377507/5000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9591331047/10000000000) := sin_encl2 _ (9081/2048) (iadd (-4819377507/5000000000) (-9591331047/10000000000) (imul_py (-9615219449/10000000000) (-2403716653/2500000000) pt128.2 hd13.1 (by norm_num)) (imul_nx (-4707113/2000000000) (4707113/2000000000) pt128.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-2829653581/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-2664808357/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-4819377507/5000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-9591331047/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-629553133/10000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-293483159/5000000000) := imul_px (-629553133/10000000000) (-293483159/5000000000) hp13 hc13 (by norm_num)
  have hi13 : (-2144470423/10000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-132040177/625000000) := imul_px (-2144470423/10000000000) (-132040177/625000000) hp13 hs13 (by norm_num)
  have hS13 : (-1435649131/10000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-963080981/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (162934887/10000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (675779217/10000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (221087/1048576) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (3574051/16777216) := rpow_mid 14 (by norm_num) rp293 rp294 h1 h2
  have hx14r : (472028391618141311/12800000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (18890042483226213997/512000000000000000) := imul_nn (472028391618141311/12800000000000000) (18890042483226213997/512000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (5726575/1048576) (5745297/1048576) hx14r (by norm_num)
  have hd14 := dtrig _ (11203/2048) (9361/1048576) (by norm_num) hx14
  have hc14r : (6808323183/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (867285179/1250000000) := cos_encl2 _ (11203/2048) (isub (6808323183/10000000000) (867285179/1250000000) (imul_nn (3436582679/5000000000) (6873439257/10000000000) pt131.1 hd14.1 (by norm_num)) (imul_nx (-2593687/400000000) (2593687/400000000) pt131.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-58597461/80000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7201670057/10000000000) := sin_encl2 _ (11203/2048) (iadd (-58597461/80000000) (-7201670057/10000000000) (imul_py (-7263321059/10000000000) (-7263031623/10000000000) pt131.2 hd14.1 (by norm_num)) (imul_px (-30680783/5000000000) (30680783/5000000000) pt131.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (6808323183/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (867285179/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-58597461/80000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-7201670057/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (1435500857/10000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (1478062373/10000000000) := imul_nn (1435500857/10000000000) (1478062373/10000000000) hp14 hc14 (by norm_num)
  have hi14 : (-312075487/2000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-1518436077/10000000000) := imul_px (-312075487/2000000000) (-1518436077/10000000000) hp14 hs14 (by norm_num)
  have hS14 : (-74137/5000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (32186337/625000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-349360637/2500000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (-42132843/500000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (3396327/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (1716225/8388608) := rpow_mid 15 (by norm_num) rp295 rp296 h1 h2
  have hx15r : (38749490327558086739/1024000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (605746401038152517/16000000000000000) := imul_nn (38749490327558086739/1024000000000000000) (605746401038152517/16000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 6 (148595/1048576) (167821/1048576) hx15r (by norm_num)
  have hd15 := dtrig _ (309/2048) (9613/1048576) (by norm_num) hx15
  have hc15r : (493609921/500000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (4950086601/5000000000) := cos_encl2 _ (309/2048) (isub (493609921/500000000) (4950086601/5000000000) (imul_nn (4942989041/5000000000) (494319677/500000000) pt134.1 hd15.1 (by norm_num)) (imul_px (-6889831/5000000000) (6889831/5000000000) pt134.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (1412372747/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (398426581/2500000000) := sin_encl2 _ (309/2048) (iadd (1412372747/10000000000) (398426581/2500000000) (imul_nn (1503007953/10000000000) (751535559/5000000000) pt134.2 hd15.1 (by norm_num)) (imul_px (-45317603/5000000000) (45317603/5000000000) pt134.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (493609921/500000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (4950086601/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (1412372747/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (398426581/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (499624223/2500000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (2025476069/10000000000) := imul_nn (499624223/2500000000) (2025476069/10000000000) hp15 hc15 (by norm_num)
  have hi15 : (28591631/1000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (163028159/5000000000) := imul_nn (28591631/1000000000) (163028159/5000000000) hp15 hs15 (by norm_num)
  have hS15 : (999174309/5000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (2540457461/10000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-555763119/5000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-258300271/5000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (3269467/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (1652537/8388608) := rpow_mid 16 (by norm_num) rp297 rp298 h1 h2
  have hx16r : (19836486013257795089/512000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (39691687000416957447/1024000000000000000) := imul_nn (19836486013257795089/512000000000000000) (39691687000416957447/1024000000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (1094735/1048576) (1114033/1048576) hx16r (by norm_num)
  have hd16 := dtrig _ (2157/2048) (9649/1048576) (by norm_num) hx16
  have hc16r : (973510737/2000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1256924519/2500000000) := cos_encl2 _ (2157/2048) (isub (973510737/2000000000) (1256924519/2500000000) (imul_nn (247376057/500000000) (4947730621/10000000000) pt137.1 hd16.1 (by norm_num)) (imul_px (-15993491/2000000000) (15993491/2000000000) pt137.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (8644325223/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (349430049/400000000) := sin_encl2 _ (2157/2048) (iadd (8644325223/10000000000) (349430049/400000000) (imul_nn (4344927129/5000000000) (869022219/1000000000) pt137.2 hd16.1 (by norm_num)) (imul_px (-9105807/2000000000) (9105807/2000000000) pt137.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (973510737/2000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (1256924519/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (8644325223/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (349430049/400000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (237141641/2500000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (247611317/2500000000) := imul_nn (237141641/2500000000) (247611317/2500000000) hp16 hc16 (by norm_num)
  have hi16 : (1684566501/10000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (1720923439/10000000000) := imul_nn (1684566501/10000000000) (1720923439/10000000000) hp16 hs16 (by norm_num)
  have hS16 : (1473457591/5000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (3530902729/10000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (573040263/10000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (1204322897/10000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (3154619/16777216) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (3189731/16777216) := rpow_mid 17 (by norm_num) rp299 rp300 h1 h2
  have hx17r : (10135112435021736071/256000000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (162238295720742347193/4096000000000000000) := imul_nn (10135112435021736071/256000000000000000) (162238295720742347193/4096000000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (1982779/1048576) (2002629/1048576) hx17r (by norm_num)
  have hd17 := dtrig _ (973/512) (9925/1048576) (by norm_num) hx17
  have hc17r : (-332614931/1000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3146889519/10000000000) := cos_encl2 _ (973/512) (isub (-332614931/1000000000) (-3146889519/10000000000) (imul_py (-3236591907/10000000000) (-1618223461/5000000000) pt140.1 hd17.1 (by norm_num)) (imul_px (-89557403/10000000000) (89557403/10000000000) pt140.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (9430678417/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (9492372353/10000000000) := sin_encl2 _ (973/512) (iadd (9430678417/10000000000) (9492372353/10000000000) (imul_nn (1182664183/1250000000) (4730868653/5000000000) pt140.2 hd17.1 (by norm_num)) (imul_nx (-30635047/10000000000) (30635047/10000000000) pt140.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (-332614931/1000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-3146889519/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (9430678417/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (9492372353/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (-126475353/2000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-295854731/5000000000) := imul_px (-126475353/2000000000) (-295854731/5000000000) hp17 hc17 (by norm_num)
  have hi17 : (1773249943/10000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (1804716251/10000000000) := imul_nn (1773249943/10000000000) (1804716251/10000000000) hp17 hs17 (by norm_num)
  have hS17 : (2314538417/10000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (2939193267/10000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (1173145103/5000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (752259787/2500000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (762509/4194304) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (24099/131072) := rpow_mid 18 (by norm_num) rp301 rp302 h1 h2
  have hx18r : (5169791185465345027/128000000000000000) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (8275567898622967339/204800000000000000) := imul_nn (5169791185465345027/128000000000000000) (8275567898622967339/204800000000000000) hT hL18 (by norm_num)
  have hx18 := ared 6 (705035/262144) (710133/262144) hx18r (by norm_num)
  have hd18 := dtrig _ (691/256) (2549/262144) (by norm_num) hx18
  have hc18r : (-2269751351/2500000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2248831717/2500000000) := cos_encl2 _ (691/256) (isub (-2269751351/2500000000) (-2248831717/2500000000) (imul_py (-9037379757/10000000000) (-1807390503/2000000000) pt143.1 hd18.1 (by norm_num)) (imul_px (-41625647/10000000000) (41625647/10000000000) pt143.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18r : (262048859/625000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (4368737/10000000) := sin_encl2 _ (691/256) (iadd (262048859/625000000) (4368737/10000000) (imul_nn (4280658183/10000000000) (4280860561/10000000000) pt143.2 hd18.1 (by norm_num)) (imul_nx (-87876439/10000000000) (87876439/10000000000) pt143.1 hd18.2 (by norm_num)) (by norm_num))
  have hc18 : (-2269751351/2500000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-2248831717/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc18r; exact hc18r
  have hs18 : (262048859/625000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (4368737/10000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs18r; exact hs18r
  have hr18 : (-333854601/2000000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-408829313/2500000000) := imul_px (-333854601/2000000000) (-408829313/2500000000) hp18 hc18 (by norm_num)
  have hi18 : (762232259/10000000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (200809847/2500000000) := imul_nn (762232259/10000000000) (200809847/2500000000) hp18 hs18 (by norm_num)
  have hS18 : (161316353/2500000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (260775203/2000000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (621704493/2000000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (476534817/1250000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (2954301/16777216) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (2988481/16777216) := rpow_mid 19 (by norm_num) rp303 rp304 h1 h2
  have hx19r : (42131977352879125191/1024000000000000000) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (21075926158007395171/512000000000000000) := imul_nn (42131977352879125191/1024000000000000000) (21075926158007395171/512000000000000000) hT hL19 (by norm_num)
  have hx19 := ared 6 (1806351/524288) (1816561/524288) hx19r (by norm_num)
  have hd19 := dtrig _ (1769/512) (5105/524288) (by norm_num) hx19
  have hc19r : (-954267177/1000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-592635473/625000000) := cos_encl2 _ (1769/512) (isub (-954267177/1000000000) (-592635473/625000000) (imul_py (-4756322571/5000000000) (-2378048549/2500000000) pt146.1 hd19.1 (by norm_num)) (imul_nx (-7506657/2500000000) (7506657/2500000000) pt146.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19r : (-3176385849/10000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2990990129/10000000000) := sin_encl2 _ (1769/512) (iadd (-3176385849/10000000000) (-2990990129/10000000000) (imul_py (-1541880541/5000000000) (-192725931/625000000) pt146.2 hd19.1 (by norm_num)) (imul_nx (-92624767/10000000000) (92624767/10000000000) pt146.1 hd19.2 (by norm_num)) (by norm_num))
  have hc19 : (-954267177/1000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-592635473/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc19r; exact hc19r
  have hs19 : (-3176385849/10000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-2990990129/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs19r; exact hs19r
  have hr19 : (-84990541/500000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-1669715471/10000000000) := imul_px (-84990541/500000000) (-1669715471/10000000000) hp19 hc19 (by norm_num)
  have hi19 : (-565801189/10000000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-131670909/2500000000) := imul_px (-565801189/10000000000) (-131670909/2500000000) hp19 hs19 (by norm_num)
  have hS19 : (-2059659/19531250) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (-11432483/312500000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (635680319/2500000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (32855949/100000000) := SI_step 18 hI18 hi19 (by norm_num)
  have hL20 := logb20
  have hp20 : (2866257/16777216) ≤ (((20:ℕ)):ℝ)^(-σ) ∧ (((20:ℕ)):ℝ)^(-σ) ≤ (90625/524288) := rpow_mid 20 (by norm_num) rp305 rp306 h1 h2
  have hx20r : (42865933102270578141/1024000000000000000) ≤ t * Real.log (((20:ℕ)):ℝ) ∧ t * Real.log (((20:ℕ)):ℝ) ≤ (171544617180573494281/4096000000000000000) := imul_nn (42865933102270578141/1024000000000000000) (171544617180573494281/4096000000000000000) hT hL20 (by norm_num)
  have hx20 := ared 6 (4364009/1048576) (4385047/1048576) hx20r (by norm_num)
  have hd20 := dtrig _ (267/64) (10519/1048576) (by norm_num) hx20
  have hc20r : (-1046356787/2000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-202379701/400000000) := cos_encl2 _ (267/64) (isub (-1046356787/2000000000) (-202379701/400000000) (imul_py (-1286441923/2500000000) (-160797149/312500000) pt149.1 hd20.1 (by norm_num)) (imul_nx (-86016243/10000000000) (86016243/10000000000) pt149.2 hd20.2 (by norm_num)) (by norm_num))
  have hs20r : (-4313031961/5000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4261195439/5000000000) := sin_encl2 _ (267/64) (iadd (-4313031961/5000000000) (-4261195439/5000000000) (imul_py (-8574443123/10000000000) (-8574011677/10000000000) pt149.2 hd20.1 (by norm_num)) (imul_nx (-51620799/10000000000) (51620799/10000000000) pt149.1 hd20.2 (by norm_num)) (by norm_num))
  have hc20 : (-1046356787/2000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ≤ (-202379701/400000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc20r; exact hc20r
  have hs20 : (-4313031961/5000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ≤ (-4261195439/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs20r; exact hs20r
  have hr20 : (-904332007/10000000000) ≤ rr 20 σ t ∧ rr 20 σ t ≤ (-864374987/10000000000) := imul_px (-904332007/10000000000) (-864374987/10000000000) hp20 hc20 (by norm_num)
  have hi20 : (-1491045081/10000000000) ≤ ii 20 σ t ∧ ii 20 σ t ≤ (-291196853/2000000000) := imul_px (-1491045081/10000000000) (-291196853/2000000000) hp20 hs20 (by norm_num)
  have hS20 : (-391775483/2000000000) ≤ SR 20 σ t ∧ SR 20 σ t ≤ (-1230214443/10000000000) := SR_step 19 hS19 hr20 (by norm_num)
  have hI20 : (210335239/2000000000) ≤ SI 20 σ t ∧ SI 20 σ t ≤ (365922127/2000000000) := SI_step 19 hI19 hi20 (by norm_num)
  have hL21 := logb21
  have hp21 : (1392473/8388608) ≤ (((21:ℕ)):ℝ)^(-σ) ∧ (((21:ℕ)):ℝ)^(-σ) ≤ (2818269/16777216) := rpow_mid 21 (by norm_num) rp307 rp308 h1 h2
  have hx21r : (43564071561370980629/1024000000000000000) ≤ t * Real.log (((21:ℕ)):ℝ) ∧ t * Real.log (((21:ℕ)):ℝ) ≤ (1089615552196298351/25600000000000000) := imul_nn (43564071561370980629/1024000000000000000) (1089615552196298351/25600000000000000) hT hL21 (by norm_num)
  have hx21 := ared 6 (5079221/1048576) (5100363/1048576) hx21r (by norm_num)
  have hd21 := dtrig _ (9941/2048) (10571/1048576) (by norm_num) hx21
  have hc21r : (65577257/500000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (302244857/2000000000) := cos_encl2 _ (9941/2048) (isub (65577257/500000000) (302244857/2000000000) (imul_nn (28226977/200000000) (56456823/400000000) pt152.1 hd21.1 (by norm_num)) (imul_nx (-9980371/1000000000) (9980371/1000000000) pt152.2 hd21.2 (by norm_num)) (by norm_num))
  have hs21r : (-396564899/400000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4942580757/5000000000) := sin_encl2 _ (9941/2048) (iadd (-396564899/400000000) (-4942580757/5000000000) (imul_py (-9899893533/10000000000) (-1237423807/1250000000) pt152.2 hd21.1 (by norm_num)) (imul_px (-7114471/5000000000) (7114471/5000000000) pt152.1 hd21.2 (by norm_num)) (by norm_num))
  have hc21 : (65577257/500000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ≤ (302244857/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc21r; exact hc21r
  have hs21 : (-396564899/400000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ≤ (-4942580757/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs21r; exact hs21r
  have hr21 : (1741687/80000000) ≤ rr 21 σ t ∧ rr 21 σ t ≤ (253858361/10000000000) := imul_nn (1741687/80000000) (253858361/10000000000) hp21 hc21 (by norm_num)
  have hi21 : (-333078671/2000000000) ≤ ii 21 σ t ∧ ii 21 σ t ≤ (-1640894473/10000000000) := imul_px (-333078671/2000000000) (-1640894473/10000000000) hp21 hs21 (by norm_num)
  have hS21 : (-87058327/500000000) ≤ SR 21 σ t ∧ SR 21 σ t ≤ (-488178041/5000000000) := SR_step 20 hS20 hr21 (by norm_num)
  have hI21 : (-15342929/250000000) ≤ SI 21 σ t ∧ SI 21 σ t ≤ (94358081/5000000000) := SI_step 20 hI20 hi21 (by norm_num)
  have hL22 := logb22
  have hp22 : (2709567/16777216) ≤ (((22:ℕ)):ℝ)^(-σ) ∧ (((22:ℕ)):ℝ)^(-σ) ≤ (2742487/16777216) := rpow_mid 22 (by norm_num) rp309 rp310 h1 h2
  have hx22r : (44229726465090650257/1024000000000000000) ≤ t * Real.log (((22:ℕ)):ℝ) ∧ t * Real.log (((22:ℕ)):ℝ) ≤ (177002364006708614019/4096000000000000000) := imul_nn (44229726465090650257/1024000000000000000) (177002364006708614019/4096000000000000000) hT hL22 (by norm_num)
  have hx22 := ared 6 (5760851/1048576) (5782701/1048576) hx22r (by norm_num)
  have hd22 := dtrig _ (11273/2048) (10925/1048576) (by norm_num) hx22
  have hc22r : (7044063779/10000000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1797704677/2500000000) := cos_encl2 _ (11273/2048) (isub (7044063779/10000000000) (1797704677/2500000000) (imul_nn (3558624041/5000000000) (1423526881/2000000000) pt155.1 hd22.1 (by norm_num)) (imul_nx (-73184303/10000000000) (73184303/10000000000) pt155.2 hd22.2 (by norm_num)) (by norm_num))
  have hs22r : (-7098350379/10000000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-34748267/50000000) := sin_encl2 _ (11273/2048) (iadd (-7098350379/10000000000) (-34748267/50000000) (imul_py (-1404838503/2000000000) (-109747051/156250000) pt155.2 hd22.1 (by norm_num)) (imul_px (-9269733/1250000000) (9269733/1250000000) pt155.1 hd22.2 (by norm_num)) (by norm_num))
  have hc22 : (7044063779/10000000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ≤ (1797704677/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc22r; exact hc22r
  have hs22 : (-7098350379/10000000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ≤ (-34748267/50000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs22r; exact hs22r
  have hr22 : (35551121/312500000) ≤ rr 22 σ t ∧ rr 22 σ t ≤ (587723459/5000000000) := imul_nn (35551121/312500000) (587723459/5000000000) hp22 hc22 (by norm_num)
  have hi22 : (-580165793/5000000000) ≤ ii 22 σ t ∧ ii 22 σ t ≤ (-1122388333/10000000000) := imul_px (-580165793/5000000000) (-1122388333/10000000000) hp22 hs22 (by norm_num)
  have hS22 : (-150882667/2500000000) ≤ SR 22 σ t ∧ SR 22 σ t ≤ (49772709/2500000000) := SR_step 21 hS21 hr22 (by norm_num)
  have hI22 : (-887024373/5000000000) ≤ SI 22 σ t ∧ SI 22 σ t ≤ (-933672171/10000000000) := SI_step 21 hI21 hi22 (by norm_num)
  have hL23 := logb23
  have hp23 : (1319723/8388608) ≤ (((23:ℕ)):ℝ)^(-σ) ∧ (((23:ℕ)):ℝ)^(-σ) ≤ (1335989/8388608) := rpow_mid 23 (by norm_num) rp311 rp312 h1 h2
  have hx23r : (22432893367858349827/512000000000000000) ≤ t * Real.log (((23:ℕ)):ℝ) ∧ t * Real.log (((23:ℕ)):ℝ) ≤ (179547805286802281361/4096000000000000000) := imul_nn (22432893367858349827/512000000000000000) (179547805286802281361/4096000000000000000) hT hL23 (by norm_num)
  have hx23 := ared 6 (6412177/1048576) (6433903/1048576) hx23r (by norm_num)
  have hd23 := dtrig _ (12545/2048) (10863/1048576) (by norm_num) hx23
  have hc23r : (985911633/1000000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (61826157/62500000) := cos_encl2 _ (12545/2048) (isub (985911633/1000000000) (61826157/62500000) (imul_nn (4937692871/5000000000) (2468978927/2500000000) pt158.1 hd23.1 (by norm_num)) (imul_nx (-4067353/2500000000) (4067353/2500000000) pt158.2 hd23.2 (by norm_num)) (by norm_num))
  have hs23r : (-1672754431/10000000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-734022921/5000000000) := sin_encl2 _ (12545/2048) (iadd (-1672754431/10000000000) (-734022921/5000000000) (imul_py (-785221137/5000000000) (-1570357999/10000000000) pt158.2 hd23.1 (by norm_num)) (imul_px (-102312157/10000000000) (102312157/10000000000) pt158.1 hd23.2 (by norm_num)) (by norm_num))
  have hc23 : (985911633/1000000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ≤ (61826157/62500000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc23r; exact hc23r
  have hs23 : (-1672754431/10000000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ≤ (-734022921/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs23r; exact hs23r
  have hr23 : (193883517/1250000000) ≤ rr 23 σ t ∧ rr 23 σ t ≤ (31509043/200000000) := imul_nn (193883517/1250000000) (31509043/200000000) hp23 hc23 (by norm_num)
  have hi23 : (-133203359/5000000000) ≤ ii 23 σ t ∧ ii 23 σ t ≤ (-23095773/1000000000) := imul_px (-133203359/5000000000) (-23095773/1000000000) hp23 hs23 (by norm_num)
  have hS23 : (236884367/2500000000) ≤ SR 23 σ t ∧ SR 23 σ t ≤ (887271493/5000000000) := SR_step 22 hS22 hr23 (by norm_num)
  have hI23 : (-255056933/1250000000) ≤ SI 23 σ t ∧ SI 23 σ t ≤ (-1164629901/10000000000) := SI_step 22 hI22 hi23 (by norm_num)
  have hL24 := logb24
  have hp24 : (643503/4194304) ≤ (((24:ℕ)):ℝ)^(-σ) ∧ (((24:ℕ)):ℝ)^(-σ) ≤ (1303085/8388608) := rpow_mid 24 (by norm_num) rp313 rp314 h1 h2
  have hx24r : (45474772258435237309/1024000000000000000) ≤ t * Real.log (((24:ℕ)):ℝ) ∧ t * Real.log (((24:ℕ)):ℝ) ≤ (181984896487265796709/4096000000000000000) := imul_nn (45474772258435237309/1024000000000000000) (181984896487265796709/4096000000000000000) hT hL24 (by norm_num)
  have hx24 := ared 7 (223559/524288) (234681/524288) hx24r (by norm_num)
  have hd24 := dtrig _ (895/2048) (5561/524288) (by norm_num) hx24
  have hc24r : (9014803403/10000000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (9105095917/10000000000) := cos_encl2 _ (895/2048) (isub (9014803403/10000000000) (9105095917/10000000000) (imul_nn (9059694833/10000000000) (9060204487/10000000000) pt161.1 hd24.1 (by norm_num)) (imul_px (-4489143/1000000000) (4489143/1000000000) pt161.2 hd24.2 (by norm_num)) (by norm_num))
  have hs24r : (1034000401/2500000000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (541054827/1250000000) := sin_encl2 _ (895/2048) (iadd (1034000401/2500000000) (541054827/1250000000) (imul_nn (4232101071/10000000000) (4232339149/10000000000) pt161.2 hd24.1 (by norm_num)) (imul_px (-96099467/10000000000) (96099467/10000000000) pt161.1 hd24.2 (by norm_num)) (by norm_num))
  have hc24 : (9014803403/10000000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ≤ (9105095917/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc24r; exact hc24r
  have hs24 : (1034000401/2500000000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ≤ (541054827/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs24r; exact hs24r
  have hr24 : (1383078821/10000000000) ≤ rr 24 σ t ∧ rr 24 σ t ≤ (1414384117/10000000000) := imul_nn (1383078821/10000000000) (1414384117/10000000000) hp24 hc24 (by norm_num)
  have hi24 : (634558067/10000000000) ≤ ii 24 σ t ∧ ii 24 σ t ≤ (13447579/200000000) := imul_nn (634558067/10000000000) (13447579/200000000) hp24 hs24 (by norm_num)
  have hS24 : (2330616289/10000000000) ≤ SR 24 σ t ∧ SR 24 σ t ≤ (3188927103/10000000000) := SR_step 23 hS23 hr24 (by norm_num)
  have hI24 : (-1405897397/10000000000) ≤ SI 24 σ t ∧ SI 24 σ t ≤ (-492250951/10000000000) := SI_step 23 hI23 hi24 (by norm_num)
  have hL25 := logb25
  have hp25 : (2512773/16777216) ≤ (((25:ℕ)):ℝ)^(-σ) ∧ (((25:ℕ)):ℝ)^(-σ) ≤ (2544573/16777216) := rpow_mid 25 (by norm_num) rp315 rp316 h1 h2
  have hx25r : (5757361772253195763/128000000000000000) ≤ t * Real.log (((25:ℕ)):ℝ) ∧ t * Real.log (((25:ℕ)):ℝ) ≤ (184322486359479216037/4096000000000000000) := imul_nn (5757361772253195763/128000000000000000) (184322486359479216037/4096000000000000000) hT hL25 (by norm_num)
  have hx25 := ared 7 (1045521/1048576) (1068015/1048576) hx25r (by norm_num)
  have hd25 := dtrig _ (129/128) (11247/1048576) (by norm_num) hx25
  have hc25r : (2623052973/5000000000) ≤ Real.cos (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (2713912443/5000000000) := cos_encl2 _ (129/128) (isub (2623052973/5000000000) (2713912443/5000000000) (imul_nn (5336811911/10000000000) (5337118921/10000000000) pt164.1 hd25.1 (by norm_num)) (imul_px (-18141193/2000000000) (18141193/2000000000) pt164.2 hd25.2 (by norm_num)) (by norm_num))
  have hs25r : (8398931481/10000000000) ≤ Real.sin (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (8513909547/10000000000) := sin_encl2 _ (129/128) (iadd (8398931481/10000000000) (8513909547/10000000000) (imul_nn (4228088643/5000000000) (4228331871/5000000000) pt164.2 hd25.1 (by norm_num)) (imul_px (-11449161/2000000000) (11449161/2000000000) pt164.1 hd25.2 (by norm_num)) (by norm_num))
  have hc25 : (2623052973/5000000000) ≤ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ≤ (2713912443/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc25r; exact hc25r
  have hs25 : (8398931481/10000000000) ≤ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ≤ (8513909547/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs25r; exact hs25r
  have hr25 : (785724721/10000000000) ≤ rr 25 σ t ∧ rr 25 σ t ≤ (102903669/1250000000) := imul_nn (785724721/10000000000) (102903669/1250000000) hp25 hc25 (by norm_num)
  have hi25 : (628966339/5000000000) ≤ ii 25 σ t ∧ ii 25 σ t ≤ (645645391/5000000000) := imul_nn (628966339/5000000000) (645645391/5000000000) hp25 hs25 (by norm_num)
  have hS25 : (311634101/1000000000) ≤ SR 25 σ t ∧ SR 25 σ t ≤ (802431291/2000000000) := SR_step 24 hS24 hr25 (by norm_num)
  have hI25 : (-147964719/10000000000) ≤ SI 25 σ t ∧ SI 25 σ t ≤ (799039831/10000000000) := SI_step 24 hI24 hi25 (by norm_num)
  have e1 := imul_py (-1661283533/10000000000) (-639093371/5000000000) hM hS25 (by norm_num)
  have e2 := imul_px (-1034290003/5000000000) (1117075631/1000000000) hT hI25 (by norm_num)
  have e3 := icmul (785724721/400000000) (102903669/50000000) (((25:ℕ)):ℝ) (by positivity) hr25 (by norm_num)
  have hPR : (7956627243/5000000000) ≤ PRe 25 σ t ∧ PRe 25 σ t ≤ (3809162921/1250000000) := iadd (7956627243/5000000000) (3809162921/1250000000) (iadd (-3729863539/10000000000) (309142799/312500000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (680415703/156250000) (56090848409/10000000000) hT hS25 (by norm_num)
  have f2 := imul_nx (-330852431/10000000000) (30633321/5000000000) hM hI25 (by norm_num)
  have f3 := icmul (628966339/200000000) (645645391/200000000) (((25:ℕ)):ℝ) (by positivity) hi25 (by norm_num)
  have hPI : (3500959/3125000) ≤ PIm 25 σ t ∧ PIm 25 σ t ≤ (2497338389/1000000000) := isub (3500959/3125000) (2497338389/1000000000) (isub (869706767/200000000) (1410542521/250000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (75/128) ≤ σ ∧ σ ≤ (151/256) := ⟨h1, h2⟩
  have h2s : (11/64) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (23/128) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-85217101/2500000000) (-64453981/2000000000) hM hr25 (by norm_num)
  have u2 := imul_nn (3515577869/2000000000) (18052535169/10000000000) hT hi25 (by norm_num)
  have hY := iadd (17237020941/10000000000) (1108141579/625000000) u1 u2 (by norm_num)
  have v1 := imul_nn (5489714371/5000000000) (5754465623/5000000000) hT hr25 (by norm_num)
  have v2 := imul_py (-53467509/1000000000) (-515948949/10000000000) hM hi25 (by norm_num)
  have hYI := isub (11495377691/10000000000) (188181349/156250000) v1 v2 (by norm_num)
  have hm := imul_py (-1221160889/5000000000) (-2403259277/10000000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-244613640383/1250000000) (-977513699531/5000000000) hm hsq (by norm_num)
  have hwi := imul_nn (6004295349/2500000000) (5024143219/2000000000) hT h2s (by norm_num)
  have g1 := imul_py (-161098502931/10000000000) (-153611335767/10000000000) hw hr25 (by norm_num)
  have g2 := imul_nn (3021199731/10000000000) (1621907457/5000000000) hwi hi25 (by norm_num)
  have hZ := iadd (-197596629/12500000) (-150367520853/10000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (377417863/2000000000) (517002771/2500000000) hwi hr25 (by norm_num)
  have g4 := imul_py (-252693871183/10000000000) (-122964642583/5000000000) hw hi25 (by norm_num)
  have hZI := isub (247816374481/10000000000) (254761882267/10000000000) g3 g4 (by norm_num)
  have hPR2 : (652119751/1000000000) ≤ PRe2 25 σ t ∧ PRe2 25 σ t ≤ (21353567829/10000000000) := PRe2_encl 25 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (6007320213/10000000000) ≤ PIm2 25 σ t ∧ PIm2 25 σ t ≤ (501872533/250000000) := PIm2_encl 25 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (652119751/1000000000)^2 ≤ PRe2 25 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (6007320213/10000000000)^2 ≤ PIm2 25 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 25 σ t (75/128) (151/256) (57263/4096) (2544573/16777216) (652119751/1000000000) (6007320213/10000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp25.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile9 (σ t : ℝ) (h1 : (151/256) ≤ σ) (h2 : σ ≤ (19/32)) (h3 : (14309/1024) ≤ t) (h4 : t ≤ (57263/4096)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (14309/1024) ≤ t ∧ t ≤ (57263/4096) := ⟨h3, h4⟩
  have hM : (-105/256) ≤ σ - 1 ∧ σ - 1 ≤ (-13/32) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (1389611/2097152) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5573517/8388608) := rpow_mid 2 (by norm_num) rp317 rp318 h1 h2
  have hx2r : (4959121503309465663/512000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (19845843500227518671/2048000000000000000) := imul_nn (4959121503309465663/512000000000000000) (19845843500227518671/2048000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (891919/262144) (893169/262144) hx2r (by norm_num)
  have hd2 := dtrig _ (6973/2048) (625/262144) (by norm_num) hx2
  have hc2r : (-9661846049/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9649412997/10000000000) := cos_encl2 _ (6973/2048) (isub (-9661846049/10000000000) (-9649412997/10000000000) (imul_py (-1931128649/2000000000) (-9655615801/10000000000) pt95.1 hd2.1 (by norm_num)) (imul_nx (-1550701/2500000000) (1550701/2500000000) pt95.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-65616631/250000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-644654037/2500000000) := sin_encl2 _ (6973/2048) (iadd (-65616631/250000000) (-644654037/2500000000) (imul_py (-325205549/1250000000) (-650409249/2500000000) pt95.2 hd2.1 (by norm_num)) (imul_nx (-1438803/625000000) (1438803/625000000) pt95.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-9661846049/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-9649412997/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-65616631/250000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-644654037/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-6419475461/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-6393876287/10000000000) := imul_px (-6419475461/10000000000) (-6393876287/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (-1743866961/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-1708637887/10000000000) := imul_px (-1743866961/10000000000) (-1708637887/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (3580524539/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (3606123713/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-1743866961/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-1708637887/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (4369171/8388608) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (1096991/2097152) := rpow_mid 3 (by norm_num) rp319 rp320 h1 h2
  have hx3r : (7860021619269325001/512000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (62909835486052889737/4096000000000000000) := imul_nn (7860021619269325001/512000000000000000) (62909835486052889737/4096000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (182533/65536) (183035/65536) hx3r (by norm_num)
  have hd3 := dtrig _ (357/128) (251/65536) (by norm_num) hx3
  have hc3r : (-9398245051/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9371728573/10000000000) := cos_encl2 _ (357/128) (isub (-9398245051/10000000000) (-9371728573/10000000000) (imul_py (-9385021229/10000000000) (-1876990479/2000000000) pt98.1 hd3.1 (by norm_num)) (imul_px (-6611911/5000000000) (6611911/5000000000) pt98.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (3416765103/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (1744339433/5000000000) := sin_encl2 _ (357/128) (iadd (3416765103/10000000000) (1744339433/5000000000) (imul_nn (1726354661/5000000000) (3452734647/10000000000) pt98.2 hd3.1 (by norm_num)) (imul_nx (-35944219/10000000000) (35944219/10000000000) pt98.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-9398245051/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-9371728573/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (3416765103/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (1744339433/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-4916091079/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-610153149/1250000000) := imul_px (-4916091079/10000000000) (-610153149/1250000000) hp3 hc3 (by norm_num)
  have hi3 : (1779607653/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (912439661/5000000000) := imul_nn (1779607653/10000000000) (912439661/5000000000) hp3 hs3 (by norm_num)
  have hS3 : (-66778327/500000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-1275101479/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (8935173/2500000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (23248287/2000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (7366253/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (462891/1048576) := rpow_mid 4 (by norm_num) rp321 rp322 h1 h2
  have hx4r : (9918243006625585011/512000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (3969168700042961257/204800000000000000) := imul_nn (9918243006625585011/512000000000000000) (3969168700042961257/204800000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (136729/262144) (139239/262144) hx4r (by norm_num)
  have hd4 := dtrig _ (539/1024) (1255/262144) (by norm_num) hx4
  have hc4r : (8622227809/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (2167607681/2500000000) := cos_encl2 _ (539/1024) (isub (8622227809/10000000000) (2167607681/2500000000) (imul_nn (8646279723/10000000000) (864637881/1000000000) pt101.1 hd4.1 (by norm_num)) (imul_px (-12025957/5000000000) (12025957/5000000000) pt101.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (4982504321/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (633168753/1250000000) := sin_encl2 _ (539/1024) (iadd (4982504321/10000000000) (633168753/1250000000) (imul_nn (1004779677/2000000000) (125598899/250000000) pt101.2 hd4.1 (by norm_num)) (imul_px (-2587129/625000000) (2587129/625000000) pt101.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (8622227809/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (2167607681/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (4982504321/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (633168753/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (3785700289/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (3827537869/10000000000) := imul_nn (3785700289/10000000000) (3827537869/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (2187632763/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (2236084879/10000000000) := imul_nn (2187632763/10000000000) (2236084879/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (2450133749/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (255243639/1000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (444674691/2000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (1176163157/5000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (6452177/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3246437/8388608) := rpow_mid 5 (by norm_num) rp323 rp324 h1 h2
  have hx5r : (23029447089006186603/1024000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (9216124317976483237/409600000000000000) := imul_nn (23029447089006186603/1024000000000000000) (9216124317976483237/409600000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3816959/1048576) (3828225/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (3733/1024) (5633/1048576) (by norm_num) hx5
  have hc5r : (-8782927483/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8730922429/10000000000) := cos_encl2 _ (3733/1024) (isub (-8782927483/10000000000) (-8730922429/10000000000) (imul_py (-1094623517/1250000000) (-547303861/625000000) pt104.1 hd5.1 (by norm_num)) (imul_nx (-25939347/10000000000) (25939347/10000000000) pt104.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-2437810131/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-191258587/400000000) := sin_encl2 _ (3733/1024) (iadd (-2437810131/5000000000) (-191258587/400000000) (imul_py (-2414288653/5000000000) (-4828507631/10000000000) pt104.2 hd5.1 (by norm_num)) (imul_nx (-11760739/2500000000) (11760739/2500000000) pt104.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-8782927483/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-8730922429/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-2437810131/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-191258587/400000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-3399040789/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-1678867843/5000000000) := imul_px (-3399040789/10000000000) (-1678867843/5000000000) hp5 hc5 (by norm_num)
  have hi5 : (-943445803/5000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-28732099/156250000) := imul_px (-943445803/5000000000) (-28732099/156250000) hp5 hs5 (by norm_num)
  have hS5 : (-5930669/62500000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-25165603/312500000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (336481849/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (256735989/5000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (5790185/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (2915429/8388608) := rpow_mid 6 (by norm_num) rp325 rp326 h1 h2
  have hx6r : (25638286245170874389/1024000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (20520304497291415507/819200000000000000) := imul_nn (25638286245170874389/1024000000000000000) (20520304497291415507/819200000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (3244205/524288) (3250515/524288) hx6r (by norm_num)
  have hd6 := dtrig _ (12685/2048) (3155/524288) (by norm_num) hx6
  have hc6r : (2488642801/2500000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4982744683/5000000000) := cos_encl2 _ (12685/2048) (isub (2488642801/2500000000) (4982744683/5000000000) (imul_nn (4979970057/5000000000) (1245015057/1250000000) pt107.1 hd6.1 (by norm_num)) (imul_nx (-536891/1000000000) (536891/1000000000) pt107.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-952125479/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-832235589/10000000000) := sin_encl2 _ (12685/2048) (iadd (-952125479/10000000000) (-832235589/10000000000) (imul_py (-223047153/2500000000) (-111521557/1250000000) pt107.2 hd6.1 (by norm_num)) (imul_px (-59936867/10000000000) (59936867/10000000000) pt107.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (2488642801/2500000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (4982744683/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-952125479/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-832235589/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (3435540727/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (1731734079/5000000000) := imul_nn (3435540727/10000000000) (1731734079/5000000000) hp6 hc6 (by norm_num)
  have hi6 : (-82726903/2500000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-35902843/1250000000) := imul_px (-82726903/2500000000) (-35902843/1250000000) hp6 hs6 (by norm_num)
  have hS6 : (2486633687/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (1329084431/5000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (5574237/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (113124617/5000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (1320939/4194304) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (5324077/16777216) := rpow_mid 7 (by norm_num) rp327 rp328 h1 h2
  have hx7r : (27844028322819109111/1024000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (27857163216351352413/1024000000000000000) := imul_nn (27844028322819109111/1024000000000000000) (27857163216351352413/1024000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (269793/131072) (271519/131072) hx7r (by norm_num)
  have hd7 := dtrig _ (4229/2048) (863/131072) (by norm_num) hx7
  have hc7r : (-4800757077/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-585590451/1250000000) := cos_encl2 _ (4229/2048) (isub (-4800757077/10000000000) (-585590451/1250000000) (imul_py (-948558349/2000000000) (-237134447/500000000) pt110.1 hd7.1 (by norm_num)) (imul_px (-14491333/2500000000) (14491333/2500000000) pt110.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (4386163431/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (4417486181/5000000000) := sin_encl2 _ (4229/2048) (iadd (4386163431/5000000000) (4417486181/5000000000) (imul_nn (4401777099/5000000000) (4401872513/5000000000) pt110.2 hd7.1 (by norm_num)) (imul_nx (-3903417/1250000000) (3903417/1250000000) pt110.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-4800757077/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-585590451/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (4386163431/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (4417486181/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-1523470899/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-295077997/2000000000) := imul_px (-1523470899/10000000000) (-295077997/2000000000) hp7 hc7 (by norm_num)
  have hi7 : (690681259/2500000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (2803687641/10000000000) := imul_nn (690681259/2500000000) (2803687641/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (240790697/2500000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (1182778877/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (2768299273/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (4847899/16000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (4881013/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (4920827/16777216) := rpow_mid 8 (by norm_num) rp329 rp330 h1 h2
  have hx8r : (29754729019883394409/1024000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (119075061001263470201/4096000000000000000) := imul_nn (29754729019883394409/1024000000000000000) (119075061001263470201/4096000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (2057625/524288) (2064999/524288) hx8r (by norm_num)
  have hd8 := dtrig _ (2013/512) (3687/524288) (by norm_num) hx8
  have hc8r : (-7088069601/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-873497641/1250000000) := cos_encl2 _ (2013/512) (isub (-7088069601/10000000000) (-873497641/1250000000) (imul_py (-3519056191/5000000000) (-7037938347/10000000000) pt113.1 hd8.1 (by norm_num)) (imul_nx (-49957219/10000000000) (49957219/10000000000) pt113.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-894170643/1250000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7054199917/10000000000) := sin_encl2 _ (2013/512) (iadd (-894170643/1250000000) (-7054199917/10000000000) (imul_py (-7103870361/10000000000) (-71036947/100000000) pt113.2 hd8.1 (by norm_num)) (imul_nx (-49494783/10000000000) (49494783/10000000000) pt113.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-7088069601/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-873497641/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-894170643/1250000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-7054199917/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-2078960197/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-2033020659/10000000000) := imul_px (-2078960197/10000000000) (-2033020659/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (-41962233/200000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-6413393/31250000) := imul_px (-41962233/200000000) (-6413393/31250000) hp8 hs8 (by norm_num)
  have hS8 : (-1115797409/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-425120891/5000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (670187623/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (195530223/2000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (142229/524288) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (4590565/16777216) := rpow_mid 9 (by norm_num) rp331 rp332 h1 h2
  have hx9r : (7860021619272644689/256000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (125819670972054987193/4096000000000000000) := imul_nn (7860021619272644689/256000000000000000) (125819670972054987193/4096000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (1460225/262144) (1464063/262144) hx9r (by norm_num)
  have hd9 := dtrig _ (11423/2048) (1919/262144) (by norm_num) hx9
  have hc9r : (3782443043/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (119687947/156250000) := cos_encl2 _ (11423/2048) (isub (3782443043/5000000000) (119687947/156250000) (imul_nn (47577221/62500000) (3806279667/5000000000) pt116.1 hd9.1 (by norm_num)) (imul_nx (-23734637/5000000000) (23734637/5000000000) pt116.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-1635060611/2500000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6428614673/10000000000) := sin_encl2 _ (11423/2048) (iadd (-1635060611/2500000000) (-6428614673/10000000000) (imul_py (-6484515433/10000000000) (-1621085421/2500000000) pt116.2 hd9.1 (by norm_num)) (imul_px (-55727011/10000000000) (55727011/10000000000) pt116.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (3782443043/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (119687947/156250000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-1635060611/2500000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-6428614673/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (2052204481/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (2095929339/10000000000) := imul_nn (2052204481/10000000000) (2095929339/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (-1789534573/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-435989111/2500000000) := imul_px (-1789534573/10000000000) (-435989111/2500000000) hp9 hs9 (by norm_num)
  have hS9 : (29262721/312500000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (1245687557/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-22386939/200000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-766305329/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2137665/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (4313963/16777216) := rpow_mid 10 (by norm_num) rp333 rp334 h1 h2
  have hx10r : (3294769009563841099/102400000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (65926465090084567347/2048000000000000000) := imul_nn (3294769009563841099/102400000000000000) (65926465090084567347/2048000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (796333/1048576) (812371/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (1571/2048) (8019/1048576) (by norm_num) hx10
  have hc10r : (3573023661/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (3626205967/5000000000) := cos_encl2 _ (1571/2048) (isub (3573023661/5000000000) (3626205967/5000000000) (imul_nn (1439824873/2000000000) (7199334891/10000000000) pt119.1 hd10.1 (by norm_num)) (imul_px (-53077043/10000000000) (53077043/10000000000) pt119.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (1721292661/2500000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (6995487633/10000000000) := sin_encl2 _ (1571/2048) (iadd (1721292661/2500000000) (6995487633/10000000000) (imul_nn (6940227661/10000000000) (867553827/1250000000) pt119.2 hd10.1 (by norm_num)) (imul_px (-55057017/10000000000) (55057017/10000000000) pt119.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (3573023661/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (3626205967/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (1721292661/2500000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (6995487633/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (1821023851/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (186482887/1000000000) := imul_nn (1821023851/10000000000) (186482887/1000000000) hp10 hc10 (by norm_num)
  have hi10 : (1754544771/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (1798765351/10000000000) := imul_nn (1754544771/10000000000) (1798765351/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (2757430923/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (3110516427/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (635197821/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (516230011/5000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (2020053/8388608) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4078131/16777216) := rpow_mid 11 (by norm_num) rp335 rp336 h1 h2
  have hx11r : (17155741729229241553/512000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (137310677006304197169/4096000000000000000) := imul_nn (17155741729229241553/512000000000000000) (137310677006304197169/4096000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (1096311/524288) (1104777/524288) hx11r (by norm_num)
  have hd11 := dtrig _ (4299/2048) (4233/524288) (by norm_num) hx11
  have hc11r : (-102212039/200000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2485489171/5000000000) := cos_encl2 _ (4299/2048) (isub (-102212039/200000000) (-2485489171/5000000000) (imul_py (-630109037/1250000000) (-1260176999/2500000000) pt122.1 hd11.1 (by norm_num)) (imul_px (-34864827/5000000000) (34864827/5000000000) pt122.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (4297773467/5000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1735445297/2000000000) := sin_encl2 _ (4299/2048) (iadd (4297773467/5000000000) (1735445297/2000000000) (imul_nn (8636245963/10000000000) (269891483/312500000) pt122.2 hd11.1 (by norm_num)) (imul_nx (-40699029/10000000000) (40699029/10000000000) pt122.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-102212039/200000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-2485489171/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (4297773467/5000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (1735445297/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-621131189/5000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-37408023/312500000) := imul_px (-621131189/5000000000) (-37408023/312500000) hp11 hc11 (by norm_num)
  have hi11 : (1034942887/5000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (2109221597/10000000000) := imul_nn (1034942887/5000000000) (2109221597/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (303033709/2000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (1913459691/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (541016719/2000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (3141681619/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (1918341/8388608) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (3874109/16777216) := rpow_mid 12 (by norm_num) rp337 rp338 h1 h2
  have hx12r : (35556529251803084467/1024000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (142293209486861379859/4096000000000000000) := imul_nn (35556529251803084467/1024000000000000000) (142293209486861379859/4096000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (1733939/524288) (1742541/524288) hx12r (by norm_num)
  have hd12 := dtrig _ (3395/1024) (4301/524288) (by norm_num) hx12
  have hc12r : (-1972694513/2000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1966952623/2000000000) := cos_encl2 _ (3395/1024) (isub (-1972694513/2000000000) (-1966952623/2000000000) (imul_py (-9849283549/10000000000) (-9848952131/10000000000) pt125.1 hd12.1 (by norm_num)) (imul_nx (-1773627/1250000000) (1773627/1250000000) pt125.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-452606707/2500000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1648771303/10000000000) := sin_encl2 _ (3395/1024) (iadd (-452606707/2500000000) (-1648771303/10000000000) (imul_py (-864814083/5000000000) (-345913993/2000000000) pt125.2 hd12.1 (by norm_num)) (imul_nx (-40399331/5000000000) (40399331/5000000000) pt125.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-1972694513/2000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-1966952623/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-452606707/2500000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-1648771303/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-227762269/1000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-1124526817/5000000000) := imul_px (-227762269/1000000000) (-1124526817/5000000000) hp12 hc12 (by norm_num)
  have hi12 : (-209027257/5000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-23565483/625000000) := imul_px (-209027257/5000000000) (-23565483/625000000) hp12 hs12 (by norm_num)
  have hS12 : (-152490829/2000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-335593943/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (2287029081/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (2764633891/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (3658607/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (3695453/16777216) := rpow_mid 13 (by norm_num) rp339 rp340 h1 h2
  have hx13r : (36701860355903711091/1024000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (14687669505637112909/409600000000000000) := imul_nn (36701860355903711091/1024000000000000000) (14687669505637112909/409600000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (4640489/1048576) (4658455/1048576) hx13r (by norm_num)
  have hd13 := dtrig _ (9081/2048) (8983/1048576) (by norm_num) hx13
  have hc13r : (-2829653581/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2664808357/10000000000) := cos_encl2 _ (9081/2048) (isub (-2829653581/10000000000) (-2664808357/10000000000) (imul_py (-85852543/312500000) (-1373590281/5000000000) pt128.1 hd13.1 (by norm_num)) (imul_nx (-16474441/2000000000) (16474441/2000000000) pt128.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-4819377507/5000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9591331047/10000000000) := sin_encl2 _ (9081/2048) (iadd (-4819377507/5000000000) (-9591331047/10000000000) (imul_py (-9615219449/10000000000) (-2403716653/2500000000) pt128.2 hd13.1 (by norm_num)) (imul_nx (-4707113/2000000000) (4707113/2000000000) pt128.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-2829653581/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-2664808357/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-4819377507/5000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-9591331047/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-311638469/5000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-14527867/250000000) := imul_px (-311638469/5000000000) (-14527867/250000000) hp13 hc13 (by norm_num)
  have hi13 : (-2123091587/10000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-2091581279/10000000000) := imul_px (-2123091587/10000000000) (-2091581279/10000000000) hp13 hs13 (by norm_num)
  have hS13 : (-1385731083/10000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-916708623/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (81968747/5000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (168263153/2500000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (437639/2097152) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (3537397/16777216) := rpow_mid 14 (by norm_num) rp341 rp342 h1 h2
  have hx14r : (472028391618141311/12800000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (18890042483226213997/512000000000000000) := imul_nn (472028391618141311/12800000000000000) (18890042483226213997/512000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (5726575/1048576) (5745297/1048576) hx14r (by norm_num)
  have hd14 := dtrig _ (11203/2048) (9361/1048576) (by norm_num) hx14
  have hc14r : (6808323183/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (867285179/1250000000) := cos_encl2 _ (11203/2048) (isub (6808323183/10000000000) (867285179/1250000000) (imul_nn (3436582679/5000000000) (6873439257/10000000000) pt131.1 hd14.1 (by norm_num)) (imul_nx (-2593687/400000000) (2593687/400000000) pt131.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-58597461/80000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7201670057/10000000000) := sin_encl2 _ (11203/2048) (iadd (-58597461/80000000) (-7201670057/10000000000) (imul_py (-7263321059/10000000000) (-7263031623/10000000000) pt131.2 hd14.1 (by norm_num)) (imul_px (-30680783/5000000000) (30680783/5000000000) pt131.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (6808323183/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (867285179/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-58597461/80000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-7201670057/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (284155631/2000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (365725993/2500000000) := imul_nn (284155631/2000000000) (365725993/2500000000) hp14 hc14 (by norm_num)
  have hi14 : (-308874969/2000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-751431389/5000000000) := imul_px (-308874969/2000000000) (-751431389/5000000000) hp14 hs14 (by norm_num)
  have hS14 : (1095221/312500000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (546195349/10000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-1380437351/10000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (-414905083/5000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (3360589/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (849083/4194304) := rpow_mid 15 (by norm_num) rp343 rp344 h1 h2
  have hx15r : (38749490327558086739/1024000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (605746401038152517/16000000000000000) := imul_nn (38749490327558086739/1024000000000000000) (605746401038152517/16000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 6 (148595/1048576) (167821/1048576) hx15r (by norm_num)
  have hd15 := dtrig _ (309/2048) (9613/1048576) (by norm_num) hx15
  have hc15r : (493609921/500000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (4950086601/5000000000) := cos_encl2 _ (309/2048) (isub (493609921/500000000) (4950086601/5000000000) (imul_nn (4942989041/5000000000) (494319677/500000000) pt134.1 hd15.1 (by norm_num)) (imul_px (-6889831/5000000000) (6889831/5000000000) pt134.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (1412372747/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (398426581/2500000000) := sin_encl2 _ (309/2048) (iadd (1412372747/10000000000) (398426581/2500000000) (imul_nn (1503007953/10000000000) (751535559/5000000000) pt134.2 hd15.1 (by norm_num)) (imul_px (-45317603/5000000000) (45317603/5000000000) pt134.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (493609921/500000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (4950086601/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (1412372747/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (398426581/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (1977467621/10000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (2004162971/10000000000) := imul_nn (1977467621/10000000000) (2004162971/10000000000) hp15 hc15 (by norm_num)
  have hi15 : (282907743/10000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (161312693/5000000000) := imul_nn (282907743/10000000000) (161312693/5000000000) hp15 hs15 (by norm_num)
  have hS15 : (2012514693/10000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (31879479/125000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-137191201/1250000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-25359239/500000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (404281/2097152) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (102171/524288) := rpow_mid 16 (by norm_num) rp345 rp346 h1 h2
  have hx16r : (19836486013257795089/512000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (39691687000416957447/1024000000000000000) := imul_nn (19836486013257795089/512000000000000000) (39691687000416957447/1024000000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (1094735/1048576) (1114033/1048576) hx16r (by norm_num)
  have hd16 := dtrig _ (2157/2048) (9649/1048576) (by norm_num) hx16
  have hc16r : (973510737/2000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1256924519/2500000000) := cos_encl2 _ (2157/2048) (isub (973510737/2000000000) (1256924519/2500000000) (imul_nn (247376057/500000000) (4947730621/10000000000) pt137.1 hd16.1 (by norm_num)) (imul_px (-15993491/2000000000) (15993491/2000000000) pt137.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (8644325223/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (349430049/400000000) := sin_encl2 _ (2157/2048) (iadd (8644325223/10000000000) (349430049/400000000) (imul_nn (4344927129/5000000000) (869022219/1000000000) pt137.2 hd16.1 (by norm_num)) (imul_px (-9105807/2000000000) (9105807/2000000000) pt137.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (973510737/2000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (1256924519/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (8644325223/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (349430049/400000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (469174259/5000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (979776269/10000000000) := imul_nn (469174259/5000000000) (979776269/10000000000) hp16 hc16 (by norm_num)
  have hi16 : (333284039/2000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (340477157/2000000000) := imul_nn (333284039/2000000000) (340477157/2000000000) hp16 hs16 (by norm_num)
  have hS16 : (2950863211/10000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (3530134589/10000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (568890587/10000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (239040201/2000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (3119899/16777216) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (49291/262144) := rpow_mid 17 (by norm_num) rp347 rp348 h1 h2
  have hx17r : (10135112435021736071/256000000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (162238295720742347193/4096000000000000000) := imul_nn (10135112435021736071/256000000000000000) (162238295720742347193/4096000000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (1982779/1048576) (2002629/1048576) hx17r (by norm_num)
  have hd17 := dtrig _ (973/512) (9925/1048576) (by norm_num) hx17
  have hc17r : (-332614931/1000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3146889519/10000000000) := cos_encl2 _ (973/512) (isub (-332614931/1000000000) (-3146889519/10000000000) (imul_py (-3236591907/10000000000) (-1618223461/5000000000) pt140.1 hd17.1 (by norm_num)) (imul_px (-89557403/10000000000) (89557403/10000000000) pt140.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (9430678417/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (9492372353/10000000000) := sin_encl2 _ (973/512) (iadd (9430678417/10000000000) (9492372353/10000000000) (imul_nn (1182664183/1250000000) (4730868653/5000000000) pt140.2 hd17.1 (by norm_num)) (imul_nx (-30635047/10000000000) (30635047/10000000000) pt140.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (-332614931/1000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-3146889519/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (9430678417/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (9492372353/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (-625416663/10000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-585197059/10000000000) := imul_px (-625416663/10000000000) (-585197059/10000000000) hp17 hc17 (by norm_num)
  have hi17 : (876866703/5000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (44621327/250000000) := imul_nn (876866703/5000000000) (44621327/250000000) hp17 hs17 (by norm_num)
  have hS17 : (581361637/2500000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (294493753/1000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (2322623993/10000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (596010817/2000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (3015793/16777216) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (3050041/16777216) := rpow_mid 18 (by norm_num) rp349 rp350 h1 h2
  have hx18r : (5169791185465345027/128000000000000000) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (8275567898622967339/204800000000000000) := imul_nn (5169791185465345027/128000000000000000) (8275567898622967339/204800000000000000) hT hL18 (by norm_num)
  have hx18 := ared 6 (705035/262144) (710133/262144) hx18r (by norm_num)
  have hd18 := dtrig _ (691/256) (2549/262144) (by norm_num) hx18
  have hc18r : (-2269751351/2500000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2248831717/2500000000) := cos_encl2 _ (691/256) (isub (-2269751351/2500000000) (-2248831717/2500000000) (imul_py (-9037379757/10000000000) (-1807390503/2000000000) pt143.1 hd18.1 (by norm_num)) (imul_px (-41625647/10000000000) (41625647/10000000000) pt143.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18r : (262048859/625000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (4368737/10000000) := sin_encl2 _ (691/256) (iadd (262048859/625000000) (4368737/10000000) (imul_nn (4280658183/10000000000) (4280860561/10000000000) pt143.2 hd18.1 (by norm_num)) (imul_nx (-87876439/10000000000) (87876439/10000000000) pt143.1 hd18.2 (by norm_num)) (by norm_num))
  have hc18 : (-2269751351/2500000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-2248831717/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc18r; exact hc18r
  have hs18 : (262048859/625000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (4368737/10000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs18r; exact hs18r
  have hr18 : (-206316551/1250000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-808478707/5000000000) := imul_px (-206316551/1250000000) (-808478707/5000000000) hp18 hc18 (by norm_num)
  have hi18 : (94209327/1250000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (794221579/10000000000) := imul_nn (94209327/1250000000) (794221579/10000000000) hp18 hs18 (by norm_num)
  have hS18 : (33745707/500000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (331995029/2500000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (3076298609/10000000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (235892229/625000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (730129/4194304) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (1477153/8388608) := rpow_mid 19 (by norm_num) rp351 rp352 h1 h2
  have hx19r : (42131977352879125191/1024000000000000000) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (21075926158007395171/512000000000000000) := imul_nn (42131977352879125191/1024000000000000000) (21075926158007395171/512000000000000000) hT hL19 (by norm_num)
  have hx19 := ared 6 (1806351/524288) (1816561/524288) hx19r (by norm_num)
  have hd19 := dtrig _ (1769/512) (5105/524288) (by norm_num) hx19
  have hc19r : (-954267177/1000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-592635473/625000000) := cos_encl2 _ (1769/512) (isub (-954267177/1000000000) (-592635473/625000000) (imul_py (-4756322571/5000000000) (-2378048549/2500000000) pt146.1 hd19.1 (by norm_num)) (imul_nx (-7506657/2500000000) (7506657/2500000000) pt146.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19r : (-3176385849/10000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2990990129/10000000000) := sin_encl2 _ (1769/512) (iadd (-3176385849/10000000000) (-2990990129/10000000000) (imul_py (-1541880541/5000000000) (-192725931/625000000) pt146.2 hd19.1 (by norm_num)) (imul_nx (-92624767/10000000000) (92624767/10000000000) pt146.1 hd19.2 (by norm_num)) (by norm_num))
  have hc19 : (-954267177/1000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-592635473/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc19r; exact hc19r
  have hs19 : (-3176385849/10000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-2990990129/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs19r; exact hs19r
  have hr19 : (-336074501/2000000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-1650620823/10000000000) := imul_px (-336074501/2000000000) (-1650620823/10000000000) hp19 hc19 (by norm_num)
  have hi19 : (-559330927/10000000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-520660551/10000000000) := imul_px (-559330927/10000000000) (-520660551/10000000000) hp19 hs19 (by norm_num)
  have hS19 : (-201091673/2000000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (-322640707/10000000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (1258483841/5000000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (3253615113/10000000000) := SI_step 18 hI18 hi19 (by norm_num)
  have hL20 := logb20
  have hp20 : (2832911/16777216) ≤ (((20:ℕ)):ℝ)^(-σ) ∧ (((20:ℕ)):ℝ)^(-σ) ≤ (1433131/8388608) := rpow_mid 20 (by norm_num) rp353 rp354 h1 h2
  have hx20r : (42865933102270578141/1024000000000000000) ≤ t * Real.log (((20:ℕ)):ℝ) ∧ t * Real.log (((20:ℕ)):ℝ) ≤ (171544617180573494281/4096000000000000000) := imul_nn (42865933102270578141/1024000000000000000) (171544617180573494281/4096000000000000000) hT hL20 (by norm_num)
  have hx20 := ared 6 (4364009/1048576) (4385047/1048576) hx20r (by norm_num)
  have hd20 := dtrig _ (267/64) (10519/1048576) (by norm_num) hx20
  have hc20r : (-1046356787/2000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-202379701/400000000) := cos_encl2 _ (267/64) (isub (-1046356787/2000000000) (-202379701/400000000) (imul_py (-1286441923/2500000000) (-160797149/312500000) pt149.1 hd20.1 (by norm_num)) (imul_nx (-86016243/10000000000) (86016243/10000000000) pt149.2 hd20.2 (by norm_num)) (by norm_num))
  have hs20r : (-4313031961/5000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4261195439/5000000000) := sin_encl2 _ (267/64) (iadd (-4313031961/5000000000) (-4261195439/5000000000) (imul_py (-8574443123/10000000000) (-8574011677/10000000000) pt149.2 hd20.1 (by norm_num)) (imul_nx (-51620799/10000000000) (51620799/10000000000) pt149.1 hd20.2 (by norm_num)) (by norm_num))
  have hc20 : (-1046356787/2000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ≤ (-202379701/400000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc20r; exact hc20r
  have hs20 : (-4313031961/5000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ≤ (-4261195439/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs20r; exact hs20r
  have hr20 : (-223452799/2500000000) ≤ rr 20 σ t ∧ rr 20 σ t ≤ (-427159429/5000000000) := imul_px (-223452799/2500000000) (-427159429/5000000000) hp20 hc20 (by norm_num)
  have hi20 : (-1473698571/10000000000) ≤ ii 20 σ t ∧ ii 20 σ t ≤ (-1439045361/10000000000) := imul_px (-1473698571/10000000000) (-1439045361/10000000000) hp20 hs20 (by norm_num)
  have hS20 : (-1899269561/10000000000) ≤ SR 20 σ t ∧ SR 20 σ t ≤ (-235391913/2000000000) := SR_step 19 hS19 hr20 (by norm_num)
  have hI20 : (1043269111/10000000000) ≤ SI 20 σ t ∧ SI 20 σ t ≤ (226821219/1250000000) := SI_step 19 hI19 hi20 (by norm_num)
  have hL21 := logb21
  have hp21 : (2752021/16777216) ≤ (((21:ℕ)):ℝ)^(-σ) ∧ (((21:ℕ)):ℝ)^(-σ) ≤ (2784951/16777216) := rpow_mid 21 (by norm_num) rp355 rp356 h1 h2
  have hx21r : (43564071561370980629/1024000000000000000) ≤ t * Real.log (((21:ℕ)):ℝ) ∧ t * Real.log (((21:ℕ)):ℝ) ≤ (1089615552196298351/25600000000000000) := imul_nn (43564071561370980629/1024000000000000000) (1089615552196298351/25600000000000000) hT hL21 (by norm_num)
  have hx21 := ared 6 (5079221/1048576) (5100363/1048576) hx21r (by norm_num)
  have hd21 := dtrig _ (9941/2048) (10571/1048576) (by norm_num) hx21
  have hc21r : (65577257/500000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (302244857/2000000000) := cos_encl2 _ (9941/2048) (isub (65577257/500000000) (302244857/2000000000) (imul_nn (28226977/200000000) (56456823/400000000) pt152.1 hd21.1 (by norm_num)) (imul_nx (-9980371/1000000000) (9980371/1000000000) pt152.2 hd21.2 (by norm_num)) (by norm_num))
  have hs21r : (-396564899/400000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4942580757/5000000000) := sin_encl2 _ (9941/2048) (iadd (-396564899/400000000) (-4942580757/5000000000) (imul_py (-9899893533/10000000000) (-1237423807/1250000000) pt152.2 hd21.1 (by norm_num)) (imul_px (-7114471/5000000000) (7114471/5000000000) pt152.1 hd21.2 (by norm_num)) (by norm_num))
  have hc21 : (65577257/500000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ≤ (302244857/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc21r; exact hc21r
  have hs21 : (-396564899/400000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ≤ (-4942580757/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs21r; exact hs21r
  have hr21 : (215136991/10000000000) ≤ rr 21 σ t ∧ rr 21 σ t ≤ (25085721/1000000000) := imul_nn (215136991/10000000000) (25085721/1000000000) hp21 hc21 (by norm_num)
  have hi21 : (-205713103/1250000000) ≤ ii 21 σ t ∧ ii 21 σ t ≤ (-405373753/2500000000) := imul_px (-205713103/1250000000) (-405373753/2500000000) hp21 hs21 (by norm_num)
  have hS21 : (-168413257/1000000000) ≤ SR 21 σ t ∧ SR 21 σ t ≤ (-185220471/2000000000) := SR_step 20 hS20 hr21 (by norm_num)
  have hI21 : (-602435713/10000000000) ≤ SI 21 σ t ∧ SI 21 σ t ≤ (9653737/500000000) := SI_step 20 hI20 hi21 (by norm_num)
  have hL22 := logb22
  have hp22 : (2677047/16777216) ≤ (((22:ℕ)):ℝ)^(-σ) ∧ (((22:ℕ)):ℝ)^(-σ) ≤ (677393/4194304) := rpow_mid 22 (by norm_num) rp357 rp358 h1 h2
  have hx22r : (44229726465090650257/1024000000000000000) ≤ t * Real.log (((22:ℕ)):ℝ) ∧ t * Real.log (((22:ℕ)):ℝ) ≤ (177002364006708614019/4096000000000000000) := imul_nn (44229726465090650257/1024000000000000000) (177002364006708614019/4096000000000000000) hT hL22 (by norm_num)
  have hx22 := ared 6 (5760851/1048576) (5782701/1048576) hx22r (by norm_num)
  have hd22 := dtrig _ (11273/2048) (10925/1048576) (by norm_num) hx22
  have hc22r : (7044063779/10000000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1797704677/2500000000) := cos_encl2 _ (11273/2048) (isub (7044063779/10000000000) (1797704677/2500000000) (imul_nn (3558624041/5000000000) (1423526881/2000000000) pt155.1 hd22.1 (by norm_num)) (imul_nx (-73184303/10000000000) (73184303/10000000000) pt155.2 hd22.2 (by norm_num)) (by norm_num))
  have hs22r : (-7098350379/10000000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-34748267/50000000) := sin_encl2 _ (11273/2048) (iadd (-7098350379/10000000000) (-34748267/50000000) (imul_py (-1404838503/2000000000) (-109747051/156250000) pt155.2 hd22.1 (by norm_num)) (imul_px (-9269733/1250000000) (9269733/1250000000) pt155.1 hd22.2 (by norm_num)) (by norm_num))
  have hc22 : (7044063779/10000000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ≤ (1797704677/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc22r; exact hc22r
  have hs22 : (-7098350379/10000000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ≤ (-34748267/50000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs22r; exact hs22r
  have hr22 : (56199103/500000000) ≤ rr 22 σ t ∧ rr 22 σ t ≤ (232267869/2000000000) := imul_nn (56199103/500000000) (232267869/2000000000) hp22 hc22 (by norm_num)
  have hi22 : (-45856217/400000000) ≤ ii 22 σ t ∧ ii 22 σ t ≤ (-1108917521/10000000000) := imul_px (-45856217/400000000) (-1108917521/10000000000) hp22 hs22 (by norm_num)
  have hS22 : (-56015051/1000000000) ≤ SR 22 σ t ∧ SR 22 σ t ≤ (23523699/1000000000) := SR_step 21 hS21 hr22 (by norm_num)
  have hI22 : (-874420569/5000000000) ≤ SI 22 σ t ∧ SI 22 σ t ≤ (-915842781/10000000000) := SI_step 21 hI21 hi22 (by norm_num)
  have hL23 := logb23
  have hp23 : (2607315/16777216) ≤ (((23:ℕ)):ℝ)^(-σ) ∧ (((23:ℕ)):ℝ)^(-σ) ≤ (2639451/16777216) := rpow_mid 23 (by norm_num) rp359 rp360 h1 h2
  have hx23r : (22432893367858349827/512000000000000000) ≤ t * Real.log (((23:ℕ)):ℝ) ∧ t * Real.log (((23:ℕ)):ℝ) ≤ (179547805286802281361/4096000000000000000) := imul_nn (22432893367858349827/512000000000000000) (179547805286802281361/4096000000000000000) hT hL23 (by norm_num)
  have hx23 := ared 6 (6412177/1048576) (6433903/1048576) hx23r (by norm_num)
  have hd23 := dtrig _ (12545/2048) (10863/1048576) (by norm_num) hx23
  have hc23r : (985911633/1000000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (61826157/62500000) := cos_encl2 _ (12545/2048) (isub (985911633/1000000000) (61826157/62500000) (imul_nn (4937692871/5000000000) (2468978927/2500000000) pt158.1 hd23.1 (by norm_num)) (imul_nx (-4067353/2500000000) (4067353/2500000000) pt158.2 hd23.2 (by norm_num)) (by norm_num))
  have hs23r : (-1672754431/10000000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-734022921/5000000000) := sin_encl2 _ (12545/2048) (iadd (-1672754431/10000000000) (-734022921/5000000000) (imul_py (-785221137/5000000000) (-1570357999/10000000000) pt158.2 hd23.1 (by norm_num)) (imul_px (-102312157/10000000000) (102312157/10000000000) pt158.1 hd23.2 (by norm_num)) (by norm_num))
  have hc23 : (985911633/1000000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ≤ (61826157/62500000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc23r; exact hc23r
  have hs23 : (-1672754431/10000000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ≤ (-734022921/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs23r; exact hs23r
  have hr23 : (766093191/5000000000) ≤ rr 23 σ t ∧ rr 23 σ t ≤ (62250943/400000000) := imul_nn (766093191/5000000000) (62250943/400000000) hp23 hc23 (by norm_num)
  have hi23 : (-1027983/39062500) ≤ ii 23 σ t ∧ ii 23 σ t ≤ (-14259137/625000000) := imul_px (-1027983/39062500) (-14259137/625000000) hp23 hs23 (by norm_num)
  have hS23 : (30376121/312500000) ≤ SR 23 σ t ∧ SR 23 σ t ≤ (358302113/2000000000) := SR_step 22 hS22 hr23 (by norm_num)
  have hI23 : (-1006002393/5000000000) ≤ SI 23 σ t ∧ SI 23 σ t ≤ (-1143988973/10000000000) := SI_step 22 hI22 hi23 (by norm_num)
  have e1 := imul_py (-91849907/1250000000) (-394889573/10000000000) hM hS23 (by norm_num)
  have e2 := imul_px (-3516034853/1250000000) (-319713637/200000000) hT hI23 (by norm_num)
  have e3 := icmul (17620143393/5000000000) (1431771689/400000000) (((23:ℕ)):ℝ) (by positivity) hr23 (by norm_num)
  have hPR : (3188604353/5000000000) ≤ PRe 23 σ t ∧ PRe 23 σ t ≤ (9706860401/5000000000) := iadd (3188604353/5000000000) (9706860401/5000000000) (iadd (-90197119/31250000) (-16380571423/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (2716574471/2000000000) (25045720089/10000000000) hT hS23 (by norm_num)
  have f2 := imul_nx (5809319/125000000) (825236339/10000000000) hM hI23 (by norm_num)
  have f3 := icmul (-23643609/39062500) (-327960151/625000000) (((23:ℕ)):ℝ) (by positivity) hi23 (by norm_num)
  have hPI : (562656201/312500000) ≤ PIm 23 σ t ∧ PIm 23 σ t ≤ (30633738473/10000000000) := isub (562656201/312500000) (30633738473/10000000000) (isub (797352251/625000000) (24580974569/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (151/256) ≤ σ ∧ σ ≤ (19/32) := ⟨h1, h2⟩
  have h2s : (23/128) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (3/16) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-319157667/5000000000) (-622450717/10000000000) hM hr23 (by norm_num)
  have u2 := imul_px (-3679086909/10000000000) (-1594015557/5000000000) hT hi23 (by norm_num)
  have hY := iadd (-4317402243/10000000000) (-3810481831/10000000000) u1 u2 (by norm_num)
  have v1 := imul_nn (10705104951/5000000000) (21757054133/10000000000) hT hr23 (by norm_num)
  have v2 := imul_nx (9268439/1000000000) (21587643/2000000000) hM hi23 (by norm_num)
  have hYI := isub (21302271687/10000000000) (21664369743/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-487060547/2000000000) (-1198120117/5000000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-1956902104021/10000000000) (-1955020380019/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (25108871459/10000000000) (26212921143/10000000000) hT h2s (by norm_num)
  have g1 := imul_py (-60909500667/2000000000) (-299545560279/10000000000) hw hr23 (by norm_num)
  have g2 := imul_px (-172457199/2500000000) (-28642467/500000000) hwi hi23 (by norm_num)
  have hZ := iadd (-305237332131/10000000000) (-300118409619/10000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (3847147091/10000000000) (81588953/200000000) hwi hr23 (by norm_num)
  have g4 := imul_nx (22301522749/5000000000) (3218659353/625000000) hw hi23 (by norm_num)
  have hZI := isub (-47651402557/10000000000) (-5065449731/1250000000) g3 g4 (by norm_num)
  have hPR2 : (3588258629/5000000000) ≤ PRe2 23 σ t ∧ PRe2 23 σ t ≤ (10242518191/5000000000) := PRe2_encl 23 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (140003271/200000000) ≤ PIm2 23 σ t ∧ PIm2 23 σ t ≤ (19835778001/10000000000) := PIm2_encl 23 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (3588258629/5000000000)^2 ≤ PRe2 23 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (140003271/200000000)^2 ≤ PIm2 23 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 23 σ t (151/256) (19/32) (57263/4096) (2639451/16777216) (3588258629/5000000000) (140003271/200000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp23.2 hdR hdI (by norm_num)

end RB2_H_c84
end EM

#print axioms EM.RB2_H_c84.tile0
#print axioms EM.RB2_H_c84.tile1
#print axioms EM.RB2_H_c84.tile2
#print axioms EM.RB2_H_c84.tile3
#print axioms EM.RB2_H_c84.tile4
#print axioms EM.RB2_H_c84.tile5
#print axioms EM.RB2_H_c84.tile6
#print axioms EM.RB2_H_c84.tile7
#print axioms EM.RB2_H_c84.tile8
#print axioms EM.RB2_H_c84.tile9
