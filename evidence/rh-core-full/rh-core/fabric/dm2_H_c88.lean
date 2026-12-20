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
namespace RB2_H_c88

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

theorem pt0 : ((-4850533659/5000000000) ≤ Real.cos (867/256) ∧ Real.cos (867/256) ≤ (-9701067317/10000000000)) ∧ ((-2426786537/10000000000) ≤ Real.sin (867/256) ∧ Real.sin (867/256) ≤ (-303348317/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp1 : (5468873/8388608) ≤ (((2:ℕ)):ℝ)^(-((79/128):ℝ)) :=
  rpow_lo 2 (by norm_num) (79/128) 79 128 (5468873/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp2 : (((2:ℕ)):ℝ)^(-((39/64):ℝ)) ≤ (5498571/8388608) :=
  rpow_hi 2 (by norm_num) (39/64) 78 128 (5498571/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt3 : ((-9279854037/10000000000) ≤ Real.cos (1413/512) ∧ Real.cos (1413/512) ≤ (-2319963509/2500000000)) ∧ ((1863082731/5000000000) ≤ Real.sin (1413/512) ∧ Real.sin (1413/512) ≤ (3726165463/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp4 : (8516213/16777216) ≤ (((3:ℕ)):ℝ)^(-((79/128):ℝ)) :=
  rpow_lo 3 (by norm_num) (79/128) 79 128 (8516213/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp5 : (((3:ℕ)):ℝ)^(-((39/64):ℝ)) ≤ (4294813/8388608) :=
  rpow_hi 3 (by norm_num) (39/64) 78 128 (4294813/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt6 : ((4411112657/5000000000) ≤ Real.cos (251/512) ∧ Real.cos (251/512) ≤ (1764445063/2000000000)) ∧ ((14713521/31250000) ≤ Real.sin (251/512) ∧ Real.sin (251/512) ≤ (4708326721/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp7 : (891345/2097152) ≤ (((4:ℕ)):ℝ)^(-((79/128):ℝ)) :=
  rpow_lo 4 (by norm_num) (79/128) 79 128 (891345/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp8 : (((4:ℕ)):ℝ)^(-((39/64):ℝ)) ≤ (3604207/8388608) :=
  rpow_hi 4 (by norm_num) (39/64) 78 128 (3604207/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt9 : ((-2238536619/2500000000) ≤ Real.cos (7379/2048) ∧ Real.cos (7379/2048) ≤ (-358165859/400000000)) ∧ ((-2226166037/5000000000) ≤ Real.sin (7379/2048) ∧ Real.sin (7379/2048) ≤ (-4452332073/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp10 : (3106663/8388608) ≤ (((5:ℕ)):ℝ)^(-((79/128):ℝ)) :=
  rpow_lo 5 (by norm_num) (79/128) 79 128 (3106663/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp11 : (((5:ℕ)):ℝ)^(-((39/64):ℝ)) ≤ (6291949/16777216) :=
  rpow_hi 5 (by norm_num) (39/64) 78 128 (6291949/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt12 : ((9906709689/10000000000) ≤ Real.cos (3147/512) ∧ Real.cos (3147/512) ≤ (990670969/1000000000)) ∧ ((-272551143/2000000000) ≤ Real.sin (3147/512) ∧ Real.sin (3147/512) ≤ (-681377857/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp13 : (86751/262144) ≤ (((6:ℕ)):ℝ)^(-((79/128):ℝ)) :=
  rpow_lo 6 (by norm_num) (79/128) 79 128 (86751/262144) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp14 : (((6:ℕ)):ℝ)^(-((39/64):ℝ)) ≤ (2815167/8388608) :=
  rpow_hi 6 (by norm_num) (39/64) 78 128 (2815167/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt15 : ((-535674197/1250000000) ≤ Real.cos (1031/512) ∧ Real.cos (1031/512) ≤ (-171415743/400000000)) ∧ ((2258807787/2500000000) ≤ Real.sin (1031/512) ∧ Real.sin (1031/512) ≤ (9035231149/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp16 : (2524095/8388608) ≤ (((7:ℕ)):ℝ)^(-((79/128):ℝ)) :=
  rpow_lo 7 (by norm_num) (79/128) 79 128 (2524095/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp17 : (((7:ℕ)):ℝ)^(-((39/64):ℝ)) ≤ (5125527/16777216) :=
  rpow_hi 7 (by norm_num) (39/64) 78 128 (5125527/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt18 : ((-148383291/200000000) ≤ Real.cos (7939/2048) ∧ Real.cos (7939/2048) ≤ (-7419164549/10000000000)) ∧ ((-6704923369/10000000000) ≤ Real.sin (7939/2048) ∧ Real.sin (7939/2048) ≤ (-838115421/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp19 : (36319/131072) ≤ (((8:ℕ)):ℝ)^(-((79/128):ℝ)) :=
  rpow_lo 8 (by norm_num) (79/128) 79 128 (36319/131072) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp20 : (((8:ℕ)):ℝ)^(-((39/64):ℝ)) ≤ (4724977/16777216) :=
  rpow_hi 8 (by norm_num) (39/64) 78 128 (4724977/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt21 : ((112914283/156250000) ≤ Real.cos (11305/2048) ∧ Real.cos (11305/2048) ≤ (7226514113/10000000000)) ∧ ((-276485063/400000000) ≤ Real.sin (11305/2048) ∧ Real.sin (11305/2048) ≤ (-3456063287/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp22 : (4322879/16777216) ≤ (((9:ℕ)):ℝ)^(-((79/128):ℝ)) :=
  rpow_lo 9 (by norm_num) (79/128) 79 128 (4322879/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp23 : (((9:ℕ)):ℝ)^(-((39/64):ℝ)) ≤ (4397731/16777216) :=
  rpow_hi 9 (by norm_num) (39/64) 78 128 (4397731/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt24 : ((950763437/1250000000) ≤ Real.cos (1447/2048) ∧ Real.cos (1447/2048) ≤ (7606107497/10000000000)) ∧ ((1623020501/2500000000) ≤ Real.sin (1447/2048) ∧ Real.sin (1447/2048) ≤ (1298416401/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp25 : (4050719/16777216) ≤ (((10:ℕ)):ℝ)^(-((79/128):ℝ)) :=
  rpow_lo 10 (by norm_num) (79/128) 79 128 (4050719/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp26 : (((10:ℕ)):ℝ)^(-((39/64):ℝ)) ≤ (1031063/4194304) :=
  rpow_hi 10 (by norm_num) (39/64) 78 128 (1031063/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt27 : ((-4487235343/10000000000) ≤ Real.cos (2085/1024) ∧ Real.cos (2085/1024) ≤ (-2243617671/5000000000)) ∧ ((8936706271/10000000000) ≤ Real.sin (2085/1024) ∧ Real.sin (2085/1024) ≤ (279272071/312500000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp28 : (3819311/16777216) ≤ (((11:ℕ)):ℝ)^(-((79/128):ℝ)) :=
  rpow_lo 11 (by norm_num) (79/128) 79 128 (3819311/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp29 : (((11:ℕ)):ℝ)^(-((39/64):ℝ)) ≤ (972885/4194304) :=
  rpow_hi 11 (by norm_num) (39/64) 78 128 (972885/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt30 : ((-9941296761/10000000000) ≤ Real.cos (13/4) ∧ Real.cos (13/4) ≤ (-248532419/250000000)) ∧ ((-540975673/5000000000) ≤ Real.sin (13/4) ∧ Real.sin (13/4) ≤ (-216390269/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp31 : (3619615/16777216) ≤ (((12:ℕ)):ℝ)^(-((79/128):ℝ)) :=
  rpow_lo 12 (by norm_num) (79/128) 79 128 (3619615/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp32 : (((12:ℕ)):ℝ)^(-((39/64):ℝ)) ≤ (230661/1048576) :=
  rpow_hi 12 (by norm_num) (39/64) 78 128 (230661/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt33 : ((-677691429/2000000000) ≤ Real.cos (8943/2048) ∧ Real.cos (8943/2048) ≤ (-423557143/1250000000)) ∧ ((-9408419537/10000000000) ≤ Real.sin (8943/2048) ∧ Real.sin (8943/2048) ≤ (-588026221/625000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp34 : (1722573/8388608) ≤ (((13:ℕ)):ℝ)^(-((79/128):ℝ)) :=
  rpow_lo 13 (by norm_num) (79/128) 79 128 (1722573/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp35 : (((13:ℕ)):ℝ)^(-((39/64):ℝ)) ≤ (878721/4194304) :=
  rpow_hi 13 (by norm_num) (39/64) 78 128 (878721/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt36 : ((3174973443/5000000000) ≤ Real.cos (2765/512) ∧ Real.cos (2765/512) ≤ (6349946887/10000000000)) ∧ ((-3862582509/5000000000) ≤ Real.sin (2765/512) ∧ Real.sin (2765/512) ≤ (-7725165017/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp37 : (205695/1048576) ≤ (((14:ℕ)):ℝ)^(-((79/128):ℝ)) :=
  rpow_lo 14 (by norm_num) (79/128) 79 128 (205695/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp38 : (((14:ℕ)):ℝ)^(-((39/64):ℝ)) ≤ (839921/4194304) :=
  rpow_hi 14 (by norm_num) (39/64) 78 128 (839921/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt39 : ((9968343999/10000000000) ≤ Real.cos (163/2048) ∧ Real.cos (163/2048) ≤ (1246043/1250000)) ∧ ((198764607/2500000000) ≤ Real.sin (163/2048) ∧ Real.sin (163/2048) ≤ (795058429/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp40 : (385/2048) ≤ (((15:ℕ)):ℝ)^(-((79/128):ℝ)) :=
  rpow_lo 15 (by norm_num) (79/128) 79 128 (385/2048) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp41 : (((15:ℕ)):ℝ)^(-((39/64):ℝ)) ≤ (3221363/16777216) :=
  rpow_hi 15 (by norm_num) (39/64) 78 128 (3221363/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt42 : ((5570387673/10000000000) ≤ Real.cos (2007/2048) ∧ Real.cos (2007/2048) ≤ (2785193837/5000000000)) ∧ ((8304864909/10000000000) ≤ Real.sin (2007/2048) ∧ Real.sin (2007/2048) ≤ (830486491/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp43 : (3030761/16777216) ≤ (((16:ℕ)):ℝ)^(-((79/128):ℝ)) :=
  rpow_lo 16 (by norm_num) (79/128) 79 128 (3030761/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp44 : (((16:ℕ)):ℝ)^(-((39/64):ℝ)) ≤ (3097131/16777216) :=
  rpow_hi 16 (by norm_num) (39/64) 78 128 (3097131/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt45 : ((-504272639/2000000000) ≤ Real.cos (3739/2048) ∧ Real.cos (3739/2048) ≤ (-1260681597/5000000000)) ∧ ((9676917259/10000000000) ≤ Real.sin (3739/2048) ∧ Real.sin (3739/2048) ≤ (483845863/500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp46 : (2919455/16777216) ≤ (((17:ℕ)):ℝ)^(-((79/128):ℝ)) :=
  rpow_lo 17 (by norm_num) (79/128) 79 128 (2919455/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp47 : (((17:ℕ)):ℝ)^(-((39/64):ℝ)) ≤ (2984801/16777216) :=
  rpow_hi 17 (by norm_num) (39/64) 78 128 (2984801/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt48 : ((-2171352089/2500000000) ≤ Real.cos (1343/512) ∧ Real.cos (1343/512) ≤ (-1737081671/2000000000)) ∧ ((1239044029/2500000000) ≤ Real.sin (1343/512) ∧ Real.sin (1343/512) ≤ (4956176117/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp49 : (704565/4194304) ≤ (((18:ℕ)):ℝ)^(-((79/128):ℝ)) :=
  rpow_lo 18 (by norm_num) (79/128) 79 128 (704565/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp50 : (((18:ℕ)):ℝ)^(-((39/64):ℝ)) ≤ (720657/4194304) :=
  rpow_hi 18 (by norm_num) (39/64) 78 128 (720657/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt51 : ((-194463273/200000000) ≤ Real.cos (6917/2048) ∧ Real.cos (6917/2048) ≤ (-9723163649/10000000000)) ∧ ((-2336683257/10000000000) ≤ Real.sin (6917/2048) ∧ Real.sin (6917/2048) ≤ (-292085407/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp52 : (2725767/16777216) ≤ (((19:ℕ)):ℝ)^(-((79/128):ℝ)) :=
  rpow_lo 19 (by norm_num) (79/128) 79 128 (2725767/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp53 : (((19:ℕ)):ℝ)^(-((39/64):ℝ)) ≤ (2789201/16777216) :=
  rpow_hi 19 (by norm_num) (39/64) 78 128 (2789201/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt54 : ((-1450811591/2500000000) ≤ Real.cos (8383/2048) ∧ Real.cos (8383/2048) ≤ (-5803246363/10000000000)) ∧ ((-254495387/312500000) ≤ Real.sin (8383/2048) ∧ Real.sin (8383/2048) ≤ (-8143852383/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp55 : (660207/4194304) ≤ (((20:ℕ)):ℝ)^(-((79/128):ℝ)) :=
  rpow_lo 20 (by norm_num) (79/128) 79 128 (660207/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp56 : (((20:ℕ)):ℝ)^(-((39/64):ℝ)) ≤ (337921/2097152) :=
  rpow_hi 20 (by norm_num) (39/64) 78 128 (337921/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt57 : ((-969030909/1000000000) ≤ Real.cos (6945/2048) ∧ Real.cos (6945/2048) ≤ (-9690309089/10000000000)) ∧ ((-2469394611/10000000000) ≤ Real.sin (6945/2048) ∧ Real.sin (6945/2048) ≤ (-246939461/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt58 : ((-465344807/500000000) ≤ Real.cos (5667/2048) ∧ Real.cos (5667/2048) ≤ (-9306896139/10000000000)) ∧ ((1829049223/5000000000) ≤ Real.sin (5667/2048) ∧ Real.sin (5667/2048) ≤ (3658098447/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt59 : ((8780503323/10000000000) ≤ Real.cos (511/1024) ∧ Real.cos (511/1024) ≤ (2195125831/2500000000)) ∧ ((4785682959/10000000000) ≤ Real.sin (511/1024) ∧ Real.sin (511/1024) ≤ (59821037/125000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt60 : ((-1781160597/2000000000) ≤ Real.cos (7401/2048) ∧ Real.cos (7401/2048) ≤ (-1113225373/1250000000)) ∧ ((-4548260459/10000000000) ≤ Real.sin (7401/2048) ∧ Real.sin (7401/2048) ≤ (-2274130229/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt61 : ((1984399777/2000000000) ≤ Real.cos (3153/512) ∧ Real.cos (3153/512) ≤ (4960999443/5000000000)) ∧ ((-623285273/5000000000) ≤ Real.sin (3153/512) ∧ Real.sin (3153/512) ≤ (-249314109/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt62 : ((-4404134531/10000000000) ≤ Real.cos (4151/2048) ∧ Real.cos (4151/2048) ≤ (-440413453/1000000000)) ∧ ((4488975357/5000000000) ≤ Real.sin (4151/2048) ∧ Real.sin (4151/2048) ≤ (1795590143/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt63 : ((-7326805147/10000000000) ≤ Real.cos (7967/2048) ∧ Real.cos (7967/2048) ≤ (-3663402573/5000000000)) ∧ ((-6805727467/10000000000) ≤ Real.sin (7967/2048) ∧ Real.sin (7967/2048) ≤ (-3402863733/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt64 : ((7323663151/10000000000) ≤ Real.cos (5667/1024) ∧ Real.cos (5667/1024) ≤ (457728947/625000000)) ∧ ((-3404554231/5000000000) ≤ Real.sin (5667/1024) ∧ Real.sin (5667/1024) ≤ (-6809108461/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt65 : ((7506971089/10000000000) ≤ Real.cos (739/1024) ∧ Real.cos (739/1024) ≤ (750697109/1000000000)) ∧ ((3303232699/5000000000) ≤ Real.sin (739/1024) ∧ Real.sin (739/1024) ≤ (6606465399/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt66 : ((-92526359/200000000) ≤ Real.cos (2101/1024) ∧ Real.cos (2101/1024) ≤ (-4626317949/10000000000)) ∧ ((8865505187/10000000000) ≤ Real.sin (2101/1024) ∧ Real.sin (2101/1024) ≤ (2216376297/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt67 : ((-9922573189/10000000000) ≤ Real.cos (6689/2048) ∧ Real.cos (6689/2048) ≤ (-2480643297/2500000000)) ∧ ((-124199087/1000000000) ≤ Real.sin (6689/2048) ∧ Real.sin (6689/2048) ≤ (-1241990869/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt68 : ((-807950729/2500000000) ≤ Real.cos (8977/2048) ∧ Real.cos (8977/2048) ≤ (-646360583/2000000000)) ∧ ((-946337413/1000000000) ≤ Real.sin (8977/2048) ∧ Real.sin (8977/2048) ≤ (-9463374129/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt69 : ((3242376399/5000000000) ≤ Real.cos (1387/256) ∧ Real.cos (1387/256) ≤ (6484752799/10000000000)) ∧ ((-1522471427/2000000000) ≤ Real.sin (1387/256) ∧ Real.sin (1387/256) ≤ (-3806178567/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt70 : ((9952354167/10000000000) ≤ Real.cos (25/256) ∧ Real.cos (25/256) ≤ (1244044271/1250000000)) ∧ ((195002207/2000000000) ≤ Real.sin (25/256) ∧ Real.sin (25/256) ≤ (243752759/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt71 : ((1353835873/2500000000) ≤ Real.cos (2045/2048) ∧ Real.cos (2045/2048) ≤ (5415343493/10000000000)) ∧ ((4203393119/5000000000) ≤ Real.sin (2045/2048) ∧ Real.sin (2045/2048) ≤ (8406786239/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt72 : ((-2705172137/10000000000) ≤ Real.cos (1889/1024) ∧ Real.cos (1889/1024) ≤ (-338146517/1250000000)) ∧ ((481357569/500000000) ≤ Real.sin (1889/1024) ∧ Real.sin (1889/1024) ≤ (9627151381/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt73 : ((-8778208191/10000000000) ≤ Real.cos (5411/2048) ∧ Real.cos (5411/2048) ≤ (-877820819/1000000000)) ∧ ((4789891539/10000000000) ≤ Real.sin (5411/2048) ∧ Real.sin (5411/2048) ≤ (239494577/500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt74 : ((-9675673719/10000000000) ≤ Real.cos (6957/2048) ∧ Real.cos (6957/2048) ≤ (-4837836859/5000000000)) ∧ ((-2526131051/10000000000) ≤ Real.sin (6957/2048) ∧ Real.sin (6957/2048) ≤ (-50522621/200000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt75 : ((-2821545007/5000000000) ≤ Real.cos (8423/2048) ∧ Real.cos (8423/2048) ≤ (-5643090013/10000000000)) ∧ ((-4127818283/5000000000) ≤ Real.sin (8423/2048) ∧ Real.sin (8423/2048) ≤ (-1651127313/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt76 : ((81465951/1000000000) ≤ Real.cos (4909/1024) ∧ Real.cos (4909/1024) ≤ (814659511/10000000000)) ∧ ((-4983380627/5000000000) ≤ Real.sin (4909/1024) ∧ Real.sin (4909/1024) ≤ (-9966761253/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp77 : (1281245/8388608) ≤ (((21:ℕ)):ℝ)^(-((79/128):ℝ)) :=
  rpow_lo 21 (by norm_num) (79/128) 79 128 (1281245/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp78 : (((21:ℕ)):ℝ)^(-((39/64):ℝ)) ≤ (164011/1048576) :=
  rpow_hi 21 (by norm_num) (39/64) 78 128 (164011/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp79 : (2719669/4194304) ≤ (((2:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 2 (by norm_num) (5/8) 80 128 (2719669/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp80 : (((2:ℕ)):ℝ)^(-((79/128):ℝ)) ≤ (10937751/16777216) :=
  rpow_hi 2 (by norm_num) (79/128) 79 128 (10937751/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp81 : (8443431/16777216) ≤ (((3:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 3 (by norm_num) (5/8) 80 128 (8443431/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp82 : (((3:ℕ)):ℝ)^(-((79/128):ℝ)) ≤ (4258109/8388608) :=
  rpow_hi 3 (by norm_num) (79/128) 79 128 (4258109/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp83 : (1763487/4194304) ≤ (((4:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 4 (by norm_num) (5/8) 80 128 (1763487/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp84 : (((4:ℕ)):ℝ)^(-((79/128):ℝ)) ≤ (7130765/16777216) :=
  rpow_hi 4 (by norm_num) (79/128) 79 128 (7130765/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp85 : (6135691/16777216) ≤ (((5:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 5 (by norm_num) (5/8) 80 128 (6135691/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp86 : (((5:ℕ)):ℝ)^(-((79/128):ℝ)) ≤ (6213331/16777216) :=
  rpow_hi 5 (by norm_num) (79/128) 79 128 (6213331/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp87 : (5474887/16777216) ≤ (((6:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 6 (by norm_num) (5/8) 80 128 (5474887/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp88 : (((6:ℕ)):ℝ)^(-((79/128):ℝ)) ≤ (5552069/16777216) :=
  rpow_hi 6 (by norm_num) (79/128) 79 128 (5552069/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp89 : (2486013/8388608) ≤ (((7:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 7 (by norm_num) (5/8) 80 128 (2486013/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp90 : (((7:ℕ)):ℝ)^(-((79/128):ℝ)) ≤ (5048195/16777216) :=
  rpow_hi 7 (by norm_num) (79/128) 79 128 (5048195/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp91 : (2286959/8388608) ≤ (((8:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 8 (by norm_num) (5/8) 80 128 (2286959/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp92 : (((8:ℕ)):ℝ)^(-((79/128):ℝ)) ≤ (4648837/16777216) :=
  rpow_hi 8 (by norm_num) (79/128) 79 128 (4648837/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp93 : (4249307/16777216) ≤ (((9:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 9 (by norm_num) (5/8) 80 128 (4249307/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp94 : (((9:ℕ)):ℝ)^(-((79/128):ℝ)) ≤ (1080721/4194304) :=
  rpow_hi 9 (by norm_num) (79/128) 79 128 (1080721/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp95 : (1989251/8388608) ≤ (((10:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 10 (by norm_num) (5/8) 80 128 (1989251/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp96 : (((10:ℕ)):ℝ)^(-((79/128):ℝ)) ≤ (1012681/4194304) :=
  rpow_hi 10 (by norm_num) (79/128) 79 128 (1012681/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp97 : (937107/4194304) ≤ (((11:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 11 (by norm_num) (5/8) 80 128 (937107/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp98 : (((11:ℕ)):ℝ)^(-((79/128):ℝ)) ≤ (954829/4194304) :=
  rpow_hi 11 (by norm_num) (79/128) 79 128 (954829/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp99 : (443753/2097152) ≤ (((12:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 12 (by norm_num) (5/8) 80 128 (443753/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp100 : (((12:ℕ)):ℝ)^(-((79/128):ℝ)) ≤ (904905/4194304) :=
  rpow_hi 12 (by norm_num) (79/128) 79 128 (904905/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp101 : (3376797/16777216) ≤ (((13:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 13 (by norm_num) (5/8) 80 128 (3376797/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp102 : (((13:ℕ)):ℝ)^(-((79/128):ℝ)) ≤ (3445151/16777216) :=
  rpow_hi 13 (by norm_num) (79/128) 79 128 (3445151/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp103 : (3223959/16777216) ≤ (((14:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 14 (by norm_num) (5/8) 80 128 (3223959/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp104 : (((14:ℕ)):ℝ)^(-((79/128):ℝ)) ≤ (3291125/16777216) :=
  rpow_hi 14 (by norm_num) (79/128) 79 128 (3291125/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp105 : (3087895/16777216) ≤ (((15:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 15 (by norm_num) (5/8) 80 128 (3087895/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp106 : (((15:ℕ)):ℝ)^(-((79/128):ℝ)) ≤ (3153925/16777216) :=
  rpow_hi 15 (by norm_num) (79/128) 79 128 (3153925/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp107 : (1482909/8388608) ≤ (((16:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 16 (by norm_num) (5/8) 80 128 (1482909/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp108 : (((16:ℕ)):ℝ)^(-((79/128):ℝ)) ≤ (1515383/8388608) :=
  rpow_hi 16 (by norm_num) (79/128) 79 128 (1515383/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp109 : (2855545/16777216) ≤ (((17:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 17 (by norm_num) (5/8) 80 128 (2855545/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp110 : (((17:ℕ)):ℝ)^(-((79/128):ℝ)) ≤ (729865/4194304) :=
  rpow_hi 17 (by norm_num) (79/128) 79 128 (729865/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp111 : (1377667/8388608) ≤ (((18:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 18 (by norm_num) (5/8) 80 128 (1377667/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp112 : (((18:ℕ)):ℝ)^(-((79/128):ℝ)) ≤ (2818265/16777216) :=
  rpow_hi 18 (by norm_num) (79/128) 79 128 (2818265/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp113 : (2663781/16777216) ≤ (((19:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 19 (by norm_num) (5/8) 80 128 (2663781/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp114 : (((19:ℕ)):ℝ)^(-((79/128):ℝ)) ≤ (681443/4194304) :=
  rpow_hi 19 (by norm_num) (79/128) 79 128 (681443/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt115 : ((-387174549/400000000) ≤ Real.cos (3477/1024) ∧ Real.cos (3477/1024) ≤ (-2419840931/2500000000)) ∧ ((-627988749/2500000000) ≤ Real.sin (3477/1024) ∧ Real.sin (3477/1024) ≤ (-502390999/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt116 : ((-1866687797/2000000000) ≤ Real.cos (2841/1024) ∧ Real.cos (2841/1024) ≤ (-1166679873/1250000000)) ∧ ((1794917597/5000000000) ≤ Real.sin (2841/1024) ∧ Real.sin (2841/1024) ≤ (717967039/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt117 : ((1091965959/1250000000) ≤ Real.cos (1041/2048) ∧ Real.cos (1041/2048) ≤ (8735727673/10000000000)) ∧ ((4866935589/10000000000) ≤ Real.sin (1041/2048) ∧ Real.sin (1041/2048) ≤ (486693559/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt118 : ((-442934909/500000000) ≤ Real.cos (3711/1024) ∧ Real.cos (3711/1024) ≤ (-8858698179/10000000000)) ∧ ((-2319669511/5000000000) ≤ Real.sin (3711/1024) ∧ Real.sin (3711/1024) ≤ (-4639339021/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt119 : ((9935925517/10000000000) ≤ Real.cos (3159/512) ∧ Real.cos (3159/512) ≤ (4967962759/5000000000)) ∧ ((-1130214189/10000000000) ≤ Real.sin (3159/512) ∧ Real.sin (3159/512) ≤ (-282553547/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt120 : ((-903550891/2000000000) ≤ Real.cos (4177/2048) ∧ Real.cos (4177/2048) ≤ (-2258877227/5000000000)) ∧ ((8921316869/10000000000) ≤ Real.sin (4177/2048) ∧ Real.sin (4177/2048) ≤ (892131687/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt121 : ((-7233076237/10000000000) ≤ Real.cos (7995/2048) ∧ Real.cos (7995/2048) ≤ (-1808269059/2500000000)) ∧ ((-107894679/156250000) ≤ Real.sin (7995/2048) ∧ Real.sin (7995/2048) ≤ (-1381051891/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt122 : ((3711308327/5000000000) ≤ Real.cos (2841/512) ∧ Real.cos (2841/512) ≤ (1484523331/2000000000)) ∧ ((-6701101551/10000000000) ≤ Real.sin (2841/512) ∧ Real.sin (2841/512) ≤ (-134022031/200000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt123 : ((1481222943/2000000000) ≤ Real.cos (1509/2048) ∧ Real.cos (1509/2048) ≤ (1851528679/2500000000)) ∧ ((3359667573/5000000000) ≤ Real.sin (1509/2048) ∧ Real.sin (1509/2048) ≤ (6719335147/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt124 : ((-596070447/1250000000) ≤ Real.cos (4235/2048) ∧ Real.cos (4235/2048) ≤ (-190742543/400000000)) ∧ ((1757962473/2000000000) ≤ Real.sin (4235/2048) ∧ Real.sin (4235/2048) ≤ (4394906183/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt125 : ((-9900587789/10000000000) ≤ Real.cos (6723/2048) ∧ Real.cos (6723/2048) ≤ (-2475146947/2500000000)) ∧ ((-351635593/2500000000) ≤ Real.sin (6723/2048) ∧ Real.sin (6723/2048) ≤ (-1406542371/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt126 : ((-306961127/1000000000) ≤ Real.cos (2253/512) ∧ Real.cos (2253/512) ≤ (-3069611269/10000000000)) ∧ ((-2379305133/2500000000) ≤ Real.sin (2253/512) ∧ Real.sin (2253/512) ≤ (-9517220531/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt127 : ((1322778701/2000000000) ≤ Real.cos (11131/2048) ∧ Real.cos (11131/2048) ≤ (3306946753/5000000000)) ∧ ((-3750213751/5000000000) ≤ Real.sin (11131/2048) ∧ Real.sin (11131/2048) ≤ (-7500427501/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt128 : ((1241709829/1250000000) ≤ Real.cos (59/512) ∧ Real.cos (59/512) ≤ (9933678633/10000000000)) ∧ ((1149795121/10000000000) ≤ Real.sin (59/512) ∧ Real.sin (59/512) ≤ (574897561/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt129 : ((657823449/1250000000) ≤ Real.cos (1041/1024) ∧ Real.cos (1041/1024) ≤ (5262587593/10000000000)) ∧ ((4251622391/5000000000) ≤ Real.sin (1041/1024) ∧ Real.sin (1041/1024) ≤ (8503244783/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt130 : ((-2883325023/10000000000) ≤ Real.cos (477/256) ∧ Real.cos (477/256) ≤ (-1441662511/5000000000)) ∧ ((2393825871/2500000000) ≤ Real.sin (477/256) ∧ Real.sin (477/256) ≤ (1915060697/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt131 : ((-221695621/250000000) ≤ Real.cos (2725/1024) ∧ Real.cos (2725/1024) ≤ (-8867824839/10000000000)) ∧ ((2310935017/5000000000) ≤ Real.sin (2725/1024) ∧ Real.sin (2725/1024) ≤ (924374007/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt132 : ((-962449293/1000000000) ≤ Real.cos (6997/2048) ∧ Real.cos (6997/2048) ≤ (-9624492929/10000000000)) ∧ ((-2714615233/10000000000) ≤ Real.sin (6997/2048) ∧ Real.sin (6997/2048) ≤ (-42415863/156250000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt133 : ((-685097633/1250000000) ≤ Real.cos (8463/2048) ∧ Real.cos (8463/2048) ≤ (-5480781063/10000000000)) ∧ ((-8364271573/10000000000) ≤ Real.sin (8463/2048) ∧ Real.sin (8463/2048) ≤ (-2091067893/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt134 : ((507006413/5000000000) ≤ Real.cos (9859/2048) ∧ Real.cos (9859/2048) ≤ (1014012827/10000000000)) ∧ ((-9948456061/10000000000) ≤ Real.sin (9859/2048) ∧ Real.sin (9859/2048) ≤ (-497422803/500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt135 : ((1705906859/2500000000) ≤ Real.cos (11189/2048) ∧ Real.cos (11189/2048) ≤ (6823627437/10000000000)) ∧ ((-7310137387/10000000000) ≤ Real.sin (11189/2048) ∧ Real.sin (11189/2048) ≤ (-3655068693/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp136 : (2489963/16777216) ≤ (((22:ℕ)):ℝ)^(-((79/128):ℝ)) :=
  rpow_lo 22 (by norm_num) (79/128) 79 128 (2489963/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp137 : (((22:ℕ)):ℝ)^(-((39/64):ℝ)) ≤ (1275415/8388608) :=
  rpow_hi 22 (by norm_num) (39/64) 78 128 (1275415/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt138 : ((1225281269/1250000000) ≤ Real.cos (3115/512) ∧ Real.cos (3115/512) ≤ (9802250153/10000000000)) ∧ ((-989430639/5000000000) ≤ Real.sin (3115/512) ∧ Real.sin (3115/512) ≤ (-1978861277/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp139 : (605645/4194304) ≤ (((23:ℕ)):ℝ)^(-((79/128):ℝ)) :=
  rpow_lo 23 (by norm_num) (79/128) 79 128 (605645/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp140 : (((23:ℕ)):ℝ)^(-((39/64):ℝ)) ≤ (2482661/16777216) :=
  rpow_hi 23 (by norm_num) (39/64) 78 128 (2482661/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt141 : ((-9666982981/10000000000) ≤ Real.cos (1741/512) ∧ Real.cos (1741/512) ≤ (-483349149/500000000)) ∧ ((-2559187381/10000000000) ≤ Real.sin (1741/512) ∧ Real.sin (1741/512) ≤ (-127959369/500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt142 : ((-9359481147/10000000000) ≤ Real.cos (5697/2048) ∧ Real.cos (5697/2048) ≤ (-4679740573/5000000000)) ∧ ((352137937/1000000000) ≤ Real.sin (5697/2048) ∧ Real.sin (5697/2048) ≤ (3521379371/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt143 : ((8690200149/10000000000) ≤ Real.cos (265/512) ∧ Real.cos (265/512) ≤ (173804003/200000000)) ∧ ((4947769331/10000000000) ≤ Real.sin (265/512) ∧ Real.sin (265/512) ≤ (1236942333/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt144 : ((-8808351371/10000000000) ≤ Real.cos (1861/512) ∧ Real.cos (1861/512) ≤ (-880835137/1000000000)) ∧ ((-2367115657/5000000000) ≤ Real.sin (1861/512) ∧ Real.sin (1861/512) ≤ (-4734231313/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt145 : ((9948981459/10000000000) ≤ Real.cos (12661/2048) ∧ Real.cos (12661/2048) ≤ (497449073/500000000)) ∧ ((-1008844841/10000000000) ≤ Real.sin (12661/2048) ∧ Real.sin (12661/2048) ≤ (-25221121/250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt146 : ((-2315323129/5000000000) ≤ Real.cos (4203/2048) ∧ Real.cos (4203/2048) ≤ (-4630646257/10000000000)) ∧ ((4431622593/5000000000) ≤ Real.sin (4203/2048) ∧ Real.sin (4203/2048) ≤ (8863245187/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt147 : ((-1783643703/2500000000) ≤ Real.cos (1003/256) ∧ Real.cos (1003/256) ≤ (-7134574811/10000000000)) ∧ ((-218968289/312500000) ≤ Real.sin (1003/256) ∧ Real.sin (1003/256) ≤ (-7006985247/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt148 : ((3758378993/5000000000) ≤ Real.cos (11393/2048) ∧ Real.cos (11393/2048) ≤ (7516757987/10000000000)) ∧ ((-1648831961/2500000000) ≤ Real.sin (11393/2048) ∧ Real.sin (11393/2048) ≤ (-6595327843/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt149 : ((1825890371/2500000000) ≤ Real.cos (385/512) ∧ Real.cos (385/512) ≤ (1460712297/2000000000)) ∧ ((1707666347/2500000000) ≤ Real.sin (385/512) ∧ Real.sin (385/512) ≤ (6830665389/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt150 : ((-2452658359/5000000000) ≤ Real.cos (4267/2048) ∧ Real.cos (4267/2048) ≤ (-4905316717/10000000000)) ∧ ((4357116819/5000000000) ≤ Real.sin (4267/2048) ∧ Real.sin (4267/2048) ≤ (8714233639/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt151 : ((-9876639501/10000000000) ≤ Real.cos (1689/512) ∧ Real.cos (1689/512) ≤ (-19753279/20000000)) ∧ ((-1565883833/10000000000) ≤ Real.sin (1689/512) ∧ Real.sin (1689/512) ≤ (-195735479/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt152 : ((-2906523127/10000000000) ≤ Real.cos (9047/2048) ∧ Real.cos (9047/2048) ≤ (-1453261563/5000000000)) ∧ ((-9568287377/10000000000) ≤ Real.sin (9047/2048) ∧ Real.sin (9047/2048) ≤ (-598017961/625000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt153 : ((6744708379/10000000000) ≤ Real.cos (11167/2048) ∧ Real.cos (11167/2048) ≤ (337235419/500000000)) ∧ ((-7383014891/10000000000) ≤ Real.sin (11167/2048) ∧ Real.sin (11167/2048) ≤ (-738301489/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt154 : ((9911285989/10000000000) ≤ Real.cos (273/2048) ∧ Real.cos (273/2048) ≤ (991128599/1000000000)) ∧ ((1329063593/10000000000) ≤ Real.sin (273/2048) ∧ Real.sin (273/2048) ≤ (664531797/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt155 : ((638514257/1250000000) ≤ Real.cos (2119/2048) ∧ Real.cos (2119/2048) ≤ (5108114057/10000000000)) ∧ ((1719385597/2000000000) ≤ Real.sin (2119/2048) ∧ Real.sin (2119/2048) ≤ (4298463993/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt156 : ((-765121319/2500000000) ≤ Real.cos (1927/1024) ∧ Real.cos (1927/1024) ≤ (-122419411/400000000)) ∧ ((952015913/1000000000) ≤ Real.sin (1927/1024) ∧ Real.sin (1927/1024) ≤ (9520159131/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt157 : ((-4477112903/5000000000) ≤ Real.cos (5489/2048) ∧ Real.cos (5489/2048) ≤ (-1790845161/2000000000)) ∧ ((4452172529/10000000000) ≤ Real.sin (5489/2048) ∧ Real.sin (5489/2048) ≤ (445217253/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt158 : ((-4785528343/5000000000) ≤ Real.cos (1759/512) ∧ Real.cos (1759/512) ≤ (-1914211337/2000000000)) ∧ ((-1448695441/5000000000) ≤ Real.sin (1759/512) ∧ Real.sin (1759/512) ≤ (-2897390881/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt159 : ((-5312245191/10000000000) ≤ Real.cos (1063/256) ∧ Real.cos (1063/256) ≤ (-531224519/1000000000)) ∧ ((-2118077711/2500000000) ≤ Real.sin (1063/256) ∧ Real.sin (1063/256) ≤ (-8472310843/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt160 : ((606479879/5000000000) ≤ Real.cos (2475/512) ∧ Real.cos (2475/512) ≤ (1212959759/10000000000)) ∧ ((-9926163843/10000000000) ≤ Real.sin (2475/512) ∧ Real.sin (2475/512) ≤ (-4963081921/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt161 : ((6972096997/10000000000) ≤ Real.cos (11231/2048) ∧ Real.cos (11231/2048) ≤ (3486048499/5000000000)) ∧ ((-1792168091/2500000000) ≤ Real.sin (11231/2048) ∧ Real.sin (11231/2048) ≤ (-7168672363/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt162 : ((9841634943/10000000000) ≤ Real.cos (12503/2048) ∧ Real.cos (12503/2048) ≤ (76887773/78125000)) ∧ ((-443157819/2500000000) ≤ Real.sin (12503/2048) ∧ Real.sin (12503/2048) ≤ (-70905251/400000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt163 : ((2286765897/2500000000) ≤ Real.cos (213/512) ∧ Real.cos (213/512) ≤ (9147063589/10000000000)) ∧ ((1010297843/2500000000) ≤ Real.sin (213/512) ∧ Real.sin (213/512) ≤ (4041191373/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp164 : (2359773/16777216) ≤ (((24:ℕ)):ℝ)^(-((79/128):ℝ)) :=
  rpow_lo 24 (by norm_num) (79/128) 79 128 (2359773/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp165 : (((24:ℕ)):ℝ)^(-((39/64):ℝ)) ≤ (1209551/8388608) :=
  rpow_hi 24 (by norm_num) (39/64) 78 128 (1209551/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt166 : ((344847461/625000000) ≤ Real.cos (505/512) ∧ Real.cos (505/512) ≤ (5517559377/10000000000)) ∧ ((4170028133/5000000000) ≤ Real.sin (505/512) ∧ Real.sin (505/512) ≤ (8340056267/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp167 : (1150531/8388608) ≤ (((25:ℕ)):ℝ)^(-((79/128):ℝ)) :=
  rpow_lo 25 (by norm_num) (79/128) 79 128 (1150531/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp168 : (((25:ℕ)):ℝ)^(-((39/64):ℝ)) ≤ (2359667/16777216) :=
  rpow_hi 25 (by norm_num) (39/64) 78 128 (2359667/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt169 : ((366084573/10000000000) ≤ Real.cos (1571/1024) ∧ Real.cos (1571/1024) ≤ (183042287/5000000000)) ∧ ((9993296857/10000000000) ≤ Real.sin (1571/1024) ∧ Real.sin (1571/1024) ≤ (4996648429/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp170 : (1123015/8388608) ≤ (((26:ℕ)):ℝ)^(-((79/128):ℝ)) :=
  rpow_lo 26 (by norm_num) (79/128) 79 128 (1123015/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp171 : (((26:ℕ)):ℝ)^(-((39/64):ℝ)) ≤ (2303939/16777216) :=
  rpow_hi 26 (by norm_num) (39/64) 78 128 (2303939/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp172 : (2579739/16777216) ≤ (((20:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 20 (by norm_num) (5/8) 80 128 (2579739/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp173 : (((20:ℕ)):ℝ)^(-((79/128):ℝ)) ≤ (2640833/16777216) :=
  rpow_hi 20 (by norm_num) (79/128) 79 128 (2640833/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp174 : (625565/4194304) ≤ (((21:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 21 (by norm_num) (5/8) 80 128 (625565/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp175 : (((21:ℕ)):ℝ)^(-((79/128):ℝ)) ≤ (2562495/16777216) :=
  rpow_hi 21 (by norm_num) (79/128) 79 128 (2562495/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt176 : ((-1931128649/2000000000) ≤ Real.cos (6973/2048) ∧ Real.cos (6973/2048) ≤ (-2413910811/2500000000)) ∧ ((-325205549/1250000000) ≤ Real.sin (6973/2048) ∧ Real.sin (6973/2048) ≤ (-2601644391/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp177 : (11086829/16777216) ≤ (((2:ℕ)):ℝ)^(-((153/256):ℝ)) :=
  rpow_lo 2 (by norm_num) (153/256) 153 256 (11086829/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp178 : (((2:ℕ)):ℝ)^(-((19/32):ℝ)) ≤ (11116893/16777216) :=
  rpow_hi 2 (by norm_num) (19/32) 152 256 (11116893/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt179 : ((-9385021229/10000000000) ≤ Real.cos (357/128) ∧ Real.cos (357/128) ≤ (-2346255307/2500000000)) ∧ ((1726367323/5000000000) ≤ Real.sin (357/128) ∧ Real.sin (357/128) ≤ (3452734647/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp180 : (4350461/8388608) ≤ (((3:ℕ)):ℝ)^(-((153/256):ℝ)) :=
  rpow_lo 3 (by norm_num) (153/256) 153 256 (4350461/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp181 : (((3:ℕ)):ℝ)^(-((19/32):ℝ)) ≤ (8738347/16777216) :=
  rpow_hi 3 (by norm_num) (19/32) 152 256 (8738347/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt182 : ((8646378809/10000000000) ≤ Real.cos (539/1024) ∧ Real.cos (539/1024) ≤ (864637881/1000000000)) ∧ ((5023955959/10000000000) ≤ Real.sin (539/1024) ∧ Real.sin (539/1024) ≤ (125598899/250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp183 : (7326471/16777216) ≤ (((4:ℕ)):ℝ)^(-((153/256):ℝ)) :=
  rpow_lo 4 (by norm_num) (153/256) 153 256 (7326471/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp184 : (((4:ℕ)):ℝ)^(-((19/32):ℝ)) ≤ (3683129/8388608) :=
  rpow_hi 4 (by norm_num) (19/32) 152 256 (3683129/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt185 : ((-1094623517/1250000000) ≤ Real.cos (3733/1024) ∧ Real.cos (3733/1024) ≤ (-1751397627/2000000000)) ∧ ((-2414288653/5000000000) ≤ Real.sin (3733/1024) ∧ Real.sin (3733/1024) ≤ (-965715461/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp186 : (1602935/4194304) ≤ (((5:ℕ)):ℝ)^(-((153/256):ℝ)) :=
  rpow_lo 5 (by norm_num) (153/256) 153 256 (1602935/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp187 : (((5:ℕ)):ℝ)^(-((19/32):ℝ)) ≤ (3226091/8388608) :=
  rpow_hi 5 (by norm_num) (19/32) 152 256 (3226091/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt188 : ((1992024091/2000000000) ≤ Real.cos (12685/2048) ∧ Real.cos (12685/2048) ≤ (1245015057/1250000000)) ∧ ((-223047153/2500000000) ≤ Real.sin (12685/2048) ∧ Real.sin (12685/2048) ≤ (-892188611/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp189 : (718725/2097152) ≤ (((6:ℕ)):ℝ)^(-((153/256):ℝ)) :=
  rpow_lo 6 (by norm_num) (153/256) 153 256 (718725/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp190 : (((6:ℕ)):ℝ)^(-((19/32):ℝ)) ≤ (2895095/8388608) :=
  rpow_hi 6 (by norm_num) (19/32) 152 256 (2895095/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt191 : ((-948558349/2000000000) ≤ Real.cos (4229/2048) ∧ Real.cos (4229/2048) ≤ (-74106121/156250000)) ∧ ((352149801/400000000) ≤ Real.sin (4229/2048) ∧ Real.sin (4229/2048) ≤ (4401872513/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp192 : (5243745/16777216) ≤ (((7:ℕ)):ℝ)^(-((153/256):ℝ)) :=
  rpow_lo 7 (by norm_num) (153/256) 153 256 (5243745/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp193 : (((7:ℕ)):ℝ)^(-((19/32):ℝ)) ≤ (5283761/16777216) :=
  rpow_hi 7 (by norm_num) (19/32) 152 256 (5283761/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt194 : ((-3519056191/5000000000) ≤ Real.cos (2013/512) ∧ Real.cos (2013/512) ≤ (-7038112381/10000000000)) ∧ ((-7103870361/10000000000) ≤ Real.sin (2013/512) ∧ Real.sin (2013/512) ≤ (-177596759/250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp195 : (2420763/8388608) ≤ (((8:ℕ)):ℝ)^(-((153/256):ℝ)) :=
  rpow_lo 8 (by norm_num) (153/256) 153 256 (2420763/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp196 : (((8:ℕ)):ℝ)^(-((19/32):ℝ)) ≤ (2440509/8388608) :=
  rpow_hi 8 (by norm_num) (19/32) 152 256 (2440509/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt197 : ((7612559333/10000000000) ≤ Real.cos (11423/2048) ∧ Real.cos (11423/2048) ≤ (3806279667/5000000000)) ∧ ((-6484515433/10000000000) ≤ Real.sin (11423/2048) ∧ Real.sin (11423/2048) ≤ (-810564429/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp198 : (282027/1048576) ≤ (((9:ℕ)):ℝ)^(-((153/256):ℝ)) :=
  rpow_lo 9 (by norm_num) (153/256) 153 256 (282027/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp199 : (((9:ℕ)):ℝ)^(-((19/32):ℝ)) ≤ (4551333/16777216) :=
  rpow_hi 9 (by norm_num) (19/32) 152 256 (4551333/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt200 : ((719933489/1000000000) ≤ Real.cos (1571/2048) ∧ Real.cos (1571/2048) ≤ (7199334891/10000000000)) ∧ ((1388086123/2000000000) ≤ Real.sin (1571/2048) ∧ Real.sin (1571/2048) ≤ (867553827/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp201 : (529631/2097152) ≤ (((10:ℕ)):ℝ)^(-((153/256):ℝ)) :=
  rpow_lo 10 (by norm_num) (153/256) 153 256 (529631/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp202 : (((10:ℕ)):ℝ)^(-((19/32):ℝ)) ≤ (4275335/16777216) :=
  rpow_hi 10 (by norm_num) (19/32) 152 256 (4275335/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt203 : ((-630109037/1250000000) ≤ Real.cos (4299/2048) ∧ Real.cos (4299/2048) ≤ (-1008174459/2000000000)) ∧ ((1727305491/2000000000) ≤ Real.sin (4299/2048) ∧ Real.sin (4299/2048) ≤ (269891483/312500000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp204 : (500305/2097152) ≤ (((11:ℕ)):ℝ)^(-((153/256):ℝ)) :=
  rpow_lo 11 (by norm_num) (153/256) 153 256 (500305/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp205 : (((11:ℕ)):ℝ)^(-((19/32):ℝ)) ≤ (4040111/16777216) :=
  rpow_hi 11 (by norm_num) (19/32) 152 256 (4040111/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt206 : ((-9849283549/10000000000) ≤ Real.cos (3395/1024) ∧ Real.cos (3395/1024) ≤ (-2462320887/2500000000)) ∧ ((-864814083/5000000000) ≤ Real.sin (3395/1024) ∧ Real.sin (3395/1024) ≤ (-345925633/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp207 : (949905/4194304) ≤ (((12:ℕ)):ℝ)^(-((153/256):ℝ)) :=
  rpow_lo 12 (by norm_num) (153/256) 153 256 (949905/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp208 : (((12:ℕ)):ℝ)^(-((19/32):ℝ)) ≤ (3836687/16777216) :=
  rpow_hi 12 (by norm_num) (19/32) 152 256 (3836687/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt209 : ((-85852543/312500000) ≤ Real.cos (9081/2048) ∧ Real.cos (9081/2048) ≤ (-21978251/80000000)) ∧ ((-9615219449/10000000000) ≤ Real.sin (9081/2048) ∧ Real.sin (9081/2048) ≤ (-1201902431/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp210 : (3622133/16777216) ≤ (((13:ℕ)):ℝ)^(-((153/256):ℝ)) :=
  rpow_lo 13 (by norm_num) (153/256) 153 256 (3622133/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp211 : (((13:ℕ)):ℝ)^(-((19/32):ℝ)) ≤ (914653/4194304) :=
  rpow_hi 13 (by norm_num) (19/32) 152 256 (914653/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt212 : ((859179907/1250000000) ≤ Real.cos (11203/2048) ∧ Real.cos (11203/2048) ≤ (6873439257/10000000000)) ∧ ((-7263321059/10000000000) ≤ Real.sin (11203/2048) ∧ Real.sin (11203/2048) ≤ (-3631660529/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp213 : (1732603/8388608) ≤ (((14:ℕ)):ℝ)^(-((153/256):ℝ)) :=
  rpow_lo 14 (by norm_num) (153/256) 153 256 (1732603/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp214 : (((14:ℕ)):ℝ)^(-((19/32):ℝ)) ≤ (3501117/16777216) :=
  rpow_hi 14 (by norm_num) (19/32) 152 256 (3501117/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt215 : ((9886393539/10000000000) ≤ Real.cos (309/2048) ∧ Real.cos (309/2048) ≤ (494319677/500000000)) ∧ ((1503071117/10000000000) ≤ Real.sin (309/2048) ∧ Real.sin (309/2048) ≤ (751535559/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp216 : (3325227/16777216) ≤ (((15:ℕ)):ℝ)^(-((153/256):ℝ)) :=
  rpow_lo 15 (by norm_num) (153/256) 153 256 (3325227/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp217 : (((15:ℕ)):ℝ)^(-((19/32):ℝ)) ≤ (1680297/8388608) :=
  rpow_hi 15 (by norm_num) (19/32) 152 256 (1680297/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt218 : ((247386531/500000000) ≤ Real.cos (2157/2048) ∧ Real.cos (2157/2048) ≤ (4947730621/10000000000)) ∧ ((8690222189/10000000000) ≤ Real.sin (2157/2048) ∧ Real.sin (2157/2048) ≤ (869022219/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp219 : (3199409/16777216) ≤ (((16:ℕ)):ℝ)^(-((153/256):ℝ)) :=
  rpow_lo 16 (by norm_num) (153/256) 153 256 (3199409/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp220 : (((16:ℕ)):ℝ)^(-((19/32):ℝ)) ≤ (3234253/16777216) :=
  rpow_hi 16 (by norm_num) (19/32) 152 256 (3234253/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt221 : ((-3236591907/10000000000) ≤ Real.cos (973/512) ∧ Real.cos (973/512) ≤ (-1618295953/5000000000)) ∧ ((1892347461/2000000000) ≤ Real.sin (973/512) ∧ Real.sin (973/512) ≤ (4730868653/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp222 : (385695/2097152) ≤ (((17:ℕ)):ℝ)^(-((153/256):ℝ)) :=
  rpow_lo 17 (by norm_num) (153/256) 153 256 (385695/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp223 : (((17:ℕ)):ℝ)^(-((19/32):ℝ)) ≤ (97497/524288) :=
  rpow_hi 17 (by norm_num) (19/32) 152 256 (97497/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt224 : ((-9037379757/10000000000) ≤ Real.cos (691/256) ∧ Real.cos (691/256) ≤ (-2259344939/2500000000)) ∧ ((53510757/125000000) ≤ Real.sin (691/256) ∧ Real.sin (691/256) ≤ (4280860561/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp225 : (1490967/8388608) ≤ (((18:ℕ)):ℝ)^(-((153/256):ℝ)) :=
  rpow_lo 18 (by norm_num) (153/256) 153 256 (1490967/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp226 : (((18:ℕ)):ℝ)^(-((19/32):ℝ)) ≤ (1507899/8388608) :=
  rpow_hi 18 (by norm_num) (19/32) 152 256 (1507899/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt227 : ((-4756322571/5000000000) ≤ Real.cos (1769/512) ∧ Real.cos (1769/512) ≤ (-9512645141/10000000000)) ∧ ((-1541880541/5000000000) ≤ Real.sin (1769/512) ∧ Real.sin (1769/512) ≤ (-3083761081/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp228 : (2887117/16777216) ≤ (((19:ℕ)):ℝ)^(-((153/256):ℝ)) :=
  rpow_lo 19 (by norm_num) (153/256) 153 256 (2887117/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp229 : (((19:ℕ)):ℝ)^(-((19/32):ℝ)) ≤ (2920521/16777216) :=
  rpow_hi 19 (by norm_num) (19/32) 152 256 (2920521/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt230 : ((-1286441923/2500000000) ≤ Real.cos (267/64) ∧ Real.cos (267/64) ≤ (-5145767691/10000000000)) ∧ ((-8574443123/10000000000) ≤ Real.sin (267/64) ∧ Real.sin (267/64) ≤ (-4287221561/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp231 : (2799953/16777216) ≤ (((20:ℕ)):ℝ)^(-((153/256):ℝ)) :=
  rpow_lo 20 (by norm_num) (153/256) 153 256 (2799953/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp232 : (((20:ℕ)):ℝ)^(-((19/32):ℝ)) ≤ (708229/4194304) :=
  rpow_hi 20 (by norm_num) (19/32) 152 256 (708229/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt233 : ((705710287/5000000000) ≤ Real.cos (9941/2048) ∧ Real.cos (9941/2048) ≤ (56456823/400000000)) ∧ ((-9899893533/10000000000) ≤ Real.sin (9941/2048) ∧ Real.sin (9941/2048) ≤ (-2474973383/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp234 : (1359743/8388608) ≤ (((21:ℕ)):ℝ)^(-((153/256):ℝ)) :=
  rpow_lo 21 (by norm_num) (153/256) 153 256 (1359743/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp235 : (((21:ℕ)):ℝ)^(-((19/32):ℝ)) ≤ (1376013/8388608) :=
  rpow_hi 21 (by norm_num) (19/32) 152 256 (1376013/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt236 : ((1779408601/2500000000) ≤ Real.cos (11273/2048) ∧ Real.cos (11273/2048) ≤ (1423526881/2000000000)) ∧ ((-1404838503/2000000000) ≤ Real.sin (11273/2048) ∧ Real.sin (11273/2048) ≤ (-3512096257/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp237 : (1322459/8388608) ≤ (((22:ℕ)):ℝ)^(-((153/256):ℝ)) :=
  rpow_lo 22 (by norm_num) (153/256) 153 256 (1322459/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp238 : (((22:ℕ)):ℝ)^(-((19/32):ℝ)) ≤ (669263/4194304) :=
  rpow_hi 22 (by norm_num) (19/32) 152 256 (669263/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp239 : (11056851/16777216) ≤ (((2:ℕ)):ℝ)^(-((77/128):ℝ)) :=
  rpow_lo 2 (by norm_num) (77/128) 154 256 (11056851/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp240 : (((2:ℕ)):ℝ)^(-((153/256):ℝ)) ≤ (5543417/8388608) :=
  rpow_hi 2 (by norm_num) (153/256) 153 256 (5543417/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp241 : (4331831/8388608) ≤ (((3:ℕ)):ℝ)^(-((77/128):ℝ)) :=
  rpow_lo 3 (by norm_num) (77/128) 154 256 (4331831/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp242 : (((3:ℕ)):ℝ)^(-((153/256):ℝ)) ≤ (8700927/16777216) :=
  rpow_hi 3 (by norm_num) (153/256) 153 256 (8700927/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp243 : (910863/2097152) ≤ (((4:ℕ)):ℝ)^(-((77/128):ℝ)) :=
  rpow_lo 4 (by norm_num) (77/128) 154 256 (910863/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp244 : (((4:ℕ)):ℝ)^(-((153/256):ℝ)) ≤ (1831619/4194304) :=
  rpow_hi 4 (by norm_num) (153/256) 153 256 (1831619/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp245 : (6371557/16777216) ≤ (((5:ℕ)):ℝ)^(-((77/128):ℝ)) :=
  rpow_lo 5 (by norm_num) (77/128) 154 256 (6371557/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp246 : (((5:ℕ)):ℝ)^(-((153/256):ℝ)) ≤ (6411745/16777216) :=
  rpow_hi 5 (by norm_num) (153/256) 153 256 (6411745/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp247 : (5709697/16777216) ≤ (((6:ℕ)):ℝ)^(-((77/128):ℝ)) :=
  rpow_lo 6 (by norm_num) (77/128) 154 256 (5709697/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp248 : (((6:ℕ)):ℝ)^(-((153/256):ℝ)) ≤ (5749805/16777216) :=
  rpow_hi 6 (by norm_num) (153/256) 153 256 (5749805/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp249 : (5204037/16777216) ≤ (((7:ℕ)):ℝ)^(-((77/128):ℝ)) :=
  rpow_lo 7 (by norm_num) (77/128) 154 256 (5204037/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp250 : (((7:ℕ)):ℝ)^(-((153/256):ℝ)) ≤ (2621875/8388608) :=
  rpow_hi 7 (by norm_num) (153/256) 153 256 (2621875/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp251 : (4802359/16777216) ≤ (((8:ℕ)):ℝ)^(-((77/128):ℝ)) :=
  rpow_lo 8 (by norm_num) (77/128) 154 256 (4802359/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp252 : (((8:ℕ)):ℝ)^(-((153/256):ℝ)) ≤ (4841531/16777216) :=
  rpow_hi 8 (by norm_num) (153/256) 153 256 (4841531/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp253 : (1118467/4194304) ≤ (((9:ℕ)):ℝ)^(-((77/128):ℝ)) :=
  rpow_lo 9 (by norm_num) (77/128) 154 256 (1118467/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp254 : (((9:ℕ)):ℝ)^(-((153/256):ℝ)) ≤ (4512437/16777216) :=
  rpow_hi 9 (by norm_num) (153/256) 153 256 (4512437/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp255 : (4199109/16777216) ≤ (((10:ℕ)):ℝ)^(-((77/128):ℝ)) :=
  rpow_lo 10 (by norm_num) (77/128) 154 256 (4199109/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp256 : (((10:ℕ)):ℝ)^(-((153/256):ℝ)) ≤ (4237053/16777216) :=
  rpow_hi 10 (by norm_num) (153/256) 153 256 (4237053/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp257 : (3965125/16777216) ≤ (((11:ℕ)):ℝ)^(-((77/128):ℝ)) :=
  rpow_lo 11 (by norm_num) (77/128) 154 256 (3965125/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp258 : (((11:ℕ)):ℝ)^(-((153/256):ℝ)) ≤ (4002445/16777216) :=
  rpow_hi 11 (by norm_num) (153/256) 153 256 (4002445/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp259 : (3762917/16777216) ≤ (((12:ℕ)):ℝ)^(-((77/128):ℝ)) :=
  rpow_lo 12 (by norm_num) (77/128) 154 256 (3762917/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp260 : (((12:ℕ)):ℝ)^(-((153/256):ℝ)) ≤ (3799625/16777216) :=
  rpow_hi 12 (by norm_num) (153/256) 153 256 (3799625/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp261 : (3586023/16777216) ≤ (((13:ℕ)):ℝ)^(-((77/128):ℝ)) :=
  rpow_lo 13 (by norm_num) (77/128) 154 256 (3586023/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp262 : (((13:ℕ)):ℝ)^(-((153/256):ℝ)) ≤ (1811069/8388608) :=
  rpow_hi 13 (by norm_num) (153/256) 153 256 (1811069/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp263 : (3429667/16777216) ≤ (((14:ℕ)):ℝ)^(-((77/128):ℝ)) :=
  rpow_lo 14 (by norm_num) (77/128) 154 256 (3429667/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp264 : (((14:ℕ)):ℝ)^(-((153/256):ℝ)) ≤ (3465211/16777216) :=
  rpow_hi 14 (by norm_num) (153/256) 153 256 (3465211/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp265 : (3290237/16777216) ≤ (((15:ℕ)):ℝ)^(-((77/128):ℝ)) :=
  rpow_lo 15 (by norm_num) (77/128) 154 256 (3290237/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp266 : (((15:ℕ)):ℝ)^(-((153/256):ℝ)) ≤ (207827/1048576) :=
  rpow_hi 15 (by norm_num) (153/256) 153 256 (207827/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp267 : (3164945/16777216) ≤ (((16:ℕ)):ℝ)^(-((77/128):ℝ)) :=
  rpow_lo 16 (by norm_num) (77/128) 154 256 (3164945/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp268 : (((16:ℕ)):ℝ)^(-((153/256):ℝ)) ≤ (1599707/8388608) :=
  rpow_hi 16 (by norm_num) (153/256) 153 256 (1599707/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp269 : (190725/1048576) ≤ (((17:ℕ)):ℝ)^(-((77/128):ℝ)) :=
  rpow_lo 17 (by norm_num) (77/128) 154 256 (190725/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp270 : (((17:ℕ)):ℝ)^(-((153/256):ℝ)) ≤ (3085565/16777216) :=
  rpow_hi 17 (by norm_num) (153/256) 153 256 (3085565/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp271 : (368557/2097152) ≤ (((18:ℕ)):ℝ)^(-((77/128):ℝ)) :=
  rpow_lo 18 (by norm_num) (77/128) 154 256 (368557/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp272 : (((18:ℕ)):ℝ)^(-((153/256):ℝ)) ≤ (2981939/16777216) :=
  rpow_hi 18 (by norm_num) (153/256) 153 256 (2981939/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp273 : (2854101/16777216) ≤ (((19:ℕ)):ℝ)^(-((77/128):ℝ)) :=
  rpow_lo 19 (by norm_num) (77/128) 154 256 (2854101/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp274 : (((19:ℕ)):ℝ)^(-((153/256):ℝ)) ≤ (1443561/8388608) :=
  rpow_hi 19 (by norm_num) (153/256) 153 256 (1443561/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp275 : (2767379/16777216) ≤ (((20:ℕ)):ℝ)^(-((77/128):ℝ)) :=
  rpow_lo 20 (by norm_num) (77/128) 154 256 (2767379/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp276 : (((20:ℕ)):ℝ)^(-((153/256):ℝ)) ≤ (1399979/8388608) :=
  rpow_hi 20 (by norm_num) (153/256) 153 256 (1399979/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp277 : (335917/2097152) ≤ (((21:ℕ)):ℝ)^(-((77/128):ℝ)) :=
  rpow_lo 21 (by norm_num) (77/128) 154 256 (335917/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp278 : (((21:ℕ)):ℝ)^(-((153/256):ℝ)) ≤ (2719491/16777216) :=
  rpow_hi 21 (by norm_num) (153/256) 153 256 (2719491/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile0 (σ t : ℝ) (h1 : (39/64) ≤ σ) (h2 : σ ≤ (79/128)) (h3 : (7141/512) ≤ t) (h4 : t ≤ (57155/4096)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (7141/512) ≤ t ∧ t ≤ (57155/4096) := ⟨h3, h4⟩
  have hM : (-25/64) ≤ σ - 1 ∧ σ - 1 ≤ (-49/128) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (5468873/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5498571/8388608) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2r : (2474882008185959487/256000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (3961682710495446727/409600000000000000) := imul_nn (2474882008185959487/256000000000000000) (3961682710495446727/409600000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (1774359/524288) (1776873/524288) hx2r (by norm_num)
  have hd2 := dtrig _ (867/256) (1257/524288) (by norm_num) hx2
  have hc2r : (-970688563/1000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9695221123/10000000000) := cos_encl2 _ (867/256) (isub (-970688563/1000000000) (-9695221123/10000000000) (imul_py (-4850533659/5000000000) (-1940207887/2000000000) pt0.1 hd2.1 (by norm_num)) (imul_nx (-727289/1250000000) (727289/1250000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-306255651/1250000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-240352089/1000000000) := sin_encl2 _ (867/256) (iadd (-306255651/1250000000) (-240352089/1000000000) (imul_py (-2426786537/10000000000) (-2426779561/10000000000) pt0.2 hd2.1 (by norm_num)) (imul_nx (-23258671/10000000000) (23258671/10000000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-970688563/1000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-9695221123/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-306255651/1250000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-240352089/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-31813383/50000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-3160353483/5000000000) := imul_px (-31813383/50000000) (-3160353483/5000000000) hp2 hc2 (by norm_num)
  have hi2 : (-401489363/2500000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-783476263/5000000000) := imul_px (-401489363/2500000000) (-783476263/5000000000) hp2 hs2 (by norm_num)
  have hS2 : (18186617/50000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (1839646517/5000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-401489363/2500000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-783476263/5000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (8516213/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4294813/8388608) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3r : (3922595176686159049/256000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (12558237071775327569/819200000000000000) := imul_nn (3922595176686159049/256000000000000000) (12558237071775327569/819200000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (361237/131072) (362219/131072) hx3r (by norm_num)
  have hd3 := dtrig _ (1413/512) (491/131072) (by norm_num) hx3
  have hc3r : (-74350499/80000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9265830587/10000000000) := cos_encl2 _ (1413/512) (isub (-74350499/80000000) (-9265830587/10000000000) (imul_py (-9279854037/10000000000) (-371191557/400000000) pt3.1 hd3.1 (by norm_num)) (imul_px (-6979169/5000000000) (6979169/5000000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (92284417/250000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (37609281/100000000) := sin_encl2 _ (1413/512) (iadd (92284417/250000000) (37609281/100000000) (imul_nn (3726139317/10000000000) (3726165463/10000000000) pt3.2 hd3.1 (by norm_num)) (imul_nx (-34762637/10000000000) (34762637/10000000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-74350499/80000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-9265830587/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (92284417/250000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (37609281/100000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-4758260991/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-4703389817/10000000000) := imul_px (-4758260991/10000000000) (-4703389817/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (1873764399/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (1925526011/10000000000) := imul_nn (1873764399/10000000000) (1925526011/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (-1120937591/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-1024096783/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (267806947/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (71714697/2000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (891345/2097152) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (3604207/8388608) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4r : (4949764016375239539/256000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (792336542098581809/40960000000000000) := imul_nn (4949764016375239539/256000000000000000) (792336542098581809/40960000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (509039/1048576) (519057/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (251/512) (5009/1048576) (by norm_num) hx4
  have hc4r : (8799633191/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (8844716779/10000000000) := cos_encl2 _ (251/512) (isub (8799633191/10000000000) (8844716779/10000000000) (imul_nn (1764424931/2000000000) (1764445063/2000000000) pt6.1 hd4.1 (by norm_num)) (imul_px (-2811433/1250000000) (2811433/1250000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (1166532407/2500000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (1187617523/2500000000) := sin_encl2 _ (251/512) (iadd (1166532407/2500000000) (1187617523/2500000000) (imul_nn (4708272999/10000000000) (4708326721/10000000000) pt6.2 hd4.1 (by norm_num)) (imul_px (-42143371/10000000000) (42143371/10000000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (8799633191/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (8844716779/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (1166532407/2500000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (1187617523/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (935019141/2500000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (1900088199/5000000000) := imul_nn (935019141/2500000000) (1900088199/5000000000) hp4 hc4 (by norm_num)
  have hi4 : (495807089/2500000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (1020531509/5000000000) := imul_nn (495807089/2500000000) (1020531509/5000000000) hp4 hs4 (by norm_num)
  have hS4 : (2619138973/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (555215923/2000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (2251035303/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (2399636503/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (3106663/8388608) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (6291949/16777216) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5r : (11492996132685245547/512000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1839748477704437069/81920000000000000) := imul_nn (11492996132685245547/512000000000000000) (1839748477704437069/81920000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3772461/1048576) (3783635/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (7379/2048) (5587/1048576) (by norm_num) hx5
  have hc5r : (-561116831/625000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8930296553/10000000000) := cos_encl2 _ (7379/2048) (isub (-561116831/625000000) (-8930296553/10000000000) (imul_py (-2238536619/2500000000) (-8954019373/10000000000) pt9.1 hd5.1 (by norm_num)) (imul_nx (-1186141/500000000) (1186141/500000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-1125010341/2500000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4404559583/10000000000) := sin_encl2 _ (7379/2048) (iadd (-1125010341/2500000000) (-4404559583/10000000000) (imul_py (-2226166037/5000000000) (-4452268873/10000000000) pt9.2 hd5.1 (by norm_num)) (imul_nx (-4770929/1000000000) (4770929/1000000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-561116831/625000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-8930296553/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-1125010341/2500000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-4404559583/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-1683482401/5000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-826818403/2500000000) := imul_px (-1683482401/5000000000) (-826818403/2500000000) hp5 hc5 (by norm_num)
  have hi5 : (-843823873/5000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-815599101/5000000000) := imul_px (-843823873/5000000000) (-815599101/5000000000) hp5 hs5 (by norm_num)
  have hS5 : (-747825829/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-531193997/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (563387557/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (768438301/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (86751/262144) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (2815167/8388608) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6r : (12794954369750871061/512000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (4096320498551214059/163840000000000000) := imul_nn (12794954369750871061/512000000000000000) (4096320498551214059/163840000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (100607/16384) (100801/16384) hx6r (by norm_num)
  have hd6 := dtrig _ (3147/512) (97/16384) (by norm_num) hx6
  have hc6r : (4949233997/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9914777763/10000000000) := cos_encl2 _ (3147/512) (isub (4949233997/5000000000) (9914777763/10000000000) (imul_nn (9906536067/10000000000) (990670969/1000000000) pt12.1 hd6.1 (by norm_num)) (imul_nx (-8068073/10000000000) (8068073/10000000000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-568563/4000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-260816009/2000000000) := sin_encl2 _ (3147/512) (iadd (-568563/4000000) (-260816009/2000000000) (imul_py (-272551143/2000000000) (-136273183/1000000000) pt12.2 hd6.1 (by norm_num)) (imul_px (-11730357/2000000000) (11730357/2000000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (4949233997/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (9914777763/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-568563/4000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-260816009/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (3275688159/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (665468101/2000000000) := imul_nn (3275688159/10000000000) (665468101/2000000000) hp6 hc6 (by norm_num)
  have hi6 : (-59626989/1250000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-431557647/10000000000) := imul_px (-59626989/1250000000) (-431557647/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (252786233/1000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (699036627/2500000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (17274329/2000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (168440327/5000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (2524095/8388608) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (5125527/16777216) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7r : (13895744374397320439/512000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (5560924728465366981/204800000000000000) := imul_nn (13895744374397320439/512000000000000000) (5560924728465366981/204800000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (2104625/1048576) (2118351/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (1031/512) (6863/1048576) (by norm_num) hx7
  have hc7r : (-543066221/1250000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2113082797/5000000000) := cos_encl2 _ (1031/512) (isub (-543066221/1250000000) (-2113082797/5000000000) (imul_py (-535674197/1250000000) (-2142650893/5000000000) pt15.1 hd7.1 (by norm_num)) (imul_px (-924003/156250000) (924003/156250000) pt15.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (4503494717/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (9063279337/10000000000) := sin_encl2 _ (1031/512) (iadd (4503494717/5000000000) (9063279337/10000000000) (imul_nn (4517518811/5000000000) (9035231149/10000000000) pt15.2 hd7.1 (by norm_num)) (imul_nx (-7012047/2500000000) (7012047/2500000000) pt15.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-543066221/1250000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-2113082797/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (4503494717/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (9063279337/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-663638253/5000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-79477157/625000000) := imul_px (-663638253/5000000000) (-79477157/625000000) hp7 hc7 (by norm_num)
  have hi7 : (542032647/2000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (2768879113/10000000000) := imul_nn (542032647/2000000000) (2768879113/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (37518307/312500000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (381127999/2500000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (17478343/62500000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (3105759767/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (36319/131072) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (4724977/16777216) := rpow_mid 8 (by norm_num) rp19 rp20 h1 h2
  have hx8r : (14849292049129032041/512000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (23770096262952390337/819200000000000000) := imul_nn (14849292049129032041/512000000000000000) (23770096262952390337/819200000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (1014349/262144) (1018035/262144) hx8r (by norm_num)
  have hd8 := dtrig _ (7939/2048) (1843/262144) (by norm_num) hx8
  have hc8r : (-7466303427/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1474368463/2000000000) := cos_encl2 _ (7939/2048) (isub (-7466303427/10000000000) (-1474368463/2000000000) (imul_py (-148383291/200000000) (-927372649/1250000000) pt18.1 hd8.1 (by norm_num)) (imul_nx (-47138877/10000000000) (47138877/10000000000) pt18.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-675708371/1000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3326298661/5000000000) := sin_encl2 _ (7939/2048) (iadd (-675708371/1000000000) (-3326298661/5000000000) (imul_py (-6704923369/10000000000) (-6704757663/10000000000) pt18.2 hd8.1 (by norm_num)) (imul_nx (-52160341/10000000000) (52160341/10000000000) pt18.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-7466303427/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-1474368463/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-675708371/1000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-3326298661/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-2102739333/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-2042678383/10000000000) := imul_px (-2102739333/10000000000) (-2042678383/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (-59468793/312500000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-1843381363/10000000000) := imul_px (-59468793/312500000) (-1843381363/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (-902153509/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-518166387/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (13961461/156250000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (315594601/2500000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (4322879/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (4397731/16777216) := rpow_mid 9 (by norm_num) rp22 rp23 h1 h2
  have hx9r : (3922595176687815761/128000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (25116474143540515841/819200000000000000) := imul_nn (3922595176687815761/128000000000000000) (25116474143540515841/819200000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (5780307/1048576) (5796013/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (11305/2048) (7853/1048576) (by norm_num) hx9
  have hc9r : (7174545121/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (3639140221/5000000000) := cos_encl2 _ (11305/2048) (isub (7174545121/10000000000) (3639140221/5000000000) (imul_nn (144526229/200000000) (7226514113/10000000000) pt21.1 hd9.1 (by norm_num)) (imul_nx (-51766329/10000000000) (51766329/10000000000) pt21.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-6966247417/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6857811887/10000000000) := sin_encl2 _ (11305/2048) (iadd (-6966247417/10000000000) (-6857811887/10000000000) (imul_py (-276485063/400000000) (-6911932729/10000000000) pt21.2 hd9.1 (by norm_num)) (imul_px (-27060421/5000000000) (27060421/5000000000) pt21.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (7174545121/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (3639140221/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-6966247417/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-6857811887/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (924309803/5000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (953910337/5000000000) := imul_nn (924309803/5000000000) (953910337/5000000000) hp9 hc9 (by norm_num)
  have hi9 : (-1826028957/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-1767008959/10000000000) := imul_px (-1826028957/10000000000) (-1767008959/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (946466097/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (1389654287/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-932495453/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-100926111/2000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (4050719/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (1031063/4194304) := rpow_mid 10 (by norm_num) rp25 rp26 h1 h2
  have hx10r : (1644276014906379851/51200000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (13160425099012568139/409600000000000000) := imul_nn (1644276014906379851/51200000000000000) (13160425099012568139/409600000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (366391/524288) (374473/524288) hx10r (by norm_num)
  have hd10 := dtrig _ (1447/2048) (4041/524288) (by norm_num) hx10
  have hc10r : (3777921611/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (3828072921/5000000000) := cos_encl2 _ (1447/2048) (isub (3777921611/5000000000) (3828072921/5000000000) (imul_nn (7605881567/10000000000) (7606107497/10000000000) pt24.1 hd10.1 (by norm_num)) (imul_px (-10007669/2000000000) (10007669/2000000000) pt24.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (6433264363/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (818838351/1250000000) := sin_encl2 _ (1447/2048) (iadd (6433264363/10000000000) (818838351/1250000000) (imul_nn (3245944583/5000000000) (1298416401/2000000000) pt24.2 hd10.1 (by norm_num)) (imul_px (-58624803/10000000000) (58624803/10000000000) pt24.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (3777921611/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (3828072921/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (6433264363/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (818838351/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (1824295383/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (1882068801/10000000000) := imul_nn (1824295383/10000000000) (1882068801/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (194157259/1250000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (20129059/125000000) := imul_nn (194157259/1250000000) (20129059/125000000) hp10 hs10 (by norm_num)
  have hS10 : (69269037/250000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (204482693/625000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (620762619/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (221138833/2000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (3819311/16777216) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (972885/4194304) := rpow_mid 11 (by norm_num) rp28 rp29 h1 h2
  have hx11r : (8561685071523238097/256000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (27410340863368375353/819200000000000000) := imul_nn (8561685071523238097/256000000000000000) (27410340863368375353/819200000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (2126671/1048576) (2143409/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (2085/1024) (8369/1048576) (by norm_num) hx11
  have hc11r : (-113964047/250000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4415765883/10000000000) := cos_encl2 _ (2085/1024) (isub (-113964047/250000000) (-4415765883/10000000000) (imul_py (-4487235343/10000000000) (-224354621/500000000) pt27.1 hd11.1 (by norm_num)) (imul_px (-71326537/10000000000) (71326537/10000000000) pt27.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (8900607657/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (4486260123/5000000000) := sin_encl2 _ (2085/1024) (iadd (8900607657/10000000000) (4486260123/5000000000) (imul_nn (8936421631/10000000000) (279272071/312500000) pt27.2 hd11.1 (by norm_num)) (imul_nx (-17906987/5000000000) (17906987/5000000000) pt27.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-113964047/250000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-4415765883/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (8900607657/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (4486260123/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-528688011/5000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-502621627/5000000000) := imul_px (-528688011/5000000000) (-502621627/5000000000) hp11 hc11 (by norm_num)
  have hi11 : (2026211543/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (2081210699/10000000000) := imul_nn (2026211543/10000000000) (2081210699/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (856692729/5000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (1133239917/5000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (1323487081/5000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (99590777/312500000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (3619615/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (230661/1048576) := rpow_mid 12 (by norm_num) rp31 rp32 h1 h2
  have hx12r : (17744718386129416883/512000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (28404967913736835883/819200000000000000) := imul_nn (17744718386129416883/512000000000000000) (28404967913736835883/819200000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (3399193/1048576) (3416551/1048576) hx12r (by norm_num)
  have hd12 := dtrig _ (13/4) (8679/1048576) (by norm_num) hx12
  have hc12r : (-9950252007/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4966000493/5000000000) := cos_encl2 _ (13/4) (isub (-9950252007/10000000000) (-4966000493/5000000000) (imul_py (-9941296761/10000000000) (-1242619529/1250000000) pt30.1 hd12.1 (by norm_num)) (imul_nx (-4477623/5000000000) (4477623/5000000000) pt30.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-1164234857/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-249907693/2500000000) := sin_encl2 _ (13/4) (iadd (-1164234857/10000000000) (-249907693/2500000000) (imul_py (-540975673/5000000000) (-1081914283/10000000000) pt30.2 hd12.1 (by norm_num)) (imul_nx (-82283511/10000000000) (82283511/10000000000) pt30.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-9950252007/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-4966000493/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-1164234857/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-249907693/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-2188811377/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-535697039/2500000000) := imul_px (-2188811377/10000000000) (-535697039/2500000000) hp12 hc12 (by norm_num)
  have hi12 : (-32012889/1250000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-107833103/5000000000) := imul_px (-32012889/1250000000) (-107833103/5000000000) hp12 hs12 (by norm_num)
  have hS12 : (-475425919/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (61845839/5000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (47817421/200000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (1485619329/5000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (1722573/8388608) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (878721/4194304) := rpow_mid 13 (by norm_num) rp34 rp35 h1 h2
  have hx13r : (18316303361626137459/512000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (2931993610515303733/81920000000000000) := imul_nn (18316303361626137459/512000000000000000) (2931993610515303733/81920000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (4569799/1048576) (4587833/1048576) hx13r (by norm_num)
  have hd13 := dtrig _ (8943/2048) (9017/1048576) (by norm_num) hx13
  have hc13r : (-433670349/1250000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-826856553/2500000000) := cos_encl2 _ (8943/2048) (isub (-433670349/1250000000) (-826856553/2500000000) (imul_py (-677691429/2000000000) (-3388331859/10000000000) pt33.1 hd13.1 (by norm_num)) (imul_nx (-80905647/10000000000) (80905647/10000000000) pt33.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-4718778917/5000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9378933373/10000000000) := sin_encl2 _ (8943/2048) (iadd (-4718778917/5000000000) (-9378933373/10000000000) (imul_py (-9408419537/10000000000) (-940807167/1000000000) pt33.2 hd13.1 (by norm_num)) (imul_nx (-29138297/10000000000) (29138297/10000000000) pt33.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-433670349/1250000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-826856553/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-4718778917/5000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-9378933373/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-45427709/625000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-679169069/10000000000) := imul_px (-45427709/625000000) (-679169069/10000000000) hp13 hc13 (by norm_num)
  have hi13 : (-197720057/1000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-38518661/200000000) := imul_px (-197720057/1000000000) (-38518661/200000000) hp13 hs13 (by norm_num)
  have hS13 : (-1202269263/10000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-555477391/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (5170881/125000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (130663201/1250000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (205695/1048576) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (839921/4194304) := rpow_mid 14 (by norm_num) rp37 rp38 h1 h2
  have hx14r : (235568854884698239/6400000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (3770883041855279189/102400000000000000) := imul_nn (235568854884698239/6400000000000000) (3770883041855279189/102400000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (5653577/1048576) (5671863/1048576) hx14r (by norm_num)
  have hd14 := dtrig _ (2765/512) (9143/1048576) (by norm_num) hx14
  have hc14r : (125646927/200000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (6417306033/10000000000) := cos_encl2 _ (2765/512) (isub (125646927/200000000) (6417306033/10000000000) (imul_nn (793713187/1250000000) (6349946887/10000000000) pt36.1 hd14.1 (by norm_num)) (imul_nx (-33679573/5000000000) (33679573/5000000000) pt36.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-7780533027/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-383475167/500000000) := sin_encl2 _ (2765/512) (iadd (-7780533027/10000000000) (-383475167/500000000) (imul_py (-3862582509/5000000000) (-7724871349/10000000000) pt36.2 hd14.1 (by norm_num)) (imul_px (-55368009/10000000000) (55368009/10000000000) pt36.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (125646927/200000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (6417306033/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-7780533027/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-383475167/500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (308095749/2500000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (642541659/5000000000) := imul_nn (308095749/2500000000) (642541659/5000000000) hp14 hc14 (by norm_num)
  have hi14 : (-779036651/5000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-1504496087/10000000000) := imul_px (-779036651/5000000000) (-1504496087/10000000000) hp14 hs14 (by norm_num)
  have hS14 : (30113733/10000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (729605927/10000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-572201411/5000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (-459190479/10000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (385/2048) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (3221363/16777216) := rpow_mid 15 (by norm_num) rp40 rp41 h1 h2
  have hx15r : (19338186486064176211/512000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (120920788471912429/3200000000000000) := imul_nn (19338186486064176211/512000000000000000) (120920788471912429/3200000000000000) hT hL15 (by norm_num)
  have hx15 := ared 6 (73963/1048576) (92949/1048576) hx15r (by norm_num)
  have hd15 := dtrig _ (163/2048) (9493/1048576) (by norm_num) hx15
  have hc15r : (9960737643/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1246942731/1250000000) := cos_encl2 _ (163/2048) (isub (9960737643/10000000000) (1246942731/1250000000) (imul_nn (9967935491/10000000000) (1246043/1250000) pt39.1 hd15.1 (by norm_num)) (imul_px (-899731/1250000000) (899731/1250000000) pt39.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (176195033/2500000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (885304143/10000000000) := sin_encl2 _ (163/2048) (iadd (176195033/2500000000) (885304143/10000000000) (imul_nn (397512923/5000000000) (795058429/10000000000) pt39.2 hd15.1 (by norm_num)) (imul_px (-45122857/5000000000) (45122857/5000000000) pt39.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (9960737643/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (1246942731/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (176195033/2500000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (885304143/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (1872501949/10000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (119711613/625000000) := imul_nn (1872501949/10000000000) (119711613/625000000) hp15 hc15 (by norm_num)
  have hi15 : (26498081/2000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (169985653/10000000000) := imul_nn (26498081/2000000000) (169985653/10000000000) hp15 hs15 (by norm_num)
  have hS15 : (951307841/5000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (528998347/2000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-1011912417/10000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-144602413/5000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (3030761/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (3097131/16777216) := rpow_mid 16 (by norm_num) rp43 rp44 h1 h2
  have hx16r : (9899528032753785361/256000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (7923365420983291839/204800000000000000) := imul_nn (9899528032753785361/256000000000000000) (7923365420983291839/204800000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (127239/131072) (129657/131072) hx16r (by norm_num)
  have hd16 := dtrig _ (2007/2048) (1209/131072) (by norm_num) hx16
  have hc16r : (2746773573/5000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (5646991233/10000000000) := cos_encl2 _ (2007/2048) (isub (2746773573/5000000000) (5646991233/10000000000) (imul_nn (1114030141/2000000000) (2785193837/5000000000) pt42.1 hd16.1 (by norm_num)) (imul_px (-76603559/10000000000) (76603559/10000000000) pt42.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (515820669/625000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (8356245821/10000000000) := sin_encl2 _ (2007/2048) (iadd (515820669/625000000) (8356245821/10000000000) (imul_nn (1660902323/2000000000) (830486491/1000000000) pt42.2 hd16.1 (by norm_num)) (imul_px (-51380911/10000000000) (51380911/10000000000) pt42.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (2746773573/5000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (5646991233/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (515820669/625000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (8356245821/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (248098797/2500000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (1042453743/10000000000) := imul_nn (248098797/2500000000) (1042453743/10000000000) hp16 hc16 (by norm_num)
  have hi16 : (745453437/5000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (385647833/2500000000) := imul_nn (745453437/5000000000) (385647833/2500000000) hp16 hs16 (by norm_num)
  have hS16 : (289501087/1000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (1843722739/5000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (478994457/10000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (626693253/5000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (2919455/16777216) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (2984801/16777216) := rpow_mid 17 (by norm_num) rp46 rp47 h1 h2
  have hx17r : (5057994122474681479/128000000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (32386461735916835841/819200000000000000) := imul_nn (5057994122474681479/128000000000000000) (32386461735916835841/819200000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (238055/131072) (240537/131072) hx17r (by norm_num)
  have hd17 := dtrig _ (3739/2048) (1241/131072) (by norm_num) hx17
  have hc17r : (-2612985009/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1214814183/5000000000) := cos_encl2 _ (3739/2048) (isub (-2612985009/10000000000) (-1214814183/5000000000) (imul_py (-504272639/2000000000) (-126062509/500000000) pt45.1 hd17.1 (by norm_num)) (imul_px (-45810907/5000000000) (45810907/5000000000) pt45.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (2413152763/2500000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (388031589/400000000) := sin_encl2 _ (3739/2048) (iadd (2413152763/2500000000) (388031589/400000000) (imul_nn (9676483517/10000000000) (483845863/500000000) pt45.2 hd17.1 (by norm_num)) (imul_nx (-4774493/2000000000) (4774493/2000000000) pt45.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (-2612985009/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-1214814183/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (2413152763/2500000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (388031589/400000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (-232435473/5000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-42278711/1000000000) := imul_px (-232435473/5000000000) (-42278711/1000000000) hp17 hc17 (by norm_num)
  have hi17 : (1679680561/10000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (1725848131/10000000000) := imul_nn (1679680561/10000000000) (1725848131/10000000000) hp17 hs17 (by norm_num)
  have hS17 : (607534981/2500000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (51010287/156250000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (1079337509/5000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (2979234637/10000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (704565/4194304) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (720657/4194304) := rpow_mid 18 (by norm_num) rp49 rp50 h1 h2
  have hx18r : (2580018090391224323/64000000000000000) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (1651991978226064643/40960000000000000) := imul_nn (2580018090391224323/64000000000000000) (1651991978226064643/40960000000000000) hT hL18 (by norm_num)
  have hx18 := ared 6 (2740309/1048576) (2760619/1048576) hx18r (by norm_num)
  have hd18 := dtrig _ (1343/512) (10155/1048576) (by norm_num) hx18
  have hc18r : (-1746681351/2000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-172740053/200000000) := cos_encl2 _ (1343/512) (isub (-1746681351/2000000000) (-172740053/200000000) (imul_py (-2171352089/2500000000) (-8685001049/10000000000) pt48.1 hd18.1 (by norm_num)) (imul_px (-47998399/10000000000) (47998399/10000000000) pt48.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18r : (76122333/156250000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (5040290499/10000000000) := sin_encl2 _ (1343/512) (iadd (76122333/156250000) (5040290499/10000000000) (imul_nn (2477971847/5000000000) (4956176117/10000000000) pt48.2 hd18.1 (by norm_num)) (imul_nx (-42057191/5000000000) (42057191/5000000000) pt48.1 hd18.2 (by norm_num)) (by norm_num))
  have hc18 : (-1746681351/2000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-172740053/200000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc18r; exact hc18r
  have hs18 : (76122333/156250000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (5040290499/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs18r; exact hs18r
  have hr18 : (-1500556639/10000000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-1450855677/10000000000) := imul_px (-1500556639/10000000000) (-1450855677/10000000000) hp18 hc18 (by norm_num)
  have hi18 : (818376641/10000000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (216503181/2500000000) := imul_nn (818376641/10000000000) (216503181/2500000000) hp18 hs18 (by norm_num)
  have hS18 : (185916657/2000000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (1813802691/10000000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (2977051659/10000000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (3845247361/10000000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (2725767/16777216) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (2789201/16777216) := rpow_mid 19 (by norm_num) rp52 rp53 h1 h2
  have hx19r : (21026238750220828359/512000000000000000) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (4207235246357727227/102400000000000000) := imul_nn (21026238750220828359/512000000000000000) (4207235246357727227/102400000000000000) hT hL19 (by norm_num)
  have hx19 := ared 6 (1765647/524288) (1775857/524288) hx19r (by norm_num)
  have hd19 := dtrig _ (6917/2048) (5105/524288) (by norm_num) hx19
  have hc19r : (-974591597/1000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1939990081/2000000000) := cos_encl2 _ (6917/2048) (isub (-974591597/1000000000) (-1939990081/2000000000) (imul_py (-194463273/200000000) (-388908109/400000000) pt51.1 hd19.1 (by norm_num)) (imul_nx (-71101/31250000) (71101/31250000) pt51.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19r : (-1215678923/5000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2241897897/10000000000) := sin_encl2 _ (6917/2048) (iadd (-1215678923/5000000000) (-2241897897/10000000000) (imul_py (-2336683257/10000000000) (-1168286243/5000000000) pt51.2 hd19.1 (by norm_num)) (imul_nx (-94674589/10000000000) (94674589/10000000000) pt51.1 hd19.2 (by norm_num)) (by norm_num))
  have hc19 : (-974591597/1000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-1939990081/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc19r; exact hc19r
  have hs19 : (-1215678923/5000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-2241897897/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs19r; exact hs19r
  have hr19 : (-101265753/625000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-24623987/156250000) := imul_px (-101265753/625000000) (-24623987/156250000) hp19 hc19 (by norm_num)
  have hi19 : (-3233693/80000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-72847501/2000000000) := imul_px (-3233693/80000000) (-72847501/2000000000) hp19 hs19 (by norm_num)
  have hS19 : (-690668763/10000000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (237867523/10000000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (1286420017/5000000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (54390779/156250000) := SI_step 18 hI18 hi19 (by norm_num)
  have hL20 := logb20
  have hp20 : (660207/4194304) ≤ (((20:ℕ)):ℝ)^(-σ) ∧ (((20:ℕ)):ℝ)^(-σ) ≤ (337921/2097152) := rpow_mid 20 (by norm_num) rp55 rp56 h1 h2
  have hx20r : (21392524165442322909/512000000000000000) ≤ t * Real.log (((20:ℕ)):ℝ) ∧ t * Real.log (((20:ℕ)):ℝ) ≤ (34244215619005913297/819200000000000000) := imul_nn (21392524165442322909/512000000000000000) (34244215619005913297/819200000000000000) hT hL20 (by norm_num)
  have hx20 := ared 6 (4281501/1048576) (4302691/1048576) hx20r (by norm_num)
  have hd20 := dtrig _ (8383/2048) (10595/1048576) (by norm_num) hx20
  have hc20r : (-588553331/1000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-5720663177/10000000000) := cos_encl2 _ (8383/2048) (isub (-588553331/1000000000) (-5720663177/10000000000) (imul_py (-1450811591/2500000000) (-5802950123/10000000000) pt54.1 hd20.1 (by norm_num)) (imul_nx (-41143473/5000000000) (41143473/5000000000) pt54.2 hd20.2 (by norm_num)) (by norm_num))
  have hs20r : (-8202489427/10000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4042399809/5000000000) := sin_encl2 _ (8383/2048) (iadd (-8202489427/10000000000) (-4042399809/5000000000) (imul_py (-254495387/312500000) (-8143436661/10000000000) pt54.2 hd20.1 (by norm_num)) (imul_nx (-58637043/10000000000) (58637043/10000000000) pt54.1 hd20.2 (by norm_num)) (by norm_num))
  have hc20 : (-588553331/1000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ≤ (-5720663177/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc20r; exact hc20r
  have hs20 : (-8202489427/10000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ≤ (-4042399809/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs20r; exact hs20r
  have hr20 : (-474177671/5000000000) ≤ rr 20 σ t ∧ rr 20 σ t ≤ (-112558063/1250000000) := imul_px (-474177671/5000000000) (-112558063/1250000000) hp20 hc20 (by norm_num)
  have hi20 : (-1321694103/10000000000) ≤ ii 20 σ t ∧ ii 20 σ t ≤ (-636296427/5000000000) := imul_px (-1321694103/10000000000) (-636296427/5000000000) hp20 hs20 (by norm_num)
  have hS20 : (-327804821/2000000000) ≤ SR 20 σ t ∧ SR 20 σ t ≤ (-662596981/10000000000) := SR_step 19 hS19 hr20 (by norm_num)
  have hI20 : (1251145931/10000000000) ≤ SI 20 σ t ∧ SI 20 σ t ≤ (1104208501/5000000000) := SI_step 19 hI19 hi20 (by norm_num)
  have e1 := imul_nx (126825203/5000000000) (40015237/625000000) hM hS20 (by norm_num)
  have e2 := imul_nn (3490012927/2000000000) (15407967987/5000000000) hT hI20 (by norm_num)
  have e3 := icmul (-474177671/250000000) (-112558063/62500000) (((20:ℕ)):ℝ) (by positivity) hr20 (by norm_num)
  have hPR : (-1263391799/10000000000) ≤ PRe 20 σ t ∧ PRe 20 σ t ≤ (6723444843/5000000000) := iadd (-1263391799/10000000000) (6723444843/5000000000) (iadd (17703715041/10000000000) (15728089883/5000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-22870708673/10000000000) (-288794253/312500000) hT hS20 (by norm_num)
  have f2 := imul_py (-215665723/2500000000) (-478954301/10000000000) hM hI20 (by norm_num)
  have f3 := icmul (-1321694103/500000000) (-636296427/250000000) (((20:ℕ)):ℝ) (by positivity) hi20 (by norm_num)
  have hPI : (765025677/2500000000) ≤ PIm 20 σ t ∧ PIm 20 σ t ≤ (2256891107/1250000000) := isub (765025677/2500000000) (2256891107/1250000000) (isub (-5597938593/2500000000) (-2094688301/2500000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (39/64) ≤ σ ∧ σ ≤ (79/128) := ⟨h1, h2⟩
  have h2s : (7/32) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (15/64) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (344709067/10000000000) (185225653/5000000000) hM hr20 (by norm_num)
  have u2 := imul_px (-18442731069/10000000000) (-17749190567/10000000000) hT hi20 (by norm_num)
  have hY := iadd (-9049011001/5000000000) (-17378739261/10000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-3308303807/2500000000) (-12559017623/10000000000) hT hr20 (by norm_num)
  have v2 := imul_nx (487164451/10000000000) (516286759/10000000000) hM hi20 (by norm_num)
  have hYI := isub (-13749501987/10000000000) (-6523091037/5000000000) v1 v2 (by norm_num)
  have hm := imul_py (-75340271/312500000) (-2332763671/10000000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-1949512258173/10000000000) (-973797473907/5000000000) hm hsq (by norm_num)
  have hwi := imul_nn (15254821777/5000000000) (32704353333/10000000000) hT h2s (by norm_num)
  have g1 := imul_nx (175374011867/10000000000) (92441518217/5000000000) hw hr20 (by norm_num)
  have g2 := imul_px (-864503019/2000000000) (-970658859/2500000000) hwi hi20 (by norm_num)
  have hZ := iadd (42762874193/2500000000) (90500200499/5000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-155076741/500000000) (-549457021/2000000000) hwi hr20 (by norm_num)
  have g4 := imul_nx (247849541307/10000000000) (8052058923/312500000) hw hi20 (by norm_num)
  have hZI := isub (-65191855089/2500000000) (-62649206603/2500000000) g3 g4 (by norm_num)
  have hPR2 : (20346731/25000000) ≤ PRe2 20 σ t ∧ PRe2 20 σ t ≤ (930002761/400000000) := PRe2_encl 20 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (4248331413/5000000000) ≤ PIm2 20 σ t ∧ PIm2 20 σ t ≤ (23885726407/10000000000) := PIm2_encl 20 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (20346731/25000000)^2 ≤ PRe2 20 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (4248331413/5000000000)^2 ≤ PIm2 20 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 20 σ t (39/64) (79/128) (57155/4096) (337921/2097152) (20346731/25000000) (4248331413/5000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp20.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile1 (σ t : ℝ) (h1 : (39/64) ≤ σ) (h2 : σ ≤ (79/128)) (h3 : (57155/4096) ≤ t) (h4 : t ≤ (28591/2048)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (57155/4096) ≤ t ∧ t ≤ (28591/2048) := ⟨h3, h4⟩
  have hM : (-25/64) ≤ σ - 1 ∧ σ - 1 ≤ (-49/128) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (5468873/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5498571/8388608) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2r : (3961682710485044517/409600000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (9908885519707402447/1024000000000000000) := imul_nn (3961682710485044517/409600000000000000) (9908885519707402447/1024000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (3553377/1048576) (3558303/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (6945/2048) (2463/1048576) (by norm_num) hx2
  have hc2r : (-9696109451/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1936896399/2000000000) := cos_encl2 _ (6945/2048) (isub (-9696109451/10000000000) (-1936896399/2000000000) (imul_py (-969030909/1000000000) (-2422570589/2500000000) pt57.1 hd2.1 (by norm_num)) (imul_nx (-5800361/10000000000) (5800361/10000000000) pt57.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-2492156177/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2446626231/10000000000) := sin_encl2 _ (6945/2048) (iadd (-2492156177/10000000000) (-2446626231/10000000000) (imul_py (-2469394611/10000000000) (-2469387797/10000000000) pt57.2 hd2.1 (by norm_num)) (imul_nx (-11380783/5000000000) (11380783/5000000000) pt57.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-9696109451/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-1936896399/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-2492156177/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-2446626231/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-3177806511/5000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-3156852847/5000000000) := imul_px (-3177806511/5000000000) (-3156852847/5000000000) hp2 hc2 (by norm_num)
  have hi2 : (-816780191/5000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-797527321/5000000000) := imul_px (-816780191/5000000000) (-797527321/5000000000) hp2 hs2 (by norm_num)
  have hS2 : (1822193489/5000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (1843147153/5000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-816780191/5000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-797527321/5000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (8516213/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4294813/8388608) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3r : (6279118535877255859/409600000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (31410423945335350409/2048000000000000000) := imul_nn (6279118535877255859/409600000000000000) (31410423945335350409/2048000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (1448831/524288) (1452673/524288) hx3r (by norm_num)
  have hd3 := dtrig _ (5667/2048) (1921/524288) (by norm_num) hx3
  have hc3r : (-4660149737/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2323357583/2500000000) := cos_encl2 _ (5667/2048) (isub (-4660149737/5000000000) (-2323357583/2500000000) (imul_py (-465344807/500000000) (-4653416833/5000000000) pt58.1 hd3.1 (by norm_num)) (imul_px (-6701667/5000000000) (6701667/5000000000) pt58.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (1811986633/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (3692199071/10000000000) := sin_encl2 _ (5667/2048) (iadd (1811986633/5000000000) (3692199071/10000000000) (imul_nn (365807389/1000000000) (3658098447/10000000000) pt58.2 hd3.1 (by norm_num)) (imul_nx (-2131289/625000000) (2131289/625000000) pt58.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-4660149737/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-2323357583/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (1811986633/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (3692199071/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-2385910949/5000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-4717399609/10000000000) := imul_px (-2385910949/5000000000) (-4717399609/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (114971877/625000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (472584503/2500000000) := imul_nn (114971877/625000000) (472584503/2500000000) hp3 hs3 (by norm_num)
  have hS3 : (-28185873/250000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-1031105303/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (4119793/200000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (29528337/1000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (891345/2097152) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (3604207/8388608) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4r : (7923365420975404449/409600000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1981777103940211049/102400000000000000) := imul_nn (7923365420975404449/409600000000000000) (1981777103940211049/102400000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (259159/524288) (264105/524288) hx4r (by norm_num)
  have hd4 := dtrig _ (511/1024) (2473/524288) (by norm_num) hx4
  have hc4r : (1094729023/1250000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (550192299/625000000) := cos_encl2 _ (511/1024) (isub (1094729023/1250000000) (550192299/625000000) (imul_nn (2195101411/2500000000) (2195125831/2500000000) pt59.1 hd4.1 (by norm_num)) (imul_px (-1128673/500000000) (1128673/500000000) pt59.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (4744213199/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4827099481/10000000000) := sin_encl2 _ (511/1024) (iadd (4744213199/10000000000) (4827099481/10000000000) (imul_nn (119640743/250000000) (59821037/125000000) pt59.2 hd4.1 (by norm_num)) (imul_px (-41416521/10000000000) (41416521/10000000000) pt59.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (1094729023/1250000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (550192299/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (4744213199/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (4827099481/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (3722310031/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (14774553/39062500) := imul_nn (3722310031/10000000000) (14774553/39062500) hp4 hc4 (by norm_num)
  have hi4 : (31506499/156250000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (414797443/2000000000) := imul_nn (31506499/156250000) (414797443/2000000000) hp4 hs4 (by norm_num)
  have hS4 : (2594875111/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (550236053/2000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (1111202793/5000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (473854117/2000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (3106663/8388608) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (6291949/16777216) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5r : (18397484777023531977/819200000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (4601543935442879909/204800000000000000) := imul_nn (18397484777023531977/819200000000000000) (4601543935442879909/204800000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (1891793/524288) (1897519/524288) hx5r (by norm_num)
  have hd5 := dtrig _ (7401/2048) (2863/524288) (by norm_num) hx5
  have hc5r : (-8930639849/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1776166667/2000000000) := cos_encl2 _ (7401/2048) (isub (-8930639849/10000000000) (-1776166667/2000000000) (imul_py (-1781160597/2000000000) (-8905670199/10000000000) pt60.1 hd5.1 (by norm_num)) (imul_nx (-97019/39062500) (97019/39062500) pt60.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-2298446363/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4499560377/10000000000) := sin_encl2 _ (7401/2048) (iadd (-2298446363/5000000000) (-4499560377/10000000000) (imul_py (-4548260459/10000000000) (-1137048161/2500000000) pt60.2 hd5.1 (by norm_num)) (imul_nx (-48632267/10000000000) (48632267/10000000000) pt60.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-8930639849/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-1776166667/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-2298446363/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-4499560377/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-837313093/2500000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-3288955251/10000000000) := imul_px (-837313093/2500000000) (-3288955251/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (-1723969853/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-1666381089/10000000000) := imul_px (-1723969853/10000000000) (-1666381089/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (-754377261/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-268887493/5000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (498435733/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (87861187/1250000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (86751/262144) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (2815167/8388608) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6r : (20481602492735220151/819200000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (10245638996944953299/409600000000000000) := imul_nn (20481602492735220151/819200000000000000) (10245638996944953299/409600000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (201595/32768) (201989/32768) hx6r (by norm_num)
  have hd6 := dtrig _ (3153/512) (197/32768) (by norm_num) hx6
  have hc6r : (247858131/250000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4964746611/5000000000) := cos_encl2 _ (3153/512) (isub (247858131/250000000) (4964746611/5000000000) (imul_nn (1240227447/1250000000) (4960999443/5000000000) pt61.1 hd6.1 (by norm_num)) (imul_nx (-117099/156250000) (117099/156250000) pt61.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-326555309/2500000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1186897327/10000000000) := sin_encl2 _ (3153/512) (iadd (-326555309/2500000000) (-1186897327/10000000000) (imul_py (-623285273/5000000000) (-1246548017/10000000000) pt61.2 hd6.1 (by norm_num)) (imul_px (-5965069/1000000000) (5965069/1000000000) pt61.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (247858131/250000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (4964746611/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-326555309/2500000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-1186897327/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (3280935779/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (133291157/400000000) := imul_nn (3280935779/10000000000) (133291157/400000000) hp6 hc6 (by norm_num)
  have hi6 : (-219180043/5000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-392778511/10000000000) := imul_px (-219180043/5000000000) (-392778511/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (1263279259/5000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (2794503939/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (60075647/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (62022197/2000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (2524095/8388608) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (5125527/16777216) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7r : (22243698913840606349/819200000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (13908879267916482141/512000000000000000) := imul_nn (22243698913840606349/819200000000000000) (13908879267916482141/512000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (1059171/524288) (1066141/524288) hx7r (by norm_num)
  have hd7 := dtrig _ (4151/2048) (3485/524288) (by norm_num) hx7
  have hc7r : (-4463811957/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4344359807/10000000000) := cos_encl2 _ (4151/2048) (isub (-4463811957/10000000000) (-4344359807/10000000000) (imul_py (-4404134531/10000000000) (-4404037233/10000000000) pt62.1 hd7.1 (by norm_num)) (imul_px (-29838713/5000000000) (29838713/5000000000) pt62.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (1789695521/2000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (4503612741/5000000000) := sin_encl2 _ (4151/2048) (iadd (1789695521/2000000000) (4503612741/5000000000) (imul_nn (2244438093/2500000000) (1795590143/2000000000) pt62.2 hd7.1 (by norm_num)) (imul_nx (-29274767/10000000000) (29274767/10000000000) pt62.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-4463811957/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-4344359807/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (1789695521/2000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (4503612741/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-1363717837/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-1307198627/10000000000) := imul_px (-1363717837/10000000000) (-1307198627/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (673139321/2500000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (21498081/78125000) := imul_nn (673139321/2500000000) (21498081/78125000) hp7 hs7 (by norm_num)
  have hS7 : (1162840681/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (46478291/312500000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (2752632931/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (3061865353/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (36319/131072) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (4724977/16777216) := rpow_mid 8 (by norm_num) rp19 rp20 h1 h2
  have hx8r : (23770096262931517331/819200000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (59453313118193665657/2048000000000000000) := imul_nn (23770096262931517331/819200000000000000) (59453313118193665657/2048000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (4071695/1048576) (4086513/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (7967/2048) (7409/1048576) (by norm_num) hx8
  have hc8r : (-7374892873/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1819633631/2500000000) := cos_encl2 _ (7967/2048) (isub (-7374892873/10000000000) (-1819633631/2500000000) (imul_py (-7326805147/10000000000) (-29306489/40000000) pt63.1 hd8.1 (by norm_num)) (imul_nx (-24043863/5000000000) (24043863/5000000000) pt63.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-685749701/1000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3376894017/5000000000) := sin_encl2 _ (7967/2048) (iadd (-685749701/1000000000) (-3376894017/5000000000) (imul_py (-6805727467/10000000000) (-6805557577/10000000000) pt63.2 hd8.1 (by norm_num)) (imul_nx (-51769543/10000000000) (51769543/10000000000) pt63.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-7374892873/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-1819633631/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-685749701/1000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-3376894017/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-1038497663/5000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-1008411771/5000000000) := imul_px (-1038497663/5000000000) (-1008411771/5000000000) hp8 hc8 (by norm_num)
  have hi8 : (-1931280831/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-935710249/5000000000) := imul_px (-1931280831/10000000000) (-935710249/5000000000) hp8 hs8 (by norm_num)
  have hS8 : (-182830929/2000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-52951823/1000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (8213521/100000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (238088971/2000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (4322879/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (4397731/16777216) := rpow_mid 9 (by norm_num) rp22 rp23 h1 h2
  have hx9r : (6279118535879907851/204800000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (62820847890645340601/2048000000000000000) := imul_nn (6279118535879907851/204800000000000000) (62820847890645340601/2048000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (5795325/1048576) (5810691/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (5667/1024) (7683/1048576) (by norm_num) hx9
  have hc9r : (5682481/7812500) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (7373554033/10000000000) := cos_encl2 _ (5667/1024) (isub (5682481/7812500) (7373554033/10000000000) (imul_nn (7323466561/10000000000) (457728947/625000000) pt64.1 hd9.1 (by norm_num)) (imul_nx (-49890881/10000000000) (49890881/10000000000) pt64.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-6862769527/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3377632309/5000000000) := sin_encl2 _ (5667/1024) (iadd (-6862769527/10000000000) (-3377632309/5000000000) (imul_py (-3404554231/5000000000) (-6808925683/10000000000) pt64.2 hd9.1 (by norm_num)) (imul_px (-10732213/2000000000) (10732213/2000000000) pt64.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (5682481/7812500) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (7373554033/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-6862769527/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-3377632309/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (1874136183/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (966397141/5000000000) := imul_nn (1874136183/10000000000) (966397141/5000000000) hp9 hc9 (by norm_num)
  have hi9 : (-359780959/2000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-870293127/5000000000) := imul_px (-359780959/2000000000) (-870293127/5000000000) hp9 hs9 (by norm_num)
  have hS9 : (479990769/5000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (350819013/2500000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-195510539/2000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-550141399/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (4050719/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (1031063/4194304) := rpow_mid 10 (by norm_num) rp25 rp26 h1 h2
  have hx10r : (2632085019800424041/81920000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (32916605196909136179/1024000000000000000) := imul_nn (2632085019800424041/81920000000000000) (32916605196909136179/1024000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (374349/524288) (382387/524288) hx10r (by norm_num)
  have hd10 := dtrig _ (739/1024) (4019/524288) (by norm_num) hx10
  have hc10r : (7456107779/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (7557613837/10000000000) := cos_encl2 _ (739/1024) (isub (7456107779/10000000000) (7557613837/10000000000) (imul_nn (3753375263/5000000000) (750697109/1000000000) pt65.1 hd10.1 (by norm_num)) (imul_px (-50642747/10000000000) (50642747/10000000000) pt65.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (6548725599/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (6664011093/10000000000) := sin_encl2 _ (739/1024) (iadd (6548725599/10000000000) (6664011093/10000000000) (imul_nn (6606271293/10000000000) (6606465399/10000000000) pt65.2 hd10.1 (by norm_num)) (imul_px (-28772847/5000000000) (28772847/5000000000) pt65.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (7456107779/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (7557613837/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (6548725599/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (6664011093/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (450053773/2500000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (1857847213/10000000000) := imul_nn (450053773/2500000000) (1857847213/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (63245409/400000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (819088849/5000000000) := imul_nn (63245409/400000000) (819088849/5000000000) hp10 hs10 (by norm_num)
  have hS10 : (276019663/1000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (652224653/2000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (60358253/1000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (1088036299/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (3819311/16777216) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (972885/4194304) := rpow_mid 11 (by norm_num) rp28 rp29 h1 h2
  have hx11r : (13705170431673734027/409600000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (68558223744603728433/2048000000000000000) := imul_nn (13705170431673734027/409600000000000000) (68558223744603728433/2048000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (2143017/1048576) (2159831/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (2101/1024) (8407/1048576) (by norm_num) hx11
  have hc11r : (-4697397493/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4555089713/10000000000) := cos_encl2 _ (2101/1024) (isub (-4697397493/10000000000) (-4555089713/10000000000) (imul_py (-92526359/200000000) (-578271157/1250000000) pt66.1 hd11.1 (by norm_num)) (imul_px (-71079543/10000000000) (71079543/10000000000) pt66.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (1765625711/2000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (4451298439/5000000000) := sin_encl2 _ (2101/1024) (iadd (1765625711/2000000000) (4451298439/5000000000) (imul_nn (1773044049/2000000000) (2216376297/2500000000) pt66.2 hd11.1 (by norm_num)) (imul_nx (-3709169/1000000000) (3709169/1000000000) pt66.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-4697397493/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-4555089713/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (1765625711/2000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (4451298439/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-544789739/5000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-1036960139/10000000000) := imul_px (-544789739/5000000000) (-1036960139/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (502427943/2500000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (258123963/1250000000) := imul_nn (502427943/2500000000) (258123963/1250000000) hp11 hs11 (by norm_num)
  have hS11 : (26103393/156250000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (1112081563/5000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (1306647151/5000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (3153028003/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (3619615/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (230661/1048576) := rpow_mid 12 (by norm_num) rp31 rp32 h1 h2
  have hx12r : (28404967913715917153/819200000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (71045966024114239763/2048000000000000000) := imul_nn (28404967913715917153/819200000000000000) (71045966024114239763/2048000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (3415981/1048576) (3433555/1048576) hx12r (by norm_num)
  have hd12 := dtrig _ (6689/2048) (8787/1048576) (by norm_num) hx12
  have hc12r : (-4966490497/5000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1238977123/1250000000) := cos_encl2 _ (6689/2048) (isub (-4966490497/5000000000) (-1238977123/1250000000) (imul_py (-9922573189/10000000000) (-9922224789/10000000000) pt67.1 hd12.1 (by norm_num)) (imul_nx (-2081561/2000000000) (2081561/2000000000) pt67.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-1325141401/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1158796729/10000000000) := sin_encl2 _ (6689/2048) (iadd (-1325141401/10000000000) (-1158796729/10000000000) (imul_py (-124199087/1000000000) (-62097363/500000000) pt67.2 hd12.1 (by norm_num)) (imul_nx (-83150531/10000000000) (83150531/10000000000) pt67.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-4966490497/5000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-1238977123/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-1325141401/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-1158796729/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-1092506089/5000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-2138433541/10000000000) := imul_px (-1092506089/5000000000) (-2138433541/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (-58299721/2000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-62501401/2500000000) := imul_px (-58299721/2000000000) (-62501401/2500000000) hp12 hs12 (by norm_num)
  have hS12 : (-257197513/5000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (17145917/2000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (2321795697/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (2903022399/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (1722573/8388608) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (878721/4194304) := rpow_mid 13 (by norm_num) rp34 rp35 h1 h2
  have hx13r : (29319936105132107169/819200000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (7333446707920833613/204800000000000000) := imul_nn (29319936105132107169/819200000000000000) (7333446707920833613/204800000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (1146795/262144) (1151317/262144) hx13r (by norm_num)
  have hd13 := dtrig _ (8977/2048) (2261/262144) (by norm_num) hx13
  have hc13r : (-3313424807/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-630012163/2000000000) := cos_encl2 _ (8977/2048) (isub (-3313424807/10000000000) (-630012163/2000000000) (imul_py (-807950729/2500000000) (-1615841353/5000000000) pt68.1 hd13.1 (by norm_num)) (imul_nx (-81621891/10000000000) (81621891/10000000000) pt68.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-9491248529/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4717573867/5000000000) := sin_encl2 _ (8977/2048) (iadd (-9491248529/10000000000) (-4717573867/5000000000) (imul_py (-946337413/1000000000) (-9463022133/10000000000) pt68.2 hd13.1 (by norm_num)) (imul_nx (-27874399/10000000000) (27874399/10000000000) pt68.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-3313424807/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-630012163/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-9491248529/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-4717573867/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-173543451/2500000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-161713651/2500000000) := imul_px (-173543451/2500000000) (-161713651/2500000000) hp13 hc13 (by norm_num)
  have hi13 : (-994224477/5000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-484369121/2500000000) := imul_px (-994224477/5000000000) (-484369121/2500000000) hp13 hs13 (by norm_num)
  have hS13 : (-120856883/1000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-561125019/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (333346743/10000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (193109183/2000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (205695/1048576) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (839921/4194304) := rpow_mid 14 (by norm_num) rp37 rp38 h1 h2
  have hx14r : (377088304185266149/10240000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (9431661013881925229/256000000000000000) := imul_nn (377088304185266149/10240000000000000) (9431661013881925229/256000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (1417963/262144) (1422613/262144) hx14r (by norm_num)
  have hd14 := dtrig _ (1387/256) (2325/262144) (by norm_num) hx14
  have hc14r : (3208491223/5000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (3276134049/5000000000) := cos_encl2 _ (1387/256) (isub (3208491223/5000000000) (3276134049/5000000000) (imul_nn (1296899549/2000000000) (6484752799/10000000000) pt69.1 hd14.1 (by norm_num)) (imul_nx (-67515299/10000000000) (67515299/10000000000) pt69.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-3834935759/5000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1888635837/2500000000) := sin_encl2 _ (1387/256) (iadd (-3834935759/5000000000) (-1888635837/2500000000) (imul_py (-1522471427/2000000000) (-7612057731/10000000000) pt69.2 hd14.1 (by norm_num)) (imul_px (-57514383/10000000000) (57514383/10000000000) pt69.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (3208491223/5000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (3276134049/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-3834935759/5000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-1888635837/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (50351761/400000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (656054923/5000000000) := imul_nn (50351761/400000000) (656054923/5000000000) hp14 hc14 (by norm_num)
  have hi14 : (-383978257/2500000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-1481944841/10000000000) := imul_px (-383978257/2500000000) (-1481944841/10000000000) hp14 hs14 (by norm_num)
  have hS14 : (10045039/2000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (750984827/10000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-240513257/2000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (-258199463/5000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (385/2048) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (3221363/16777216) := rpow_mid 15 (by norm_num) rp40 rp41 h1 h2
  have hx15r : (30955721848788628801/819200000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (302444778514604869/8000000000000000) := imul_nn (30955721848788628801/819200000000000000) (302444778514604869/8000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 6 (92935/1048576) (111865/1048576) hx15r (by norm_num)
  have hd15 := dtrig _ (25/256) (9465/1048576) (by norm_num) hx15
  have hc15r : (9943147753/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (2490288783/2500000000) := cos_encl2 _ (25/256) (isub (9943147753/10000000000) (2490288783/2500000000) (imul_nn (9951948717/10000000000) (1244044271/1250000000) pt70.1 hd15.1 (by norm_num)) (imul_px (-2200241/2500000000) (2200241/2500000000) pt70.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (177027223/2000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (532423117/5000000000) := sin_encl2 _ (25/256) (iadd (177027223/2000000000) (532423117/5000000000) (imul_nn (974971313/10000000000) (243752759/2500000000) pt70.2 hd15.1 (by norm_num)) (imul_px (-44917599/5000000000) (44917599/5000000000) pt70.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (9943147753/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (2490288783/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (177027223/2000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (532423117/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (233649407/1250000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (23907793/125000000) := imul_nn (233649407/1250000000) (23907793/125000000) hp15 hc15 (by norm_num)
  have hi15 : (10399701/625000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (102229603/5000000000) := imul_nn (10399701/625000000) (102229603/5000000000) hp15 hs15 (by norm_num)
  have hS15 : (1919420451/10000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (2663608267/10000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-1036171069/10000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-7798493/250000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (3030761/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (3097131/16777216) := rpow_mid 16 (by norm_num) rp43 rp44 h1 h2
  have hx16r : (15846730841956101451/409600000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (19817771039395791879/512000000000000000) := imul_nn (15846730841956101451/409600000000000000) (19817771039395791879/512000000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (518621/524288) (528419/524288) hx16r (by norm_num)
  have hd16 := dtrig _ (2045/2048) (4899/524288) (by norm_num) hx16
  have hc16r : (5336553219/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (5493897353/10000000000) := cos_encl2 _ (2045/2048) (isub (5336553219/10000000000) (5493897353/10000000000) (imul_nn (5415107079/10000000000) (5415343493/10000000000) pt71.1 hd16.1 (by norm_num)) (imul_px (-3927693/500000000) (3927693/500000000) pt71.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (8355817713/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (2114346939/2500000000) := sin_encl2 _ (2045/2048) (iadd (8355817713/10000000000) (2114346939/2500000000) (imul_nn (840641923/1000000000) (8406786239/10000000000) pt71.2 hd16.1 (by norm_num)) (imul_px (-50601517/10000000000) (50601517/10000000000) pt71.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (5336553219/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (5493897353/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (8355817713/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (2114346939/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (964034639/10000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (1014192093/10000000000) := imul_nn (964034639/10000000000) (1014192093/10000000000) hp16 hc16 (by norm_num)
  have hi16 : (754728509/5000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (1561262477/10000000000) := imul_nn (754728509/5000000000) (1561262477/10000000000) hp16 hs16 (by norm_num)
  have hS16 : (288345509/1000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (91945009/250000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (473285949/10000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (1249322757/10000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (2919455/16777216) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (2984801/16777216) := rpow_mid 17 (by norm_num) rp46 rp47 h1 h2
  have hx17r : (8096615433973964989/204800000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (81004402719936860601/2048000000000000000) := imul_nn (8096615433973964989/204800000000000000) (81004402719936860601/2048000000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (962141/524288) (972195/524288) hx17r (by norm_num)
  have hd17 := dtrig _ (1889/1024) (5027/524288) (by norm_num) hx17
  have hc17r : (-2797479591/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-653185083/2500000000) := cos_encl2 _ (1889/1024) (isub (-2797479591/10000000000) (-653185083/2500000000) (imul_py (-2705172137/10000000000) (-1352523893/5000000000) pt72.1 hd17.1 (by norm_num)) (imul_px (-46153727/5000000000) (46153727/5000000000) pt72.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (4800385501/5000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (386123569/400000000) := sin_encl2 _ (1889/1024) (iadd (4800385501/5000000000) (386123569/400000000) (imul_nn (4813354423/5000000000) (9627151381/10000000000) pt72.2 hd17.1 (by norm_num)) (imul_nx (-6484461/2500000000) (6484461/2500000000) pt72.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (-2797479591/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-653185083/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (4800385501/5000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (386123569/400000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (-497694009/10000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-454650987/10000000000) := imul_px (-497694009/10000000000) (-454650987/10000000000) hp17 hc17 (by norm_num)
  have hi17 : (334131943/2000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (171736183/1000000000) := imul_nn (334131943/2000000000) (171736183/1000000000) hp17 hs17 (by norm_num)
  have hS17 : (2385761081/10000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (3223149373/10000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (33499151/156250000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (2966684587/10000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (704565/4194304) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (720657/4194304) := rpow_mid 18 (by norm_num) rp49 rp50 h1 h2
  have hx18r : (4129979945562538193/102400000000000000) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (4131930946501742123/102400000000000000) := imul_nn (4129979945562538193/102400000000000000) (4131930946501742123/102400000000000000) hT hL18 (by norm_num)
  have hx18 := ared 6 (1380133/524288) (1390299/524288) hx18r (by norm_num)
  have hd18 := dtrig _ (5411/2048) (5083/524288) (by norm_num) hx18
  have hc18r : (-2206161611/2500000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8731357387/10000000000) := cos_encl2 _ (5411/2048) (isub (-2206161611/2500000000) (-8731357387/10000000000) (imul_py (-8778208191/10000000000) (-219444891/250000000) pt73.1 hd18.1 (by norm_num)) (imul_px (-46438253/10000000000) (46438253/10000000000) pt73.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18r : (4704561233/10000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (974999347/2000000000) := sin_encl2 _ (5411/2048) (iadd (4704561233/10000000000) (974999347/2000000000) (imul_nn (1197416607/2500000000) (239494577/500000000) pt73.2 hd18.1 (by norm_num)) (imul_nx (-17021039/2000000000) (17021039/2000000000) pt73.1 hd18.2 (by norm_num)) (by norm_num))
  have hc18 : (-2206161611/2500000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-8731357387/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc18r; exact hc18r
  have hs18 : (4704561233/10000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (974999347/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs18r; exact hs18r
  have hr18 : (-758116631/5000000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-1466705517/10000000000) := imul_px (-758116631/5000000000) (-1466705517/10000000000) hp18 hc18 (by norm_num)
  have hi18 : (790278717/10000000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (837612277/10000000000) := imul_nn (790278717/10000000000) (837612277/10000000000) hp18 hs18 (by norm_num)
  have hS18 : (869527819/10000000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (109777741/625000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (2934224381/10000000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (118884277/312500000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (2725767/16777216) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (2789201/16777216) := rpow_mid 19 (by norm_num) rp52 rp53 h1 h2
  have hx19r : (33657881970840819069/819200000000000000) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (10523056856671662947/256000000000000000) := imul_nn (33657881970840819069/819200000000000000) (10523056856671662947/256000000000000000) hT hL19 (by norm_num)
  have hx19 := ared 6 (887925/262144) (893067/262144) hx19r (by norm_num)
  have hd19 := dtrig _ (6957/2048) (2571/262144) (by norm_num) hx19
  have hc19r : (-9700448969/10000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4825216561/5000000000) := cos_encl2 _ (6957/2048) (isub (-9700448969/10000000000) (-4825216561/5000000000) (imul_py (-9675673719/10000000000) (-2418802093/2500000000) pt74.1 hd19.1 (by norm_num)) (imul_nx (-99101/40000000) (99101/40000000) pt74.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19r : (-131051303/500000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-607778637/2500000000) := sin_encl2 _ (6957/2048) (iadd (-131051303/500000000) (-607778637/2500000000) (imul_py (-2526131051/10000000000) (-2526009557/10000000000) pt74.2 hd19.1 (by norm_num)) (imul_nx (-94895009/10000000000) (94895009/10000000000) pt74.1 hd19.2 (by norm_num)) (by norm_num))
  have hc19 : (-9700448969/10000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-4825216561/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc19r; exact hc19r
  have hs19 : (-131051303/500000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-607778637/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs19r; exact hs19r
  have hr19 : (-1612693189/10000000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-62715607/400000000) := imul_px (-1612693189/10000000000) (-62715607/400000000) hp19 hc19 (by norm_num)
  have hi19 : (-2723399/62500000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-394979227/10000000000) := imul_px (-2723399/62500000) (-394979227/10000000000) hp19 hs19 (by norm_num)
  have hS19 : (-74316537/1000000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (188553681/10000000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (2498480541/10000000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (3409317637/10000000000) := SI_step 18 hI18 hi19 (by norm_num)
  have hL20 := logb20
  have hp20 : (660207/4194304) ≤ (((20:ℕ)):ℝ)^(-σ) ∧ (((20:ℕ)):ℝ)^(-σ) ≤ (337921/2097152) := rpow_mid 20 (by norm_num) rp55 rp56 h1 h2
  have hx20r : (34244215618984903119/819200000000000000) ≤ t * Real.log (((20:ℕ)):ℝ) ∧ t * Real.log (((20:ℕ)):ℝ) ≤ (85650981433207774217/2048000000000000000) := imul_nn (34244215618984903119/819200000000000000) (85650981433207774217/2048000000000000000) hT hL20 (by norm_num)
  have hx20 := ared 6 (4302207/1048576) (4322945/1048576) hx20r (by norm_num)
  have hd20 := dtrig _ (8423/2048) (10369/1048576) (by norm_num) hx20
  have hc20r : (-5724727107/10000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2780588507/5000000000) := cos_encl2 _ (8423/2048) (isub (-5724727107/10000000000) (-2780588507/5000000000) (imul_py (-2821545007/5000000000) (-5642814107/10000000000) pt75.1 hd20.1 (by norm_num)) (imul_nx (-81637093/10000000000) (81637093/10000000000) pt75.2 hd20.2 (by norm_num)) (by norm_num))
  have hs20r : (-8311439103/10000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8199430387/10000000000) := sin_encl2 _ (8423/2048) (iadd (-8311439103/10000000000) (-8199430387/10000000000) (imul_py (-4127818283/5000000000) (-2063808231/2500000000) pt75.2 hd20.1 (by norm_num)) (imul_nx (-55802537/10000000000) (55802537/10000000000) pt75.1 hd20.2 (by norm_num)) (by norm_num))
  have hc20 : (-5724727107/10000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ≤ (-2780588507/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc20r; exact hc20r
  have hs20 : (-8311439103/10000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ≤ (-8199430387/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs20r; exact hs20r
  have hr20 : (-92244411/1000000000) ≤ rr 20 σ t ∧ rr 20 σ t ≤ (-875360487/10000000000) := imul_px (-92244411/1000000000) (-875360487/10000000000) hp20 hc20 (by norm_num)
  have hi20 : (-669624761/5000000000) ≤ ii 20 σ t ∧ ii 20 σ t ≤ (-1290636381/10000000000) := imul_px (-669624761/5000000000) (-1290636381/10000000000) hp20 hs20 (by norm_num)
  have hS20 : (-41640237/250000000) ≤ SR 20 σ t ∧ SR 20 σ t ≤ (-343403403/5000000000) := SR_step 19 hS19 hr20 (by norm_num)
  have hI20 : (1159231019/10000000000) ≤ SI 20 σ t ∧ SI 20 σ t ≤ (264835157/1250000000) := SI_step 19 hI19 hi20 (by norm_num)
  have hL21 := logb21
  have hp21 : (1281245/8388608) ≤ (((21:ℕ)):ℝ)^(-σ) ∧ (((21:ℕ)):ℝ)^(-σ) ≤ (164011/1048576) := rpow_mid 21 (by norm_num) rp77 rp78 h1 h2
  have hx21r : (34801935985605680311/819200000000000000) ≤ t * Real.log (((21:ℕ)):ℝ) ∧ t * Real.log (((21:ℕ)):ℝ) ≤ (544037131356100207/12800000000000000) := imul_nn (34801935985605680311/819200000000000000) (544037131356100207/12800000000000000) hT hL21 (by norm_num)
  have hx21 := ared 6 (5016089/1048576) (5037543/1048576) hx21r (by norm_num)
  have hd21 := dtrig _ (4909/1024) (10727/1048576) (by norm_num) hx21
  have hc21r : (712656271/10000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (916620121/10000000000) := cos_encl2 _ (4909/1024) (isub (712656271/10000000000) (916620121/10000000000) (imul_nn (814616881/10000000000) (814659511/10000000000) pt76.1 hd21.1 (by norm_num)) (imul_nx (-10196061/1000000000) (10196061/1000000000) pt76.2 hd21.2 (by norm_num)) (by norm_num))
  have hs21r : (-4987547637/5000000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9957905701/10000000000) := sin_encl2 _ (4909/1024) (iadd (-4987547637/5000000000) (-9957905701/10000000000) (imul_py (-4983380627/5000000000) (-9966239721/10000000000) pt76.2 hd21.1 (by norm_num)) (imul_px (-416701/500000000) (416701/500000000) pt76.1 hd21.2 (by norm_num)) (by norm_num))
  have hc21 : (712656271/10000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ≤ (916620121/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc21r; exact hc21r
  have hs21 : (-4987547637/5000000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ≤ (-9957905701/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs21r; exact hs21r
  have hr21 : (54424243/5000000000) ≤ rr 21 σ t ∧ rr 21 σ t ≤ (1146971/80000000) := imul_nn (54424243/5000000000) (1146971/80000000) hp21 hc21 (by norm_num)
  have hi21 : (-1560235359/10000000000) ≤ ii 21 σ t ∧ ii 21 σ t ≤ (-760466867/5000000000) := imul_px (-1560235359/10000000000) (-760466867/5000000000) hp21 hs21 (by norm_num)
  have hS21 : (-778380497/5000000000) ≤ SR 21 σ t ∧ SR 21 σ t ≤ (-543435431/10000000000) := SR_step 20 hS20 hr21 (by norm_num)
  have hI21 : (-20050217/500000000) ≤ SI 21 σ t ∧ SI 21 σ t ≤ (298873761/5000000000) := SI_step 20 hI20 hi21 (by norm_num)
  have e1 := imul_nx (1664271/80000000) (152027441/2500000000) hM hS21 (by norm_num)
  have e2 := imul_px (-2799100363/5000000000) (8344823927/10000000000) hT hI21 (by norm_num)
  have e3 := icmul (1142909103/5000000000) (24086391/80000000) (((21:ℕ)):ℝ) (by positivity) hr21 (by norm_num)
  have hPR : (-620869729/2000000000) ≤ PRe 21 σ t ∧ PRe 21 σ t ≤ (5981866283/5000000000) := iadd (-620869729/2000000000) (5981866283/5000000000) (iadd (-5390166851/10000000000) (8952933691/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-21733082803/10000000000) (-3791510261/5000000000) hT hS21 (by norm_num)
  have f2 := imul_nx (-116747563/5000000000) (156642321/10000000000) hM hI21 (by norm_num)
  have f3 := icmul (-32764942539/10000000000) (-15969804207/5000000000) (((21:ℕ)):ℝ) (by positivity) hi21 (by norm_num)
  have hPI : (1004988329/1000000000) ≤ PIm 21 σ t ∧ PIm 21 σ t ≤ (25415417143/10000000000) := isub (1004988329/1000000000) (25415417143/10000000000) (isub (-5472431281/2500000000) (-1837381349/2500000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (39/64) ≤ σ ∧ σ ≤ (79/128) := ⟨h1, h2⟩
  have h2s : (7/32) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (15/64) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-14001111/2500000000) (-41668561/10000000000) hM hr21 (by norm_num)
  have u2 := imul_px (-21781586499/10000000000) (-2652861559/1250000000) hT hi21 (by norm_num)
  have hY := iadd (-21837590943/10000000000) (-21264561033/10000000000) u1 u2 (by norm_num)
  have v1 := imul_nn (759428127/5000000000) (2001528801/10000000000) hT hr21 (by norm_num)
  have v2 := imul_nx (116446489/2000000000) (304733469/5000000000) hM hi21 (by norm_num)
  have hYI := isub (227347329/2500000000) (354824089/2500000000) v1 v2 (by norm_num)
  have hm := imul_py (-75340271/312500000) (-2332763671/10000000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-390270462513/2000000000) (-1949434133171/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (3052406311/1000000000) (32719802857/10000000000) hT h2s (by norm_num)
  have g1 := imul_py (-27976806417/10000000000) (-4243859079/2000000000) hw hr21 (by norm_num)
  have g2 := imul_px (-638132417/1250000000) (-290156733/625000000) hwi hi21 (by norm_num)
  have hZ := iadd (-33081865753/10000000000) (-25861803123/10000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (66449961/2000000000) (469108313/10000000000) hwi hr21 (by norm_num)
  have g4 := imul_nx (59299202707/2000000000) (152228443797/5000000000) hw hi21 (by norm_num)
  have hZI := isub (-304124637789/10000000000) (-148013452611/5000000000) g3 g4 (by norm_num)
  have hPR2 : (59173237/80000000) ≤ PRe2 21 σ t ∧ PRe2 21 σ t ≤ (5694975459/2500000000) := PRe2_encl 21 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (8133391311/10000000000) ≤ PIm2 21 σ t ∧ PIm2 21 σ t ≤ (185828223/78125000) := PIm2_encl 21 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (59173237/80000000)^2 ≤ PRe2 21 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (8133391311/10000000000)^2 ≤ PIm2 21 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 21 σ t (39/64) (79/128) (28591/2048) (164011/1048576) (59173237/80000000) (8133391311/10000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp21.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile2 (σ t : ℝ) (h1 : (79/128) ≤ σ) (h2 : σ ≤ (5/8)) (h3 : (7141/512) ≤ t) (h4 : t ≤ (57155/4096)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (7141/512) ≤ t ∧ t ≤ (57155/4096) := ⟨h3, h4⟩
  have hM : (-49/128) ≤ σ - 1 ∧ σ - 1 ≤ (-3/8) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2719669/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (10937751/16777216) := rpow_mid 2 (by norm_num) rp79 rp80 h1 h2
  have hx2r : (2474882008185959487/256000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (3961682710495446727/409600000000000000) := imul_nn (2474882008185959487/256000000000000000) (3961682710495446727/409600000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (1774359/524288) (1776873/524288) hx2r (by norm_num)
  have hd2 := dtrig _ (867/256) (1257/524288) (by norm_num) hx2
  have hc2r : (-970688563/1000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9695221123/10000000000) := cos_encl2 _ (867/256) (isub (-970688563/1000000000) (-9695221123/10000000000) (imul_py (-4850533659/5000000000) (-1940207887/2000000000) pt0.1 hd2.1 (by norm_num)) (imul_nx (-727289/1250000000) (727289/1250000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-306255651/1250000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-240352089/1000000000) := sin_encl2 _ (867/256) (iadd (-306255651/1250000000) (-240352089/1000000000) (imul_py (-2426786537/10000000000) (-2426779561/10000000000) pt0.2 hd2.1 (by norm_num)) (imul_nx (-23258671/10000000000) (23258671/10000000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-970688563/1000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-9695221123/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-306255651/1250000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-240352089/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-791039303/1250000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-3143285791/5000000000) := imul_px (-791039303/1250000000) (-3143285791/5000000000) hp2 hc2 (by norm_num)
  have hi2 : (-1597284343/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-779245049/5000000000) := imul_px (-1597284343/10000000000) (-779245049/5000000000) hp2 hs2 (by norm_num)
  have hS2 : (458960697/1250000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (1856714209/5000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-1597284343/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-779245049/5000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (8443431/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4258109/8388608) := rpow_mid 3 (by norm_num) rp81 rp82 h1 h2
  have hx3r : (3922595176686159049/256000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (12558237071775327569/819200000000000000) := imul_nn (3922595176686159049/256000000000000000) (12558237071775327569/819200000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (361237/131072) (362219/131072) hx3r (by norm_num)
  have hd3 := dtrig _ (1413/512) (491/131072) (by norm_num) hx3
  have hc3r : (-74350499/80000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9265830587/10000000000) := cos_encl2 _ (1413/512) (isub (-74350499/80000000) (-9265830587/10000000000) (imul_py (-9279854037/10000000000) (-371191557/400000000) pt3.1 hd3.1 (by norm_num)) (imul_px (-6979169/5000000000) (6979169/5000000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (92284417/250000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (37609281/100000000) := sin_encl2 _ (1413/512) (iadd (92284417/250000000) (37609281/100000000) (imul_nn (3726139317/10000000000) (3726165463/10000000000) pt3.2 hd3.1 (by norm_num)) (imul_nx (-34762637/10000000000) (34762637/10000000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-74350499/80000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-9265830587/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (92284417/250000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (37609281/100000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-4717596307/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-2331596649/5000000000) := imul_px (-4717596307/10000000000) (-2331596649/5000000000) hp3 hc3 (by norm_num)
  have hi3 : (1857750671/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (1909070229/10000000000) := imul_nn (1857750671/10000000000) (1909070229/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (-1045910731/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-11872061/125000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (32558291/1250000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (350580131/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (1763487/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (7130765/16777216) := rpow_mid 4 (by norm_num) rp83 rp84 h1 h2
  have hx4r : (4949764016375239539/256000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (792336542098581809/40960000000000000) := imul_nn (4949764016375239539/256000000000000000) (792336542098581809/40960000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (509039/1048576) (519057/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (251/512) (5009/1048576) (by norm_num) hx4
  have hc4r : (8799633191/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (8844716779/10000000000) := cos_encl2 _ (251/512) (isub (8799633191/10000000000) (8844716779/10000000000) (imul_nn (1764424931/2000000000) (1764445063/2000000000) pt6.1 hd4.1 (by norm_num)) (imul_px (-2811433/1250000000) (2811433/1250000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (1166532407/2500000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (1187617523/2500000000) := sin_encl2 _ (251/512) (iadd (1166532407/2500000000) (1187617523/2500000000) (imul_nn (4708272999/10000000000) (4708326721/10000000000) pt6.2 hd4.1 (by norm_num)) (imul_px (-42143371/10000000000) (42143371/10000000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (8799633191/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (8844716779/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (1166532407/2500000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (1187617523/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (1849894373/5000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (939810229/2500000000) := imul_nn (1849894373/5000000000) (939810229/2500000000) hp4 hc4 (by norm_num)
  have hi4 : (490466293/2500000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (2019076697/10000000000) := imul_nn (490466293/2500000000) (2019076697/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (530775603/2000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (702369009/2500000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (4444663/20000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (592414207/2500000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (6135691/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (6213331/16777216) := rpow_mid 5 (by norm_num) rp85 rp86 h1 h2
  have hx5r : (11492996132685245547/512000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1839748477704437069/81920000000000000) := imul_nn (11492996132685245547/512000000000000000) (1839748477704437069/81920000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3772461/1048576) (3783635/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (7379/2048) (5587/1048576) (by norm_num) hx5
  have hc5r : (-561116831/625000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8930296553/10000000000) := cos_encl2 _ (7379/2048) (isub (-561116831/625000000) (-8930296553/10000000000) (imul_py (-2238536619/2500000000) (-8954019373/10000000000) pt9.1 hd5.1 (by norm_num)) (imul_nx (-1186141/500000000) (1186141/500000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-1125010341/2500000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4404559583/10000000000) := sin_encl2 _ (7379/2048) (iadd (-1125010341/2500000000) (-4404559583/10000000000) (imul_py (-2226166037/5000000000) (-4452268873/10000000000) pt9.2 hd5.1 (by norm_num)) (imul_nx (-4770929/1000000000) (4770929/1000000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-561116831/625000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-8930296553/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-1125010341/2500000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-4404559583/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-132995781/400000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-1632974749/5000000000) := imul_px (-132995781/400000000) (-1632974749/5000000000) hp5 hc5 (by norm_num)
  have hi5 : (-1666560561/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-805408257/5000000000) := imul_px (-1666560561/10000000000) (-805408257/5000000000) hp5 hs5 (by norm_num)
  have hS5 : (-67101651/1000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-228236731/5000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (555770939/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (379420157/5000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (5474887/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (5552069/16777216) := rpow_mid 6 (by norm_num) rp87 rp88 h1 h2
  have hx6r : (12794954369750871061/512000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (4096320498551214059/163840000000000000) := imul_nn (12794954369750871061/512000000000000000) (4096320498551214059/163840000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (100607/16384) (100801/16384) hx6r (by norm_num)
  have hd6 := dtrig _ (3147/512) (97/16384) (by norm_num) hx6
  have hc6r : (4949233997/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9914777763/10000000000) := cos_encl2 _ (3147/512) (isub (4949233997/5000000000) (9914777763/10000000000) (imul_nn (9906536067/10000000000) (990670969/1000000000) pt12.1 hd6.1 (by norm_num)) (imul_nx (-8068073/10000000000) (8068073/10000000000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-568563/4000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-260816009/2000000000) := sin_encl2 _ (3147/512) (iadd (-568563/4000000) (-260816009/2000000000) (imul_py (-272551143/2000000000) (-136273183/1000000000) pt12.2 hd6.1 (by norm_num)) (imul_px (-11730357/2000000000) (11730357/2000000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (4949233997/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (9914777763/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-568563/4000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-260816009/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (3230154141/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (3281088487/10000000000) := imul_nn (3230154141/10000000000) (3281088487/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (-235192553/5000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-425558739/10000000000) := imul_px (-235192553/5000000000) (-425558739/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (2559137631/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (112984601/400000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (85385833/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (13331263/400000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (2486013/8388608) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (5048195/16777216) := rpow_mid 7 (by norm_num) rp89 rp90 h1 h2
  have hx7r : (13895744374397320439/512000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (5560924728465366981/204800000000000000) := imul_nn (13895744374397320439/512000000000000000) (5560924728465366981/204800000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (2104625/1048576) (2118351/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (1031/512) (6863/1048576) (by norm_num) hx7
  have hc7r : (-543066221/1250000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2113082797/5000000000) := cos_encl2 _ (1031/512) (isub (-543066221/1250000000) (-2113082797/5000000000) (imul_py (-535674197/1250000000) (-2142650893/5000000000) pt15.1 hd7.1 (by norm_num)) (imul_px (-924003/156250000) (924003/156250000) pt15.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (4503494717/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (9063279337/10000000000) := sin_encl2 _ (1031/512) (iadd (4503494717/5000000000) (9063279337/10000000000) (imul_nn (4517518811/5000000000) (9035231149/10000000000) pt15.2 hd7.1 (by norm_num)) (imul_nx (-7012047/2500000000) (7012047/2500000000) pt15.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-543066221/1250000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-2113082797/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (4503494717/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (9063279337/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-163406383/1250000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-1252448869/10000000000) := imul_px (-163406383/1250000000) (-1252448869/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (2669273951/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (2727103319/10000000000) := imul_nn (2669273951/10000000000) (2727103319/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (1251886567/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (393041539/2500000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (344332473/1250000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (1530192447/5000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (2286959/8388608) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (4648837/16777216) := rpow_mid 8 (by norm_num) rp91 rp92 h1 h2
  have hx8r : (14849292049129032041/512000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (23770096262952390337/819200000000000000) := imul_nn (14849292049129032041/512000000000000000) (23770096262952390337/819200000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (1014349/262144) (1018035/262144) hx8r (by norm_num)
  have hd8 := dtrig _ (7939/2048) (1843/262144) (by norm_num) hx8
  have hc8r : (-7466303427/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1474368463/2000000000) := cos_encl2 _ (7939/2048) (isub (-7466303427/10000000000) (-1474368463/2000000000) (imul_py (-148383291/200000000) (-927372649/1250000000) pt18.1 hd8.1 (by norm_num)) (imul_nx (-47138877/10000000000) (47138877/10000000000) pt18.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-675708371/1000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3326298661/5000000000) := sin_encl2 _ (7939/2048) (iadd (-675708371/1000000000) (-3326298661/5000000000) (imul_py (-6704923369/10000000000) (-6704757663/10000000000) pt18.2 hd8.1 (by norm_num)) (imul_nx (-52160341/10000000000) (52160341/10000000000) pt18.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-7466303427/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-1474368463/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-675708371/1000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-3326298661/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-82754201/400000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-502440367/2500000000) := imul_px (-82754201/400000000) (-502440367/2500000000) hp8 hc8 (by norm_num)
  have hi8 : (-936167859/5000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-1813676037/10000000000) := imul_px (-936167859/5000000000) (-1813676037/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (-408484229/5000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-27349707/625000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (441162033/5000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (1246708857/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (4249307/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (1080721/4194304) := rpow_mid 9 (by norm_num) rp93 rp94 h1 h2
  have hx9r : (3922595176687815761/128000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (25116474143540515841/819200000000000000) := imul_nn (3922595176687815761/128000000000000000) (25116474143540515841/819200000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (5780307/1048576) (5796013/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (11305/2048) (7853/1048576) (by norm_num) hx9
  have hc9r : (7174545121/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (3639140221/5000000000) := cos_encl2 _ (11305/2048) (isub (7174545121/10000000000) (3639140221/5000000000) (imul_nn (144526229/200000000) (7226514113/10000000000) pt21.1 hd9.1 (by norm_num)) (imul_nx (-51766329/10000000000) (51766329/10000000000) pt21.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-6966247417/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6857811887/10000000000) := sin_encl2 _ (11305/2048) (iadd (-6966247417/10000000000) (-6857811887/10000000000) (imul_py (-276485063/400000000) (-6911932729/10000000000) pt21.2 hd9.1 (by norm_num)) (imul_px (-27060421/5000000000) (27060421/5000000000) pt21.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (7174545121/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (3639140221/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-6966247417/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-6857811887/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (908578777/5000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (1875350599/10000000000) := imul_nn (908578777/5000000000) (1875350599/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (-1794950933/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-1736935857/10000000000) := imul_px (-1794950933/10000000000) (-1736935857/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (125023637/1250000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (1437755287/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-912626867/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-490227/10000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (1989251/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (1012681/4194304) := rpow_mid 10 (by norm_num) rp95 rp96 h1 h2
  have hx10r : (1644276014906379851/51200000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (13160425099012568139/409600000000000000) := imul_nn (1644276014906379851/51200000000000000) (13160425099012568139/409600000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (366391/524288) (374473/524288) hx10r (by norm_num)
  have hd10 := dtrig _ (1447/2048) (4041/524288) (by norm_num) hx10
  have hc10r : (3777921611/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (3828072921/5000000000) := cos_encl2 _ (1447/2048) (isub (3777921611/5000000000) (3828072921/5000000000) (imul_nn (7605881567/10000000000) (7606107497/10000000000) pt24.1 hd10.1 (by norm_num)) (imul_px (-10007669/2000000000) (10007669/2000000000) pt24.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (6433264363/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (818838351/1250000000) := sin_encl2 _ (1447/2048) (iadd (6433264363/10000000000) (818838351/1250000000) (imul_nn (3245944583/5000000000) (1298416401/2000000000) pt24.2 hd10.1 (by norm_num)) (imul_px (-58624803/10000000000) (58624803/10000000000) pt24.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (3777921611/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (3828072921/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (6433264363/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (818838351/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (1791771493/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (924257449/5000000000) := imul_nn (1791771493/10000000000) (924257449/5000000000) hp10 hc10 (by norm_num)
  have hi10 : (1525566287/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (63264621/400000000) := imul_nn (1525566287/10000000000) (63264621/400000000) hp10 hs10 (by norm_num)
  have hS10 : (2791960589/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (657254037/2000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (30646971/500000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (43655541/400000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (937107/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (954829/4194304) := rpow_mid 11 (by norm_num) rp97 rp98 h1 h2
  have hx11r : (8561685071523238097/256000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (27410340863368375353/819200000000000000) := imul_nn (8561685071523238097/256000000000000000) (27410340863368375353/819200000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (2126671/1048576) (2143409/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (2085/1024) (8369/1048576) (by norm_num) hx11
  have hc11r : (-113964047/250000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4415765883/10000000000) := cos_encl2 _ (2085/1024) (isub (-113964047/250000000) (-4415765883/10000000000) (imul_py (-4487235343/10000000000) (-224354621/500000000) pt27.1 hd11.1 (by norm_num)) (imul_px (-71326537/10000000000) (71326537/10000000000) pt27.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (8900607657/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (4486260123/5000000000) := sin_encl2 _ (2085/1024) (iadd (8900607657/10000000000) (4486260123/5000000000) (imul_nn (8936421631/10000000000) (279272071/312500000) pt27.2 hd11.1 (by norm_num)) (imul_nx (-17906987/5000000000) (17906987/5000000000) pt27.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-113964047/250000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-4415765883/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (8900607657/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (4486260123/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-1037751933/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-986586837/10000000000) := imul_px (-1037751933/10000000000) (-986586837/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (1988606867/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (31915391/156250000) := imul_nn (1988606867/10000000000) (31915391/156250000) hp11 hs11 (by norm_num)
  have hS11 : (109638041/625000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (574920837/2500000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (2601546287/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (3133973549/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (443753/2097152) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (904905/4194304) := rpow_mid 12 (by norm_num) rp99 rp100 h1 h2
  have hx12r : (17744718386129416883/512000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (28404967913736835883/819200000000000000) := imul_nn (17744718386129416883/512000000000000000) (28404967913736835883/819200000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (3399193/1048576) (3416551/1048576) hx12r (by norm_num)
  have hd12 := dtrig _ (13/4) (8679/1048576) (by norm_num) hx12
  have hc12r : (-9950252007/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4966000493/5000000000) := cos_encl2 _ (13/4) (isub (-9950252007/10000000000) (-4966000493/5000000000) (imul_py (-9941296761/10000000000) (-1242619529/1250000000) pt30.1 hd12.1 (by norm_num)) (imul_nx (-4477623/5000000000) (4477623/5000000000) pt30.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-1164234857/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-249907693/2500000000) := sin_encl2 _ (13/4) (iadd (-1164234857/10000000000) (-249907693/2500000000) (imul_py (-540975673/5000000000) (-1081914283/10000000000) pt30.2 hd12.1 (by norm_num)) (imul_nx (-82283511/10000000000) (82283511/10000000000) pt30.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-9950252007/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-4966000493/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-1164234857/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-249907693/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-429345741/2000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-262698843/1250000000) := imul_px (-429345741/2000000000) (-262698843/1250000000) hp12 hc12 (by norm_num)
  have hi12 : (-50235841/2000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-211519791/10000000000) := imul_px (-50235841/2000000000) (-211519791/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (-392520049/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (49523151/2500000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (1175183541/5000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (1461226879/5000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (3376797/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (3445151/16777216) := rpow_mid 13 (by norm_num) rp101 rp102 h1 h2
  have hx13r : (18316303361626137459/512000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (2931993610515303733/81920000000000000) := imul_nn (18316303361626137459/512000000000000000) (2931993610515303733/81920000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (4569799/1048576) (4587833/1048576) hx13r (by norm_num)
  have hd13 := dtrig _ (8943/2048) (9017/1048576) (by norm_num) hx13
  have hc13r : (-433670349/1250000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-826856553/2500000000) := cos_encl2 _ (8943/2048) (isub (-433670349/1250000000) (-826856553/2500000000) (imul_py (-677691429/2000000000) (-3388331859/10000000000) pt33.1 hd13.1 (by norm_num)) (imul_nx (-80905647/10000000000) (80905647/10000000000) pt33.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-4718778917/5000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9378933373/10000000000) := sin_encl2 _ (8943/2048) (iadd (-4718778917/5000000000) (-9378933373/10000000000) (imul_py (-9408419537/10000000000) (-940807167/1000000000) pt33.2 hd13.1 (by norm_num)) (imul_nx (-29138297/10000000000) (29138297/10000000000) pt33.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-433670349/1250000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-826856553/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-4718778917/5000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-9378933373/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-712423247/10000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-665694887/10000000000) := imul_px (-712423247/10000000000) (-665694887/10000000000) hp13 hc13 (by norm_num)
  have hi13 : (-484493551/2500000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-943862023/5000000000) := imul_px (-484493551/2500000000) (-943862023/5000000000) hp13 hs13 (by norm_num)
  have hS13 : (-17264739/156250000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-467602283/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (206196439/5000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (64670607/625000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (3223959/16777216) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (3291125/16777216) := rpow_mid 14 (by norm_num) rp103 rp104 h1 h2
  have hx14r : (235568854884698239/6400000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (3770883041855279189/102400000000000000) := imul_nn (235568854884698239/6400000000000000) (3770883041855279189/102400000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (5653577/1048576) (5671863/1048576) hx14r (by norm_num)
  have hd14 := dtrig _ (2765/512) (9143/1048576) (by norm_num) hx14
  have hc14r : (125646927/200000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (6417306033/10000000000) := cos_encl2 _ (2765/512) (isub (125646927/200000000) (6417306033/10000000000) (imul_nn (793713187/1250000000) (6349946887/10000000000) pt36.1 hd14.1 (by norm_num)) (imul_nx (-33679573/5000000000) (33679573/5000000000) pt36.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-7780533027/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-383475167/500000000) := sin_encl2 _ (2765/512) (iadd (-7780533027/10000000000) (-383475167/500000000) (imul_py (-3862582509/5000000000) (-7724871349/10000000000) pt36.2 hd14.1 (by norm_num)) (imul_px (-55368009/10000000000) (55368009/10000000000) pt36.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (125646927/200000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (6417306033/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-7780533027/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-383475167/500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (1207234087/10000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (251771883/2000000000) := imul_nn (1207234087/10000000000) (251771883/2000000000) hp14 hc14 (by norm_num)
  have hi14 : (-1526278661/10000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-4605607/31250000) := imul_px (-1526278661/10000000000) (-4605607/31250000) hp14 hs14 (by norm_num)
  have hS14 : (102290791/10000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (197814283/2500000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-1113885783/10000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (-27441533/625000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (3087895/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (3153925/16777216) := rpow_mid 15 (by norm_num) rp105 rp106 h1 h2
  have hx15r : (19338186486064176211/512000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (120920788471912429/3200000000000000) := imul_nn (19338186486064176211/512000000000000000) (120920788471912429/3200000000000000) hT hL15 (by norm_num)
  have hx15 := ared 6 (73963/1048576) (92949/1048576) hx15r (by norm_num)
  have hd15 := dtrig _ (163/2048) (9493/1048576) (by norm_num) hx15
  have hc15r : (9960737643/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1246942731/1250000000) := cos_encl2 _ (163/2048) (isub (9960737643/10000000000) (1246942731/1250000000) (imul_nn (9967935491/10000000000) (1246043/1250000) pt39.1 hd15.1 (by norm_num)) (imul_px (-899731/1250000000) (899731/1250000000) pt39.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (176195033/2500000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (885304143/10000000000) := sin_encl2 _ (163/2048) (iadd (176195033/2500000000) (885304143/10000000000) (imul_nn (397512923/5000000000) (795058429/10000000000) pt39.2 hd15.1 (by norm_num)) (imul_px (-45122857/5000000000) (45122857/5000000000) pt39.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (9960737643/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (1246942731/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (176195033/2500000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (885304143/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (366660499/2000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (93764397/500000000) := imul_nn (366660499/2000000000) (93764397/500000000) hp15 hc15 (by norm_num)
  have hi15 : (8107301/625000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (166427069/10000000000) := imul_nn (8107301/625000000) (166427069/10000000000) hp15 hs15 (by norm_num)
  have hS15 : (967796643/5000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (166659067/625000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-984168967/10000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-272637459/10000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (1482909/8388608) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (1515383/8388608) := rpow_mid 16 (by norm_num) rp107 rp108 h1 h2
  have hx16r : (9899528032753785361/256000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (7923365420983291839/204800000000000000) := imul_nn (9899528032753785361/256000000000000000) (7923365420983291839/204800000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (127239/131072) (129657/131072) hx16r (by norm_num)
  have hd16 := dtrig _ (2007/2048) (1209/131072) (by norm_num) hx16
  have hc16r : (2746773573/5000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (5646991233/10000000000) := cos_encl2 _ (2007/2048) (isub (2746773573/5000000000) (5646991233/10000000000) (imul_nn (1114030141/2000000000) (2785193837/5000000000) pt42.1 hd16.1 (by norm_num)) (imul_px (-76603559/10000000000) (76603559/10000000000) pt42.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (515820669/625000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (8356245821/10000000000) := sin_encl2 _ (2007/2048) (iadd (515820669/625000000) (8356245821/10000000000) (imul_nn (1660902323/2000000000) (830486491/1000000000) pt42.2 hd16.1 (by norm_num)) (imul_px (-51380911/10000000000) (51380911/10000000000) pt42.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (2746773573/5000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (5646991233/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (515820669/625000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (8356245821/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (60695637/625000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (1020116153/10000000000) := imul_nn (60695637/625000000) (1020116153/10000000000) hp16 hc16 (by norm_num)
  have hi16 : (1458959793/10000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (754768423/5000000000) := imul_nn (1458959793/10000000000) (754768423/5000000000) hp16 hs16 (by norm_num)
  have hS16 : (1453361739/5000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (147466449/400000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (237395413/5000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (1236899387/10000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (2855545/16777216) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (729865/4194304) := rpow_mid 17 (by norm_num) rp109 rp110 h1 h2
  have hx17r : (5057994122474681479/128000000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (32386461735916835841/819200000000000000) := imul_nn (5057994122474681479/128000000000000000) (32386461735916835841/819200000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (238055/131072) (240537/131072) hx17r (by norm_num)
  have hd17 := dtrig _ (3739/2048) (1241/131072) (by norm_num) hx17
  have hc17r : (-2612985009/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1214814183/5000000000) := cos_encl2 _ (3739/2048) (isub (-2612985009/10000000000) (-1214814183/5000000000) (imul_py (-504272639/2000000000) (-126062509/500000000) pt45.1 hd17.1 (by norm_num)) (imul_px (-45810907/5000000000) (45810907/5000000000) pt45.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (2413152763/2500000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (388031589/400000000) := sin_encl2 _ (3739/2048) (iadd (2413152763/2500000000) (388031589/400000000) (imul_nn (9676483517/10000000000) (483845863/500000000) pt45.2 hd17.1 (by norm_num)) (imul_nx (-4774493/2000000000) (4774493/2000000000) pt45.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (-2612985009/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-1214814183/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (2413152763/2500000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (388031589/400000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (-56836793/1250000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-413531847/10000000000) := imul_px (-56836793/1250000000) (-413531847/10000000000) hp17 hc17 (by norm_num)
  have hi17 : (1642910553/10000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (1688067173/10000000000) := imul_nn (1642910553/10000000000) (1688067173/10000000000) hp17 hs17 (by norm_num)
  have hS17 : (1226014567/5000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (1636564689/5000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (2117701379/10000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (18281041/62500000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (1377667/8388608) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (2818265/16777216) := rpow_mid 18 (by norm_num) rp111 rp112 h1 h2
  have hx18r : (2580018090391224323/64000000000000000) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (1651991978226064643/40960000000000000) := imul_nn (2580018090391224323/64000000000000000) (1651991978226064643/40960000000000000) hT hL18 (by norm_num)
  have hx18 := ared 6 (2740309/1048576) (2760619/1048576) hx18r (by norm_num)
  have hd18 := dtrig _ (1343/512) (10155/1048576) (by norm_num) hx18
  have hc18r : (-1746681351/2000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-172740053/200000000) := cos_encl2 _ (1343/512) (isub (-1746681351/2000000000) (-172740053/200000000) (imul_py (-2171352089/2500000000) (-8685001049/10000000000) pt48.1 hd18.1 (by norm_num)) (imul_px (-47998399/10000000000) (47998399/10000000000) pt48.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18r : (76122333/156250000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (5040290499/10000000000) := sin_encl2 _ (1343/512) (iadd (76122333/156250000) (5040290499/10000000000) (imul_nn (2477971847/5000000000) (4956176117/10000000000) pt48.2 hd18.1 (by norm_num)) (imul_nx (-42057191/5000000000) (42057191/5000000000) pt48.1 hd18.2 (by norm_num)) (by norm_num))
  have hc18 : (-1746681351/2000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-172740053/200000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc18r; exact hc18r
  have hs18 : (76122333/156250000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (5040290499/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs18r; exact hs18r
  have hr18 : (-183381547/1250000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-354615257/2500000000) := imul_px (-183381547/1250000000) (-354615257/2500000000) hp18 hc18 (by norm_num)
  have hi18 : (800103959/10000000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (846676487/10000000000) := imul_nn (800103959/10000000000) (846676487/10000000000) hp18 hs18 (by norm_num)
  have hS18 : (492488379/5000000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (37093367/200000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (1458902669/5000000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (3771643047/10000000000) := SI_step 17 hI17 hi18 (by norm_num)
  have e1 := imul_py (-177497557/2500000000) (-92341571/2500000000) hM hS18 (by norm_num)
  have e2 := imul_nn (40695406091/10000000000) (2105158773/400000000) hT hI18 (by norm_num)
  have e3 := icmul (-1650433923/625000000) (-3191537313/1250000000) (((18:ℕ)):ℝ) (by positivity) hr18 (by norm_num)
  have hPR : (2715694619/2000000000) ≤ PRe 18 σ t ∧ PRe 18 σ t ≤ (26727304537/10000000000) := iadd (2715694619/2000000000) (26727304537/10000000000) (iadd (39985415863/10000000000) (52259603041/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (6868866239/5000000000) (25879777721/10000000000) hT hS18 (by norm_num)
  have f2 := imul_py (-180479013/1250000000) (-1094177001/10000000000) hM hI18 (by norm_num)
  have f3 := icmul (7200935631/5000000000) (7620088383/5000000000) (((18:ℕ)):ℝ) (by positivity) hi18 (by norm_num)
  have hPI : (-408267287/10000000000) ≤ PIm 18 σ t ∧ PIm 18 σ t ≤ (12921738563/10000000000) := isub (-408267287/10000000000) (12921738563/10000000000) (isub (14831909479/10000000000) (1092944393/400000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (79/128) ≤ σ ∧ σ ≤ (5/8) := ⟨h1, h2⟩
  have h2s : (15/64) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/4) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (106384577/2000000000) (140401497/2500000000) hM hr18 (by norm_num)
  have u2 := imul_nn (11159262443/10000000000) (11814402983/10000000000) hT hi18 (by norm_num)
  have hY := iadd (730699083/625000000) (12376008971/10000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-10235519843/5000000000) (-154559787/78125000) hT hr18 (by norm_num)
  have v2 := imul_py (-324118343/10000000000) (-37504873/1250000000) hM hi18 (by norm_num)
  have hYI := isub (-10085500351/5000000000) (-19459534393/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-245/1024) (-237/1024) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-974746973813/5000000000) (-486894159317/2500000000) hm hsq (by norm_num)
  have hwi := imul_nn (255382061/78125000) (6976928711/2000000000) hT h2s (by norm_num)
  have g1 := imul_nx (2762561559/100000000) (286000972787/10000000000) hw hr18 (by norm_num)
  have g2 := imul_nn (523090427/2000000000) (1476800373/5000000000) hwi hi18 (by norm_num)
  have hZ := iadd (55774321607/2000000000) (288954573533/10000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-2558879961/5000000000) (-4636793609/10000000000) hwi hr18 (by norm_num)
  have g4 := imul_py (-165059068701/10000000000) (-155826377793/10000000000) hw hi18 (by norm_num)
  have hZI := isub (150708617871/10000000000) (40105568773/2500000000) g3 g4 (by norm_num)
  have hPR2 : (2170385217/2500000000) ≤ PRe2 18 σ t ∧ PRe2 18 σ t ≤ (22219464529/10000000000) := PRe2_encl 18 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (10019224991/10000000000) ≤ PIm2 18 σ t ∧ PIm2 18 σ t ≤ (23749934633/10000000000) := PIm2_encl 18 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (2170385217/2500000000)^2 ≤ PRe2 18 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (10019224991/10000000000)^2 ≤ PIm2 18 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 18 σ t (79/128) (5/8) (57155/4096) (2818265/16777216) (2170385217/2500000000) (10019224991/10000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp18.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile3 (σ t : ℝ) (h1 : (79/128) ≤ σ) (h2 : σ ≤ (5/8)) (h3 : (57155/4096) ≤ t) (h4 : t ≤ (28591/2048)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (57155/4096) ≤ t ∧ t ≤ (28591/2048) := ⟨h3, h4⟩
  have hM : (-49/128) ≤ σ - 1 ∧ σ - 1 ≤ (-3/8) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2719669/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (10937751/16777216) := rpow_mid 2 (by norm_num) rp79 rp80 h1 h2
  have hx2r : (3961682710485044517/409600000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (9908885519707402447/1024000000000000000) := imul_nn (3961682710485044517/409600000000000000) (9908885519707402447/1024000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (3553377/1048576) (3558303/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (6945/2048) (2463/1048576) (by norm_num) hx2
  have hc2r : (-9696109451/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1936896399/2000000000) := cos_encl2 _ (6945/2048) (isub (-9696109451/10000000000) (-1936896399/2000000000) (imul_py (-969030909/1000000000) (-2422570589/2500000000) pt57.1 hd2.1 (by norm_num)) (imul_nx (-5800361/10000000000) (5800361/10000000000) pt57.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-2492156177/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2446626231/10000000000) := sin_encl2 _ (6945/2048) (iadd (-2492156177/10000000000) (-2446626231/10000000000) (imul_py (-2469394611/10000000000) (-2469387797/10000000000) pt57.2 hd2.1 (by norm_num)) (imul_nx (-11380783/5000000000) (11380783/5000000000) pt57.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-9696109451/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-1936896399/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-2492156177/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-2446626231/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-3160644497/5000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-6279608121/10000000000) := imul_px (-3160644497/5000000000) (-6279608121/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (-8123691/50000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-1586440447/10000000000) := imul_px (-8123691/50000000) (-1586440447/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (1839355503/5000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (3720391879/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-8123691/50000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-1586440447/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (8443431/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4258109/8388608) := rpow_mid 3 (by norm_num) rp81 rp82 h1 h2
  have hx3r : (6279118535877255859/409600000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (31410423945335350409/2048000000000000000) := imul_nn (6279118535877255859/409600000000000000) (31410423945335350409/2048000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (1448831/524288) (1452673/524288) hx3r (by norm_num)
  have hd3 := dtrig _ (5667/2048) (1921/524288) (by norm_num) hx3
  have hc3r : (-4660149737/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2323357583/2500000000) := cos_encl2 _ (5667/2048) (isub (-4660149737/5000000000) (-2323357583/2500000000) (imul_py (-465344807/500000000) (-4653416833/5000000000) pt58.1 hd3.1 (by norm_num)) (imul_px (-6701667/5000000000) (6701667/5000000000) pt58.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (1811986633/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (3692199071/10000000000) := sin_encl2 _ (5667/2048) (iadd (1811986633/5000000000) (3692199071/10000000000) (imul_nn (365807389/1000000000) (3658098447/10000000000) pt58.2 hd3.1 (by norm_num)) (imul_nx (-2131289/625000000) (2131289/625000000) pt58.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-4660149737/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-2323357583/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (1811986633/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (3692199071/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-4731041321/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-2338541679/5000000000) := imul_px (-4731041321/10000000000) (-2338541679/5000000000) hp3 hc3 (by norm_num)
  have hi3 : (182382871/1000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (1874182951/10000000000) := imul_nn (182382871/1000000000) (1874182951/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (-210466063/2000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-956691479/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (19909051/1000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (35967813/1250000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (1763487/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (7130765/16777216) := rpow_mid 4 (by norm_num) rp83 rp84 h1 h2
  have hx4r : (7923365420975404449/409600000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1981777103940211049/102400000000000000) := imul_nn (7923365420975404449/409600000000000000) (1981777103940211049/102400000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (259159/524288) (264105/524288) hx4r (by norm_num)
  have hd4 := dtrig _ (511/1024) (2473/524288) (by norm_num) hx4
  have hc4r : (1094729023/1250000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (550192299/625000000) := cos_encl2 _ (511/1024) (isub (1094729023/1250000000) (550192299/625000000) (imul_nn (2195101411/2500000000) (2195125831/2500000000) pt59.1 hd4.1 (by norm_num)) (imul_px (-1128673/500000000) (1128673/500000000) pt59.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (4744213199/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4827099481/10000000000) := sin_encl2 _ (511/1024) (iadd (4744213199/10000000000) (4827099481/10000000000) (imul_nn (119640743/250000000) (59821037/125000000) pt59.2 hd4.1 (by norm_num)) (imul_px (-41416521/10000000000) (41416521/10000000000) pt59.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (1094729023/1250000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (550192299/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (4744213199/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (4827099481/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (3682213593/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (1870771403/5000000000) := imul_nn (3682213593/10000000000) (1870771403/5000000000) hp4 hc4 (by norm_num)
  have hi4 : (997347629/5000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (410329247/2000000000) := imul_nn (997347629/5000000000) (410329247/2000000000) hp4 hs4 (by norm_num)
  have hS4 : (1314941639/5000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (2784851327/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (274223221/1250000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (2339388739/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (6135691/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (6213331/16777216) := rpow_mid 5 (by norm_num) rp85 rp86 h1 h2
  have hx5r : (18397484777023531977/819200000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (4601543935442879909/204800000000000000) := imul_nn (18397484777023531977/819200000000000000) (4601543935442879909/204800000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (1891793/524288) (1897519/524288) hx5r (by norm_num)
  have hd5 := dtrig _ (7401/2048) (2863/524288) (by norm_num) hx5
  have hc5r : (-8930639849/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1776166667/2000000000) := cos_encl2 _ (7401/2048) (isub (-8930639849/10000000000) (-1776166667/2000000000) (imul_py (-1781160597/2000000000) (-8905670199/10000000000) pt60.1 hd5.1 (by norm_num)) (imul_nx (-97019/39062500) (97019/39062500) pt60.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-2298446363/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4499560377/10000000000) := sin_encl2 _ (7401/2048) (iadd (-2298446363/5000000000) (-4499560377/10000000000) (imul_py (-4548260459/10000000000) (-1137048161/2500000000) pt60.2 hd5.1 (by norm_num)) (imul_nx (-48632267/10000000000) (48632267/10000000000) pt60.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-8930639849/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-1776166667/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-2298446363/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-4499560377/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-3307403411/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-405982503/1250000000) := imul_px (-3307403411/10000000000) (-405982503/1250000000) hp5 hc5 (by norm_num)
  have hi5 : (-1702428823/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-822779897/5000000000) := imul_px (-1702428823/10000000000) (-822779897/5000000000) hp5 hs5 (by norm_num)
  have hS5 : (-677520133/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-463008697/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (98271389/2000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (138765789/2000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (5474887/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (5552069/16777216) := rpow_mid 6 (by norm_num) rp87 rp88 h1 h2
  have hx6r : (20481602492735220151/819200000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (10245638996944953299/409600000000000000) := imul_nn (20481602492735220151/819200000000000000) (10245638996944953299/409600000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (201595/32768) (201989/32768) hx6r (by norm_num)
  have hd6 := dtrig _ (3153/512) (197/32768) (by norm_num) hx6
  have hc6r : (247858131/250000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4964746611/5000000000) := cos_encl2 _ (3153/512) (isub (247858131/250000000) (4964746611/5000000000) (imul_nn (1240227447/1250000000) (4960999443/5000000000) pt61.1 hd6.1 (by norm_num)) (imul_nx (-117099/156250000) (117099/156250000) pt61.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-326555309/2500000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1186897327/10000000000) := sin_encl2 _ (3153/512) (iadd (-326555309/2500000000) (-1186897327/10000000000) (imul_py (-623285273/5000000000) (-1246548017/10000000000) pt61.2 hd6.1 (by norm_num)) (imul_px (-5965069/1000000000) (5965069/1000000000) pt61.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (247858131/250000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (4964746611/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-326555309/2500000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-1186897327/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (647065763/2000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (3285958261/10000000000) := imul_nn (647065763/2000000000) (3285958261/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (-432266619/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-77463731/2000000000) := imul_px (-432266619/10000000000) (-77463731/2000000000) hp6 hs6 (by norm_num)
  have hS6 : (1278904341/5000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (705737391/2500000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (29545163/5000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (30651029/1000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (2486013/8388608) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (5048195/16777216) := rpow_mid 7 (by norm_num) rp89 rp90 h1 h2
  have hx7r : (22243698913840606349/819200000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (13908879267916482141/512000000000000000) := imul_nn (22243698913840606349/819200000000000000) (13908879267916482141/512000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (1059171/524288) (1066141/524288) hx7r (by norm_num)
  have hd7 := dtrig _ (4151/2048) (3485/524288) (by norm_num) hx7
  have hc7r : (-4463811957/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4344359807/10000000000) := cos_encl2 _ (4151/2048) (isub (-4463811957/10000000000) (-4344359807/10000000000) (imul_py (-4404134531/10000000000) (-4404037233/10000000000) pt62.1 hd7.1 (by norm_num)) (imul_px (-29838713/5000000000) (29838713/5000000000) pt62.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (1789695521/2000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (4503612741/5000000000) := sin_encl2 _ (4151/2048) (iadd (1789695521/2000000000) (4503612741/5000000000) (imul_nn (2244438093/2500000000) (1795590143/2000000000) pt62.2 hd7.1 (by norm_num)) (imul_nx (-29274767/10000000000) (29274767/10000000000) pt62.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-4463811957/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-4344359807/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (1789695521/2000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (4503612741/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-671571291/5000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-257495283/2000000000) := imul_px (-671571291/5000000000) (-257495283/2000000000) hp7 hc7 (by norm_num)
  have hi7 : (2651933629/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (1355118473/5000000000) := imul_nn (2651933629/10000000000) (1355118473/5000000000) hp7 hs7 (by norm_num)
  have hS7 : (12146661/100000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (1535473149/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (542204791/2000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (754186809/2500000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (2286959/8388608) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (4648837/16777216) := rpow_mid 8 (by norm_num) rp91 rp92 h1 h2
  have hx8r : (23770096262931517331/819200000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (59453313118193665657/2048000000000000000) := imul_nn (23770096262931517331/819200000000000000) (59453313118193665657/2048000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (4071695/1048576) (4086513/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (7967/2048) (7409/1048576) (by norm_num) hx8
  have hc8r : (-7374892873/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1819633631/2500000000) := cos_encl2 _ (7967/2048) (isub (-7374892873/10000000000) (-1819633631/2500000000) (imul_py (-7326805147/10000000000) (-29306489/40000000) pt63.1 hd8.1 (by norm_num)) (imul_nx (-24043863/5000000000) (24043863/5000000000) pt63.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-685749701/1000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3376894017/5000000000) := sin_encl2 _ (7967/2048) (iadd (-685749701/1000000000) (-3376894017/5000000000) (imul_py (-6805727467/10000000000) (-6805557577/10000000000) pt63.2 hd8.1 (by norm_num)) (imul_nx (-51769543/10000000000) (51769543/10000000000) pt63.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-7374892873/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-1819633631/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-685749701/1000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-3376894017/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-2043525867/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-1984323267/10000000000) := imul_px (-2043525867/10000000000) (-1984323267/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (-475039867/2500000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-1841263333/10000000000) := imul_px (-475039867/2500000000) (-1841263333/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (-828859767/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-224425059/5000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (810864487/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (1175483903/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (4249307/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (1080721/4194304) := rpow_mid 9 (by norm_num) rp93 rp94 h1 h2
  have hx9r : (6279118535879907851/204800000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (62820847890645340601/2048000000000000000) := imul_nn (6279118535879907851/204800000000000000) (62820847890645340601/2048000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (5795325/1048576) (5810691/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (5667/1024) (7683/1048576) (by norm_num) hx9
  have hc9r : (5682481/7812500) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (7373554033/10000000000) := cos_encl2 _ (5667/1024) (isub (5682481/7812500) (7373554033/10000000000) (imul_nn (7323466561/10000000000) (457728947/625000000) pt64.1 hd9.1 (by norm_num)) (imul_nx (-49890881/10000000000) (49890881/10000000000) pt64.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-6862769527/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3377632309/5000000000) := sin_encl2 _ (5667/1024) (iadd (-6862769527/10000000000) (-3377632309/5000000000) (imul_py (-3404554231/5000000000) (-6808925683/10000000000) pt64.2 hd9.1 (by norm_num)) (imul_px (-10732213/2000000000) (10732213/2000000000) pt64.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (5682481/7812500) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (7373554033/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-6862769527/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-3377632309/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (1842239859/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (189989917/1000000000) := imul_nn (1842239859/10000000000) (189989917/1000000000) hp9 hc9 (by norm_num)
  have hi9 : (-1768288409/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-342192569/2000000000) := imul_px (-1768288409/10000000000) (-342192569/2000000000) hp9 hs9 (by norm_num)
  have hS9 : (253345023/2500000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (362762263/2500000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-478711961/5000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-267739471/5000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (1989251/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (1012681/4194304) := rpow_mid 10 (by norm_num) rp95 rp96 h1 h2
  have hx10r : (2632085019800424041/81920000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (32916605196909136179/1024000000000000000) := imul_nn (2632085019800424041/81920000000000000) (32916605196909136179/1024000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (374349/524288) (382387/524288) hx10r (by norm_num)
  have hd10 := dtrig _ (739/1024) (4019/524288) (by norm_num) hx10
  have hc10r : (7456107779/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (7557613837/10000000000) := cos_encl2 _ (739/1024) (isub (7456107779/10000000000) (7557613837/10000000000) (imul_nn (3753375263/5000000000) (750697109/1000000000) pt65.1 hd10.1 (by norm_num)) (imul_px (-50642747/10000000000) (50642747/10000000000) pt65.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (6548725599/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (6664011093/10000000000) := sin_encl2 _ (739/1024) (iadd (6548725599/10000000000) (6664011093/10000000000) (imul_nn (6606271293/10000000000) (6606465399/10000000000) pt65.2 hd10.1 (by norm_num)) (imul_px (-28772847/5000000000) (28772847/5000000000) pt65.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (7456107779/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (7557613837/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (6548725599/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (6664011093/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (176812051/1000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (1824725137/10000000000) := imul_nn (176812051/1000000000) (1824725137/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (1552946441/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (804485967/5000000000) := imul_nn (1552946441/10000000000) (804485967/5000000000) hp10 hs10 (by norm_num)
  have hS10 : (1390750301/5000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (3275774189/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (595522519/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (1048333/9765625) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (937107/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (954829/4194304) := rpow_mid 11 (by norm_num) rp97 rp98 h1 h2
  have hx11r : (13705170431673734027/409600000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (68558223744603728433/2048000000000000000) := imul_nn (13705170431673734027/409600000000000000) (68558223744603728433/2048000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (2143017/1048576) (2159831/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (2101/1024) (8407/1048576) (by norm_num) hx11
  have hc11r : (-4697397493/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4555089713/10000000000) := cos_encl2 _ (2101/1024) (isub (-4697397493/10000000000) (-4555089713/10000000000) (imul_py (-92526359/200000000) (-578271157/1250000000) pt66.1 hd11.1 (by norm_num)) (imul_px (-71079543/10000000000) (71079543/10000000000) pt66.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (1765625711/2000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (4451298439/5000000000) := sin_encl2 _ (2101/1024) (iadd (1765625711/2000000000) (4451298439/5000000000) (imul_nn (1773044049/2000000000) (2216376297/2500000000) pt66.2 hd11.1 (by norm_num)) (imul_nx (-3709169/1000000000) (3709169/1000000000) pt66.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-4697397493/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-4555089713/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (1765625711/2000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (4451298439/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-534678859/5000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-203543017/2000000000) := imul_px (-534678859/5000000000) (-203543017/2000000000) hp11 hc11 (by norm_num)
  have hi11 : (1972413317/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (2026667041/10000000000) := imul_nn (1972413317/10000000000) (2026667041/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (428035721/2500000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (70564347/312500000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (641983959/2500000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (3100160033/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (443753/2097152) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (904905/4194304) := rpow_mid 12 (by norm_num) rp99 rp100 h1 h2
  have hx12r : (28404967913715917153/819200000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (71045966024114239763/2048000000000000000) := imul_nn (28404967913715917153/819200000000000000) (71045966024114239763/2048000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (3415981/1048576) (3433555/1048576) hx12r (by norm_num)
  have hd12 := dtrig _ (6689/2048) (8787/1048576) (by norm_num) hx12
  have hc12r : (-4966490497/5000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1238977123/1250000000) := cos_encl2 _ (6689/2048) (isub (-4966490497/5000000000) (-1238977123/1250000000) (imul_py (-9922573189/10000000000) (-9922224789/10000000000) pt67.1 hd12.1 (by norm_num)) (imul_nx (-2081561/2000000000) (2081561/2000000000) pt67.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-1325141401/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1158796729/10000000000) := sin_encl2 _ (6689/2048) (iadd (-1325141401/10000000000) (-1158796729/10000000000) (imul_py (-124199087/1000000000) (-62097363/500000000) pt67.2 hd12.1 (by norm_num)) (imul_nx (-83150531/10000000000) (83150531/10000000000) pt67.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-4966490497/5000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-1238977123/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-1325141401/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-1158796729/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-42860051/200000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-2097319851/10000000000) := imul_px (-42860051/200000000) (-2097319851/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (-11435767/400000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-1915617/78125000) := imul_px (-11435767/400000000) (-1915617/78125000) hp12 hs12 (by norm_num)
  have hS12 : (-215429833/5000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (160739253/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (2282041661/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (2854961057/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (3376797/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (3445151/16777216) := rpow_mid 13 (by norm_num) rp101 rp102 h1 h2
  have hx13r : (29319936105132107169/819200000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (7333446707920833613/204800000000000000) := imul_nn (29319936105132107169/819200000000000000) (7333446707920833613/204800000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (1146795/262144) (1151317/262144) hx13r (by norm_num)
  have hd13 := dtrig _ (8977/2048) (2261/262144) (by norm_num) hx13
  have hc13r : (-3313424807/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-630012163/2000000000) := cos_encl2 _ (8977/2048) (isub (-3313424807/10000000000) (-630012163/2000000000) (imul_py (-807950729/2500000000) (-1615841353/5000000000) pt68.1 hd13.1 (by norm_num)) (imul_nx (-81621891/10000000000) (81621891/10000000000) pt68.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-9491248529/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4717573867/5000000000) := sin_encl2 _ (8977/2048) (iadd (-9491248529/10000000000) (-4717573867/5000000000) (imul_py (-946337413/1000000000) (-9463022133/10000000000) pt68.2 hd13.1 (by norm_num)) (imul_nx (-27874399/10000000000) (27874399/10000000000) pt68.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-3313424807/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-630012163/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-9491248529/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-4717573867/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-680401849/10000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-126804303/2000000000) := imul_px (-680401849/10000000000) (-126804303/2000000000) hp13 hc13 (by norm_num)
  have hi13 : (-1948999427/10000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-1899038467/10000000000) := imul_px (-1948999427/10000000000) (-1899038467/10000000000) hp13 hs13 (by norm_num)
  have hS13 : (-222252303/2000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-236641131/5000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (166521117/5000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (95592259/1000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (3223959/16777216) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (3291125/16777216) := rpow_mid 14 (by norm_num) rp103 rp104 h1 h2
  have hx14r : (377088304185266149/10240000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (9431661013881925229/256000000000000000) := imul_nn (377088304185266149/10240000000000000) (9431661013881925229/256000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (1417963/262144) (1422613/262144) hx14r (by norm_num)
  have hd14 := dtrig _ (1387/256) (2325/262144) (by norm_num) hx14
  have hc14r : (3208491223/5000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (3276134049/5000000000) := cos_encl2 _ (1387/256) (isub (3208491223/5000000000) (3276134049/5000000000) (imul_nn (1296899549/2000000000) (6484752799/10000000000) pt69.1 hd14.1 (by norm_num)) (imul_nx (-67515299/10000000000) (67515299/10000000000) pt69.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-3834935759/5000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1888635837/2500000000) := sin_encl2 _ (1387/256) (iadd (-3834935759/5000000000) (-1888635837/2500000000) (imul_py (-1522471427/2000000000) (-7612057731/10000000000) pt69.2 hd14.1 (by norm_num)) (imul_px (-57514383/10000000000) (57514383/10000000000) pt69.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (3208491223/5000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (3276134049/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-3834935759/5000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-1888635837/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (616553077/5000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (1285334429/10000000000) := imul_nn (616553077/5000000000) (1285334429/10000000000) hp14 hc14 (by norm_num)
  have hi14 : (-752285299/5000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-1451703191/10000000000) := imul_px (-752285299/5000000000) (-1451703191/10000000000) hp14 hs14 (by norm_num)
  have hS14 : (121844639/10000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (812052167/10000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-292882091/2500000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (-495780601/10000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (3087895/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (3153925/16777216) := rpow_mid 15 (by norm_num) rp105 rp106 h1 h2
  have hx15r : (30955721848788628801/819200000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (302444778514604869/8000000000000000) := imul_nn (30955721848788628801/819200000000000000) (302444778514604869/8000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 6 (92935/1048576) (111865/1048576) hx15r (by norm_num)
  have hd15 := dtrig _ (25/256) (9465/1048576) (by norm_num) hx15
  have hc15r : (9943147753/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (2490288783/2500000000) := cos_encl2 _ (25/256) (isub (9943147753/10000000000) (2490288783/2500000000) (imul_nn (9951948717/10000000000) (1244044271/1250000000) pt70.1 hd15.1 (by norm_num)) (imul_px (-2200241/2500000000) (2200241/2500000000) pt70.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (177027223/2000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (532423117/5000000000) := sin_encl2 _ (25/256) (iadd (177027223/2000000000) (532423117/5000000000) (imul_nn (974971313/10000000000) (243752759/2500000000) pt70.2 hd15.1 (by norm_num)) (imul_px (-44917599/5000000000) (44917599/5000000000) pt70.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (9943147753/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (2490288783/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (177027223/2000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (532423117/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (73202601/400000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (936291701/5000000000) := imul_nn (73202601/400000000) (936291701/5000000000) hp15 hc15 (by norm_num)
  have hi15 : (32582371/2000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (200178931/10000000000) := imul_nn (32582371/2000000000) (200178931/10000000000) hp15 hs15 (by norm_num)
  have hS15 : (60997177/312500000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (2684635569/10000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-1008616509/10000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-29560167/1000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (1482909/8388608) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (1515383/8388608) := rpow_mid 16 (by norm_num) rp107 rp108 h1 h2
  have hx16r : (15846730841956101451/409600000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (19817771039395791879/512000000000000000) := imul_nn (15846730841956101451/409600000000000000) (19817771039395791879/512000000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (518621/524288) (528419/524288) hx16r (by norm_num)
  have hd16 := dtrig _ (2045/2048) (4899/524288) (by norm_num) hx16
  have hc16r : (5336553219/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (5493897353/10000000000) := cos_encl2 _ (2045/2048) (isub (5336553219/10000000000) (5493897353/10000000000) (imul_nn (5415107079/10000000000) (5415343493/10000000000) pt71.1 hd16.1 (by norm_num)) (imul_px (-3927693/500000000) (3927693/500000000) pt71.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (8355817713/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (2114346939/2500000000) := sin_encl2 _ (2045/2048) (iadd (8355817713/10000000000) (2114346939/2500000000) (imul_nn (840641923/1000000000) (8406786239/10000000000) pt71.2 hd16.1 (by norm_num)) (imul_px (-50601517/10000000000) (50601517/10000000000) pt71.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (5336553219/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (5493897353/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (8355817713/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (2114346939/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (943377351/10000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (992460091/10000000000) := imul_nn (943377351/10000000000) (992460091/10000000000) hp16 hc16 (by norm_num)
  have hi16 : (738556223/5000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (1527807907/10000000000) := imul_nn (738556223/5000000000) (1527807907/10000000000) hp16 hs16 (by norm_num)
  have hS16 : (579057403/2000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (183854783/500000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (468495937/10000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (1232206237/10000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (2855545/16777216) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (729865/4194304) := rpow_mid 17 (by norm_num) rp109 rp110 h1 h2
  have hx17r : (8096615433973964989/204800000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (81004402719936860601/2048000000000000000) := imul_nn (8096615433973964989/204800000000000000) (81004402719936860601/2048000000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (962141/524288) (972195/524288) hx17r (by norm_num)
  have hd17 := dtrig _ (1889/1024) (5027/524288) (by norm_num) hx17
  have hc17r : (-2797479591/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-653185083/2500000000) := cos_encl2 _ (1889/1024) (isub (-2797479591/10000000000) (-653185083/2500000000) (imul_py (-2705172137/10000000000) (-1352523893/5000000000) pt72.1 hd17.1 (by norm_num)) (imul_px (-46153727/5000000000) (46153727/5000000000) pt72.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (4800385501/5000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (386123569/400000000) := sin_encl2 _ (1889/1024) (iadd (4800385501/5000000000) (386123569/400000000) (imul_nn (4813354423/5000000000) (9627151381/10000000000) pt72.2 hd17.1 (by norm_num)) (imul_nx (-6484461/2500000000) (6484461/2500000000) pt72.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (-2797479591/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-653185083/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (4800385501/5000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (386123569/400000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (-486798869/10000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-44469819/1000000000) := imul_px (-486798869/10000000000) (-44469819/1000000000) hp17 hc17 (by norm_num)
  have hi17 : (817043591/5000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (209970831/1250000000) := imul_nn (817043591/5000000000) (209970831/1250000000) hp17 hs17 (by norm_num)
  have hS17 : (1204244073/5000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (323239747/1000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (2102583119/10000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (582394577/2000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (1377667/8388608) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (2818265/16777216) := rpow_mid 18 (by norm_num) rp111 rp112 h1 h2
  have hx18r : (4129979945562538193/102400000000000000) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (4131930946501742123/102400000000000000) := imul_nn (4129979945562538193/102400000000000000) (4131930946501742123/102400000000000000) hT hL18 (by norm_num)
  have hx18 := ared 6 (1380133/524288) (1390299/524288) hx18r (by norm_num)
  have hd18 := dtrig _ (5411/2048) (5083/524288) (by norm_num) hx18
  have hc18r : (-2206161611/2500000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8731357387/10000000000) := cos_encl2 _ (5411/2048) (isub (-2206161611/2500000000) (-8731357387/10000000000) (imul_py (-8778208191/10000000000) (-219444891/250000000) pt73.1 hd18.1 (by norm_num)) (imul_px (-46438253/10000000000) (46438253/10000000000) pt73.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18r : (4704561233/10000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (974999347/2000000000) := sin_encl2 _ (5411/2048) (iadd (4704561233/10000000000) (974999347/2000000000) (imul_nn (1197416607/2500000000) (239494577/500000000) pt73.2 hd18.1 (by norm_num)) (imul_nx (-17021039/2000000000) (17021039/2000000000) pt73.1 hd18.2 (by norm_num)) (by norm_num))
  have hc18 : (-2206161611/2500000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-8731357387/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc18r; exact hc18r
  have hs18 : (4704561233/10000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (974999347/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs18r; exact hs18r
  have hr18 : (-1482378973/10000000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-1433956973/10000000000) := imul_px (-1482378973/10000000000) (-1433956973/10000000000) hp18 hc18 (by norm_num)
  have hi18 : (193158351/2500000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (818910163/10000000000) := imul_nn (193158351/2500000000) (818910163/10000000000) hp18 hs18 (by norm_num)
  have hS18 : (926109173/10000000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (1798440497/10000000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (2875216523/10000000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (466360381/1250000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (2663781/16777216) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (681443/4194304) := rpow_mid 19 (by norm_num) rp113 rp114 h1 h2
  have hx19r : (33657881970840819069/819200000000000000) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (10523056856671662947/256000000000000000) := imul_nn (33657881970840819069/819200000000000000) (10523056856671662947/256000000000000000) hT hL19 (by norm_num)
  have hx19 := ared 6 (887925/262144) (893067/262144) hx19r (by norm_num)
  have hd19 := dtrig _ (6957/2048) (2571/262144) (by norm_num) hx19
  have hc19r : (-9700448969/10000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4825216561/5000000000) := cos_encl2 _ (6957/2048) (isub (-9700448969/10000000000) (-4825216561/5000000000) (imul_py (-9675673719/10000000000) (-2418802093/2500000000) pt74.1 hd19.1 (by norm_num)) (imul_nx (-99101/40000000) (99101/40000000) pt74.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19r : (-131051303/500000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-607778637/2500000000) := sin_encl2 _ (6957/2048) (iadd (-131051303/500000000) (-607778637/2500000000) (imul_py (-2526131051/10000000000) (-2526009557/10000000000) pt74.2 hd19.1 (by norm_num)) (imul_nx (-94895009/10000000000) (94895009/10000000000) pt74.1 hd19.2 (by norm_num)) (by norm_num))
  have hc19 : (-9700448969/10000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-4825216561/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc19r; exact hc19r
  have hs19 : (-131051303/500000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-607778637/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs19r; exact hs19r
  have hr19 : (-78800953/500000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-47882349/312500000) := imul_px (-78800953/500000000) (-47882349/312500000) hp19 hc19 (by norm_num)
  have hi19 : (-425834623/10000000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-385997101/10000000000) := imul_px (-425834623/10000000000) (-385997101/10000000000) hp19 hs19 (by norm_num)
  have hS19 : (-649909887/10000000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (266205329/10000000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (24493819/100000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (3344885947/10000000000) := SI_step 18 hI18 hi19 (by norm_num)
  have e1 := imul_nx (-12738341/1250000000) (248793629/10000000000) hM hS19 (by norm_num)
  have e2 := imul_nn (8544581451/2500000000) (23348055203/5000000000) hT hI19 (by norm_num)
  have e3 := icmul (-1497218107/500000000) (-909764631/312500000) (((19:ℕ)):ℝ) (by positivity) hr19 (by norm_num)
  have hPR : (516507117/1250000000) ≤ PRe 19 σ t ∧ PRe 19 σ t ≤ (17832435843/10000000000) := iadd (516507117/1250000000) (17832435843/10000000000) (iadd (8519104769/2500000000) (9388980807/2000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-362921359/400000000) (1858172989/5000000000) hT hS19 (by norm_num)
  have f2 := imul_py (-160058019/1250000000) (-229629553/2500000000) hM hI19 (by norm_num)
  have f3 := icmul (-8090857837/10000000000) (-7333944919/10000000000) (((19:ℕ)):ℝ) (by positivity) hi19 (by norm_num)
  have hPI : (-205142711/2500000000) ≤ PIm 19 σ t ∧ PIm 19 σ t ≤ (13087667967/10000000000) := isub (-205142711/2500000000) (13087667967/10000000000) (isub (-8154515763/10000000000) (499681013/1000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (79/128) ≤ σ ∧ σ ≤ (5/8) := ⟨h1, h2⟩
  have h2s : (15/64) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/4) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (143647047/2500000000) (603319797/10000000000) hM hr19 (by norm_num)
  have u2 := imul_px (-594484263/1000000000) (-168317141/312500000) hT hi19 (by norm_num)
  have hY := iadd (-2685127221/5000000000) (-956565743/2000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-4400386811/2000000000) (-21380591071/10000000000) hT hr19 (by norm_num)
  have v2 := imul_nx (9046807/625000000) (163014817/10000000000) hM hi19 (by norm_num)
  have hYI := isub (-2770618609/1250000000) (-21525339983/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-245/1024) (-237/1024) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-975667001009/5000000000) (-15595326581/80000000) hm hsq (by norm_num)
  have hwi := imul_nn (8176088333/2500000000) (34901123047/10000000000) hT h2s (by norm_num)
  have g1 := imul_nx (18668521753/625000000) (307533957961/10000000000) hw hr19 (by norm_num)
  have g2 := imul_px (-743105329/5000000000) (-1262378557/10000000000) hwi hi19 (by norm_num)
  have hZ := iadd (29721013739/1000000000) (76567894851/2500000000) g1 g2 (by norm_num)
  have g3 := imul_px (-2750241757/5000000000) (-78298063/156250000) hwi hr19 (by norm_num)
  have g4 := imul_nx (75246885617/10000000000) (8309455791/1000000000) hw hi19 (by norm_num)
  have hZI := isub (-5537190089/625000000) (-80257961649/10000000000) g3 g4 (by norm_num)
  have hPR2 : (7827024527/10000000000) ≤ PRe2 19 σ t ∧ PRe2 19 σ t ≤ (4372171893/2000000000) := PRe2_encl 19 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (9553524403/10000000000) ≤ PIm2 19 σ t ∧ PIm2 19 σ t ≤ (119090669/50000000) := PIm2_encl 19 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (7827024527/10000000000)^2 ≤ PRe2 19 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (9553524403/10000000000)^2 ≤ PIm2 19 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 19 σ t (79/128) (5/8) (28591/2048) (681443/4194304) (7827024527/10000000000) (9553524403/10000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp19.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile4 (σ t : ℝ) (h1 : (39/64) ≤ σ) (h2 : σ ≤ (79/128)) (h3 : (28591/2048) ≤ t) (h4 : t ≤ (57209/4096)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (28591/2048) ≤ t ∧ t ≤ (57209/4096) := ⟨h3, h4⟩
  have hM : (-25/64) ≤ σ - 1 ∧ σ - 1 ≤ (-49/128) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (5468873/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5498571/8388608) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2r : (9908885519681384637/1024000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (19827128526352376153/2048000000000000000) := imul_nn (9908885519681384637/1024000000000000000) (19827128526352376153/2048000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (1778901/524288) (1781547/524288) hx2r (by norm_num)
  have hd2 := dtrig _ (3477/1024) (1323/524288) (by norm_num) hx2
  have hc2r : (-9685702449/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4836497091/5000000000) := cos_encl2 _ (3477/1024) (isub (-9685702449/10000000000) (-4836497091/5000000000) (imul_py (-387174549/400000000) (-4839666453/5000000000) pt115.1 hd2.1 (by norm_num)) (imul_nx (-1584681/2500000000) (1584681/2500000000) pt115.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-1268190059/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-796007/3200000) := sin_encl2 _ (3477/1024) (iadd (-1268190059/5000000000) (-796007/3200000) (imul_py (-627988749/2500000000) (-2511946997/10000000000) pt115.2 hd2.1 (by norm_num)) (imul_nx (-12212561/5000000000) (12212561/5000000000) pt115.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-9685702449/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-4836497091/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-1268190059/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-796007/3200000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-6348791433/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-1576554081/2500000000) := imul_px (-6348791433/10000000000) (-1576554081/2500000000) hp2 hc2 (by norm_num)
  have hi2 : (-1662548323/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-1621716167/10000000000) := imul_px (-1662548323/10000000000) (-1621716167/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (3651208567/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (923445919/2500000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-1662548323/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-1621716167/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (8516213/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4294813/8388608) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3r : (15705211972641643099/1024000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (62850510422464763791/4096000000000000000) := imul_nn (15705211972641643099/1024000000000000000) (62850510422464763791/4096000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (726335/262144) (728257/262144) hx3r (by norm_num)
  have hd3 := dtrig _ (2841/1024) (961/262144) (by norm_num) hx3
  have hc3r : (-9346599049/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9320216203/10000000000) := cos_encl2 _ (2841/1024) (isub (-9346599049/10000000000) (-9320216203/10000000000) (imul_py (-1866687797/2000000000) (-9333376267/10000000000) pt116.1 hd3.1 (by norm_num)) (imul_px (-102813/78125000) (102813/78125000) pt116.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (3555595393/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (1812025437/5000000000) := sin_encl2 _ (2841/1024) (iadd (3555595393/10000000000) (1812025437/5000000000) (imul_nn (28045399/78125000) (717967039/2000000000) pt116.2 hd3.1 (by norm_num)) (imul_nx (-34215679/10000000000) (34215679/10000000000) pt116.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-9346599049/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-9320216203/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (3555595393/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (1812025437/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-4785286797/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-2365498137/5000000000) := imul_px (-4785286797/10000000000) (-2365498137/5000000000) hp3 hc3 (by norm_num)
  have hi3 : (28200641/156250000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (1855447389/10000000000) := imul_nn (28200641/156250000) (1855447389/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (-113407823/1000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-518606299/5000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (142292701/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (116865611/5000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (891345/2097152) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (3604207/8388608) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4r : (19817771039376064089/1024000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (3965425705267935151/204800000000000000) := imul_nn (19817771039376064089/1024000000000000000) (3965425705267935151/204800000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (8253/16384) (8403/16384) hx4r (by norm_num)
  have hd4 := dtrig _ (1041/2048) (75/16384) (by norm_num) hx4
  have hc4r : (217833927/250000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (8758006737/10000000000) := cos_encl2 _ (1041/2048) (isub (217833927/250000000) (8758006737/10000000000) (imul_nn (545977259/625000000) (8735727673/10000000000) pt117.1 hd4.1 (by norm_num)) (imul_px (-2784883/1250000000) (2784883/1250000000) pt117.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (603361951/1250000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (2453462289/5000000000) := sin_encl2 _ (1041/2048) (iadd (603361951/1250000000) (2453462289/5000000000) (imul_nn (1216721149/2500000000) (486693559/1000000000) pt117.2 hd4.1 (by norm_num)) (imul_px (-9997247/2500000000) (9997247/2500000000) pt117.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (217833927/250000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (8758006737/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (603361951/1250000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (2453462289/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (3703406937/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (3762920999/10000000000) := imul_nn (3703406937/10000000000) (3762920999/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (8013899/39062500) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (2108284463/10000000000) := imul_nn (8013899/39062500) (2108284463/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (2569328707/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (2725708401/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (438770169/2000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (468403137/2000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (3106663/8388608) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (6291949/16777216) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5r : (46015439354376677697/2048000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (9207433353249334291/409600000000000000) := imul_nn (46015439354376677697/2048000000000000000) (9207433353249334291/409600000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (1897143/524288) (1902921/524288) hx5r (by norm_num)
  have hd5 := dtrig _ (3711/1024) (2889/524288) (by norm_num) hx5
  have hc5r : (-888426247/1000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8832999397/10000000000) := cos_encl2 _ (3711/1024) (isub (-888426247/1000000000) (-8832999397/10000000000) (imul_py (-442934909/500000000) (-8858563687/10000000000) pt118.1 hd5.1 (by norm_num)) (imul_nx (-2556429/1000000000) (2556429/1000000000) pt118.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-37505227/80000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2295227117/5000000000) := sin_encl2 _ (3711/1024) (iadd (-37505227/80000000) (-2295227117/5000000000) (imul_py (-2319669511/5000000000) (-4639268587/10000000000) pt118.2 hd5.1 (by norm_num)) (imul_nx (-48814353/10000000000) (48814353/10000000000) pt118.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-888426247/1000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-8832999397/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-37505227/80000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-2295227117/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-832964873/2500000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-1635620141/5000000000) := imul_px (-832964873/2500000000) (-1635620141/5000000000) hp5 hc5 (by norm_num)
  have hi5 : (-879097639/5000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-1700043001/10000000000) := imul_px (-879097639/5000000000) (-1700043001/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (-152506157/2000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-545531881/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (435655567/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (160493171/2500000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (86751/262144) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (2815167/8388608) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6r : (51228194984672616511/2048000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (20500953495023742901/819200000000000000) := imul_nn (51228194984672616511/2048000000000000000) (20500953495023742901/819200000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (6463231/1048576) (6476033/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (3159/512) (6401/1048576) (by norm_num) hx6
  have hc6r : (992884103/1000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (2485706219/2500000000) := cos_encl2 _ (3159/512) (isub (992884103/1000000000) (2485706219/2500000000) (imul_nn (2483935097/2500000000) (4967962759/5000000000) pt119.1 hd6.1 (by norm_num)) (imul_nx (-3449679/5000000000) (3449679/5000000000) pt119.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-595433871/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-133692447/1250000000) := sin_encl2 _ (3159/512) (iadd (-595433871/5000000000) (-133692447/1250000000) (imul_py (-1130214189/10000000000) (-1130193129/10000000000) pt119.2 hd6.1 (by norm_num)) (imul_px (-60653553/10000000000) (60653553/10000000000) pt119.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (992884103/1000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (2485706219/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-595433871/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-133692447/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (205358717/625000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (3336752949/10000000000) := imul_nn (205358717/625000000) (3336752949/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (-399648139/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-353941451/10000000000) := imul_px (-399648139/10000000000) (-353941451/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (2523208687/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (697805267/2500000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (9001857/2500000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (288031233/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (2524095/8388608) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (5125527/16777216) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7r : (55635517071613749989/2048000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (27830893429339093659/1024000000000000000) := imul_nn (55635517071613749989/2048000000000000000) (27830893429339093659/1024000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (133237/65536) (134091/65536) hx7r (by norm_num)
  have hd7 := dtrig _ (4177/2048) (427/65536) (by norm_num) hx7
  have hc7r : (-2287940661/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4459531693/10000000000) := cos_encl2 _ (4177/2048) (isub (-2287940661/5000000000) (-4459531693/10000000000) (imul_py (-903550891/2000000000) (-14117683/31250000) pt120.1 hd7.1 (by norm_num)) (imul_px (-58126867/10000000000) (58126867/10000000000) pt120.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (8891692063/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (8950752313/10000000000) := sin_encl2 _ (4177/2048) (iadd (8891692063/10000000000) (8950752313/10000000000) (imul_nn (4460563753/5000000000) (892131687/1000000000) pt120.2 hd7.1 (by norm_num)) (imul_nx (-29435443/10000000000) (29435443/10000000000) pt120.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-2287940661/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-4459531693/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (8891692063/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (8950752313/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-1397955613/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-670926669/5000000000) := imul_px (-1397955613/10000000000) (-670926669/5000000000) hp7 hc7 (by norm_num)
  have hi7 : (1337735383/5000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (34181269/125000000) := imul_nn (1337735383/5000000000) (34181269/125000000) hp7 hs7 (by norm_num)
  have hS7 : (562626537/5000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (144936773/1000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (1355739097/5000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (3022532753/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (36319/131072) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (4724977/16777216) := rpow_mid 8 (by norm_num) rp19 rp20 h1 h2
  have hx8r : (59453313118141458491/2048000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (118962771158012710943/4096000000000000000) := imul_nn (59453313118141458491/2048000000000000000) (118962771158012710943/4096000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (2042997/524288) (2050443/524288) hx8r (by norm_num)
  have hd8 := dtrig _ (7995/2048) (3723/524288) (by norm_num) hx8
  have hc8r : (-1820527723/2500000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-448991201/625000000) := cos_encl2 _ (7995/2048) (isub (-1820527723/2500000000) (-448991201/625000000) (imul_py (-7233076237/10000000000) (-7232893871/10000000000) pt121.1 hd8.1 (by norm_num)) (imul_nx (-9806931/2000000000) (9806931/2000000000) pt121.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-6956621957/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1370744571/2000000000) := sin_encl2 _ (7995/2048) (iadd (-6956621957/10000000000) (-1370744571/2000000000) (imul_py (-107894679/156250000) (-1726271339/2500000000) pt121.2 hd8.1 (by norm_num)) (imul_nx (-51362501/10000000000) (51362501/10000000000) pt121.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-1820527723/2500000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-448991201/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-6956621957/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-1370744571/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-2050865083/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-995294887/5000000000) := imul_px (-2050865083/10000000000) (-995294887/5000000000) hp8 hc8 (by norm_num)
  have hi8 : (-1959197447/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-474777909/2500000000) := imul_px (-1959197447/10000000000) (-474777909/2500000000) hp8 hs8 (by norm_num)
  have hS8 : (-925612009/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-135305511/2500000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (752280747/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (1123421117/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (4322879/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (4397731/16777216) := rpow_mid 9 (by norm_num) rp22 rp23 h1 h2
  have hx9r : (15705211972648276211/512000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (125701020844878783199/4096000000000000000) := imul_nn (15705211972648276211/512000000000000000) (125701020844878783199/4096000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (5810681/1048576) (5826055/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (2841/512) (7687/1048576) (by norm_num) hx9
  have hc9r : (7373292131/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (1867935431/2500000000) := cos_encl2 _ (2841/512) (isub (7373292131/10000000000) (1867935431/2500000000) (imul_nn (18556043/25000000) (1484523331/2000000000) pt122.1 hd9.1 (by norm_num)) (imul_nx (-49125069/10000000000) (49125069/10000000000) pt122.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-6755515971/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-830813383/1250000000) := sin_encl2 _ (2841/512) (iadd (-6755515971/10000000000) (-830813383/1250000000) (imul_py (-6701101551/10000000000) (-1675230371/2500000000) pt122.2 hd9.1 (by norm_num)) (imul_px (-2720721/500000000) (2720721/500000000) pt122.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (7373292131/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (1867935431/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-6755515971/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-830813383/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (1899829489/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (7834127/40000000) := imul_nn (1899829489/10000000000) (7834127/40000000) hp9 hc9 (by norm_num)
  have hi9 : (-354158187/2000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-214070423/1250000000) := imul_px (-354158187/2000000000) (-214070423/1250000000) hp9 hs9 (by norm_num)
  have hS9 : (24355437/250000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (708654853/5000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-254627547/2500000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-589142267/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (4050719/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (1031063/4194304) := rpow_mid 10 (by norm_num) rp25 rp26 h1 h2
  have hx10r : (6583321039376600801/204800000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (65864295292573704021/2048000000000000000) := imul_nn (6583321039376600801/204800000000000000) (65864295292573704021/2048000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (764613/1048576) (780603/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (1509/2048) (7995/1048576) (by norm_num) hx10
  have hc10r : (7354667019/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1491469427/2000000000) := cos_encl2 _ (1509/2048) (isub (7354667019/10000000000) (1491469427/2000000000) (imul_nn (3702949719/5000000000) (1851528679/2500000000) pt123.1 hd10.1 (by norm_num)) (imul_px (-51232419/10000000000) (51232419/10000000000) pt123.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (3331335487/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1693951001/2500000000) := sin_encl2 _ (1509/2048) (iadd (3331335487/5000000000) (1693951001/2500000000) (imul_nn (6719139831/10000000000) (6719335147/10000000000) pt123.2 hd10.1 (by norm_num)) (imul_px (-56468857/10000000000) (56468857/10000000000) pt123.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (7354667019/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (1491469427/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (3331335487/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (1693951001/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (355144613/2000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (916599597/5000000000) := imul_nn (355144613/2000000000) (916599597/5000000000) hp10 hc10 (by norm_num)
  have hi10 : (1608646387/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (1665659143/10000000000) := imul_nn (1608646387/10000000000) (1665659143/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (549988109/2000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (32505089/100000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (590136199/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (269129219/2500000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (3819311/16777216) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (972885/4194304) := rpow_mid 11 (by norm_num) rp28 rp29 h1 h2
  have hx11r : (34279111872275717747/1024000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (137181190661573036967/4096000000000000000) := imul_nn (34279111872275717747/1024000000000000000) (137181190661573036967/4096000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (539955/262144) (544205/262144) hx11r (by norm_num)
  have hd11 := dtrig _ (4235/2048) (2125/262144) (by norm_num) hx11
  have hc11r : (-604976979/1250000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-939430929/2000000000) := cos_encl2 _ (4235/2048) (isub (-604976979/1250000000) (-939430929/2000000000) (imul_py (-596070447/1250000000) (-4768406901/10000000000) pt124.1 hd11.1 (by norm_num)) (imul_px (-2226633/312500000) (2226633/312500000) pt124.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (8750868489/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1103558431/1250000000) := sin_encl2 _ (4235/2048) (iadd (8750868489/10000000000) (1103558431/1250000000) (imul_nn (8789523571/10000000000) (4394906183/5000000000) pt124.2 hd11.1 (by norm_num)) (imul_nx (-19327541/5000000000) (19327541/5000000000) pt124.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-604976979/1250000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-939430929/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (8750868489/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (1103558431/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-1122613961/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-1069301033/10000000000) := imul_px (-1122613961/10000000000) (-1069301033/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (99606181/500000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (2047797097/10000000000) := imul_nn (99606181/500000000) (2047797097/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (203415823/1250000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (2181207867/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (2582259819/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (3124313973/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (3619615/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (230661/1048576) := rpow_mid 12 (by norm_num) rp31 rp32 h1 h2
  have hx12r : (71045966024061918233/2048000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (142159024527772779637/4096000000000000000) := imul_nn (71045966024061918233/2048000000000000000) (142159024527772779637/4096000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (429193/131072) (431351/131072) hx12r (by norm_num)
  have hd12 := dtrig _ (6723/2048) (1079/131072) (by norm_num) hx12
  have hc12r : (-991216661/1000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1236084187/1250000000) := cos_encl2 _ (6723/2048) (isub (-991216661/1000000000) (-1236084187/1250000000) (imul_py (-9900587789/10000000000) (-9900252317/10000000000) pt125.1 hd12.1 (by norm_num)) (imul_nx (-11578821/10000000000) (11578821/10000000000) pt125.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-1488045167/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-331247979/2500000000) := sin_encl2 _ (6723/2048) (iadd (-1488045167/10000000000) (-331247979/2500000000) (imul_py (-351635593/2500000000) (-1406494711/10000000000) pt125.2 hd12.1 (by norm_num)) (imul_nx (-16300559/2000000000) (16300559/2000000000) pt125.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-991216661/1000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-1236084187/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-1488045167/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-331247979/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-545108381/2500000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-2133440429/10000000000) := imul_px (-545108381/2500000000) (-2133440429/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (-163666719/5000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-35732691/1250000000) := imul_px (-163666719/5000000000) (-35732691/1250000000) hp12 hs12 (by norm_num)
  have hS12 : (-27655347/500000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (23883719/5000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (2254926381/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (567690489/2000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (1722573/8388608) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (878721/4194304) := rpow_mid 13 (by norm_num) rp34 rp35 h1 h2
  have hx13r : (73334467079155986009/2048000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (14673818779106815787/409600000000000000) := imul_nn (73334467079155986009/2048000000000000000) (14673818779106815787/409600000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (575657/131072) (577879/131072) hx13r (by norm_num)
  have hd13 := dtrig _ (2253/512) (1111/131072) (by norm_num) hx13
  have hc13r : (-3150281681/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1494415293/5000000000) := cos_encl2 _ (2253/512) (isub (-3150281681/10000000000) (-1494415293/5000000000) (imul_py (-306961127/1000000000) (-3069500997/10000000000) pt126.1 hd13.1 (by norm_num)) (imul_nx (-80670411/10000000000) (80670411/10000000000) pt126.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-2385809837/2500000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9490859823/10000000000) := sin_encl2 _ (2253/512) (iadd (-2385809837/2500000000) (-9490859823/10000000000) (imul_py (-2379305133/2500000000) (-9516878639/10000000000) pt126.2 hd13.1 (by norm_num)) (imul_nx (-25409/9765625) (25409/9765625) pt126.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-3150281681/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-1494415293/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-2385809837/2500000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-9490859823/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-329997381/5000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-153436627/2500000000) := imul_px (-329997381/5000000000) (-153436627/2500000000) hp13 hc13 (by norm_num)
  have hi13 : (-249917651/1250000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-974458389/5000000000) := imul_px (-249917651/1250000000) (-974458389/5000000000) hp13 hs13 (by norm_num)
  have hS13 : (-606550851/5000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-56597907/1000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (255585173/10000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (889535667/10000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (205695/1048576) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (839921/4194304) := rpow_mid 14 (by norm_num) rp37 rp38 h1 h2
  have hx14r : (943166101387537789/25600000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (18872228846251304971/512000000000000000) := imul_nn (943166101387537789/25600000000000000) (18872228846251304971/512000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (5689799/1048576) (5708345/1048576) hx14r (by norm_num)
  have hd14 := dtrig _ (11131/2048) (9273/1048576) (by norm_num) hx14
  have hc14r : (1309461087/2000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (835027869/1250000000) := cos_encl2 _ (11131/2048) (isub (1309461087/2000000000) (835027869/1250000000) (imul_nn (6613634881/10000000000) (3306946753/5000000000) pt127.1 hd14.1 (by norm_num)) (imul_nx (-33164723/5000000000) (33164723/5000000000) pt127.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-7558916953/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-186041119/250000000) := sin_encl2 _ (11131/2048) (iadd (-7558916953/10000000000) (-186041119/250000000) (imul_py (-3750213751/5000000000) (-7500134211/10000000000) pt127.2 hd14.1 (by norm_num)) (imul_px (-58489451/10000000000) (58489451/10000000000) pt127.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (1309461087/2000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (835027869/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-7558916953/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-186041119/250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (128435897/1000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (33443329/250000000) := imul_nn (128435897/1000000000) (33443329/250000000) hp14 hc14 (by norm_num)
  have hi14 : (-1513694069/10000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-364949493/2500000000) := imul_px (-1513694069/10000000000) (-364949493/2500000000) hp14 hs14 (by norm_num)
  have hS14 : (17814317/2500000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (77175409/1000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-39315903/312500000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (-114052461/2000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (385/2048) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (3221363/16777216) := rpow_mid 15 (by norm_num) rp40 rp41 h1 h2
  have hx15r : (77425863299686439161/2048000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (605175171698857331/16000000000000000) := imul_nn (77425863299686439161/2048000000000000000) (605175171698857331/16000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 6 (111279/1048576) (130385/1048576) hx15r (by norm_num)
  have hd15 := dtrig _ (59/512) (9553/1048576) (by norm_num) hx15
  have hc15r : (992279123/1000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1988830757/2000000000) := cos_encl2 _ (59/512) (isub (992279123/1000000000) (1988830757/2000000000) (imul_nn (4966633191/5000000000) (9933678633/10000000000) pt128.1 hd15.1 (by norm_num)) (imul_px (-654697/625000000) (654697/625000000) pt128.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (529623557/5000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (310073853/2500000000) := sin_encl2 _ (59/512) (iadd (529623557/5000000000) (310073853/2500000000) (imul_nn (287436851/2500000000) (574897561/5000000000) pt128.2 hd15.1 (by norm_num)) (imul_px (-9050029/1000000000) (9050029/1000000000) pt128.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (992279123/1000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (1988830757/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (529623557/5000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (310073853/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (466342117/2500000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (1909359043/10000000000) := imul_nn (466342117/2500000000) (1909359043/10000000000) hp15 hc15 (by norm_num)
  have hi15 : (49781511/2500000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (238146887/10000000000) := imul_nn (49781511/2500000000) (238146887/10000000000) hp15 hs15 (by norm_num)
  have hS15 : (242078217/1250000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (2681113133/10000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-264745713/2500000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-166057709/5000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (3030761/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (3097131/16777216) := rpow_mid 16 (by norm_num) rp43 rp44 h1 h2
  have hx16r : (39635542078765365811/1024000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (39654257052666708321/1024000000000000000) := imul_nn (39635542078765365811/1024000000000000000) (39654257052666708321/1024000000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (8253/8192) (8403/8192) hx16r (by norm_num)
  have hd16 := dtrig _ (1041/1024) (75/8192) (by norm_num) hx16
  have hc16r : (5184517507/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (42723497/80000000) := cos_encl2 _ (1041/1024) (isub (5184517507/10000000000) (42723497/80000000) (imul_nn (5262367039/10000000000) (5262587593/10000000000) pt129.1 hd16.1 (by norm_num)) (imul_px (-19462383/2500000000) (19462383/2500000000) pt129.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (4227353993/5000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (2137856303/2500000000) := sin_encl2 _ (1041/1024) (iadd (4227353993/5000000000) (2137856303/2500000000) (imul_nn (1700577683/2000000000) (8503244783/10000000000) pt129.2 hd16.1 (by norm_num)) (imul_px (-48180429/10000000000) (48180429/10000000000) pt129.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (5184517507/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (42723497/80000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (4227353993/5000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (2137856303/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (936569777/10000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (492931407/5000000000) := imul_nn (936569777/10000000000) (492931407/5000000000) hp16 hc16 (by norm_num)
  have hi16 : (381830323/2500000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (157862211/1000000000) := imul_nn (381830323/2500000000) (157862211/1000000000) hp16 hs16 (by norm_num)
  have hS16 : (2873195513/10000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (3666975947/10000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (11708461/250000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (311626673/2500000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (2919455/16777216) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (2984801/16777216) := rpow_mid 17 (by norm_num) rp46 rp47 h1 h2
  have hx17r : (20251100679971099029/512000000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (162085302200163263199/4096000000000000000) := imul_nn (20251100679971099029/512000000000000000) (162085302200163263199/4096000000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (1943865/1048576) (1963719/1048576) hx17r (by norm_num)
  have hd17 := dtrig _ (477/256) (9927/1048576) (by norm_num) hx17
  have hc17r : (-1486987809/5000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-558509043/2000000000) := cos_encl2 _ (477/256) (isub (-1486987809/5000000000) (-558509043/2000000000) (imul_py (-2883325023/10000000000) (-288319581/1000000000) pt130.1 hd17.1 (by norm_num)) (imul_px (-18130119/2000000000) (18130119/2000000000) pt130.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (596723599/625000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (2400650071/2500000000) := sin_encl2 _ (477/256) (iadd (596723599/625000000) (2400650071/2500000000) (imul_nn (9574874383/10000000000) (1915060697/2000000000) pt130.2 hd17.1 (by norm_num)) (imul_nx (-27296799/10000000000) (27296799/10000000000) pt130.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (-1486987809/5000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-558509043/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (596723599/625000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (2400650071/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (-105818813/2000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-121484847/2500000000) := imul_px (-105818813/2000000000) (-121484847/2500000000) hp17 hc17 (by norm_num)
  have hi17 : (415350841/2500000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (427094861/2500000000) := imul_nn (415350841/2500000000) (427094861/2500000000) hp17 hs17 (by norm_num)
  have hS17 : (293012681/1250000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (3181036559/10000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (532435451/2500000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (369360767/1250000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (704565/4194304) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (720657/4194304) := rpow_mid 18 (by norm_num) rp49 rp50 h1 h2
  have hx18r : (10329827366247793673/256000000000000000) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (8267763894876645277/204800000000000000) := imul_nn (10329827366247793673/256000000000000000) (8267763894876645277/204800000000000000) hT hL18 (by norm_num)
  have hx18 := ared 6 (43441/16384) (43759/16384) hx18r (by norm_num)
  have hd18 := dtrig _ (2725/1024) (159/16384) (by norm_num) hx18
  have hc18r : (-4456339097/5000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8822553903/10000000000) := cos_encl2 _ (2725/1024) (isub (-4456339097/5000000000) (-8822553903/10000000000) (imul_py (-221695621/250000000) (-8867407257/10000000000) pt131.1 hd18.1 (by norm_num)) (imul_px (-22426677/5000000000) (22426677/5000000000) pt131.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18r : (4535593789/10000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (2353964319/5000000000) := sin_encl2 _ (2725/1024) (iadd (4535593789/10000000000) (2353964319/5000000000) (imul_nn (577706549/1250000000) (924374007/2000000000) pt131.2 hd18.1 (by norm_num)) (imul_nx (-86058603/10000000000) (86058603/10000000000) pt131.1 hd18.2 (by norm_num)) (by norm_num))
  have hc18 : (-4456339097/5000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-8822553903/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc18r; exact hc18r
  have hs18 : (4535593789/10000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (2353964319/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs18r; exact hs18r
  have hr18 : (-1531358703/10000000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-741012417/5000000000) := imul_px (-1531358703/10000000000) (-741012417/5000000000) hp18 hc18 (by norm_num)
  have hi18 : (761895331/10000000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (101113371/1250000000) := imul_nn (761895331/10000000000) (101113371/1250000000) hp18 hs18 (by norm_num)
  have hS18 : (162548549/2000000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (67960469/400000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (578327427/2000000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (235237069/625000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (2725767/16777216) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (2789201/16777216) := rpow_mid 19 (by norm_num) rp52 rp53 h1 h2
  have hx19r : (84184454853320781909/2048000000000000000) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (21056051194898015653/512000000000000000) := imul_nn (84184454853320781909/2048000000000000000) (21056051194898015653/512000000000000000) hT hL19 (by norm_num)
  have hx19 := ared 6 (893013/262144) (898219/262144) hx19r (by norm_num)
  have hd19 := dtrig _ (6997/2048) (2603/262144) (by norm_num) hx19
  have hc19r : (-9651448129/10000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9597063251/10000000000) := cos_encl2 _ (6997/2048) (isub (-9651448129/10000000000) (-9597063251/10000000000) (imul_py (-962449293/1000000000) (-192480369/200000000) pt132.1 hd19.1 (by norm_num)) (imul_nx (-26955199/10000000000) (26955199/10000000000) pt132.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19r : (-2810183147/10000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-261891349/1000000000) := sin_encl2 _ (6997/2048) (iadd (-2810183147/10000000000) (-261891349/1000000000) (imul_py (-2714615233/10000000000) (-678620351/2500000000) pt132.2 hd19.1 (by norm_num)) (imul_nx (-47783957/5000000000) (47783957/5000000000) pt132.1 hd19.2 (by norm_num)) (by norm_num))
  have hc19 : (-9651448129/10000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-9597063251/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc19r; exact hc19r
  have hs19 : (-2810183147/10000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-261891349/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs19r; exact hs19r
  have hr19 : (-100284177/625000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-1559219259/10000000000) := imul_px (-100284177/625000000) (-1559219259/10000000000) hp19 hc19 (by norm_num)
  have hi19 : (-467191079/10000000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-85098123/2000000000) := imul_px (-467191079/10000000000) (-85098123/2000000000) hp19 hs19 (by norm_num)
  have hS19 : (-791804087/10000000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (69896233/5000000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (303055757/1250000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (3338302489/10000000000) := SI_step 18 hI18 hi19 (by norm_num)
  have hL20 := logb20
  have hp20 : (660207/4194304) ≤ (((20:ℕ)):ℝ)^(-σ) ∧ (((20:ℕ)):ℝ)^(-σ) ≤ (337921/2097152) := rpow_mid 20 (by norm_num) rp55 rp56 h1 h2
  have hx20r : (85650981433155223959/2048000000000000000) ≤ t * Real.log (((20:ℕ)):ℝ) ∧ t * Real.log (((20:ℕ)):ℝ) ≤ (171382847637801530383/4096000000000000000) := imul_nn (85650981433155223959/2048000000000000000) (171382847637801530383/4096000000000000000) hT hL20 (by norm_num)
  have hx20 := ared 6 (2161239/524288) (2171817/524288) hx20r (by norm_num)
  have hd20 := dtrig _ (8463/2048) (5289/524288) (by norm_num) hx20
  have hc20r : (-5565159559/10000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2698061843/5000000000) := cos_encl2 _ (8463/2048) (isub (-5565159559/10000000000) (-2698061843/5000000000) (imul_py (-685097633/1250000000) (-5480502181/10000000000) pt133.1 hd20.1 (by norm_num)) (imul_nx (-16875699/2000000000) (16875699/2000000000) pt133.2 hd20.2 (by norm_num)) (by norm_num))
  have hs20r : (-1052445189/1250000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8308556029/10000000000) := sin_encl2 _ (8463/2048) (iadd (-1052445189/1250000000) (-8308556029/10000000000) (imul_py (-8364271573/10000000000) (-522740373/625000000) pt133.2 hd20.1 (by norm_num)) (imul_nx (-55289939/10000000000) (55289939/10000000000) pt133.1 hd20.2 (by norm_num)) (by norm_num))
  have hc20 : (-5565159559/10000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ≤ (-2698061843/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc20r; exact hc20r
  have hs20 : (-1052445189/1250000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ≤ (-8308556029/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs20r; exact hs20r
  have hr20 : (-448366233/5000000000) ≤ rr 20 σ t ∧ rr 20 σ t ≤ (-424690083/5000000000) := imul_px (-448366233/5000000000) (-424690083/5000000000) hp20 hc20 (by norm_num)
  have hi20 : (-678335821/5000000000) ≤ ii 20 σ t ∧ ii 20 σ t ≤ (-130781337/1000000000) := imul_px (-678335821/5000000000) (-130781337/1000000000) hp20 hs20 (by norm_num)
  have hS20 : (-1688536553/10000000000) ≤ SR 20 σ t ∧ SR 20 σ t ≤ (-7095877/100000000) := SR_step 19 hS19 hr20 (by norm_num)
  have hI20 : (533887207/5000000000) ≤ SI 20 σ t ∧ SI 20 σ t ≤ (2030489119/10000000000) := SI_step 19 hI19 hi20 (by norm_num)
  have hL21 := logb21
  have hp21 : (1281245/8388608) ≤ (((21:ℕ)):ℝ)^(-σ) ∧ (((21:ℕ)):ℝ)^(-σ) ≤ (164011/1048576) := rpow_mid 21 (by norm_num) rp77 rp78 h1 h2
  have hx21r : (87045941016923454271/2048000000000000000) ≤ t * Real.log (((21:ℕ)):ℝ) ∧ t * Real.log (((21:ℕ)):ℝ) ≤ (1088588025873566393/25600000000000000) := imul_nn (87045941016923454271/2048000000000000000) (1088588025873566393/25600000000000000) hT hL21 (by norm_num)
  have hx21 := ared 6 (5037133/1048576) (5058483/1048576) hx21r (by norm_num)
  have hd21 := dtrig _ (9859/2048) (10675/1048576) (by norm_num) hx21
  have hc21r : (456340143/5000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1115292819/10000000000) := cos_encl2 _ (9859/2048) (isub (456340143/5000000000) (1115292819/10000000000) (imul_nn (506980139/5000000000) (1014012827/10000000000) pt134.1 hd21.1 (by norm_num)) (imul_nx (-12659999/1250000000) (12659999/1250000000) pt134.2 hd21.2 (by norm_num)) (by norm_num))
  have hs21r : (-1244847399/1250000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9937617389/10000000000) := sin_encl2 _ (9859/2048) (iadd (-1244847399/1250000000) (-9937617389/10000000000) (imul_py (-9948456061/10000000000) (-248698513/250000000) pt134.2 hd21.1 (by norm_num)) (imul_px (-10323131/10000000000) (10323131/10000000000) pt134.1 hd21.2 (by norm_num)) (by norm_num))
  have hc21 : (456340143/5000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ≤ (1115292819/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc21r; exact hc21r
  have hs21 : (-1244847399/1250000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ≤ (-9937617389/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs21r; exact hs21r
  have hr21 : (27879883/2000000000) ≤ rr 21 σ t ∧ rr 21 σ t ≤ (10902899/625000000) := imul_nn (27879883/2000000000) (10902899/625000000) hp21 hc21 (by norm_num)
  have hi21 : (-155768331/1000000000) ≤ ii 21 σ t ∧ ii 21 σ t ≤ (-379458743/2500000000) := imul_px (-155768331/1000000000) (-379458743/2500000000) hp21 hs21 (by norm_num)
  have hS21 : (-774568569/5000000000) ≤ SR 21 σ t ∧ SR 21 σ t ≤ (-133785329/2500000000) := SR_step 20 hS20 hr21 (by norm_num)
  have hI21 : (-15309653/312500000) ≤ SI 21 σ t ∧ SI 21 σ t ≤ (512654147/10000000000) := SI_step 20 hI20 hi21 (by norm_num)
  have hL22 := logb22
  have hp22 : (2489963/16777216) ≤ (((22:ℕ)):ℝ)^(-σ) ∧ (((22:ℕ)):ℝ)^(-σ) ≤ (1275415/8388608) := rpow_mid 22 (by norm_num) rp136 rp137 h1 h2
  have hx22r : (88375994783940651443/2048000000000000000) ≤ t * Real.log (((22:ℕ)):ℝ) ∧ t * Real.log (((22:ℕ)):ℝ) ≤ (176835447714227216517/4096000000000000000) := imul_nn (88375994783940651443/2048000000000000000) (176835447714227216517/4096000000000000000) hT hL22 (by norm_num)
  have hx22 := ared 6 (5718037/1048576) (5739499/1048576) hx22r (by norm_num)
  have hd22 := dtrig _ (11189/2048) (10731/1048576) (by norm_num) hx22
  have hc22r : (1349691809/2000000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (13796877/20000000) := cos_encl2 _ (11189/2048) (isub (1349691809/2000000000) (13796877/20000000) (imul_nn (1705817527/2500000000) (6823627437/10000000000) pt135.1 hd22.1 (by norm_num)) (imul_nx (-74811063/10000000000) (74811063/10000000000) pt135.2 hd22.2 (by norm_num)) (by norm_num))
  have hs22r : (-3689984783/5000000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7239922403/10000000000) := sin_encl2 _ (11189/2048) (iadd (-3689984783/5000000000) (-7239922403/10000000000) (imul_py (-7310137387/10000000000) (-3654877291/5000000000) pt135.2 hd22.1 (by norm_num)) (imul_px (-69832179/10000000000) (69832179/10000000000) pt135.1 hd22.2 (by norm_num)) (by norm_num))
  have hc22 : (1349691809/2000000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ≤ (13796877/20000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc22r; exact hc22r
  have hs22 : (-3689984783/5000000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ≤ (-7239922403/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs22r; exact hs22r
  have hr22 : (500780741/5000000000) ≤ rr 22 σ t ∧ rr 22 σ t ≤ (1048847669/10000000000) := imul_nn (500780741/5000000000) (1048847669/10000000000) hp22 hc22 (by norm_num)
  have hi22 : (-561030143/5000000000) ≤ ii 22 σ t ∧ ii 22 σ t ≤ (-107450121/1000000000) := imul_px (-561030143/5000000000) (-107450121/1000000000) hp22 hs22 (by norm_num)
  have hS22 : (-68446957/1250000000) ≤ SR 22 σ t ∧ SR 22 σ t ≤ (513706353/10000000000) := SR_step 21 hS21 hr22 (by norm_num)
  have hI22 : (-805984591/5000000000) ≤ SI 22 σ t ∧ SI 22 σ t ≤ (-561847063/10000000000) := SI_step 21 hI21 hi22 (by norm_num)
  have hL23 := logb23
  have hp23 : (605645/4194304) ≤ (((23:ℕ)):ℝ)^(-σ) ∧ (((23:ℕ)):ℝ)^(-σ) ≤ (2482661/16777216) := rpow_mid 23 (by norm_num) rp139 rp140 h1 h2
  have hx23r : (44823457563801668873/1024000000000000000) ≤ t * Real.log (((23:ℕ)):ℝ) ∧ t * Real.log (((23:ℕ)):ℝ) ≤ (179378488599142058823/4096000000000000000) := imul_nn (44823457563801668873/1024000000000000000) (179378488599142058823/4096000000000000000) hT hL23 (by norm_num)
  have hx23 := ared 6 (3184261/524288) (3195259/524288) hx23r (by norm_num)
  have hd23 := dtrig _ (3115/512) (5499/524288) (by norm_num) hx23
  have hc23r : (9780955677/10000000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (491150273/500000000) := cos_encl2 _ (3115/512) (isub (9780955677/10000000000) (491150273/500000000) (imul_nn (1225213873/1250000000) (9802250153/10000000000) pt138.1 hd23.1 (by norm_num)) (imul_nx (-20755307/10000000000) (20755307/10000000000) pt138.2 hd23.2 (by norm_num)) (by norm_num))
  have hs23r : (-2081672279/10000000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1875941429/10000000000) := sin_encl2 _ (3115/512) (iadd (-2081672279/10000000000) (-1875941429/10000000000) (imul_py (-989430639/5000000000) (-197875243/1000000000) pt138.2 hd23.1 (by norm_num)) (imul_px (-102811001/10000000000) (102811001/10000000000) pt138.1 hd23.2 (by norm_num)) (by norm_num))
  have hc23 : (9780955677/10000000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ≤ (491150273/500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc23r; exact hc23r
  have hs23 : (-2081672279/10000000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ≤ (-1875941429/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs23r; exact hs23r
  have hr23 : (282468171/2000000000) ≤ rr 23 σ t ∧ rr 23 σ t ≤ (29071799/200000000) := imul_nn (282468171/2000000000) (29071799/200000000) hp23 hc23 (by norm_num)
  have hi23 : (-61608393/2000000000) ≤ ii 23 σ t ∧ ii 23 σ t ≤ (-8465011/312500000) := imul_px (-61608393/2000000000) (-8465011/312500000) hp23 hs23 (by norm_num)
  have hS23 : (864765199/10000000000) ≤ SR 23 σ t ∧ SR 23 σ t ≤ (1967296303/10000000000) := SR_step 22 hS22 hr23 (by norm_num)
  have hI23 : (-1920011147/10000000000) ≤ SI 23 σ t ∧ SI 23 σ t ≤ (-166545483/2000000000) := SI_step 22 hI22 hi23 (by norm_num)
  have e1 := imul_py (-768475119/10000000000) (-331042927/10000000000) hM hS23 (by norm_num)
  have e2 := imul_px (-26816874441/10000000000) (-1162524879/1000000000) hT hI23 (by norm_num)
  have e3 := icmul (6496767933/2000000000) (668651377/200000000) (((23:ℕ)):ℝ) (by positivity) hr23 (by norm_num)
  have hPR : (979698021/2000000000) ≤ PRe 23 σ t ∧ PRe 23 σ t ≤ (21476277133/10000000000) := iadd (979698021/2000000000) (21476277133/10000000000) (iadd (-689633739/250000000) (-11956291717/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (6036255323/5000000000) (13738654077/5000000000) hT hS23 (by norm_num)
  have f2 := imul_nx (318778463/10000000000) (150000871/2000000000) hM hI23 (by norm_num)
  have f3 := icmul (-1416993039/2000000000) (-194695253/312500000) (((23:ℕ)):ℝ) (by positivity) hi23 (by norm_num)
  have hPI : (17552754387/10000000000) ≤ PIm 23 σ t ∧ PIm 23 σ t ≤ (17121747443/5000000000) := isub (17552754387/10000000000) (17121747443/5000000000) (isub (11322506291/10000000000) (27158529691/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (39/64) ≤ σ ∧ σ ≤ (79/128) := ⟨h1, h2⟩
  have h2s : (7/32) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (15/64) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-22712343/400000000) (-540661733/10000000000) hM hr23 (by norm_num)
  have u2 := imul_px (-107560869/250000000) (-1890805699/5000000000) hT hi23 (by norm_num)
  have hY := iadd (-974048667/2000000000) (-4322273131/10000000000) u1 u2 (by norm_num)
  have v1 := imul_nn (3943382557/2000000000) (5075587613/2500000000) hT hr23 (by norm_num)
  have v2 := imul_nx (101266/9765625) (120328893/10000000000) hM hi23 (by norm_num)
  have hYI := isub (4899145973/2500000000) (5049663517/2500000000) v1 v2 (by norm_num)
  have hm := imul_py (-75340271/312500000) (-2332763671/10000000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-976596617997/5000000000) (-1951274187563/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (15269241333/5000000000) (32735252381/10000000000) hT h2s (by norm_num)
  have g1 := imul_py (-11356568233/400000000) (-1722415159/62500000) hw hr23 (by norm_num)
  have g2 := imul_px (-1008383147/10000000000) (-827227493/10000000000) hwi hi23 (by norm_num)
  have hZ := iadd (-71230647243/2500000000) (-276413652933/10000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (4313074671/10000000000) (1189590847/2500000000) hwi hr23 (by norm_num)
  have g4 := imul_nx (52856183877/10000000000) (12033309649/2000000000) hw hi23 (by norm_num)
  have hZI := isub (-27926736787/5000000000) (-48097820489/10000000000) g3 g4 (by norm_num)
  have hPR2 : (6027298449/10000000000) ≤ PRe2 23 σ t ∧ PRe2 23 σ t ≤ (22909900059/10000000000) := PRe2_encl 23 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (1450211939/2000000000) ≤ PIm2 23 σ t ∧ PIm2 23 σ t ≤ (970837419/400000000) := PIm2_encl 23 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (6027298449/10000000000)^2 ≤ PRe2 23 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (1450211939/2000000000)^2 ≤ PIm2 23 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 23 σ t (39/64) (79/128) (57209/4096) (2482661/16777216) (6027298449/10000000000) (1450211939/2000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp23.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile5 (σ t : ℝ) (h1 : (39/64) ≤ σ) (h2 : σ ≤ (79/128)) (h3 : (57209/4096) ≤ t) (h4 : t ≤ (14309/1024)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (57209/4096) ≤ t ∧ t ≤ (14309/1024) := ⟨h3, h4⟩
  have hM : (-25/64) ≤ σ - 1 ∧ σ - 1 ≤ (-49/128) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (5468873/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5498571/8388608) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2r : (19827128526300315963/2048000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (4959121503322486853/512000000000000000) := imul_nn (19827128526300315963/2048000000000000000) (4959121503322486853/512000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (3563091/1048576) (3568045/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (1741/512) (2477/1048576) (by norm_num) hx2
  have hc2r : (-386921137/400000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2415227641/2500000000) := cos_encl2 _ (1741/512) (isub (-386921137/400000000) (-2415227641/2500000000) (imul_py (-9666982981/10000000000) (-1208369501/1250000000) pt141.1 hd2.1 (by norm_num)) (imul_nx (-1511361/2500000000) (1511361/2500000000) pt141.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-322752903/1250000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-634086099/2500000000) := sin_encl2 _ (1741/512) (iadd (-322752903/1250000000) (-634086099/2500000000) (imul_py (-2559187381/10000000000) (-2559180239/10000000000) pt141.2 hd2.1 (by norm_num)) (imul_nx (-22835843/10000000000) (22835843/10000000000) pt141.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-386921137/400000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-2415227641/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-322752903/1250000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-634086099/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-3170241927/5000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-251933541/400000000) := imul_px (-3170241927/5000000000) (-251933541/400000000) hp2 hc2 (by norm_num)
  have hi2 : (-3384933/20000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-206693193/1250000000) := imul_px (-3384933/20000000) (-206693193/1250000000) hp2 hs2 (by norm_num)
  have hS2 : (1829758073/5000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (148066459/400000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-3384933/20000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-206693193/1250000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (8516213/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4294813/8388608) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3r : (31425255211180293101/2048000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (15720043238564706691/1024000000000000000) := imul_nn (31425255211180293101/2048000000000000000) (15720043238564706691/1024000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (1456467/524288) (1460397/524288) hx3r (by norm_num)
  have hd3 := dtrig _ (5697/2048) (1965/524288) (by norm_num) hx3
  have hc3r : (-4686339533/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-934621749/1000000000) := cos_encl2 _ (5697/2048) (isub (-4686339533/5000000000) (-934621749/1000000000) (imul_py (-9359481147/10000000000) (-9359415409/10000000000) pt142.1 hd3.1 (by norm_num)) (imul_px (-13197919/10000000000) (13197919/10000000000) pt142.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (1743137931/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (1778229073/5000000000) := sin_encl2 _ (5697/2048) (iadd (1743137931/5000000000) (1778229073/5000000000) (imul_nn (3521354637/10000000000) (3521379371/10000000000) pt142.2 hd3.1 (by norm_num)) (imul_nx (-1403151/400000000) (1403151/400000000) pt142.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-4686339533/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-934621749/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (1743137931/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (1778229073/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-2399319643/5000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-4744194679/10000000000) := imul_px (-2399319643/5000000000) (-4744194679/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (221206753/1250000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (364168231/2000000000) := imul_nn (221206753/1250000000) (364168231/2000000000) hp3 hs3 (by norm_num)
  have hS3 : (-56956157/500000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-260633301/2500000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (19296881/2500000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (167295611/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (891345/2097152) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (3604207/8388608) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4r : (39654257052627234111/2048000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (991824300663862051/51200000000000000) := imul_nn (39654257052627234111/2048000000000000000) (991824300663862051/51200000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (537785/1048576) (547655/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (265/512) (4935/1048576) (by norm_num) hx4
  have hc4r : (8666817807/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (8713486247/10000000000) := cos_encl2 _ (265/512) (isub (8666817807/10000000000) (8713486247/10000000000) (imul_nn (271565747/312500000) (173804003/200000000) pt143.1 hd4.1 (by norm_num)) (imul_px (-23286097/10000000000) (23286097/10000000000) pt143.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (39254521/80000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4988668741/10000000000) := sin_encl2 _ (265/512) (iadd (39254521/80000000) (4988668741/10000000000) (imul_nn (2473857267/5000000000) (1236942333/2500000000) pt143.2 hd4.1 (by norm_num)) (imul_px (-40899409/10000000000) (40899409/10000000000) pt143.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (8666817807/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (8713486247/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (39254521/80000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (4988668741/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (3683626517/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (3743792549/10000000000) := imul_nn (3683626517/10000000000) (3743792549/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (41710521/200000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (267925781/1250000000) := imul_nn (41710521/200000000) (267925781/1250000000) hp4 hs4 (by norm_num)
  have hS4 : (2544503377/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (540251869/2000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (1081356787/5000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (2310701859/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (3106663/8388608) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (6291949/16777216) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5r : (92074333532389050903/4096000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (2302944708903227191/102400000000000000) := imul_nn (92074333532389050903/4096000000000000000) (2302944708903227191/102400000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (1902845/524288) (1908483/524288) hx5r (by norm_num)
  have hd5 := dtrig _ (1861/512) (2819/524288) (by norm_num) hx5
  have hc5r : (-8833806461/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4391384477/5000000000) := cos_encl2 _ (1861/512) (isub (-8833806461/10000000000) (-4391384477/5000000000) (imul_py (-8808351371/10000000000) (-2202056011/2500000000) pt144.1 hd5.1 (by norm_num)) (imul_nx (-2545509/1000000000) (2545509/1000000000) pt144.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-4781592197/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1171700499/2500000000) := sin_encl2 _ (1861/512) (iadd (-4781592197/10000000000) (-1171700499/2500000000) (imul_py (-2367115657/5000000000) (-4734162879/10000000000) pt144.2 hd5.1 (by norm_num)) (imul_nx (-47360883/10000000000) (47360883/10000000000) pt144.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-8833806461/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-4391384477/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-4781592197/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-1171700499/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-1656468503/5000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-650527557/2000000000) := imul_px (-1656468503/5000000000) (-650527557/2000000000) hp5 hc5 (by norm_num)
  have hi5 : (-896618791/5000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-1735724729/10000000000) := imul_px (-896618791/5000000000) (-1735724729/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (-768433629/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-13784461/250000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (46184499/1250000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (57497713/1000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (86751/262144) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (2815167/8388608) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6r : (102504767475014365289/4096000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (5127657249039394801/204800000000000000) := imul_nn (102504767475014365289/4096000000000000000) (5127657249039394801/204800000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (3238013/524288) (3244419/524288) hx6r (by norm_num)
  have hd6 := dtrig _ (12661/2048) (3203/524288) (by norm_num) hx6
  have hc6r : (2485658131/2500000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9955144733/10000000000) := cos_encl2 _ (12661/2048) (isub (2485658131/2500000000) (9955144733/10000000000) (imul_nn (9948795797/10000000000) (497449073/500000000) pt145.1 hd6.1 (by norm_num)) (imul_nx (-6163273/10000000000) (6163273/10000000000) pt145.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-534812767/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-23701133/250000000) := sin_encl2 _ (12661/2048) (iadd (-534812767/5000000000) (-23701133/250000000) (imul_py (-1008844841/10000000000) (-1008826013/10000000000) pt145.2 hd6.1 (by norm_num)) (imul_px (-60780693/10000000000) (60780693/10000000000) pt145.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (2485658131/2500000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (9955144733/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-534812767/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-23701133/250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (1645151737/5000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (167044371/500000000) := imul_nn (1645151737/5000000000) (167044371/500000000) hp6 hc6 (by norm_num)
  have hi6 : (-179479987/5000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-156867751/5000000000) := imul_px (-179479987/5000000000) (-156867751/5000000000) hp6 hs6 (by norm_num)
  have hS6 : (504373969/2000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (139475449/500000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (5258009/5000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (65310407/2500000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (2524095/8388608) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (5125527/16777216) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7r : (111323573717251968211/4096000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (6961007080711305759/256000000000000000) := imul_nn (111323573717251968211/4096000000000000000) (6961007080711305759/256000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (1072585/524288) (1079351/524288) hx7r (by norm_num)
  have hd7 := dtrig _ (4203/2048) (3383/524288) (by norm_num) hx7
  have hc7r : (-1171959221/2500000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4573359231/10000000000) := cos_encl2 _ (4203/2048) (isub (-1171959221/2500000000) (-4573359231/10000000000) (imul_py (-2315323129/5000000000) (-4630549857/10000000000) pt146.1 hd7.1 (by norm_num)) (imul_px (-28595313/5000000000) (28595313/5000000000) pt146.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (2208295287/2500000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (1111640589/1250000000) := sin_encl2 _ (4203/2048) (iadd (2208295287/2500000000) (1111640589/1250000000) (imul_nn (8863060673/10000000000) (8863245187/10000000000) pt146.2 hd7.1 (by norm_num)) (imul_nx (-1195181/400000000) (1195181/400000000) pt146.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-1171959221/2500000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-4573359231/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (2208295287/2500000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (1111640589/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-1432158621/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-68805177/500000000) := imul_px (-1432158621/10000000000) (-68805177/500000000) hp7 hc7 (by norm_num)
  have hi7 : (2657865091/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (679223997/2500000000) := imul_nn (2657865091/10000000000) (679223997/2500000000) hp7 hs7 (by norm_num)
  have hS7 : (136213903/1250000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (1104223/7812500) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (2668381109/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (186133601/625000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (36319/131072) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (4724977/16777216) := rpow_mid 8 (by norm_num) rp19 rp20 h1 h2
  have hx8r : (118962771157908247309/4096000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (29754729019909522643/1024000000000000000) := imul_nn (118962771157908247309/4096000000000000000) (29754729019909522643/1024000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (4100877/1048576) (4115699/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (1003/256) (7411/1048576) (by norm_num) hx8
  have hc8r : (-1436819589/2000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1771218371/2500000000) := cos_encl2 _ (1003/256) (isub (-1436819589/2000000000) (-1771218371/2500000000) (imul_py (-1783643703/2500000000) (-7134396617/10000000000) pt147.1 hd8.1 (by norm_num)) (imul_nx (-49523133/10000000000) (49523133/10000000000) pt147.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-7057410143/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1391277069/2000000000) := sin_encl2 _ (1003/256) (iadd (-7057410143/10000000000) (-1391277069/2000000000) (imul_py (-218968289/312500000) (-10948141/15625000) pt147.2 hd8.1 (by norm_num)) (imul_nx (-10084979/2000000000) (10084979/2000000000) pt147.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-1436819589/2000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-1771218371/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-7057410143/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-1391277069/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-50581541/250000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-1963161621/10000000000) := imul_px (-50581541/250000000) (-1963161621/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (-993791241/5000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-481889647/2500000000) := imul_px (-993791241/5000000000) (-481889647/2500000000) hp8 hs8 (by norm_num)
  have hS8 : (-58346901/625000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-549756181/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (680798627/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (262644757/2500000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (4322879/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (4397731/16777216) := rpow_mid 9 (by norm_num) rp22 rp23 h1 h2
  have hx9r : (31425255211193565589/1024000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (31440086477116721299/1024000000000000000) := imul_nn (31425255211193565589/1024000000000000000) (31440086477116721299/1024000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (5825367/1048576) (5841065/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (11393/2048) (7849/1048576) (by norm_num) hx9
  have hc9r : (18667947/25000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (7566126587/10000000000) := cos_encl2 _ (11393/2048) (isub (18667947/25000000) (7566126587/10000000000) (imul_nn (37582737/50000000) (7516757987/10000000000) pt148.1 hd9.1 (by norm_num)) (imul_nx (-246843/50000000) (246843/50000000) pt148.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-6651593707/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-817359651/1250000000) := sin_encl2 _ (11393/2048) (iadd (-6651593707/10000000000) (-817359651/1250000000) (imul_py (-1648831961/2500000000) (-6595143071/10000000000) pt148.2 hd9.1 (by norm_num)) (imul_px (-56265863/10000000000) (56265863/10000000000) pt148.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (18667947/25000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (7566126587/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-6651593707/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-817359651/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (1924020673/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (4958181/25000000) := imul_nn (1924020673/10000000000) (4958181/25000000) hp9 hc9 (by norm_num)
  have hi9 : (-435887573/2500000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-42120777/250000000) := imul_px (-435887573/2500000000) (-42120777/250000000) hp9 hs9 (by norm_num)
  have hS9 : (990470257/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (1433516219/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-212550333/2000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-158563013/2500000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (4050719/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (1031063/4194304) := rpow_mid 10 (by norm_num) rp25 rp26 h1 h2
  have hx10r : (13172859058504282999/409600000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (16473845047832283921/512000000000000000) := imul_nn (13172859058504282999/409600000000000000) (16473845047832283921/512000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (780505/1048576) (796455/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (385/512) (7975/1048576) (by norm_num) hx10
  have hc10r : (3625699631/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (7355512471/10000000000) := cos_encl2 _ (385/512) (isub (3625699631/5000000000) (7355512471/10000000000) (imul_nn (912918781/1250000000) (1460712297/2000000000) pt149.1 hd10.1 (by norm_num)) (imul_px (-25975493/5000000000) (25975493/5000000000) pt149.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (423432513/625000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (6886213011/10000000000) := sin_encl2 _ (385/512) (iadd (423432513/625000000) (6886213011/10000000000) (imul_nn (683046783/1000000000) (6830665389/10000000000) pt149.2 hd10.1 (by norm_num)) (imul_px (-27773811/5000000000) (27773811/5000000000) pt149.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (3625699631/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (7355512471/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (423432513/625000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (6886213011/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (875394963/5000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (1808165731/10000000000) := imul_nn (875394963/5000000000) (1808165731/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (1635748029/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (169280039/1000000000) := imul_nn (1635748029/10000000000) (169280039/1000000000) hp10 hs10 (by norm_num)
  have hS10 : (2741260183/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (64833639/200000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (143249091/2500000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (529274169/5000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (3819311/16777216) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (972885/4194304) := rpow_mid 11 (by norm_num) rp28 rp29 h1 h2
  have hx11r : (68590595330734200853/2048000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (34311483458484654267/1024000000000000000) := imul_nn (68590595330734200853/2048000000000000000) (34311483458484654267/1024000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (1088197/524288) (1096507/524288) hx11r (by norm_num)
  have hd11 := dtrig _ (4267/2048) (4155/524288) (by norm_num) hx11
  have hc11r : (-4974377313/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4836102079/10000000000) := cos_encl2 _ (4267/2048) (isub (-4974377313/10000000000) (-4836102079/10000000000) (imul_py (-2452658359/5000000000) (-2452581337/5000000000) pt150.1 hd11.1 (by norm_num)) (imul_px (-13812119/2000000000) (13812119/2000000000) pt150.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (67774103/78125000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (8753108439/10000000000) := sin_encl2 _ (4267/2048) (iadd (67774103/78125000) (8753108439/10000000000) (imul_nn (544622499/625000000) (8714233639/10000000000) pt150.2 hd11.1 (by norm_num)) (imul_nx (-97187/25000000) (97187/25000000) pt150.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-4974377313/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-4836102079/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (67774103/78125000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (8753108439/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-36057063/312500000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-137616529/1250000000) := imul_px (-36057063/312500000) (-137616529/1250000000) hp11 hc11 (by norm_num)
  have hi11 : (1974871651/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (507579321/2500000000) := imul_nn (1974871651/10000000000) (507579321/2500000000) hp11 hs11 (by norm_num)
  have hS11 : (1587434167/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (1070374859/5000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (509573603/2000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (1544432811/5000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (3619615/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (230661/1048576) := rpow_mid 12 (by norm_num) rp31 rp32 h1 h2
  have hx12r : (142159024527668087167/4096000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (35556529251829269937/1024000000000000000) := imul_nn (142159024527668087167/4096000000000000000) (35556529251829269937/1024000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (3450237/1048576) (3467907/1048576) hx12r (by norm_num)
  have hd12 := dtrig _ (1689/512) (8835/1048576) (by norm_num) hx12
  have hc12r : (-9889833189/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9863095227/10000000000) := cos_encl2 _ (1689/512) (isub (-9889833189/10000000000) (-9863095227/10000000000) (imul_py (-9876639501/10000000000) (-1975257783/2000000000) pt151.1 hd12.1 (by norm_num)) (imul_nx (-1649211/1250000000) (1649211/1250000000) pt151.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-1649101559/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-741305261/5000000000) := sin_encl2 _ (1689/512) (iadd (-1649101559/10000000000) (-741305261/5000000000) (imul_py (-1565883833/10000000000) (-195728531/1250000000) pt151.2 hd12.1 (by norm_num)) (imul_nx (-41608863/5000000000) (41608863/5000000000) pt151.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-9889833189/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-9863095227/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-1649101559/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-741305261/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-2175520719/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-265990253/1250000000) := imul_px (-2175520719/10000000000) (-265990253/1250000000) hp12 hc12 (by norm_num)
  have hi12 : (-362761893/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-319867091/10000000000) := imul_px (-362761893/10000000000) (-319867091/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (-73510819/1250000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (6413847/5000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (1092553061/5000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (2768998531/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (1722573/8388608) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (878721/4194304) := rpow_mid 13 (by norm_num) rp34 rp35 h1 h2
  have hx13r : (146738187790963408191/4096000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (3670186035592991087/102400000000000000) := imul_nn (146738187790963408191/4096000000000000000) (3670186035592991087/102400000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (4622985/1048576) (4641143/1048576) hx13r (by norm_num)
  have hd13 := dtrig _ (9047/2048) (9079/1048576) (by norm_num) hx13
  have hc13r : (-1494684637/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-282356803/1000000000) := cos_encl2 _ (9047/2048) (isub (-1494684637/5000000000) (-282356803/1000000000) (imul_py (-2906523127/10000000000) (-2906414177/10000000000) pt152.1 hd13.1 (by norm_num)) (imul_nx (-82846147/10000000000) (82846147/10000000000) pt152.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-2398363311/2500000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9542762851/10000000000) := sin_encl2 _ (9047/2048) (iadd (-2398363311/2500000000) (-9542762851/10000000000) (imul_py (-9568287377/10000000000) (-4783964359/5000000000) pt152.2 hd13.1 (by norm_num)) (imul_nx (-25165867/10000000000) (25165867/10000000000) pt152.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-1494684637/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-282356803/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-2398363311/2500000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-9542762851/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-78285383/1250000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-579810387/10000000000) := imul_px (-78285383/1250000000) (-579810387/10000000000) hp13 hc13 (by norm_num)
  have hi13 : (-200986119/1000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-979787447/5000000000) := imul_px (-200986119/1000000000) (-979787447/5000000000) hp13 hs13 (by norm_num)
  have hS13 : (-75898101/625000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-566982693/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (43811233/2500000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (809423637/10000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (205695/1048576) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (839921/4194304) := rpow_mid 14 (by norm_num) rp37 rp38 h1 h2
  have hx14r : (1887222884623820411/51200000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (4720283916184689871/128000000000000000) := imul_nn (1887222884623820411/51200000000000000) (4720283916184689871/128000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (2854167/524288) (2863337/524288) hx14r (by norm_num)
  have hd14 := dtrig _ (11167/2048) (4585/524288) (by norm_num) hx14
  have hc14r : (1669971143/2500000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (3404637137/5000000000) := cos_encl2 _ (11167/2048) (isub (1669971143/2500000000) (3404637137/5000000000) (imul_nn (3372225233/5000000000) (337235419/500000000) pt153.1 hd14.1 (by norm_num)) (imul_nx (-32282947/5000000000) (32282947/5000000000) pt153.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-7441998671/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7323748789/10000000000) := sin_encl2 _ (11167/2048) (iadd (-7441998671/10000000000) (-7323748789/10000000000) (imul_py (-7383014891/10000000000) (-7382732569/10000000000) pt153.2 hd14.1 (by norm_num)) (imul_px (-2949189/500000000) (2949189/500000000) pt153.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (1669971143/2500000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (3404637137/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-7441998671/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-7323748789/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (655183247/5000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (272715209/2000000000) := imul_nn (655183247/5000000000) (272715209/2000000000) hp14 hc14 (by norm_num)
  have hi14 : (-1490280859/10000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-1436670787/10000000000) := imul_px (-1490280859/10000000000) (-1436670787/10000000000) hp14 hs14 (by norm_num)
  have hS14 : (47998439/5000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (99574169/1250000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-1315035927/10000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (-12544943/200000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (385/2048) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (3221363/16777216) := rpow_mid 15 (by norm_num) rp40 rp41 h1 h2
  have hx15r : (154924843954802612639/4096000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (151365196592126231/4000000000000000) := imul_nn (154924843954802612639/4096000000000000000) (151365196592126231/4000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 6 (130371/1048576) (149181/1048576) hx15r (by norm_num)
  have hd15 := dtrig _ (273/2048) (9405/1048576) (by norm_num) hx15
  have hc15r : (1979793307/2000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (992320677/1000000000) := cos_encl2 _ (273/2048) (isub (1979793307/2000000000) (992320677/1000000000) (imul_nn (1982177463/2000000000) (991128599/1000000000) pt154.1 hd15.1 (by norm_num)) (imul_px (-596039/500000000) (596039/500000000) pt154.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (248022553/2000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1417960961/10000000000) := sin_encl2 _ (273/2048) (iadd (248022553/2000000000) (1417960961/10000000000) (imul_nn (332252533/2500000000) (664531797/5000000000) pt154.2 hd15.1 (by norm_num)) (imul_px (-88897367/10000000000) (88897367/10000000000) pt154.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (1979793307/2000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (992320677/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (248022553/2000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (1417960961/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (372177941/2000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (476334261/2500000000) := imul_nn (372177941/2000000000) (476334261/2500000000) hp15 hc15 (by norm_num)
  have hi15 : (233126667/10000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (8508129/312500000) := imul_nn (233126667/10000000000) (8508129/312500000) hp15 hs15 (by norm_num)
  have hS15 : (1956886583/10000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (675482599/2500000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-54095463/500000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-177493511/5000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (3030761/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (3097131/16777216) := rpow_mid 16 (by norm_num) rp43 rp44 h1 h2
  have hx16r : (79308514105280955989/2048000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (9918243006635458221/256000000000000000) := imul_nn (79308514105280955989/2048000000000000000) (9918243006635458221/256000000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (268777/262144) (273687/262144) hx16r (by norm_num)
  have hd16 := dtrig _ (2119/2048) (2455/262144) (by norm_num) hx16
  have hc16r : (5027379119/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (5188624991/10000000000) := cos_encl2 _ (2119/2048) (isub (5027379119/10000000000) (5188624991/10000000000) (imul_nn (5107890053/10000000000) (5108114057/10000000000) pt155.1 hd16.1 (by norm_num)) (imul_px (-40255467/5000000000) (40255467/5000000000) pt155.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (8548713083/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (2161191473/2500000000) := sin_encl2 _ (2119/2048) (iadd (8548713083/10000000000) (2161191473/2500000000) (imul_nn (8596550989/10000000000) (4298463993/5000000000) pt155.2 hd16.1 (by norm_num)) (imul_px (-23918953/5000000000) (23918953/5000000000) pt155.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (5027379119/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (5188624991/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (8548713083/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (2161191473/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (908183131/10000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (957837779/10000000000) := imul_nn (908183131/10000000000) (957837779/10000000000) hp16 hc16 (by norm_num)
  have hi16 : (48259471/312500000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (1595853117/10000000000) := imul_nn (48259471/312500000) (1595853117/10000000000) hp16 hs16 (by norm_num)
  have hS16 : (1432534857/5000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (146390727/400000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (115598453/2500000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (248173219/2000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (2919455/16777216) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (2984801/16777216) := rpow_mid 17 (by norm_num) rp46 rp47 h1 h2
  have hx17r : (40521325550014571171/1024000000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (40540449740113201299/1024000000000000000) := imul_nn (40521325550014571171/1024000000000000000) (40540449740113201299/1024000000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (1963449/1048576) (1983047/1048576) hx17r (by norm_num)
  have hd17 := dtrig _ (1927/1024) (9799/1048576) (by norm_num) hx17
  have hc17r : (-787362921/2500000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-297138523/1000000000) := cos_encl2 _ (1927/1024) (isub (-787362921/2500000000) (-297138523/1000000000) (imul_py (-765121319/2500000000) (-1530175819/5000000000) pt156.1 hd17.1 (by norm_num)) (imul_px (-11120801/1250000000) (11120801/1250000000) pt156.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (9491143029/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (4774379767/5000000000) := sin_encl2 _ (1927/1024) (iadd (9491143029/10000000000) (4774379767/5000000000) (imul_nn (1189967929/1250000000) (9520159131/10000000000) pt156.2 hd17.1 (by norm_num)) (imul_nx (-28600403/10000000000) (28600403/10000000000) pt156.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (-787362921/2500000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-297138523/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (9491143029/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (4774379767/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (-560312661/10000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-51705989/1000000000) := imul_px (-560312661/10000000000) (-51705989/1000000000) hp17 hc17 (by norm_num)
  have hi17 : (825791507/5000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (1698800743/10000000000) := imul_nn (825791507/5000000000) (1698800743/10000000000) hp17 hs17 (by norm_num)
  have hS17 : (2304757053/10000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (628541657/2000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (1056988413/5000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (1469833419/5000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (704565/4194304) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (720657/4194304) := rpow_mid 18 (by norm_num) rp49 rp50 h1 h2
  have hx18r : (20669409737178483727/512000000000000000) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (2067916474187451577/51200000000000000) := imul_nn (20669409737178483727/512000000000000000) (2067916474187451577/51200000000000000) hT hL18 (by norm_num)
  have hx18 := ared 6 (1400091/524288) (1410277/524288) hx18r (by norm_num)
  have hd18 := dtrig _ (5489/2048) (5093/524288) (by norm_num) hx18
  have hc18r : (-4498737387/5000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8910554357/10000000000) := cos_encl2 _ (5489/2048) (isub (-4498737387/5000000000) (-8910554357/10000000000) (imul_py (-4477112903/5000000000) (-358152133/400000000) pt157.1 hd18.1 (by norm_num)) (imul_px (-5406121/1250000000) (5406121/1250000000) pt157.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18r : (4364979983/10000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (4539155013/10000000000) := sin_encl2 _ (5489/2048) (iadd (4364979983/10000000000) (4539155013/10000000000) (imul_nn (2225981233/5000000000) (445217253/1000000000) pt157.2 hd18.1 (by norm_num)) (imul_nx (-86982483/10000000000) (86982483/10000000000) pt157.1 hd18.2 (by norm_num)) (by norm_num))
  have hc18 : (-4498737387/5000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-8910554357/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc18r; exact hc18r
  have hs18 : (4364979983/10000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (4539155013/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs18r; exact hs18r
  have hr18 : (-1545928283/10000000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-187100909/1250000000) := imul_px (-1545928283/10000000000) (-187100909/1250000000) hp18 hc18 (by norm_num)
  have hi18 : (183308847/2500000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (389954309/5000000000) := imul_nn (183308847/2500000000) (389954309/5000000000) hp18 hs18 (by norm_num)
  have hS18 : (75882877/1000000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (1645901013/10000000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (1423606107/5000000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (116236733/312500000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (2725767/16777216) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (2789201/16777216) := rpow_mid 19 (by norm_num) rp52 rp53 h1 h2
  have hx19r : (168448409559079032291/4096000000000000000) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (5266497169113176353/128000000000000000) := imul_nn (168448409559079032291/4096000000000000000) (5266497169113176353/128000000000000000) hT hL19 (by norm_num)
  have hx19 := ared 6 (1796047/524288) (1806385/524288) hx19r (by norm_num)
  have hd19 := dtrig _ (1759/512) (5169/524288) (by norm_num) hx19
  have hc19r : (-959962231/1000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-95420259/100000000) := cos_encl2 _ (1759/512) (isub (-959962231/1000000000) (-95420259/100000000) (imul_py (-4785528343/5000000000) (-2392647881/2500000000) pt158.1 hd19.1 (by norm_num)) (imul_nx (-3570703/1250000000) (3570703/1250000000) pt158.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19r : (-598350549/2000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1401444101/5000000000) := sin_encl2 _ (1759/512) (iadd (-598350549/2000000000) (-1401444101/5000000000) (imul_py (-1448695441/5000000000) (-579450013/2000000000) pt158.2 hd19.1 (by norm_num)) (imul_nx (-94361863/10000000000) (94361863/10000000000) pt158.1 hd19.2 (by norm_num)) (by norm_num))
  have hc19 : (-959962231/1000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-95420259/100000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc19r; exact hc19r
  have hs19 : (-598350549/2000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-1401444101/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs19r; exact hs19r
  have hr19 : (-199491353/1250000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-155027743/1000000000) := imul_px (-199491353/1250000000) (-155027743/1000000000) hp19 hc19 (by norm_num)
  have hi19 : (-62172113/1250000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-28461293/625000000) := imul_px (-62172113/1250000000) (-28461293/625000000) hp19 hs19 (by norm_num)
  have hS19 : (-418551027/5000000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (95623583/10000000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (234983531/1000000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (204012173/625000000) := SI_step 18 hI18 hi19 (by norm_num)
  have hL20 := logb20
  have hp20 : (660207/4194304) ≤ (((20:ℕ)):ℝ)^(-σ) ∧ (((20:ℕ)):ℝ)^(-σ) ≤ (337921/2097152) := rpow_mid 20 (by norm_num) rp55 rp56 h1 h2
  have hx20r : (171382847637696380241/4096000000000000000) ≤ t * Real.log (((20:ℕ)):ℝ) ∧ t * Real.log (((20:ℕ)):ℝ) ≤ (42865933102296878083/1024000000000000000) := imul_nn (171382847637696380241/4096000000000000000) (42865933102296878083/1024000000000000000) hT hL20 (by norm_num)
  have hx20 := ared 6 (1085905/262144) (1091119/262144) hx20r (by norm_num)
  have hd20 := dtrig _ (1063/256) (2607/262144) (by norm_num) hx20
  have hc20r : (-5396501609/10000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-5227726077/10000000000) := cos_encl2 _ (1063/256) (isub (-5396501609/10000000000) (-5227726077/10000000000) (imul_py (-5312245191/10000000000) (-1062396499/2000000000) pt159.1 hd20.1 (by norm_num)) (imul_nx (-42128209/5000000000) (42128209/5000000000) pt159.2 hd20.2 (by norm_num)) (by norm_num))
  have hs20r : (-341005627/400000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-168381241/200000000) := sin_encl2 _ (1063/256) (iadd (-341005627/400000000) (-168381241/200000000) (imul_py (-2118077711/2500000000) (-8471891881/10000000000) pt159.2 hd20.1 (by norm_num)) (imul_nx (-52829831/10000000000) (52829831/10000000000) pt159.1 hd20.2 (by norm_num)) (by norm_num))
  have hc20 : (-5396501609/10000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ≤ (-5227726077/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc20r; exact hc20r
  have hs20 : (-341005627/400000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ≤ (-168381241/200000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs20r; exact hs20r
  have hr20 : (-108694507/1250000000) ≤ rr 20 σ t ∧ rr 20 σ t ≤ (-822873437/10000000000) := imul_px (-108694507/1250000000) (-822873437/10000000000) hp20 hc20 (by norm_num)
  have hi20 : (-34342099/250000000) ≤ ii 20 σ t ∧ ii 20 σ t ≤ (-662603819/5000000000) := imul_px (-34342099/250000000) (-662603819/5000000000) hp20 hs20 (by norm_num)
  have hS20 : (-170665811/1000000000) ≤ SR 20 σ t ∧ SR 20 σ t ≤ (-363624927/5000000000) := SR_step 19 hS19 hr20 (by norm_num)
  have hI20 : (19523027/200000000) ≤ SI 20 σ t ∧ SI 20 σ t ≤ (193898713/1000000000) := SI_step 19 hI19 hi20 (by norm_num)
  have hL21 := logb21
  have hp21 : (1281245/8388608) ≤ (((21:ℕ)):ℝ)^(-σ) ∧ (((21:ℕ)):ℝ)^(-σ) ≤ (164011/1048576) := rpow_mid 21 (by norm_num) rp77 rp78 h1 h2
  have hx21r : (174174084139665415529/4096000000000000000) ≤ t * Real.log (((21:ℕ)):ℝ) ∧ t * Real.log (((21:ℕ)):ℝ) ≤ (272275447258733093/6400000000000000) := imul_nn (174174084139665415529/4096000000000000000) (272275447258733093/6400000000000000) hT hL21 (by norm_num)
  have hx21 := ared 6 (5058177/1048576) (5079423/1048576) hx21r (by norm_num)
  have hd21 := dtrig _ (2475/512) (10623/1048576) (by norm_num) hx21
  have hc21r : (556168357/5000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1313520557/10000000000) := cos_encl2 _ (2475/512) (isub (556168357/5000000000) (1313520557/10000000000) (imul_nn (151612189/1250000000) (1212959759/10000000000) pt160.1 hd21.1 (by norm_num)) (imul_nx (-50280399/5000000000) (50280399/5000000000) pt160.2 hd21.2 (by norm_num)) (by norm_num))
  have hs21r : (-2484613049/2500000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1239170763/1250000000) := sin_encl2 _ (2475/512) (iadd (-2484613049/2500000000) (-1239170763/1250000000) (imul_py (-9926163843/10000000000) (-9925654457/10000000000) pt160.2 hd21.1 (by norm_num)) (imul_px (-12288353/10000000000) (12288353/10000000000) pt160.1 hd21.2 (by norm_num)) (by norm_num))
  have hc21 : (556168357/5000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ≤ (1313520557/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc21r; exact hc21r
  have hs21 : (-2484613049/2500000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ≤ (-1239170763/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs21r; exact hs21r
  have hr21 : (849471/50000000) ≤ rr 21 σ t ∧ rr 21 σ t ≤ (102725897/5000000000) := imul_nn (849471/50000000) (102725897/5000000000) hp21 hc21 (by norm_num)
  have hi21 : (-777251951/5000000000) ≤ ii 21 σ t ∧ ii 21 σ t ≤ (-37853273/250000000) := imul_px (-777251951/5000000000) (-37853273/250000000) hp21 hs21 (by norm_num)
  have hS21 : (-153676391/1000000000) ≤ SR 21 σ t ∧ SR 21 σ t ≤ (-26089903/500000000) := SR_step 20 hS20 hr21 (by norm_num)
  have hI21 : (-72294069/1250000000) ≤ SI 21 σ t ∧ SI 21 σ t ≤ (42485621/1000000000) := SI_step 20 hI20 hi21 (by norm_num)
  have hL22 := logb22
  have hp22 : (2489963/16777216) ≤ (((22:ℕ)):ℝ)^(-σ) ∧ (((22:ℕ)):ℝ)^(-σ) ≤ (1275415/8388608) := rpow_mid 22 (by norm_num) rp136 rp137 h1 h2
  have hx22r : (176835447714121951957/4096000000000000000) ≤ t * Real.log (((22:ℕ)):ℝ) ∧ t * Real.log (((22:ℕ)):ℝ) ≤ (44229726465116978817/1024000000000000000) := imul_nn (176835447714121951957/4096000000000000000) (44229726465116978817/1024000000000000000) hT hL22 (by norm_num)
  have hx22 := ared 6 (2869743/524288) (2880529/524288) hx22r (by norm_num)
  have hd22 := dtrig _ (11231/2048) (5393/524288) (by norm_num) hx22
  have hc22r : (1724497201/2500000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (7045836337/10000000000) := cos_encl2 _ (11231/2048) (isub (1724497201/2500000000) (7045836337/10000000000) (imul_nn (6971728143/10000000000) (3486048499/5000000000) pt161.1 hd22.1 (by norm_num)) (imul_nx (-73739339/10000000000) (73739339/10000000000) pt161.2 hd22.2 (by norm_num)) (by norm_num))
  have hs22r : (-7240389663/10000000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-709657581/1000000000) := sin_encl2 _ (11231/2048) (iadd (-7240389663/10000000000) (-709657581/1000000000) (imul_py (-1792168091/2500000000) (-7168293109/10000000000) pt161.2 hd22.1 (by norm_num)) (imul_px (-71717299/10000000000) (71717299/10000000000) pt161.1 hd22.2 (by norm_num)) (by norm_num))
  have hc22 : (1724497201/2500000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ≤ (7045836337/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc22r; exact hc22r
  have hs22 : (-7240389663/10000000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ≤ (-709657581/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs22r; exact hs22r
  have hr22 : (31992303/312500000) ≤ rr 22 σ t ∧ rr 22 σ t ≤ (107125823/1000000000) := imul_nn (31992303/312500000) (107125823/1000000000) hp22 hc22 (by norm_num)
  have hi22 : (-1100838373/10000000000) ≤ ii 22 σ t ∧ ii 22 σ t ≤ (-1053226661/10000000000) := imul_px (-1100838373/10000000000) (-1053226661/10000000000) hp22 hs22 (by norm_num)
  have hS22 : (-256505107/5000000000) ≤ SR 22 σ t ∧ SR 22 σ t ≤ (54946017/1000000000) := SR_step 21 hS21 hr22 (by norm_num)
  have hI22 : (-67167637/400000000) ≤ SI 22 σ t ∧ SI 22 σ t ≤ (-628370451/10000000000) := SI_step 21 hI21 hi22 (by norm_num)
  have hL23 := logb23
  have hp23 : (605645/4194304) ≤ (((23:ℕ)):ℝ)^(-σ) ∧ (((23:ℕ)):ℝ)^(-σ) ≤ (2482661/16777216) := rpow_mid 23 (by norm_num) rp139 rp140 h1 h2
  have hx23r : (89689244299518368527/2048000000000000000) ≤ t * Real.log (((23:ℕ)):ℝ) ∧ t * Real.log (((23:ℕ)):ℝ) ≤ (44865786735743042523/1024000000000000000) := imul_nn (89689244299518368527/2048000000000000000) (44865786735743042523/1024000000000000000) hT hL23 (by norm_num)
  have hx23 := ared 6 (798813/131072) (801571/131072) hx23r (by norm_num)
  have hd23 := dtrig _ (12503/2048) (1379/131072) (by norm_num) hx23
  have hc23r : (4911220259/5000000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (9860284683/10000000000) := cos_encl2 _ (12503/2048) (isub (4911220259/5000000000) (9860284683/10000000000) (imul_nn (9841090257/10000000000) (76887773/78125000) pt162.1 hd23.1 (by norm_num)) (imul_nx (-18649739/10000000000) (18649739/10000000000) pt162.2 hd23.2 (by norm_num)) (by norm_num))
  have hs23r : (-1876174479/10000000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-333797993/2000000000) := sin_encl2 _ (12503/2048) (iadd (-1876174479/10000000000) (-333797993/2000000000) (imul_py (-443157819/2500000000) (-110783323/625000000) pt162.2 hd23.1 (by norm_num)) (imul_px (-103543203/10000000000) (103543203/10000000000) pt162.1 hd23.2 (by norm_num)) (by norm_num))
  have hc23 : (4911220259/5000000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ≤ (9860284683/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc23r; exact hc23r
  have hs23 : (-1876174479/10000000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ≤ (-333797993/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs23r; exact hs23r
  have hr23 : (1418331143/10000000000) ≤ rr 23 σ t ∧ rr 23 σ t ≤ (72955323/500000000) := imul_nn (1418331143/10000000000) (72955323/500000000) hp23 hc23 (by norm_num)
  have hi23 : (-138816393/5000000000) ≤ ii 23 σ t ∧ ii 23 σ t ≤ (-240997177/10000000000) := imul_px (-138816393/5000000000) (-240997177/10000000000) hp23 hs23 (by norm_num)
  have hS23 : (905320929/10000000000) ≤ SR 23 σ t ∧ SR 23 σ t ≤ (200856663/1000000000) := SR_step 22 hS22 hr23 (by norm_num)
  have hI23 : (-1956823711/10000000000) ≤ SI 23 σ t ∧ SI 23 σ t ≤ (-217341907/2500000000) := SI_step 22 hI22 hi23 (by norm_num)
  have hL24 := logb24
  have hp24 : (2359773/16777216) ≤ (((24:ℕ)):ℝ)^(-σ) ∧ (((24:ℕ)):ℝ)^(-σ) ≤ (1209551/8388608) := rpow_mid 24 (by norm_num) rp164 rp165 h1 h2
  have hx24r : (181813281580321580209/4096000000000000000) ≤ t * Real.log (((24:ℕ)):ℝ) ∧ t * Real.log (((24:ℕ)):ℝ) ≤ (45474772258461594487/1024000000000000000) := imul_nn (181813281580321580209/4096000000000000000) (45474772258461594487/1024000000000000000) hT hL24 (by norm_num)
  have hx24 := ared 7 (106263/262144) (111849/262144) hx24r (by norm_num)
  have hd24 := dtrig _ (213/512) (2793/262144) (by norm_num) hx24
  have hc24r : (9103487743/10000000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (9190120259/10000000000) := cos_encl2 _ (213/512) (isub (9103487743/10000000000) (9190120259/10000000000) (imul_nn (9146544413/10000000000) (9147063589/10000000000) pt163.1 hd24.1 (by norm_num)) (imul_px (-4305667/1000000000) (4305667/1000000000) pt163.2 hd24.2 (by norm_num)) (by norm_num))
  have hs24r : (246469067/625000000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (41386483/100000000) := sin_encl2 _ (213/512) (iadd (246469067/625000000) (41386483/100000000) (imul_nn (4040961999/10000000000) (4041191373/10000000000) pt163.2 hd24.1 (by norm_num)) (imul_px (-97456927/10000000000) (97456927/10000000000) pt163.1 hd24.2 (by norm_num)) (by norm_num))
  have hc24 : (9103487743/10000000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ≤ (9190120259/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc24r; exact hc24r
  have hs24 : (246469067/625000000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ≤ (41386483/100000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs24r; exact hs24r
  have hr24 : (320109197/2500000000) ≤ rr 24 σ t ∧ rr 24 σ t ≤ (53004833/400000000) := imul_nn (320109197/2500000000) (53004833/400000000) hp24 hc24 (by norm_num)
  have hi24 : (216667/3906250) ≤ ii 24 σ t ∧ ii 24 σ t ≤ (596750521/10000000000) := imul_nn (216667/3906250) (596750521/10000000000) hp24 hs24 (by norm_num)
  have hS24 : (2185757717/10000000000) ≤ SR 24 σ t ∧ SR 24 σ t ≤ (666737491/2000000000) := SR_step 23 hS23 hr24 (by norm_num)
  have hI24 : (-1402156191/10000000000) ≤ SI 24 σ t ∧ SI 24 σ t ≤ (-272617107/10000000000) := SI_step 23 hI23 hi24 (by norm_num)
  have hL25 := logb25
  have hp25 : (1150531/8388608) ≤ (((25:ℕ)):ℝ)^(-σ) ∧ (((25:ℕ)):ℝ)^(-σ) ≤ (2359667/16777216) := rpow_mid 25 (by norm_num) rp167 rp168 h1 h2
  have hx25r : (23018583383103856063/512000000000000000) ≤ t * Real.log (((25:ℕ)):ℝ) ∧ t * Real.log (((25:ℕ)):ℝ) ≤ (46058894178051937591/1024000000000000000) := imul_nn (23018583383103856063/512000000000000000) (46058894178051937591/1024000000000000000) hT hL25 (by norm_num)
  have hx25 := ared 7 (1022943/1048576) (1045537/1048576) hx25r (by norm_num)
  have hd25 := dtrig _ (505/512) (11297/1048576) (by norm_num) hx25
  have hc25r : (2713693119/5000000000) ≤ Real.cos (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (2803706149/5000000000) := cos_encl2 _ (505/512) (isub (2713693119/5000000000) (2803706149/5000000000) (imul_nn (5517239159/10000000000) (5517559377/10000000000) pt166.1 hd25.1 (by norm_num)) (imul_px (-89852921/10000000000) (89852921/10000000000) pt166.2 hd25.2 (by norm_num)) (by norm_num))
  have hs25r : (8280127941/10000000000) ≤ Real.sin (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (8399500569/10000000000) := sin_encl2 _ (505/512) (iadd (8280127941/10000000000) (8399500569/10000000000) (imul_nn (8339572243/10000000000) (8340056267/10000000000) pt166.2 hd25.1 (by norm_num)) (imul_px (-29722151/5000000000) (29722151/5000000000) pt166.1 hd25.2 (by norm_num)) (by norm_num))
  have hc25 : (2713693119/5000000000) ≤ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ≤ (2803706149/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc25r; exact hc25r
  have hs25 : (8280127941/10000000000) ≤ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ≤ (8399500569/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs25r; exact hs25r
  have hr25 : (18609691/250000000) ≤ rr 25 σ t ∧ rr 25 σ t ≤ (788666353/10000000000) := imul_nn (18609691/250000000) (788666353/10000000000) hp25 hc25 (by norm_num)
  have hi25 : (1135652527/10000000000) ≤ ii 25 σ t ∧ ii 25 σ t ≤ (1181365509/10000000000) := imul_nn (1135652527/10000000000) (1181365509/10000000000) hp25 hs25 (by norm_num)
  have hS25 : (2930145357/10000000000) ≤ SR 25 σ t ∧ SR 25 σ t ≤ (257647113/625000000) := SR_step 24 hS24 hr25 (by norm_num)
  have hI25 : (-16656479/625000000) ≤ SI 25 σ t ∧ SI 25 σ t ≤ (454374201/5000000000) := SI_step 24 hI24 hi25 (by norm_num)
  have hL26 := logb26
  have hp26 : (1123015/8388608) ≤ (((26:ℕ)):ℝ)^(-σ) ∧ (((26:ℕ)):ℝ)^(-σ) ≤ (2303939/16777216) := rpow_mid 26 (by norm_num) rp170 rp171 h1 h2
  have hx26r : (186392444843616901233/4096000000000000000) ≤ t * Real.log (((26:ℕ)):ℝ) ∧ t * Real.log (((26:ℕ)):ℝ) ≤ (46620103362562249729/1024000000000000000) := imul_nn (186392444843616901233/4096000000000000000) (46620103362562249729/1024000000000000000) hT hL26 (by norm_num)
  have hx26 := ared 7 (1597193/1048576) (1620215/1048576) hx26r (by norm_num)
  have hd26 := dtrig _ (1571/1024) (11511/1048576) (by norm_num) hx26
  have hc26r : (32044831/1250000000) ≤ Real.cos (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (11894711/250000000) := cos_encl2 _ (1571/1024) (isub (32044831/1250000000) (11894711/250000000) (imul_nn (183031257/5000000000) (183042287/5000000000) pt169.1 hd26.1 (by norm_num)) (imul_px (-54851933/5000000000) (54851933/5000000000) pt169.2 hd26.2 (by norm_num)) (by norm_num))
  have hs26r : (4994337961/5000000000) ≤ Real.sin (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (4998657821/5000000000) := sin_encl2 _ (1571/1024) (iadd (4994337961/5000000000) (4998657821/5000000000) (imul_nn (4996347353/5000000000) (4996648429/5000000000) pt169.2 hd26.1 (by norm_num)) (imul_px (-125587/312500000) (125587/312500000) pt169.1 hd26.2 (by norm_num)) (by norm_num))
  have hc26 : (32044831/1250000000) ≤ Real.cos (t * Real.log (((26:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((26:ℕ)):ℝ)) ≤ (11894711/250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc26r; exact hc26r
  have hs26 : (4994337961/5000000000) ≤ Real.sin (t * Real.log (((26:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((26:ℕ)):ℝ)) ≤ (4998657821/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs26r; exact hs26r
  have hr26 : (34319711/10000000000) ≤ rr 26 σ t ∧ rr 26 σ t ≤ (6533787/1000000000) := imul_nn (34319711/10000000000) (6533787/1000000000) hp26 hc26 (by norm_num)
  have hi26 : (267444441/2000000000) ≤ ii 26 σ t ∧ ii 26 σ t ≤ (1372886027/10000000000) := imul_nn (267444441/2000000000) (1372886027/10000000000) hp26 hs26 (by norm_num)
  have hS26 : (741116267/2500000000) ≤ SR 26 σ t ∧ SR 26 σ t ≤ (2093845839/5000000000) := SR_step 25 hS25 hr26 (by norm_num)
  have hI26 : (1070718541/10000000000) ≤ SI 26 σ t ∧ SI 26 σ t ≤ (2281634429/10000000000) := SI_step 25 hI25 hi26 (by norm_num)
  have e1 := imul_py (-817908531/5000000000) (-1134834283/10000000000) hM hS26 (by norm_num)
  have e2 := imul_nn (7477384889/5000000000) (7970680431/2500000000) hT hI26 (by norm_num)
  have e3 := icmul (446156243/5000000000) (84939231/500000000) (((26:ℕ)):ℝ) (by positivity) hr26 (by norm_num)
  have hPR : (7105632601/5000000000) ≤ PRe 26 σ t ∧ PRe 26 σ t ≤ (32446672061/10000000000) := iadd (7105632601/5000000000) (32446672061/10000000000) (iadd (3329738179/2500000000) (30747887441/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (20702402597/5000000000) (58517265841/10000000000) hT hS26 (by norm_num)
  have f2 := imul_py (-891263449/10000000000) (-409884441/10000000000) hM hI26 (by norm_num)
  have f3 := icmul (3476777733/1000000000) (17847518351/5000000000) (((26:ℕ)):ℝ) (by positivity) hi26 (by norm_num)
  have hPI : (6119652933/10000000000) ≤ PIm 26 σ t ∧ PIm 26 σ t ≤ (616018799/250000000) := isub (6119652933/10000000000) (616018799/250000000) (isub (8362937927/2000000000) (5940852929/1000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (39/64) ≤ σ ∧ σ ≤ (79/128) := ⟨h1, h2⟩
  have h2s : (7/32) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (15/64) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-12761303/5000000000) (-6569007/5000000000) hM hr26 (by norm_num)
  have u2 := imul_nn (2334629673/1250000000) (3836841047/2000000000) hT hi26 (by norm_num)
  have hY := iadd (9325757389/5000000000) (19171067221/10000000000) u1 u2 (by norm_num)
  have v1 := imul_nn (479344811/10000000000) (182601481/2000000000) hT hr26 (by norm_num)
  have v2 := imul_py (-107256721/2000000000) (-4095243/80000000) hM hi26 (by norm_num)
  have hYI := isub (495625093/5000000000) (144929101/1000000000) v1 v2 (by norm_num)
  have hm := imul_py (-75340271/312500000) (-2332763671/10000000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-977517514229/5000000000) (-122069694437/625000000) hm hsq (by norm_num)
  have hwi := imul_nn (30552902221/10000000000) (6550140381/2000000000) hT h2s (by norm_num)
  have g1 := imul_py (-6386891227/5000000000) (-1340606923/2000000000) hw hr26 (by norm_num)
  have g2 := imul_nn (4085601927/10000000000) (2248149051/5000000000) hwi hi26 (by norm_num)
  have hZ := iadd (-8688180527/10000000000) (-2206736513/10000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (104856677/10000000000) (213986111/10000000000) hwi hr26 (by norm_num)
  have g4 := imul_py (-268404027287/10000000000) (-261174889533/10000000000) hw hi26 (by norm_num)
  have hZI := isub (26127974621/1000000000) (134309006699/5000000000) g3 g4 (by norm_num)
  have hPR2 : (2298942429/5000000000) ≤ PRe2 26 σ t ∧ PRe2 26 σ t ≤ (23113841799/10000000000) := PRe2_encl 26 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (389527657/625000000) ≤ PIm2 26 σ t ∧ PIm2 26 σ t ≤ (25006082039/10000000000) := PIm2_encl 26 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (2298942429/5000000000)^2 ≤ PRe2 26 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (389527657/625000000)^2 ≤ PIm2 26 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 26 σ t (39/64) (79/128) (14309/1024) (2303939/16777216) (2298942429/5000000000) (389527657/625000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp26.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile6 (σ t : ℝ) (h1 : (79/128) ≤ σ) (h2 : σ ≤ (5/8)) (h3 : (28591/2048) ≤ t) (h4 : t ≤ (57209/4096)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (28591/2048) ≤ t ∧ t ≤ (57209/4096) := ⟨h3, h4⟩
  have hM : (-49/128) ≤ σ - 1 ∧ σ - 1 ≤ (-3/8) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2719669/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (10937751/16777216) := rpow_mid 2 (by norm_num) rp79 rp80 h1 h2
  have hx2r : (9908885519681384637/1024000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (19827128526352376153/2048000000000000000) := imul_nn (9908885519681384637/1024000000000000000) (19827128526352376153/2048000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (1778901/524288) (1781547/524288) hx2r (by norm_num)
  have hd2 := dtrig _ (3477/1024) (1323/524288) (by norm_num) hx2
  have hc2r : (-9685702449/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4836497091/5000000000) := cos_encl2 _ (3477/1024) (isub (-9685702449/10000000000) (-4836497091/5000000000) (imul_py (-387174549/400000000) (-4839666453/5000000000) pt115.1 hd2.1 (by norm_num)) (imul_nx (-1584681/2500000000) (1584681/2500000000) pt115.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-1268190059/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-796007/3200000) := sin_encl2 _ (3477/1024) (iadd (-1268190059/5000000000) (-796007/3200000) (imul_py (-627988749/2500000000) (-2511946997/10000000000) pt115.2 hd2.1 (by norm_num)) (imul_nx (-12212561/5000000000) (12212561/5000000000) pt115.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-9685702449/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-4836497091/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-1268190059/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-796007/3200000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-1262900849/2000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-3136079599/5000000000) := imul_px (-1262900849/2000000000) (-3136079599/5000000000) hp2 hc2 (by norm_num)
  have hi2 : (-165356959/1000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-322591597/2000000000) := imul_px (-165356959/1000000000) (-322591597/2000000000) hp2 hs2 (by norm_num)
  have hS2 : (737099151/2000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (1863920401/5000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-165356959/1000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-322591597/2000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (8443431/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4258109/8388608) := rpow_mid 3 (by norm_num) rp81 rp82 h1 h2
  have hx3r : (15705211972641643099/1024000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (62850510422464763791/4096000000000000000) := imul_nn (15705211972641643099/1024000000000000000) (62850510422464763791/4096000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (726335/262144) (728257/262144) hx3r (by norm_num)
  have hd3 := dtrig _ (2841/1024) (961/262144) (by norm_num) hx3
  have hc3r : (-9346599049/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9320216203/10000000000) := cos_encl2 _ (2841/1024) (isub (-9346599049/10000000000) (-9320216203/10000000000) (imul_py (-1866687797/2000000000) (-9333376267/10000000000) pt116.1 hd3.1 (by norm_num)) (imul_px (-102813/78125000) (102813/78125000) pt116.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (3555595393/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (1812025437/5000000000) := sin_encl2 _ (2841/1024) (iadd (3555595393/10000000000) (1812025437/5000000000) (imul_nn (28045399/78125000) (717967039/2000000000) pt116.2 hd3.1 (by norm_num)) (imul_nx (-34215679/10000000000) (34215679/10000000000) pt116.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-9346599049/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-9320216203/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (3555595393/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (1812025437/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-4744391147/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-2345281911/5000000000) := imul_px (-4744391147/10000000000) (-2345281911/5000000000) hp3 hc3 (by norm_num)
  have hi3 : (894708167/5000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (1839590507/10000000000) := imul_nn (894708167/5000000000) (1839590507/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (-33090481/312500000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-48136151/500000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (16980843/1250000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (113316261/5000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (1763487/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (7130765/16777216) := rpow_mid 4 (by norm_num) rp83 rp84 h1 h2
  have hx4r : (19817771039376064089/1024000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (3965425705267935151/204800000000000000) := imul_nn (19817771039376064089/1024000000000000000) (3965425705267935151/204800000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (8253/16384) (8403/16384) hx4r (by norm_num)
  have hd4 := dtrig _ (1041/2048) (75/16384) (by norm_num) hx4
  have hc4r : (217833927/250000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (8758006737/10000000000) := cos_encl2 _ (1041/2048) (isub (217833927/250000000) (8758006737/10000000000) (imul_nn (545977259/625000000) (8735727673/10000000000) pt117.1 hd4.1 (by norm_num)) (imul_px (-2784883/1250000000) (2784883/1250000000) pt117.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (603361951/1250000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (2453462289/5000000000) := sin_encl2 _ (1041/2048) (iadd (603361951/1250000000) (2453462289/5000000000) (imul_nn (1216721149/2500000000) (486693559/1000000000) pt117.2 hd4.1 (by norm_num)) (imul_px (-9997247/2500000000) (9997247/2500000000) pt117.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (217833927/250000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (8758006737/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (603361951/1250000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (2453462289/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (1831757061/5000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (232649177/625000000) := imul_nn (1831757061/5000000000) (232649177/625000000) hp4 hc4 (by norm_num)
  have hi4 : (2029458917/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (1042787017/5000000000) := imul_nn (2029458917/10000000000) (1042787017/5000000000) hp4 hs4 (by norm_num)
  have hS4 : (260461873/1000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (689915953/2500000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (2165305661/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (578051639/2500000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (6135691/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (6213331/16777216) := rpow_mid 5 (by norm_num) rp85 rp86 h1 h2
  have hx5r : (46015439354376677697/2048000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (9207433353249334291/409600000000000000) := imul_nn (46015439354376677697/2048000000000000000) (9207433353249334291/409600000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (1897143/524288) (1902921/524288) hx5r (by norm_num)
  have hd5 := dtrig _ (3711/1024) (2889/524288) (by norm_num) hx5
  have hc5r : (-888426247/1000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8832999397/10000000000) := cos_encl2 _ (3711/1024) (isub (-888426247/1000000000) (-8832999397/10000000000) (imul_py (-442934909/500000000) (-8858563687/10000000000) pt118.1 hd5.1 (by norm_num)) (imul_nx (-2556429/1000000000) (2556429/1000000000) pt118.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-37505227/80000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2295227117/5000000000) := sin_encl2 _ (3711/1024) (iadd (-37505227/80000000) (-2295227117/5000000000) (imul_py (-2319669511/5000000000) (-4639268587/10000000000) pt118.2 hd5.1 (by norm_num)) (imul_nx (-48814353/10000000000) (48814353/10000000000) pt118.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-888426247/1000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-8832999397/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-37505227/80000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-2295227117/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-205639241/625000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-3230366403/10000000000) := imul_px (-205639241/625000000) (-3230366403/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (-1736226601/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-1678801103/10000000000) := imul_px (-1736226601/10000000000) (-1678801103/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (-342804563/5000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-470702591/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (21453953/500000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (633405453/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (5474887/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (5552069/16777216) := rpow_mid 6 (by norm_num) rp87 rp88 h1 h2
  have hx6r : (51228194984672616511/2048000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (20500953495023742901/819200000000000000) := imul_nn (51228194984672616511/2048000000000000000) (20500953495023742901/819200000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (6463231/1048576) (6476033/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (3159/512) (6401/1048576) (by norm_num) hx6
  have hc6r : (992884103/1000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (2485706219/2500000000) := cos_encl2 _ (3159/512) (isub (992884103/1000000000) (2485706219/2500000000) (imul_nn (2483935097/2500000000) (4967962759/5000000000) pt119.1 hd6.1 (by norm_num)) (imul_nx (-3449679/5000000000) (3449679/5000000000) pt119.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-595433871/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-133692447/1250000000) := sin_encl2 _ (3159/512) (iadd (-595433871/5000000000) (-133692447/1250000000) (imul_py (-1130214189/10000000000) (-1130193129/10000000000) pt119.2 hd6.1 (by norm_num)) (imul_px (-60653553/10000000000) (60653553/10000000000) pt119.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (992884103/1000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (2485706219/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-595433871/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-133692447/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (1620032867/5000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (3290370093/10000000000) := imul_nn (1620032867/5000000000) (3290370093/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (-394092791/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-349021453/10000000000) := imul_px (-394092791/10000000000) (-349021453/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (79826769/312500000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (1409833751/5000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (34986269/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (8887/312500) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (2486013/8388608) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (5048195/16777216) := rpow_mid 7 (by norm_num) rp89 rp90 h1 h2
  have hx7r : (55635517071613749989/2048000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (27830893429339093659/1024000000000000000) := imul_nn (55635517071613749989/2048000000000000000) (27830893429339093659/1024000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (133237/65536) (134091/65536) hx7r (by norm_num)
  have hd7 := dtrig _ (4177/2048) (427/65536) (by norm_num) hx7
  have hc7r : (-2287940661/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4459531693/10000000000) := cos_encl2 _ (4177/2048) (isub (-2287940661/5000000000) (-4459531693/10000000000) (imul_py (-903550891/2000000000) (-14117683/31250000) pt120.1 hd7.1 (by norm_num)) (imul_px (-58126867/10000000000) (58126867/10000000000) pt120.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (8891692063/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (8950752313/10000000000) := sin_encl2 _ (4177/2048) (iadd (8891692063/10000000000) (8950752313/10000000000) (imul_nn (4460563753/5000000000) (892131687/1000000000) pt120.2 hd7.1 (by norm_num)) (imul_nx (-29435443/10000000000) (29435443/10000000000) pt120.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-2287940661/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-4459531693/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (8891692063/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (8950752313/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-1376863791/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-330402069/2500000000) := imul_px (-1376863791/10000000000) (-330402069/2500000000) hp7 hc7 (by norm_num)
  have hi7 : (2635104901/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (1346622201/5000000000) := imul_nn (2635104901/10000000000) (1346622201/5000000000) hp7 hs7 (by norm_num)
  have hS7 : (1177592817/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (749029613/5000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (267009117/1000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (1488814201/5000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (2286959/8388608) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (4648837/16777216) := rpow_mid 8 (by norm_num) rp91 rp92 h1 h2
  have hx8r : (59453313118141458491/2048000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (118962771158012710943/4096000000000000000) := imul_nn (59453313118141458491/2048000000000000000) (118962771158012710943/4096000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (2042997/524288) (2050443/524288) hx8r (by norm_num)
  have hd8 := dtrig _ (7995/2048) (3723/524288) (by norm_num) hx8
  have hc8r : (-1820527723/2500000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-448991201/625000000) := cos_encl2 _ (7995/2048) (isub (-1820527723/2500000000) (-448991201/625000000) (imul_py (-7233076237/10000000000) (-7232893871/10000000000) pt121.1 hd8.1 (by norm_num)) (imul_nx (-9806931/2000000000) (9806931/2000000000) pt121.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-6956621957/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1370744571/2000000000) := sin_encl2 _ (7995/2048) (iadd (-6956621957/10000000000) (-1370744571/2000000000) (imul_py (-107894679/156250000) (-1726271339/2500000000) pt121.2 hd8.1 (by norm_num)) (imul_nx (-51362501/10000000000) (51362501/10000000000) pt121.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-1820527723/2500000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-448991201/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-6956621957/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-1370744571/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-252227087/1250000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-391702449/2000000000) := imul_px (-252227087/1250000000) (-391702449/2000000000) hp8 hc8 (by norm_num)
  have hi8 : (-963813113/5000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-1868508239/10000000000) := imul_px (-963813113/5000000000) (-1868508239/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (-840223879/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-460453019/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (46404059/625000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (1109120163/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (4249307/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (1080721/4194304) := rpow_mid 9 (by norm_num) rp93 rp94 h1 h2
  have hx9r : (15705211972648276211/512000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (125701020844878783199/4096000000000000000) := imul_nn (15705211972648276211/512000000000000000) (125701020844878783199/4096000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (5810681/1048576) (5826055/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (2841/512) (7687/1048576) (by norm_num) hx9
  have hc9r : (7373292131/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (1867935431/2500000000) := cos_encl2 _ (2841/512) (isub (7373292131/10000000000) (1867935431/2500000000) (imul_nn (18556043/25000000) (1484523331/2000000000) pt122.1 hd9.1 (by norm_num)) (imul_nx (-49125069/10000000000) (49125069/10000000000) pt122.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-6755515971/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-830813383/1250000000) := sin_encl2 _ (2841/512) (iadd (-6755515971/10000000000) (-830813383/1250000000) (imul_py (-6701101551/10000000000) (-1675230371/2500000000) pt122.2 hd9.1 (by norm_num)) (imul_px (-2720721/500000000) (2720721/500000000) pt122.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (7373292131/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (1867935431/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-6755515971/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-830813383/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (933747943/5000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (9625993/50000000) := imul_nn (933747943/5000000000) (9625993/50000000) hp9 hc9 (by norm_num)
  have hi9 : (-1740653033/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-841708451/5000000000) := imul_px (-1740653033/10000000000) (-841708451/5000000000) hp9 hs9 (by norm_num)
  have hS9 : (1027272007/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (1464745581/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-998188089/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-574296739/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (1989251/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (1012681/4194304) := rpow_mid 10 (by norm_num) rp95 rp96 h1 h2
  have hx10r : (6583321039376600801/204800000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (65864295292573704021/2048000000000000000) := imul_nn (6583321039376600801/204800000000000000) (65864295292573704021/2048000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (764613/1048576) (780603/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (1509/2048) (7995/1048576) (by norm_num) hx10
  have hc10r : (7354667019/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1491469427/2000000000) := cos_encl2 _ (1509/2048) (isub (7354667019/10000000000) (1491469427/2000000000) (imul_nn (3702949719/5000000000) (1851528679/2500000000) pt123.1 hd10.1 (by norm_num)) (imul_px (-51232419/10000000000) (51232419/10000000000) pt123.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (3331335487/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1693951001/2500000000) := sin_encl2 _ (1509/2048) (iadd (3331335487/5000000000) (1693951001/2500000000) (imul_nn (6719139831/10000000000) (6719335147/10000000000) pt123.2 hd10.1 (by norm_num)) (imul_px (-56468857/10000000000) (56468857/10000000000) pt123.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (7354667019/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (1491469427/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (3331335487/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (1693951001/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (436016283/2500000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (1800516547/10000000000) := imul_nn (436016283/2500000000) (1800516547/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (197495891/1250000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (817981717/5000000000) := imul_nn (197495891/1250000000) (817981717/5000000000) hp10 hs10 (by norm_num)
  have hS10 : (2771337139/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (204078883/625000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (581779039/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (212333339/2000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (937107/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (954829/4194304) := rpow_mid 11 (by norm_num) rp97 rp98 h1 h2
  have hx11r : (34279111872275717747/1024000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (137181190661573036967/4096000000000000000) := imul_nn (34279111872275717747/1024000000000000000) (137181190661573036967/4096000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (539955/262144) (544205/262144) hx11r (by norm_num)
  have hd11 := dtrig _ (4235/2048) (2125/262144) (by norm_num) hx11
  have hc11r : (-604976979/1250000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-939430929/2000000000) := cos_encl2 _ (4235/2048) (isub (-604976979/1250000000) (-939430929/2000000000) (imul_py (-596070447/1250000000) (-4768406901/10000000000) pt124.1 hd11.1 (by norm_num)) (imul_px (-2226633/312500000) (2226633/312500000) pt124.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (8750868489/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1103558431/1250000000) := sin_encl2 _ (4235/2048) (iadd (8750868489/10000000000) (1103558431/1250000000) (imul_nn (8789523571/10000000000) (4394906183/5000000000) pt124.2 hd11.1 (by norm_num)) (imul_nx (-19327541/5000000000) (19327541/5000000000) pt124.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-604976979/1250000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-939430929/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (8750868489/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (1103558431/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-550889553/5000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-1049455761/10000000000) := imul_px (-550889553/5000000000) (-1049455761/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (391030317/2000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (31402993/156250000) := imul_nn (391030317/2000000000) (31402993/156250000) hp11 hs11 (by norm_num)
  have hS11 : (1669558033/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (2215806367/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (39639541/156250000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (3071458247/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (443753/2097152) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (904905/4194304) := rpow_mid 12 (by norm_num) rp99 rp100 h1 h2
  have hx12r : (71045966024061918233/2048000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (142159024527772779637/4096000000000000000) := imul_nn (71045966024061918233/2048000000000000000) (142159024527772779637/4096000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (429193/131072) (431351/131072) hx12r (by norm_num)
  have hd12 := dtrig _ (6723/2048) (1079/131072) (by norm_num) hx12
  have hc12r : (-991216661/1000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1236084187/1250000000) := cos_encl2 _ (6723/2048) (isub (-991216661/1000000000) (-1236084187/1250000000) (imul_py (-9900587789/10000000000) (-9900252317/10000000000) pt125.1 hd12.1 (by norm_num)) (imul_nx (-11578821/10000000000) (11578821/10000000000) pt125.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-1488045167/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-331247979/2500000000) := sin_encl2 _ (6723/2048) (iadd (-1488045167/10000000000) (-331247979/2500000000) (imul_py (-351635593/2500000000) (-1406494711/10000000000) pt125.2 hd12.1 (by norm_num)) (imul_nx (-16300559/2000000000) (16300559/2000000000) pt125.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-991216661/1000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-1236084187/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-1488045167/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-331247979/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-2138511927/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-1046211369/5000000000) := imul_px (-2138511927/10000000000) (-1046211369/5000000000) hp12 hc12 (by norm_num)
  have hi12 : (-160520019/5000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-70091383/2500000000) := imul_px (-160520019/5000000000) (-70091383/2500000000) hp12 hs12 (by norm_num)
  have hS12 : (-234476947/5000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (123383629/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (1107945293/5000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (558218543/2000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (3376797/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (3445151/16777216) := rpow_mid 13 (by norm_num) rp101 rp102 h1 h2
  have hx13r : (73334467079155986009/2048000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (14673818779106815787/409600000000000000) := imul_nn (73334467079155986009/2048000000000000000) (14673818779106815787/409600000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (575657/131072) (577879/131072) hx13r (by norm_num)
  have hd13 := dtrig _ (2253/512) (1111/131072) (by norm_num) hx13
  have hc13r : (-3150281681/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1494415293/5000000000) := cos_encl2 _ (2253/512) (isub (-3150281681/10000000000) (-1494415293/5000000000) (imul_py (-306961127/1000000000) (-3069500997/10000000000) pt126.1 hd13.1 (by norm_num)) (imul_nx (-80670411/10000000000) (80670411/10000000000) pt126.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-2385809837/2500000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9490859823/10000000000) := sin_encl2 _ (2253/512) (iadd (-2385809837/2500000000) (-9490859823/10000000000) (imul_py (-2379305133/2500000000) (-9516878639/10000000000) pt126.2 hd13.1 (by norm_num)) (imul_nx (-25409/9765625) (25409/9765625) pt126.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-3150281681/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-1494415293/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-2385809837/2500000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-9490859823/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-323450449/5000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-601570257/10000000000) := imul_px (-323450449/5000000000) (-601570257/10000000000) hp13 hc13 (by norm_num)
  have hi13 : (-979837793/5000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-955125897/5000000000) := imul_px (-979837793/5000000000) (-955125897/5000000000) hp13 hs13 (by norm_num)
  have hS13 : (-139481849/1250000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-119546657/2500000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (51243/2000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (880840921/10000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (3223959/16777216) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (3291125/16777216) := rpow_mid 14 (by norm_num) rp103 rp104 h1 h2
  have hx14r : (943166101387537789/25600000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (18872228846251304971/512000000000000000) := imul_nn (943166101387537789/25600000000000000) (18872228846251304971/512000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (5689799/1048576) (5708345/1048576) hx14r (by norm_num)
  have hd14 := dtrig _ (11131/2048) (9273/1048576) (by norm_num) hx14
  have hc14r : (1309461087/2000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (835027869/1250000000) := cos_encl2 _ (11131/2048) (isub (1309461087/2000000000) (835027869/1250000000) (imul_nn (6613634881/10000000000) (3306946753/5000000000) pt127.1 hd14.1 (by norm_num)) (imul_nx (-33164723/5000000000) (33164723/5000000000) pt127.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-7558916953/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-186041119/250000000) := sin_encl2 _ (11131/2048) (iadd (-7558916953/10000000000) (-186041119/250000000) (imul_py (-3750213751/5000000000) (-7500134211/10000000000) pt127.2 hd14.1 (by norm_num)) (imul_px (-58489451/10000000000) (58489451/10000000000) pt127.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (1309461087/2000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (835027869/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-7558916953/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-186041119/250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (629074701/5000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (81902179/625000000) := imul_nn (629074701/5000000000) (81902179/625000000) hp14 hc14 (by norm_num)
  have hi14 : (-1482805047/10000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-357502067/2500000000) := imul_px (-1482805047/10000000000) (-357502067/2500000000) hp14 hs14 (by norm_num)
  have hS14 : (14229461/1000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (208062059/2500000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-1226590047/10000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (-549167347/10000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (3087895/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (3153925/16777216) := rpow_mid 15 (by norm_num) rp105 rp106 h1 h2
  have hx15r : (77425863299686439161/2048000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (605175171698857331/16000000000000000) := imul_nn (77425863299686439161/2048000000000000000) (605175171698857331/16000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 6 (111279/1048576) (130385/1048576) hx15r (by norm_num)
  have hd15 := dtrig _ (59/512) (9553/1048576) (by norm_num) hx15
  have hc15r : (992279123/1000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1988830757/2000000000) := cos_encl2 _ (59/512) (isub (992279123/1000000000) (1988830757/2000000000) (imul_nn (4966633191/5000000000) (9933678633/10000000000) pt128.1 hd15.1 (by norm_num)) (imul_px (-654697/625000000) (654697/625000000) pt128.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (529623557/5000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (310073853/2500000000) := sin_encl2 _ (59/512) (iadd (529623557/5000000000) (310073853/2500000000) (imul_nn (287436851/2500000000) (574897561/5000000000) pt128.2 hd15.1 (by norm_num)) (imul_px (-9050029/1000000000) (9050029/1000000000) pt128.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (992279123/1000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (1988830757/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (529623557/5000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (310073853/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (456579587/2500000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (1869387343/10000000000) := imul_nn (456579587/2500000000) (1869387343/10000000000) hp15 hc15 (by norm_num)
  have hi15 : (97478743/5000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (233161373/10000000000) := imul_nn (97478743/5000000000) (233161373/10000000000) hp15 hs15 (by norm_num)
  have hS15 : (984306479/5000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (2701635579/10000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-1031632561/10000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-158002987/5000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (1482909/8388608) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (1515383/8388608) := rpow_mid 16 (by norm_num) rp107 rp108 h1 h2
  have hx16r : (39635542078765365811/1024000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (39654257052666708321/1024000000000000000) := imul_nn (39635542078765365811/1024000000000000000) (39654257052666708321/1024000000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (8253/8192) (8403/8192) hx16r (by norm_num)
  have hd16 := dtrig _ (1041/1024) (75/8192) (by norm_num) hx16
  have hc16r : (5184517507/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (42723497/80000000) := cos_encl2 _ (1041/1024) (isub (5184517507/10000000000) (42723497/80000000) (imul_nn (5262367039/10000000000) (5262587593/10000000000) pt129.1 hd16.1 (by norm_num)) (imul_px (-19462383/2500000000) (19462383/2500000000) pt129.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (4227353993/5000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (2137856303/2500000000) := sin_encl2 _ (1041/1024) (iadd (4227353993/5000000000) (2137856303/2500000000) (imul_nn (1700577683/2000000000) (8503244783/10000000000) pt129.2 hd16.1 (by norm_num)) (imul_px (-48180429/10000000000) (48180429/10000000000) pt129.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (5184517507/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (42723497/80000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (4227353993/5000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (2137856303/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (458250503/5000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (964737849/10000000000) := imul_nn (458250503/5000000000) (964737849/10000000000) hp16 hc16 (by norm_num)
  have hi16 : (747296963/5000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (38619889/250000000) := imul_nn (747296963/5000000000) (38619889/250000000) hp16 hs16 (by norm_num)
  have hS16 : (721278491/2500000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (916593357/2500000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (92592273/2000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (614394793/5000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (2855545/16777216) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (729865/4194304) := rpow_mid 17 (by norm_num) rp109 rp110 h1 h2
  have hx17r : (20251100679971099029/512000000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (162085302200163263199/4096000000000000000) := imul_nn (20251100679971099029/512000000000000000) (162085302200163263199/4096000000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (1943865/1048576) (1963719/1048576) hx17r (by norm_num)
  have hd17 := dtrig _ (477/256) (9927/1048576) (by norm_num) hx17
  have hc17r : (-1486987809/5000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-558509043/2000000000) := cos_encl2 _ (477/256) (isub (-1486987809/5000000000) (-558509043/2000000000) (imul_py (-2883325023/10000000000) (-288319581/1000000000) pt130.1 hd17.1 (by norm_num)) (imul_px (-18130119/2000000000) (18130119/2000000000) pt130.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (596723599/625000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (2400650071/2500000000) := sin_encl2 _ (477/256) (iadd (596723599/625000000) (2400650071/2500000000) (imul_nn (9574874383/10000000000) (1915060697/2000000000) pt130.2 hd17.1 (by norm_num)) (imul_nx (-27296799/10000000000) (27296799/10000000000) pt130.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (-1486987809/5000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-558509043/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (596723599/625000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (2400650071/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (-517511539/10000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-237650827/5000000000) := imul_px (-517511539/10000000000) (-237650827/5000000000) hp17 hc17 (by norm_num)
  have hi17 : (1625033463/10000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (1670980897/10000000000) := imul_nn (1625033463/10000000000) (1670980897/10000000000) hp17 hs17 (by norm_num)
  have hS17 : (94704097/400000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (1595535887/5000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (521998707/2500000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (2899770483/10000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (1377667/8388608) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (2818265/16777216) := rpow_mid 18 (by norm_num) rp111 rp112 h1 h2
  have hx18r : (10329827366247793673/256000000000000000) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (8267763894876645277/204800000000000000) := imul_nn (10329827366247793673/256000000000000000) (8267763894876645277/204800000000000000) hT hL18 (by norm_num)
  have hx18 := ared 6 (43441/16384) (43759/16384) hx18r (by norm_num)
  have hd18 := dtrig _ (2725/1024) (159/16384) (by norm_num) hx18
  have hc18r : (-4456339097/5000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8822553903/10000000000) := cos_encl2 _ (2725/1024) (isub (-4456339097/5000000000) (-8822553903/10000000000) (imul_py (-221695621/250000000) (-8867407257/10000000000) pt131.1 hd18.1 (by norm_num)) (imul_px (-22426677/5000000000) (22426677/5000000000) pt131.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18r : (4535593789/10000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (2353964319/5000000000) := sin_encl2 _ (2725/1024) (iadd (4535593789/10000000000) (2353964319/5000000000) (imul_nn (577706549/1250000000) (924374007/2000000000) pt131.2 hd18.1 (by norm_num)) (imul_nx (-86058603/10000000000) (86058603/10000000000) pt131.1 hd18.2 (by norm_num)) (by norm_num))
  have hc18 : (-4456339097/5000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-8822553903/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc18r; exact hc18r
  have hs18 : (4535593789/10000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (2353964319/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs18r; exact hs18r
  have hr18 : (-748583347/5000000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-1448934241/10000000000) := imul_px (-748583347/5000000000) (-1448934241/10000000000) hp18 hc18 (by norm_num)
  have hi18 : (372441881/5000000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (395422891/5000000000) := imul_nn (372441881/5000000000) (395422891/5000000000) hp18 hs18 (by norm_num)
  have hS18 : (870435731/10000000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (1742137533/10000000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (283287859/1000000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (738123253/2000000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (2663781/16777216) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (681443/4194304) := rpow_mid 19 (by norm_num) rp113 rp114 h1 h2
  have hx19r : (84184454853320781909/2048000000000000000) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (21056051194898015653/512000000000000000) := imul_nn (84184454853320781909/2048000000000000000) (21056051194898015653/512000000000000000) hT hL19 (by norm_num)
  have hx19 := ared 6 (893013/262144) (898219/262144) hx19r (by norm_num)
  have hd19 := dtrig _ (6997/2048) (2603/262144) (by norm_num) hx19
  have hc19r : (-9651448129/10000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9597063251/10000000000) := cos_encl2 _ (6997/2048) (isub (-9651448129/10000000000) (-9597063251/10000000000) (imul_py (-962449293/1000000000) (-192480369/200000000) pt132.1 hd19.1 (by norm_num)) (imul_nx (-26955199/10000000000) (26955199/10000000000) pt132.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19r : (-2810183147/10000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-261891349/1000000000) := sin_encl2 _ (6997/2048) (iadd (-2810183147/10000000000) (-261891349/1000000000) (imul_py (-2714615233/10000000000) (-678620351/2500000000) pt132.2 hd19.1 (by norm_num)) (imul_nx (-47783957/5000000000) (47783957/5000000000) pt132.1 hd19.2 (by norm_num)) (by norm_num))
  have hc19 : (-9651448129/10000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-9597063251/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc19r; exact hc19r
  have hs19 : (-2810183147/10000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-261891349/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs19r; exact hs19r
  have hr19 : (-1568057959/10000000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-304752287/2000000000) := imul_px (-1568057959/10000000000) (-304752287/2000000000) hp19 hc19 (by norm_num)
  have hi19 : (-114141681/2500000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-415814637/10000000000) := imul_px (-114141681/2500000000) (-415814637/10000000000) hp19 hs19 (by norm_num)
  have hS19 : (-174405557/2500000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (109188049/5000000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (1188155933/5000000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (818700407/2500000000) := SI_step 18 hI18 hi19 (by norm_num)
  have hL20 := logb20
  have hp20 : (2579739/16777216) ≤ (((20:ℕ)):ℝ)^(-σ) ∧ (((20:ℕ)):ℝ)^(-σ) ≤ (2640833/16777216) := rpow_mid 20 (by norm_num) rp172 rp173 h1 h2
  have hx20r : (85650981433155223959/2048000000000000000) ≤ t * Real.log (((20:ℕ)):ℝ) ∧ t * Real.log (((20:ℕ)):ℝ) ≤ (171382847637801530383/4096000000000000000) := imul_nn (85650981433155223959/2048000000000000000) (171382847637801530383/4096000000000000000) hT hL20 (by norm_num)
  have hx20 := ared 6 (2161239/524288) (2171817/524288) hx20r (by norm_num)
  have hd20 := dtrig _ (8463/2048) (5289/524288) (by norm_num) hx20
  have hc20r : (-5565159559/10000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2698061843/5000000000) := cos_encl2 _ (8463/2048) (isub (-5565159559/10000000000) (-2698061843/5000000000) (imul_py (-685097633/1250000000) (-5480502181/10000000000) pt133.1 hd20.1 (by norm_num)) (imul_nx (-16875699/2000000000) (16875699/2000000000) pt133.2 hd20.2 (by norm_num)) (by norm_num))
  have hs20r : (-1052445189/1250000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8308556029/10000000000) := sin_encl2 _ (8463/2048) (iadd (-1052445189/1250000000) (-8308556029/10000000000) (imul_py (-8364271573/10000000000) (-522740373/625000000) pt133.2 hd20.1 (by norm_num)) (imul_nx (-55289939/10000000000) (55289939/10000000000) pt133.1 hd20.2 (by norm_num)) (by norm_num))
  have hc20 : (-5565159559/10000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ≤ (-2698061843/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc20r; exact hc20r
  have hs20 : (-1052445189/1250000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ≤ (-8308556029/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs20r; exact hs20r
  have hr20 : (-875989021/10000000000) ≤ rr 20 σ t ∧ rr 20 σ t ≤ (-165946373/2000000000) := imul_px (-875989021/10000000000) (-165946373/2000000000) hp20 hc20 (by norm_num)
  have hi20 : (-662644383/5000000000) ≤ ii 20 σ t ∧ ii 20 σ t ≤ (-638780177/5000000000) := imul_px (-662644383/5000000000) (-638780177/5000000000) hp20 hs20 (by norm_num)
  have hS20 : (-1573611249/10000000000) ≤ SR 20 σ t ∧ SR 20 σ t ≤ (-611355767/10000000000) := SR_step 19 hS19 hr20 (by norm_num)
  have hI20 : (10510231/100000000) ≤ SI 20 σ t ∧ SI 20 σ t ≤ (998620637/5000000000) := SI_step 19 hI19 hi20 (by norm_num)
  have e1 := imul_nx (57314603/2500000000) (602398057/10000000000) hM hS20 (by norm_num)
  have e2 := imul_nn (2934550923/2000000000) (27895550793/10000000000) hT hI20 (by norm_num)
  have e3 := icmul (-875989021/500000000) (-165946373/100000000) (((20:ℕ)):ℝ) (by positivity) hr20 (by norm_num)
  have hPR : (-2617767393/10000000000) ≤ PRe 20 σ t ∧ PRe 20 σ t ≤ (238066231/200000000) := iadd (-2617767393/10000000000) (238066231/200000000) (iadd (14902013027/10000000000) (569958977/200000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-10989346429/5000000000) (-8534801139/10000000000) hT hS20 (by norm_num)
  have f2 := imul_py (-382284463/5000000000) (-197066831/5000000000) hM hI20 (by norm_num)
  have f3 := icmul (-662644383/250000000) (-638780177/250000000) (((20:ℕ)):ℝ) (by positivity) hi20 (by norm_num)
  have hPI : (991661971/2500000000) ≤ PIm 20 σ t ∧ PIm 20 σ t ≤ (18735543107/10000000000) := isub (991661971/2500000000) (18735543107/10000000000) (isub (-5396139799/2500000000) (-7770232213/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (79/128) ≤ σ ∧ σ ≤ (5/8) := ⟨h1, h2⟩
  have h2s : (15/64) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/4) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (311149449/10000000000) (83834887/2500000000) hM hr20 (by norm_num)
  have u2 := imul_px (-18510362553/10000000000) (-3567063289/2000000000) hT hi20 (by norm_num)
  have hY := iadd (-1137450819/625000000) (-17499976897/10000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-6117487293/5000000000) (-5791714783/5000000000) hT hr20 (by norm_num)
  have v2 := imul_nx (119771283/2500000000) (253668553/5000000000) hM hi20 (by norm_num)
  have hYI := isub (-3185577923/2500000000) (-6031257349/5000000000) v1 v2 (by norm_num)
  have hm := imul_py (-245/1024) (-237/1024) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-1953174925447/10000000000) (-1951255877017/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (4089975357/1250000000) (1745880127/500000000) hT h2s (by norm_num)
  have g1 := imul_nx (5059434931/312500000) (171095979079/10000000000) hw hr20 (by norm_num)
  have g2 := imul_px (-4627590639/10000000000) (-4180152291/10000000000) hwi hi20 (by norm_num)
  have hZ := iadd (157274327153/10000000000) (41728956697/2500000000) g1 g2 (by norm_num)
  have g3 := imul_px (-3058743647/10000000000) (-21209893/78125000) hwi hr20 (by norm_num)
  have g4 := imul_nx (124642357449/5000000000) (258852078673/10000000000) hw hi20 (by norm_num)
  have hZI := isub (-3273885279/125000000) (-125999790601/5000000000) g3 g4 (by norm_num)
  have hPR2 : (6787530751/10000000000) ≤ PRe2 20 σ t ∧ PRe2 20 σ t ≤ (10849200357/5000000000) := PRe2_encl 20 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (445330507/500000000) ≤ PIm2 20 σ t ∧ PIm2 20 σ t ≤ (12028350349/5000000000) := PIm2_encl 20 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (6787530751/10000000000)^2 ≤ PRe2 20 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (445330507/500000000)^2 ≤ PIm2 20 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 20 σ t (79/128) (5/8) (57209/4096) (2640833/16777216) (6787530751/10000000000) (445330507/500000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp20.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile7 (σ t : ℝ) (h1 : (79/128) ≤ σ) (h2 : σ ≤ (5/8)) (h3 : (57209/4096) ≤ t) (h4 : t ≤ (14309/1024)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (57209/4096) ≤ t ∧ t ≤ (14309/1024) := ⟨h3, h4⟩
  have hM : (-49/128) ≤ σ - 1 ∧ σ - 1 ≤ (-3/8) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2719669/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (10937751/16777216) := rpow_mid 2 (by norm_num) rp79 rp80 h1 h2
  have hx2r : (19827128526300315963/2048000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (4959121503322486853/512000000000000000) := imul_nn (19827128526300315963/2048000000000000000) (4959121503322486853/512000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (3563091/1048576) (3568045/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (1741/512) (2477/1048576) (by norm_num) hx2
  have hc2r : (-386921137/400000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2415227641/2500000000) := cos_encl2 _ (1741/512) (isub (-386921137/400000000) (-2415227641/2500000000) (imul_py (-9666982981/10000000000) (-1208369501/1250000000) pt141.1 hd2.1 (by norm_num)) (imul_nx (-1511361/2500000000) (1511361/2500000000) pt141.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-322752903/1250000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-634086099/2500000000) := sin_encl2 _ (1741/512) (iadd (-322752903/1250000000) (-634086099/2500000000) (imul_py (-2559187381/10000000000) (-2559180239/10000000000) pt141.2 hd2.1 (by norm_num)) (imul_nx (-22835843/10000000000) (22835843/10000000000) pt141.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-386921137/400000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-2415227641/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-322752903/1250000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-634086099/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-1576560383/2500000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-6264323943/10000000000) := imul_px (-1576560383/2500000000) (-6264323943/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (-1683326191/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-328923093/2000000000) := imul_px (-1683326191/10000000000) (-328923093/2000000000) hp2 hs2 (by norm_num)
  have hS2 : (923439617/2500000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (3735676057/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-1683326191/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-328923093/2000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (8443431/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4258109/8388608) := rpow_mid 3 (by norm_num) rp81 rp82 h1 h2
  have hx3r : (31425255211180293101/2048000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (15720043238564706691/1024000000000000000) := imul_nn (31425255211180293101/2048000000000000000) (15720043238564706691/1024000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (1456467/524288) (1460397/524288) hx3r (by norm_num)
  have hd3 := dtrig _ (5697/2048) (1965/524288) (by norm_num) hx3
  have hc3r : (-4686339533/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-934621749/1000000000) := cos_encl2 _ (5697/2048) (isub (-4686339533/5000000000) (-934621749/1000000000) (imul_py (-9359481147/10000000000) (-9359415409/10000000000) pt142.1 hd3.1 (by norm_num)) (imul_px (-13197919/10000000000) (13197919/10000000000) pt142.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (1743137931/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (1778229073/5000000000) := sin_encl2 _ (5697/2048) (iadd (1743137931/5000000000) (1778229073/5000000000) (imul_nn (3521354637/10000000000) (3521379371/10000000000) pt142.2 hd3.1 (by norm_num)) (imul_nx (-1403151/400000000) (1403151/400000000) pt142.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-4686339533/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-934621749/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (1743137931/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (1778229073/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-1189407381/2500000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-470364943/1000000000) := imul_px (-1189407381/2500000000) (-470364943/1000000000) hp3 hc3 (by norm_num)
  have hi3 : (1754530053/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (1805280023/10000000000) := imul_nn (1754530053/10000000000) (1805280023/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (-66491941/625000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-967973373/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (35601931/5000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (80332279/5000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (1763487/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (7130765/16777216) := rpow_mid 4 (by norm_num) rp83 rp84 h1 h2
  have hx4r : (39654257052627234111/2048000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (991824300663862051/51200000000000000) := imul_nn (39654257052627234111/2048000000000000000) (991824300663862051/51200000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (537785/1048576) (547655/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (265/512) (4935/1048576) (by norm_num) hx4
  have hc4r : (8666817807/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (8713486247/10000000000) := cos_encl2 _ (265/512) (isub (8666817807/10000000000) (8713486247/10000000000) (imul_nn (271565747/312500000) (173804003/200000000) pt143.1 hd4.1 (by norm_num)) (imul_px (-23286097/10000000000) (23286097/10000000000) pt143.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (39254521/80000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4988668741/10000000000) := sin_encl2 _ (265/512) (iadd (39254521/80000000) (4988668741/10000000000) (imul_nn (2473857267/5000000000) (1236942333/2500000000) pt143.2 hd4.1 (by norm_num)) (imul_px (-40899409/10000000000) (40899409/10000000000) pt143.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (8666817807/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (8713486247/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (39254521/80000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (4988668741/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (1821973387/5000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (740692887/2000000000) := imul_nn (1821973387/5000000000) (740692887/2000000000) hp4 hc4 (by norm_num)
  have hi4 : (2063060923/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (2120317487/10000000000) := imul_nn (2063060923/10000000000) (2120317487/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (1290037859/5000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (1367745531/5000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (426852957/2000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (456196409/2000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (6135691/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (6213331/16777216) := rpow_mid 5 (by norm_num) rp85 rp86 h1 h2
  have hx5r : (92074333532389050903/4096000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (2302944708903227191/102400000000000000) := imul_nn (92074333532389050903/4096000000000000000) (2302944708903227191/102400000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (1902845/524288) (1908483/524288) hx5r (by norm_num)
  have hd5 := dtrig _ (1861/512) (2819/524288) (by norm_num) hx5
  have hc5r : (-8833806461/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4391384477/5000000000) := cos_encl2 _ (1861/512) (isub (-8833806461/10000000000) (-4391384477/5000000000) (imul_py (-8808351371/10000000000) (-2202056011/2500000000) pt144.1 hd5.1 (by norm_num)) (imul_nx (-2545509/1000000000) (2545509/1000000000) pt144.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-4781592197/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1171700499/2500000000) := sin_encl2 _ (1861/512) (iadd (-4781592197/10000000000) (-1171700499/2500000000) (imul_py (-2367115657/5000000000) (-4734162879/10000000000) pt144.2 hd5.1 (by norm_num)) (imul_nx (-47360883/10000000000) (47360883/10000000000) pt144.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-8833806461/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-4391384477/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-4781592197/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-1171700499/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-1635770903/5000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-1605998171/5000000000) := imul_px (-1635770903/5000000000) (-1605998171/5000000000) hp5 hc5 (by norm_num)
  have hi5 : (-1770831051/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-171403699/1000000000) := imul_px (-1770831051/10000000000) (-171403699/1000000000) hp5 hs5 (by norm_num)
  have hS5 : (-86433261/1250000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-1489079/31250000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (181716867/5000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (113389011/2000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (5474887/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (5552069/16777216) := rpow_mid 6 (by norm_num) rp87 rp88 h1 h2
  have hx6r : (102504767475014365289/4096000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (5127657249039394801/204800000000000000) := imul_nn (102504767475014365289/4096000000000000000) (5127657249039394801/204800000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (3238013/524288) (3244419/524288) hx6r (by norm_num)
  have hd6 := dtrig _ (12661/2048) (3203/524288) (by norm_num) hx6
  have hc6r : (2485658131/2500000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9955144733/10000000000) := cos_encl2 _ (12661/2048) (isub (2485658131/2500000000) (9955144733/10000000000) (imul_nn (9948795797/10000000000) (497449073/500000000) pt145.1 hd6.1 (by norm_num)) (imul_nx (-6163273/10000000000) (6163273/10000000000) pt145.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-534812767/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-23701133/250000000) := sin_encl2 _ (12661/2048) (iadd (-534812767/5000000000) (-23701133/250000000) (imul_py (-1008844841/10000000000) (-1008826013/10000000000) pt145.2 hd6.1 (by norm_num)) (imul_px (-60780693/10000000000) (60780693/10000000000) pt145.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (2485658131/2500000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (9955144733/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-534812767/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-23701133/250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (1622283147/5000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (823611773/2500000000) := imul_nn (1622283147/5000000000) (823611773/2500000000) hp6 hc6 (by norm_num)
  have hi6 : (-44246277/1250000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-309374391/10000000000) := imul_px (-44246277/1250000000) (-309374391/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (1276550103/5000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (704485453/2500000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (4731759/5000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (32196333/1250000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (2486013/8388608) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (5048195/16777216) := rpow_mid 7 (by norm_num) rp89 rp90 h1 h2
  have hx7r : (111323573717251968211/4096000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (6961007080711305759/256000000000000000) := imul_nn (111323573717251968211/4096000000000000000) (6961007080711305759/256000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (1072585/524288) (1079351/524288) hx7r (by norm_num)
  have hd7 := dtrig _ (4203/2048) (3383/524288) (by norm_num) hx7
  have hc7r : (-1171959221/2500000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4573359231/10000000000) := cos_encl2 _ (4203/2048) (isub (-1171959221/2500000000) (-4573359231/10000000000) (imul_py (-2315323129/5000000000) (-4630549857/10000000000) pt146.1 hd7.1 (by norm_num)) (imul_px (-28595313/5000000000) (28595313/5000000000) pt146.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (2208295287/2500000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (1111640589/1250000000) := sin_encl2 _ (4203/2048) (iadd (2208295287/2500000000) (1111640589/1250000000) (imul_nn (8863060673/10000000000) (8863245187/10000000000) pt146.2 hd7.1 (by norm_num)) (imul_nx (-1195181/400000000) (1195181/400000000) pt146.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-1171959221/2500000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-4573359231/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (2208295287/2500000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (1111640589/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-1410550757/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-338835433/2500000000) := imul_px (-1410550757/10000000000) (-338835433/2500000000) hp7 hc7 (by norm_num)
  have hi7 : (52355297/200000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (535180899/2000000000) := imul_nn (52355297/200000000) (535180899/2000000000) hp7 hs7 (by norm_num)
  have hS7 : (1142549449/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (18282501/125000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (164201773/625000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (2933475159/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (2286959/8388608) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (4648837/16777216) := rpow_mid 8 (by norm_num) rp91 rp92 h1 h2
  have hx8r : (118962771157908247309/4096000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (29754729019909522643/1024000000000000000) := imul_nn (118962771157908247309/4096000000000000000) (29754729019909522643/1024000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (4100877/1048576) (4115699/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (1003/256) (7411/1048576) (by norm_num) hx8
  have hc8r : (-1436819589/2000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1771218371/2500000000) := cos_encl2 _ (1003/256) (isub (-1436819589/2000000000) (-1771218371/2500000000) (imul_py (-1783643703/2500000000) (-7134396617/10000000000) pt147.1 hd8.1 (by norm_num)) (imul_nx (-49523133/10000000000) (49523133/10000000000) pt147.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-7057410143/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1391277069/2000000000) := sin_encl2 _ (1003/256) (iadd (-7057410143/10000000000) (-1391277069/2000000000) (imul_py (-218968289/312500000) (-10948141/15625000) pt147.2 hd8.1 (by norm_num)) (imul_nx (-10084979/2000000000) (10084979/2000000000) pt147.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-1436819589/2000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-1771218371/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-7057410143/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-1391277069/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-398131613/2000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-965763043/5000000000) := imul_px (-398131613/2000000000) (-965763043/5000000000) hp8 hc8 (by norm_num)
  have hi8 : (-977776927/5000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-1896496781/10000000000) := imul_px (-977776927/5000000000) (-1896496781/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (-106013577/1250000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-234463003/5000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (335837257/5000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (518489189/5000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (4249307/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (1080721/4194304) := rpow_mid 9 (by norm_num) rp93 rp94 h1 h2
  have hx9r : (31425255211193565589/1024000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (31440086477116721299/1024000000000000000) := imul_nn (31425255211193565589/1024000000000000000) (31440086477116721299/1024000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (5825367/1048576) (5841065/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (11393/2048) (7849/1048576) (by norm_num) hx9
  have hc9r : (18667947/25000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (7566126587/10000000000) := cos_encl2 _ (11393/2048) (isub (18667947/25000000) (7566126587/10000000000) (imul_nn (37582737/50000000) (7516757987/10000000000) pt148.1 hd9.1 (by norm_num)) (imul_nx (-246843/50000000) (246843/50000000) pt148.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-6651593707/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-817359651/1250000000) := sin_encl2 _ (11393/2048) (iadd (-6651593707/10000000000) (-817359651/1250000000) (imul_py (-1648831961/2500000000) (-6595143071/10000000000) pt148.2 hd9.1 (by norm_num)) (imul_px (-56265863/10000000000) (56265863/10000000000) pt148.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (18667947/25000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (7566126587/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-6651593707/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-817359651/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (945637677/5000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (974759089/5000000000) := imul_nn (945637677/5000000000) (974759089/5000000000) hp9 hc9 (by norm_num)
  have hi9 : (-171387601/1000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-1656156581/10000000000) := imul_px (-171387601/1000000000) (-1656156581/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (521583369/5000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (370148043/2500000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-130275187/1250000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-619178203/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (1989251/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (1012681/4194304) := rpow_mid 10 (by norm_num) rp95 rp96 h1 h2
  have hx10r : (13172859058504282999/409600000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (16473845047832283921/512000000000000000) := imul_nn (13172859058504282999/409600000000000000) (16473845047832283921/512000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (780505/1048576) (796455/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (385/512) (7975/1048576) (by norm_num) hx10
  have hc10r : (3625699631/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (7355512471/10000000000) := cos_encl2 _ (385/512) (isub (3625699631/5000000000) (7355512471/10000000000) (imul_nn (912918781/1250000000) (1460712297/2000000000) pt149.1 hd10.1 (by norm_num)) (imul_px (-25975493/5000000000) (25975493/5000000000) pt149.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (423432513/625000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (6886213011/10000000000) := sin_encl2 _ (385/512) (iadd (423432513/625000000) (6886213011/10000000000) (imul_nn (683046783/1000000000) (6830665389/10000000000) pt149.2 hd10.1 (by norm_num)) (imul_px (-27773811/5000000000) (27773811/5000000000) pt149.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (3625699631/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (7355512471/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (423432513/625000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (6886213011/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (343915301/2000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (887964693/5000000000) := imul_nn (343915301/2000000000) (887964693/5000000000) hp10 hc10 (by norm_num)
  have hi10 : (1606585597/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (831310401/5000000000) := imul_nn (1606585597/10000000000) (831310401/5000000000) hp10 hs10 (by norm_num)
  have hS10 : (2762743243/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (1628260779/5000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (564384101/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (1043442599/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (937107/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (954829/4194304) := rpow_mid 11 (by norm_num) rp97 rp98 h1 h2
  have hx11r : (68590595330734200853/2048000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (34311483458484654267/1024000000000000000) := imul_nn (68590595330734200853/2048000000000000000) (34311483458484654267/1024000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (1088197/524288) (1096507/524288) hx11r (by norm_num)
  have hd11 := dtrig _ (4267/2048) (4155/524288) (by norm_num) hx11
  have hc11r : (-4974377313/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4836102079/10000000000) := cos_encl2 _ (4267/2048) (isub (-4974377313/10000000000) (-4836102079/10000000000) (imul_py (-2452658359/5000000000) (-2452581337/5000000000) pt150.1 hd11.1 (by norm_num)) (imul_px (-13812119/2000000000) (13812119/2000000000) pt150.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (67774103/78125000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (8753108439/10000000000) := sin_encl2 _ (4267/2048) (iadd (67774103/78125000) (8753108439/10000000000) (imul_nn (544622499/625000000) (8714233639/10000000000) pt150.2 hd11.1 (by norm_num)) (imul_nx (-97187/25000000) (97187/25000000) pt150.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-4974377313/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-4836102079/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (67774103/78125000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (8753108439/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-1132411889/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-1080499913/10000000000) := imul_px (-1132411889/10000000000) (-1080499913/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (1938219797/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (1992636151/10000000000) := imul_nn (1938219797/10000000000) (1992636151/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (815165677/5000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (435204329/2000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (1251301949/5000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (2428863/8000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (443753/2097152) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (904905/4194304) := rpow_mid 12 (by norm_num) rp99 rp100 h1 h2
  have hx12r : (142159024527668087167/4096000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (35556529251829269937/1024000000000000000) := imul_nn (142159024527668087167/4096000000000000000) (35556529251829269937/1024000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (3450237/1048576) (3467907/1048576) hx12r (by norm_num)
  have hd12 := dtrig _ (1689/512) (8835/1048576) (by norm_num) hx12
  have hc12r : (-9889833189/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9863095227/10000000000) := cos_encl2 _ (1689/512) (isub (-9889833189/10000000000) (-9863095227/10000000000) (imul_py (-9876639501/10000000000) (-1975257783/2000000000) pt151.1 hd12.1 (by norm_num)) (imul_nx (-1649211/1250000000) (1649211/1250000000) pt151.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-1649101559/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-741305261/5000000000) := sin_encl2 _ (1689/512) (iadd (-1649101559/10000000000) (-741305261/5000000000) (imul_py (-1565883833/10000000000) (-195728531/1250000000) pt151.2 hd12.1 (by norm_num)) (imul_nx (-41608863/5000000000) (41608863/5000000000) pt151.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-9889833189/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-9863095227/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-1649101559/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-741305261/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-2133693577/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-2087010429/10000000000) := imul_px (-2133693577/10000000000) (-2087010429/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (-44473417/1250000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-313717301/10000000000) := imul_px (-44473417/1250000000) (-313717301/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (-503362223/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (5563201/625000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (1073408281/5000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (2722361449/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (3376797/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (3445151/16777216) := rpow_mid 13 (by norm_num) rp101 rp102 h1 h2
  have hx13r : (146738187790963408191/4096000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (3670186035592991087/102400000000000000) := imul_nn (146738187790963408191/4096000000000000000) (3670186035592991087/102400000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (4622985/1048576) (4641143/1048576) hx13r (by norm_num)
  have hd13 := dtrig _ (9047/2048) (9079/1048576) (by norm_num) hx13
  have hc13r : (-1494684637/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-282356803/1000000000) := cos_encl2 _ (9047/2048) (isub (-1494684637/5000000000) (-282356803/1000000000) (imul_py (-2906523127/10000000000) (-2906414177/10000000000) pt152.1 hd13.1 (by norm_num)) (imul_nx (-82846147/10000000000) (82846147/10000000000) pt152.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-2398363311/2500000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9542762851/10000000000) := sin_encl2 _ (9047/2048) (iadd (-2398363311/2500000000) (-9542762851/10000000000) (imul_py (-9568287377/10000000000) (-4783964359/5000000000) pt152.2 hd13.1 (by norm_num)) (imul_nx (-25165867/10000000000) (25165867/10000000000) pt152.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-1494684637/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-282356803/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-2398363311/2500000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-9542762851/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-613858017/10000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-284153701/5000000000) := imul_px (-613858017/10000000000) (-284153701/5000000000) hp13 hc13 (by norm_num)
  have hi13 : (-1969986859/10000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-1920698461/10000000000) := imul_px (-1969986859/10000000000) (-1920698461/10000000000) hp13 hs13 (by norm_num)
  have hS13 : (-13965253/125000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-239648093/5000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (176829703/10000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (200415747/2500000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (3223959/16777216) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (3291125/16777216) := rpow_mid 14 (by norm_num) rp103 rp104 h1 h2
  have hx14r : (1887222884623820411/51200000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (4720283916184689871/128000000000000000) := imul_nn (1887222884623820411/51200000000000000) (4720283916184689871/128000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (2854167/524288) (2863337/524288) hx14r (by norm_num)
  have hd14 := dtrig _ (11167/2048) (4585/524288) (by norm_num) hx14
  have hc14r : (1669971143/2500000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (3404637137/5000000000) := cos_encl2 _ (11167/2048) (isub (1669971143/2500000000) (3404637137/5000000000) (imul_nn (3372225233/5000000000) (337235419/500000000) pt153.1 hd14.1 (by norm_num)) (imul_nx (-32282947/5000000000) (32282947/5000000000) pt153.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-7441998671/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7323748789/10000000000) := sin_encl2 _ (11167/2048) (iadd (-7441998671/10000000000) (-7323748789/10000000000) (imul_py (-7383014891/10000000000) (-7382732569/10000000000) pt153.2 hd14.1 (by norm_num)) (imul_px (-2949189/500000000) (2949189/500000000) pt153.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (1669971143/2500000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (3404637137/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-7441998671/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-7323748789/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (1283626197/10000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (1335750389/10000000000) := imul_nn (1283626197/10000000000) (1335750389/10000000000) hp14 hc14 (by norm_num)
  have hi14 : (-91241851/625000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-175919129/1250000000) := imul_px (-91241851/625000000) (-175919129/1250000000) hp14 hs14 (by norm_num)
  have hS14 : (166405957/10000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (856454203/10000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-1283039913/10000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (-151422511/2500000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (3087895/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (3153925/16777216) := rpow_mid 15 (by norm_num) rp105 rp106 h1 h2
  have hx15r : (154924843954802612639/4096000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (151365196592126231/4000000000000000) := imul_nn (154924843954802612639/4096000000000000000) (151365196592126231/4000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 6 (130371/1048576) (149181/1048576) hx15r (by norm_num)
  have hd15 := dtrig _ (273/2048) (9405/1048576) (by norm_num) hx15
  have hc15r : (1979793307/2000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (992320677/1000000000) := cos_encl2 _ (273/2048) (isub (1979793307/2000000000) (992320677/1000000000) (imul_nn (1982177463/2000000000) (991128599/1000000000) pt154.1 hd15.1 (by norm_num)) (imul_px (-596039/500000000) (596039/500000000) pt154.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (248022553/2000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1417960961/10000000000) := sin_encl2 _ (273/2048) (iadd (248022553/2000000000) (1417960961/10000000000) (imul_nn (332252533/2500000000) (664531797/5000000000) pt154.2 hd15.1 (by norm_num)) (imul_px (-88897367/10000000000) (88897367/10000000000) pt154.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (1979793307/2000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (992320677/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (248022553/2000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (1417960961/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (364386669/2000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (1865449543/10000000000) := imul_nn (364386669/2000000000) (1865449543/10000000000) hp15 hc15 (by norm_num)
  have hi15 : (228246331/10000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (266560467/10000000000) := imul_nn (228246331/10000000000) (266560467/10000000000) hp15 hs15 (by norm_num)
  have hS15 : (994169651/5000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (1360951873/5000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-527396791/5000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-339129577/10000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (1482909/8388608) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (1515383/8388608) := rpow_mid 16 (by norm_num) rp107 rp108 h1 h2
  have hx16r : (79308514105280955989/2048000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (9918243006635458221/256000000000000000) := imul_nn (79308514105280955989/2048000000000000000) (9918243006635458221/256000000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (268777/262144) (273687/262144) hx16r (by norm_num)
  have hd16 := dtrig _ (2119/2048) (2455/262144) (by norm_num) hx16
  have hc16r : (5027379119/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (5188624991/10000000000) := cos_encl2 _ (2119/2048) (isub (5027379119/10000000000) (5188624991/10000000000) (imul_nn (5107890053/10000000000) (5108114057/10000000000) pt155.1 hd16.1 (by norm_num)) (imul_px (-40255467/5000000000) (40255467/5000000000) pt155.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (8548713083/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (2161191473/2500000000) := sin_encl2 _ (2119/2048) (iadd (8548713083/10000000000) (2161191473/2500000000) (imul_nn (8596550989/10000000000) (4298463993/5000000000) pt155.2 hd16.1 (by norm_num)) (imul_px (-23918953/5000000000) (23918953/5000000000) pt155.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (5027379119/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (5188624991/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (8548713083/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (2161191473/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (888722627/10000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (937313331/10000000000) := imul_nn (888722627/10000000000) (937313331/10000000000) hp16 hc16 (by norm_num)
  have hi16 : (75560591/500000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (780828671/5000000000) := imul_nn (75560591/500000000) (780828671/5000000000) hp16 hs16 (by norm_num)
  have hS16 : (2877061929/10000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (3659217077/10000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (228209119/5000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (244505553/2000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (2855545/16777216) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (729865/4194304) := rpow_mid 17 (by norm_num) rp109 rp110 h1 h2
  have hx17r : (40521325550014571171/1024000000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (40540449740113201299/1024000000000000000) := imul_nn (40521325550014571171/1024000000000000000) (40540449740113201299/1024000000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (1963449/1048576) (1983047/1048576) hx17r (by norm_num)
  have hd17 := dtrig _ (1927/1024) (9799/1048576) (by norm_num) hx17
  have hc17r : (-787362921/2500000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-297138523/1000000000) := cos_encl2 _ (1927/1024) (isub (-787362921/2500000000) (-297138523/1000000000) (imul_py (-765121319/2500000000) (-1530175819/5000000000) pt156.1 hd17.1 (by norm_num)) (imul_px (-11120801/1250000000) (11120801/1250000000) pt156.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (9491143029/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (4774379767/5000000000) := sin_encl2 _ (1927/1024) (iadd (9491143029/10000000000) (4774379767/5000000000) (imul_nn (1189967929/1250000000) (9520159131/10000000000) pt156.2 hd17.1 (by norm_num)) (imul_nx (-28600403/10000000000) (28600403/10000000000) pt156.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (-787362921/2500000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-297138523/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (9491143029/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (4774379767/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (-548046721/10000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-101148179/2000000000) := imul_px (-548046721/10000000000) (-101148179/2000000000) hp17 hc17 (by norm_num)
  have hi17 : (1615428091/10000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (830805943/5000000000) := imul_nn (1615428091/10000000000) (830805943/5000000000) hp17 hs17 (by norm_num)
  have hS17 : (291126901/1250000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (1576738091/5000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (2071846329/10000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (2884139651/10000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (1377667/8388608) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (2818265/16777216) := rpow_mid 18 (by norm_num) rp111 rp112 h1 h2
  have hx18r : (20669409737178483727/512000000000000000) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (2067916474187451577/51200000000000000) := imul_nn (20669409737178483727/512000000000000000) (2067916474187451577/51200000000000000) hT hL18 (by norm_num)
  have hx18 := ared 6 (1400091/524288) (1410277/524288) hx18r (by norm_num)
  have hd18 := dtrig _ (5489/2048) (5093/524288) (by norm_num) hx18
  have hc18r : (-4498737387/5000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8910554357/10000000000) := cos_encl2 _ (5489/2048) (isub (-4498737387/5000000000) (-8910554357/10000000000) (imul_py (-4477112903/5000000000) (-358152133/400000000) pt157.1 hd18.1 (by norm_num)) (imul_px (-5406121/1250000000) (5406121/1250000000) pt157.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18r : (4364979983/10000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (4539155013/10000000000) := sin_encl2 _ (5489/2048) (iadd (4364979983/10000000000) (4539155013/10000000000) (imul_nn (2225981233/5000000000) (445217253/1000000000) pt157.2 hd18.1 (by norm_num)) (imul_nx (-86982483/10000000000) (86982483/10000000000) pt157.1 hd18.2 (by norm_num)) (by norm_num))
  have hc18 : (-4498737387/5000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-8910554357/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc18r; exact hc18r
  have hs18 : (4364979983/10000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (4539155013/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs18r; exact hs18r
  have hr18 : (-1511410967/10000000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-1463386617/10000000000) := imul_px (-1511410967/10000000000) (-1463386617/10000000000) hp18 hc18 (by norm_num)
  have hi18 : (89607967/1250000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (95311863/1250000000) := imul_nn (89607967/1250000000) (95311863/1250000000) hp18 hs18 (by norm_num)
  have hS18 : (817604241/10000000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (338017913/2000000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (557742013/2000000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (729326911/2000000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (2663781/16777216) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (681443/4194304) := rpow_mid 19 (by norm_num) rp113 rp114 h1 h2
  have hx19r : (168448409559079032291/4096000000000000000) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (5266497169113176353/128000000000000000) := imul_nn (168448409559079032291/4096000000000000000) (5266497169113176353/128000000000000000) hT hL19 (by norm_num)
  have hx19 := ared 6 (1796047/524288) (1806385/524288) hx19r (by norm_num)
  have hd19 := dtrig _ (1759/512) (5169/524288) (by norm_num) hx19
  have hc19r : (-959962231/1000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-95420259/100000000) := cos_encl2 _ (1759/512) (isub (-959962231/1000000000) (-95420259/100000000) (imul_py (-4785528343/5000000000) (-2392647881/2500000000) pt158.1 hd19.1 (by norm_num)) (imul_nx (-3570703/1250000000) (3570703/1250000000) pt158.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19r : (-598350549/2000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1401444101/5000000000) := sin_encl2 _ (1759/512) (iadd (-598350549/2000000000) (-1401444101/5000000000) (imul_py (-1448695441/5000000000) (-579450013/2000000000) pt158.2 hd19.1 (by norm_num)) (imul_nx (-94361863/10000000000) (94361863/10000000000) pt158.1 hd19.2 (by norm_num)) (by norm_num))
  have hc19 : (-959962231/1000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-95420259/100000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc19r; exact hc19r
  have hs19 : (-598350549/2000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-1401444101/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs19r; exact hs19r
  have hr19 : (-1559637887/10000000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-1515022951/10000000000) := imul_px (-1559637887/10000000000) (-1515022951/10000000000) hp19 hc19 (by norm_num)
  have hi19 : (-97213219/2000000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-445024987/10000000000) := imul_px (-97213219/2000000000) (-445024987/10000000000) hp19 hs19 (by norm_num)
  have hS19 : (-371016823/5000000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (87533307/5000000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (230264397/1000000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (100050299/312500000) := SI_step 18 hI18 hi19 (by norm_num)
  have hL20 := logb20
  have hp20 : (2579739/16777216) ≤ (((20:ℕ)):ℝ)^(-σ) ∧ (((20:ℕ)):ℝ)^(-σ) ≤ (2640833/16777216) := rpow_mid 20 (by norm_num) rp172 rp173 h1 h2
  have hx20r : (171382847637696380241/4096000000000000000) ≤ t * Real.log (((20:ℕ)):ℝ) ∧ t * Real.log (((20:ℕ)):ℝ) ≤ (42865933102296878083/1024000000000000000) := imul_nn (171382847637696380241/4096000000000000000) (42865933102296878083/1024000000000000000) hT hL20 (by norm_num)
  have hx20 := ared 6 (1085905/262144) (1091119/262144) hx20r (by norm_num)
  have hd20 := dtrig _ (1063/256) (2607/262144) (by norm_num) hx20
  have hc20r : (-5396501609/10000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-5227726077/10000000000) := cos_encl2 _ (1063/256) (isub (-5396501609/10000000000) (-5227726077/10000000000) (imul_py (-5312245191/10000000000) (-1062396499/2000000000) pt159.1 hd20.1 (by norm_num)) (imul_nx (-42128209/5000000000) (42128209/5000000000) pt159.2 hd20.2 (by norm_num)) (by norm_num))
  have hs20r : (-341005627/400000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-168381241/200000000) := sin_encl2 _ (1063/256) (iadd (-341005627/400000000) (-168381241/200000000) (imul_py (-2118077711/2500000000) (-8471891881/10000000000) pt159.2 hd20.1 (by norm_num)) (imul_nx (-52829831/10000000000) (52829831/10000000000) pt159.1 hd20.2 (by norm_num)) (by norm_num))
  have hc20 : (-5396501609/10000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ≤ (-5227726077/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc20r; exact hc20r
  have hs20 : (-341005627/400000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ≤ (-168381241/200000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs20r; exact hs20r
  have hr20 : (-849441263/10000000000) ≤ rr 20 σ t ∧ rr 20 σ t ≤ (-803838303/10000000000) := imul_px (-849441263/10000000000) (-803838303/10000000000) hp20 hc20 (by norm_num)
  have hi20 : (-1341907551/10000000000) ≤ ii 20 σ t ∧ ii 20 σ t ≤ (-1294552249/10000000000) := imul_px (-1341907551/10000000000) (-1294552249/10000000000) hp20 hs20 (by norm_num)
  have hS20 : (-1591474909/10000000000) ≤ SR 20 σ t ∧ SR 20 σ t ≤ (-628771689/10000000000) := SR_step 19 hS19 hr20 (by norm_num)
  have hI20 : (960736419/10000000000) ≤ SI 20 σ t ∧ SI 20 σ t ≤ (1907057319/10000000000) := SI_step 19 hI19 hi20 (by norm_num)
  have hL21 := logb21
  have hp21 : (625565/4194304) ≤ (((21:ℕ)):ℝ)^(-σ) ∧ (((21:ℕ)):ℝ)^(-σ) ≤ (2562495/16777216) := rpow_mid 21 (by norm_num) rp174 rp175 h1 h2
  have hx21r : (174174084139665415529/4096000000000000000) ≤ t * Real.log (((21:ℕ)):ℝ) ∧ t * Real.log (((21:ℕ)):ℝ) ≤ (272275447258733093/6400000000000000) := imul_nn (174174084139665415529/4096000000000000000) (272275447258733093/6400000000000000) hT hL21 (by norm_num)
  have hx21 := ared 6 (5058177/1048576) (5079423/1048576) hx21r (by norm_num)
  have hd21 := dtrig _ (2475/512) (10623/1048576) (by norm_num) hx21
  have hc21r : (556168357/5000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1313520557/10000000000) := cos_encl2 _ (2475/512) (isub (556168357/5000000000) (1313520557/10000000000) (imul_nn (151612189/1250000000) (1212959759/10000000000) pt160.1 hd21.1 (by norm_num)) (imul_nx (-50280399/5000000000) (50280399/5000000000) pt160.2 hd21.2 (by norm_num)) (by norm_num))
  have hs21r : (-2484613049/2500000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1239170763/1250000000) := sin_encl2 _ (2475/512) (iadd (-2484613049/2500000000) (-1239170763/1250000000) (imul_py (-9926163843/10000000000) (-9925654457/10000000000) pt160.2 hd21.1 (by norm_num)) (imul_px (-12288353/10000000000) (12288353/10000000000) pt160.1 hd21.2 (by norm_num)) (by norm_num))
  have hc21 : (556168357/5000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ≤ (1313520557/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc21r; exact hc21r
  have hs21 : (-2484613049/2500000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ≤ (-1239170763/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs21r; exact hs21r
  have hr21 : (6636037/400000000) ≤ rr 21 σ t ∧ rr 21 σ t ≤ (20062267/1000000000) := imul_nn (6636037/400000000) (20062267/1000000000) hp21 hc21 (by norm_num)
  have hi21 : (-2371821/15625000) ≤ ii 21 σ t ∧ ii 21 σ t ≤ (-1478542057/10000000000) := imul_px (-2371821/15625000) (-1478542057/10000000000) hp21 hs21 (by norm_num)
  have hS21 : (-44549187/312500000) ≤ SR 21 σ t ∧ SR 21 σ t ≤ (-428149019/10000000000) := SR_step 20 hS20 hr21 (by norm_num)
  have hI21 : (-557229021/10000000000) ≤ SI 21 σ t ∧ SI 21 σ t ≤ (214257631/5000000000) := SI_step 20 hI20 hi21 (by norm_num)
  have e1 := imul_nx (80277941/5000000000) (545727541/10000000000) hM hS21 (by norm_num)
  have e2 := imul_px (-1946628433/2500000000) (2993957463/5000000000) hT hI21 (by norm_num)
  have e3 := icmul (139356777/400000000) (421307607/1000000000) (((21:ℕ)):ℝ) (by positivity) hr21 (by norm_num)
  have hPR : (-165681537/400000000) ≤ PRe 21 σ t ∧ PRe 21 σ t ≤ (10746718537/10000000000) := iadd (-165681537/400000000) (10746718537/10000000000) (iadd (-152519157/200000000) (6533642467/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-99602237/50000000) (-5979974909/10000000000) hT hS21 (by norm_num)
  have f2 := imul_nx (-164040999/10000000000) (42662847/2000000000) hM hI21 (by norm_num)
  have f3 := icmul (-49808241/15625000) (-31049383197/10000000000) (((21:ℕ)):ℝ) (by positivity) hi21 (by norm_num)
  have hPI : (5457810781/5000000000) ≤ PIm 21 σ t ∧ PIm 21 σ t ≤ (2606134033/1000000000) := isub (5457810781/5000000000) (2606134033/1000000000) (isub (-4026752327/2000000000) (-581593391/1000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (79/128) ≤ σ ∧ σ ≤ (5/8) := ⟨h1, h2⟩
  have h2s : (15/64) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/4) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-38400433/5000000000) (-31106423/5000000000) hM hr21 (by norm_num)
  have u2 := imul_px (-21211491681/10000000000) (-20650857553/10000000000) hT hi21 (by norm_num)
  have hY := iadd (-21288292547/10000000000) (-20713070399/10000000000) u1 u2 (by norm_num)
  have v1 := imul_nn (36205391/156250000) (112137101/400000000) hT hr21 (by norm_num)
  have v2 := imul_nx (554453271/10000000000) (116219229/2000000000) hM hi21 (by norm_num)
  have hYI := isub (1736048879/10000000000) (1124487127/5000000000) v1 v2 (by norm_num)
  have hm := imul_py (-245/1024) (-237/1024) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-1955016717911/10000000000) (-976548400223/5000000000) hm hsq (by norm_num)
  have hwi := imul_nn (1636762619/500000000) (2183380127/625000000) hT h2s (by norm_num)
  have g1 := imul_py (-7844413477/2000000000) (-1620102829/500000000) hw hr21 (by norm_num)
  have g2 := imul_px (-5302872921/10000000000) (-4840044739/10000000000) hwi hi21 (by norm_num)
  have hZ := iadd (-22262470153/5000000000) (-37242101319/10000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (16971277/312500000) (350428441/5000000000) hwi hr21 (by norm_num)
  have g4 := imul_nx (57754715217/2000000000) (148382390621/5000000000) hw hi21 (by norm_num)
  have hZI := isub (-148110850189/5000000000) (-288072719203/10000000000) g3 g4 (by norm_num)
  have hPR2 : (3018905251/5000000000) ≤ PRe2 21 σ t ∧ PRe2 21 σ t ≤ (4248615739/2000000000) := PRe2_encl 21 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (1076956437/1250000000) ≤ PIm2 21 σ t ∧ PIm2 21 σ t ≤ (1202508509/500000000) := PIm2_encl 21 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (3018905251/5000000000)^2 ≤ PRe2 21 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (1076956437/1250000000)^2 ≤ PIm2 21 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 21 σ t (79/128) (5/8) (14309/1024) (2562495/16777216) (3018905251/5000000000) (1076956437/1250000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp21.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile8 (σ t : ℝ) (h1 : (19/32) ≤ σ) (h2 : σ ≤ (153/256)) (h3 : (14309/1024) ≤ t) (h4 : t ≤ (57263/4096)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (14309/1024) ≤ t ∧ t ≤ (57263/4096) := ⟨h3, h4⟩
  have hM : (-13/32) ≤ σ - 1 ∧ σ - 1 ≤ (-103/256) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11086829/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11116893/16777216) := rpow_mid 2 (by norm_num) rp177 rp178 h1 h2
  have hx2r : (4959121503309465663/512000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (19845843500227518671/2048000000000000000) := imul_nn (4959121503309465663/512000000000000000) (19845843500227518671/2048000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (891919/262144) (893169/262144) hx2r (by norm_num)
  have hd2 := dtrig _ (6973/2048) (625/262144) (by norm_num) hx2
  have hc2r : (-9661846049/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9649412997/10000000000) := cos_encl2 _ (6973/2048) (isub (-9661846049/10000000000) (-9649412997/10000000000) (imul_py (-1931128649/2000000000) (-9655615801/10000000000) pt176.1 hd2.1 (by norm_num)) (imul_nx (-1550701/2500000000) (1550701/2500000000) pt176.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-65616631/250000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-644654037/2500000000) := sin_encl2 _ (6973/2048) (iadd (-65616631/250000000) (-644654037/2500000000) (imul_py (-325205549/1250000000) (-650409249/2500000000) pt176.2 hd2.1 (by norm_num)) (imul_nx (-1438803/625000000) (1438803/625000000) pt176.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-9661846049/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-9649412997/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-65616631/250000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-644654037/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-3201058767/5000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-3188293929/5000000000) := imul_px (-3201058767/5000000000) (-3188293929/5000000000) hp2 hc2 (by norm_num)
  have hi2 : (-347830327/2000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-852008947/5000000000) := imul_px (-347830327/2000000000) (-852008947/5000000000) hp2 hs2 (by norm_num)
  have hS2 : (1798941233/5000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (1811706071/5000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-347830327/2000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-852008947/5000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (4350461/8388608) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (8738347/16777216) := rpow_mid 3 (by norm_num) rp180 rp181 h1 h2
  have hx3r : (7860021619269325001/512000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (62909835486052889737/4096000000000000000) := imul_nn (7860021619269325001/512000000000000000) (62909835486052889737/4096000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (182533/65536) (183035/65536) hx3r (by norm_num)
  have hd3 := dtrig _ (357/128) (251/65536) (by norm_num) hx3
  have hc3r : (-9398245051/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9371728573/10000000000) := cos_encl2 _ (357/128) (isub (-9398245051/10000000000) (-9371728573/10000000000) (imul_py (-9385021229/10000000000) (-1876990479/2000000000) pt179.1 hd3.1 (by norm_num)) (imul_px (-6611911/5000000000) (6611911/5000000000) pt179.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (3416765103/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (1744339433/5000000000) := sin_encl2 _ (357/128) (iadd (3416765103/10000000000) (1744339433/5000000000) (imul_nn (1726354661/5000000000) (3452734647/10000000000) pt179.2 hd3.1 (by norm_num)) (imul_nx (-35944219/10000000000) (35944219/10000000000) pt179.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-9398245051/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-9371728573/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (3416765103/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (1744339433/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-4895038989/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-2430161217/5000000000) := imul_px (-4895038989/10000000000) (-2430161217/5000000000) hp3 hc3 (by norm_num)
  have hi3 : (1771986881/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (1817064673/10000000000) := imul_nn (1771986881/10000000000) (1817064673/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (-1297156523/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-309227573/2500000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (16417623/5000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (113046779/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (7326471/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (3683129/8388608) := rpow_mid 4 (by norm_num) rp183 rp184 h1 h2
  have hx4r : (9918243006625585011/512000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (3969168700042961257/204800000000000000) := imul_nn (9918243006625585011/512000000000000000) (3969168700042961257/204800000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (136729/262144) (139239/262144) hx4r (by norm_num)
  have hd4 := dtrig _ (539/1024) (1255/262144) (by norm_num) hx4
  have hc4r : (8622227809/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (2167607681/2500000000) := cos_encl2 _ (539/1024) (isub (8622227809/10000000000) (2167607681/2500000000) (imul_nn (8646279723/10000000000) (864637881/1000000000) pt182.1 hd4.1 (by norm_num)) (imul_px (-12025957/5000000000) (12025957/5000000000) pt182.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (4982504321/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (633168753/1250000000) := sin_encl2 _ (539/1024) (iadd (4982504321/10000000000) (633168753/1250000000) (imul_nn (1004779677/2000000000) (125598899/250000000) pt182.2 hd4.1 (by norm_num)) (imul_px (-2587129/625000000) (2587129/625000000) pt182.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (8622227809/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (2167607681/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (4982504321/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (633168753/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (3765255331/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (761373397/2000000000) := imul_nn (3765255331/10000000000) (761373397/2000000000) hp4 hc4 (by norm_num)
  have hi4 : (2175818289/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (556002187/2500000000) := imul_nn (2175818289/10000000000) (556002187/2500000000) hp4 hs4 (by norm_num)
  have hS4 : (308512351/1250000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (2569956693/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (441730707/2000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (2337055527/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (1602935/4194304) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3226091/8388608) := rpow_mid 5 (by norm_num) rp186 rp187 h1 h2
  have hx5r : (23029447089006186603/1024000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (9216124317976483237/409600000000000000) := imul_nn (23029447089006186603/1024000000000000000) (9216124317976483237/409600000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3816959/1048576) (3828225/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (3733/1024) (5633/1048576) (by norm_num) hx5
  have hc5r : (-8782927483/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8730922429/10000000000) := cos_encl2 _ (3733/1024) (isub (-8782927483/10000000000) (-8730922429/10000000000) (imul_py (-1094623517/1250000000) (-547303861/625000000) pt185.1 hd5.1 (by norm_num)) (imul_nx (-25939347/10000000000) (25939347/10000000000) pt185.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-2437810131/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-191258587/400000000) := sin_encl2 _ (3733/1024) (iadd (-2437810131/5000000000) (-191258587/400000000) (imul_py (-2414288653/5000000000) (-4828507631/10000000000) pt185.2 hd5.1 (by norm_num)) (imul_nx (-11760739/2500000000) (11760739/2500000000) pt185.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-8782927483/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-8730922429/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-2437810131/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-191258587/400000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-1688869197/5000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-3336692129/10000000000) := imul_px (-1688869197/5000000000) (-3336692129/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (-46876653/250000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-456832473/2500000000) := imul_px (-46876653/250000000) (-456832473/2500000000) hp5 hs5 (by norm_num)
  have hS5 : (-454819793/5000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-191683859/2500000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (66717483/2000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (101945127/2000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (718725/2097152) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (2895095/8388608) := rpow_mid 6 (by norm_num) rp189 rp190 h1 h2
  have hx6r : (25638286245170874389/1024000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (20520304497291415507/819200000000000000) := imul_nn (25638286245170874389/1024000000000000000) (20520304497291415507/819200000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (3244205/524288) (3250515/524288) hx6r (by norm_num)
  have hd6 := dtrig _ (12685/2048) (3155/524288) (by norm_num) hx6
  have hc6r : (2488642801/2500000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4982744683/5000000000) := cos_encl2 _ (12685/2048) (isub (2488642801/2500000000) (4982744683/5000000000) (imul_nn (4979970057/5000000000) (1245015057/1250000000) pt188.1 hd6.1 (by norm_num)) (imul_nx (-536891/1000000000) (536891/1000000000) pt188.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-952125479/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-832235589/10000000000) := sin_encl2 _ (12685/2048) (iadd (-952125479/10000000000) (-832235589/10000000000) (imul_py (-223047153/2500000000) (-111521557/1250000000) pt188.2 hd6.1 (by norm_num)) (imul_px (-59936867/10000000000) (59936867/10000000000) pt188.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (2488642801/2500000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (4982744683/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-952125479/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-832235589/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (682315749/2000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (687862359/2000000000) := imul_nn (682315749/2000000000) (687862359/2000000000) hp6 hc6 (by norm_num)
  have hi6 : (-164299829/5000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-142609721/5000000000) := imul_px (-164299829/5000000000) (-142609721/5000000000) hp6 hs6 (by norm_num)
  have hS6 : (2501939159/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (2672576359/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (4987757/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (224506193/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (5243745/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (5283761/16777216) := rpow_mid 7 (by norm_num) rp192 rp193 h1 h2
  have hx7r : (27844028322819109111/1024000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (27857163216351352413/1024000000000000000) := imul_nn (27844028322819109111/1024000000000000000) (27857163216351352413/1024000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (269793/131072) (271519/131072) hx7r (by norm_num)
  have hd7 := dtrig _ (4229/2048) (863/131072) (by norm_num) hx7
  have hc7r : (-4800757077/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-585590451/1250000000) := cos_encl2 _ (4229/2048) (isub (-4800757077/10000000000) (-585590451/1250000000) (imul_py (-948558349/2000000000) (-237134447/500000000) pt191.1 hd7.1 (by norm_num)) (imul_px (-14491333/2500000000) (14491333/2500000000) pt191.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (4386163431/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (4417486181/5000000000) := sin_encl2 _ (4229/2048) (iadd (4386163431/5000000000) (4417486181/5000000000) (imul_nn (4401777099/5000000000) (4401872513/5000000000) pt191.2 hd7.1 (by norm_num)) (imul_nx (-3903417/1250000000) (3903417/1250000000) pt191.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-4800757077/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-585590451/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (4386163431/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (4417486181/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-75596729/500000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-732108831/5000000000) := imul_px (-75596729/500000000) (-732108831/5000000000) hp7 hc7 (by norm_num)
  have hi7 : (685451107/2500000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (2782457019/10000000000) := imul_nn (685451107/2500000000) (2782457019/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (990004579/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (1208358697/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (549358437/2000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (751740803/2500000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (2420763/8388608) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (2440509/8388608) := rpow_mid 8 (by norm_num) rp195 rp196 h1 h2
  have hx8r : (29754729019883394409/1024000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (119075061001263470201/4096000000000000000) := imul_nn (29754729019883394409/1024000000000000000) (119075061001263470201/4096000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (2057625/524288) (2064999/524288) hx8r (by norm_num)
  have hd8 := dtrig _ (2013/512) (3687/524288) (by norm_num) hx8
  have hc8r : (-7088069601/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-873497641/1250000000) := cos_encl2 _ (2013/512) (isub (-7088069601/10000000000) (-873497641/1250000000) (imul_py (-3519056191/5000000000) (-7037938347/10000000000) pt194.1 hd8.1 (by norm_num)) (imul_nx (-49957219/10000000000) (49957219/10000000000) pt194.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-894170643/1250000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7054199917/10000000000) := sin_encl2 _ (2013/512) (iadd (-894170643/1250000000) (-7054199917/10000000000) (imul_py (-7103870361/10000000000) (-71036947/100000000) pt194.2 hd8.1 (by norm_num)) (imul_nx (-49494783/10000000000) (49494783/10000000000) pt194.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-7088069601/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-873497641/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-894170643/1250000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-7054199917/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-128883851/625000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-1008286843/5000000000) := imul_px (-128883851/625000000) (-1008286843/5000000000) hp8 hc8 (by norm_num)
  have hi8 : (-260142267/1250000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-1017841467/5000000000) := imul_px (-260142267/1250000000) (-1017841467/5000000000) hp8 hs8 (by norm_num)
  have hS8 : (-1072137037/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-808214989/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (665654049/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (485640139/5000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (282027/1048576) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (4551333/16777216) := rpow_mid 9 (by norm_num) rp198 rp199 h1 h2
  have hx9r : (7860021619272644689/256000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (125819670972054987193/4096000000000000000) := imul_nn (7860021619272644689/256000000000000000) (125819670972054987193/4096000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (1460225/262144) (1464063/262144) hx9r (by norm_num)
  have hd9 := dtrig _ (11423/2048) (1919/262144) (by norm_num) hx9
  have hc9r : (3782443043/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (119687947/156250000) := cos_encl2 _ (11423/2048) (isub (3782443043/5000000000) (119687947/156250000) (imul_nn (47577221/62500000) (3806279667/5000000000) pt197.1 hd9.1 (by norm_num)) (imul_nx (-23734637/5000000000) (23734637/5000000000) pt197.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-1635060611/2500000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6428614673/10000000000) := sin_encl2 _ (11423/2048) (iadd (-1635060611/2500000000) (-6428614673/10000000000) (imul_py (-6484515433/10000000000) (-1621085421/2500000000) pt197.2 hd9.1 (by norm_num)) (imul_px (-55727011/10000000000) (55727011/10000000000) pt197.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (3782443043/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (119687947/156250000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-1635060611/2500000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-6428614673/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (2034666183/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (64938033/312500000) := imul_nn (2034666183/10000000000) (64938033/312500000) hp9 hc9 (by norm_num)
  have hi9 : (-221780101/1250000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-864526229/5000000000) := imul_px (-221780101/1250000000) (-864526229/5000000000) hp9 hs9 (by norm_num)
  have hS9 : (481264573/5000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (1269802067/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-1108586759/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-37888609/500000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (529631/2097152) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (4275335/16777216) := rpow_mid 10 (by norm_num) rp201 rp202 h1 h2
  have hx10r : (3294769009563841099/102400000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (65926465090084567347/2048000000000000000) := imul_nn (3294769009563841099/102400000000000000) (65926465090084567347/2048000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (796333/1048576) (812371/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (1571/2048) (8019/1048576) (by norm_num) hx10
  have hc10r : (3573023661/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (3626205967/5000000000) := cos_encl2 _ (1571/2048) (isub (3573023661/5000000000) (3626205967/5000000000) (imul_nn (1439824873/2000000000) (7199334891/10000000000) pt200.1 hd10.1 (by norm_num)) (imul_px (-53077043/10000000000) (53077043/10000000000) pt200.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (1721292661/2500000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (6995487633/10000000000) := sin_encl2 _ (1571/2048) (iadd (1721292661/2500000000) (6995487633/10000000000) (imul_nn (6940227661/10000000000) (867553827/1250000000) pt200.2 hd10.1 (by norm_num)) (imul_px (-55057017/10000000000) (55057017/10000000000) pt200.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (3573023661/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (3626205967/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (1721292661/2500000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (6995487633/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (1804718107/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (1848130857/10000000000) := imul_nn (1804718107/10000000000) (1848130857/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (434708573/2500000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (1782658883/10000000000) := imul_nn (434708573/2500000000) (1782658883/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (2767247253/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (779483231/2500000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (630247533/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (1024886703/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (500305/2097152) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4040111/16777216) := rpow_mid 11 (by norm_num) rp204 rp205 h1 h2
  have hx11r : (17155741729229241553/512000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (137310677006304197169/4096000000000000000) := imul_nn (17155741729229241553/512000000000000000) (137310677006304197169/4096000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (1096311/524288) (1104777/524288) hx11r (by norm_num)
  have hd11 := dtrig _ (4299/2048) (4233/524288) (by norm_num) hx11
  have hc11r : (-102212039/200000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2485489171/5000000000) := cos_encl2 _ (4299/2048) (isub (-102212039/200000000) (-2485489171/5000000000) (imul_py (-630109037/1250000000) (-1260176999/2500000000) pt203.1 hd11.1 (by norm_num)) (imul_px (-34864827/5000000000) (34864827/5000000000) pt203.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (4297773467/5000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1735445297/2000000000) := sin_encl2 _ (4299/2048) (iadd (4297773467/5000000000) (1735445297/2000000000) (imul_nn (8636245963/10000000000) (269891483/312500000) pt203.2 hd11.1 (by norm_num)) (imul_nx (-40699029/10000000000) (40699029/10000000000) pt203.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-102212039/200000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-2485489171/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (4297773467/5000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (1735445297/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-1230680893/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-296474137/2500000000) := imul_px (-1230680893/10000000000) (-296474137/2500000000) hp11 hc11 (by norm_num)
  have hi11 : (1025294091/5000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (2089557539/10000000000) := imul_nn (1025294091/5000000000) (2089557539/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (38414159/250000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (241504547/1250000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (536167143/2000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (1557222121/5000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (949905/4194304) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (3836687/16777216) := rpow_mid 12 (by norm_num) rp207 rp208 h1 h2
  have hx12r : (35556529251803084467/1024000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (142293209486861379859/4096000000000000000) := imul_nn (35556529251803084467/1024000000000000000) (142293209486861379859/4096000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (1733939/524288) (1742541/524288) hx12r (by norm_num)
  have hd12 := dtrig _ (3395/1024) (4301/524288) (by norm_num) hx12
  have hc12r : (-1972694513/2000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1966952623/2000000000) := cos_encl2 _ (3395/1024) (isub (-1972694513/2000000000) (-1966952623/2000000000) (imul_py (-9849283549/10000000000) (-9848952131/10000000000) pt206.1 hd12.1 (by norm_num)) (imul_nx (-1773627/1250000000) (1773627/1250000000) pt206.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-452606707/2500000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1648771303/10000000000) := sin_encl2 _ (3395/1024) (iadd (-452606707/2500000000) (-1648771303/10000000000) (imul_py (-864814083/5000000000) (-345913993/2000000000) pt206.2 hd12.1 (by norm_num)) (imul_nx (-40399331/5000000000) (40399331/5000000000) pt206.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-1972694513/2000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-1966952623/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-452606707/2500000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-1648771303/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-140976373/625000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-111366399/500000000) := imul_px (-140976373/625000000) (-111366399/500000000) hp12 hc12 (by norm_num)
  have hi12 : (-414016311/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-373405481/10000000000) := imul_px (-414016311/10000000000) (-373405481/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (-89881951/1250000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-73822901/2500000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (566704851/2500000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (2741038761/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (3622133/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (914653/4194304) := rpow_mid 13 (by norm_num) rp210 rp211 h1 h2
  have hx13r : (36701860355903711091/1024000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (14687669505637112909/409600000000000000) := imul_nn (36701860355903711091/1024000000000000000) (14687669505637112909/409600000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (4640489/1048576) (4658455/1048576) hx13r (by norm_num)
  have hd13 := dtrig _ (9081/2048) (8983/1048576) (by norm_num) hx13
  have hc13r : (-2829653581/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2664808357/10000000000) := cos_encl2 _ (9081/2048) (isub (-2829653581/10000000000) (-2664808357/10000000000) (imul_py (-85852543/312500000) (-1373590281/5000000000) pt209.1 hd13.1 (by norm_num)) (imul_nx (-16474441/2000000000) (16474441/2000000000) pt209.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-4819377507/5000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9591331047/10000000000) := sin_encl2 _ (9081/2048) (iadd (-4819377507/5000000000) (-9591331047/10000000000) (imul_py (-9615219449/10000000000) (-2403716653/2500000000) pt209.2 hd13.1 (by norm_num)) (imul_nx (-4707113/2000000000) (4707113/2000000000) pt209.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-2829653581/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-2664808357/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-4819377507/5000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-9591331047/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-617063317/10000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-575321333/10000000000) := imul_px (-617063317/10000000000) (-575321333/10000000000) hp13 hc13 (by norm_num)
  have hi13 : (-262740737/1250000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-414145907/2000000000) := imul_px (-262740737/1250000000) (-414145907/2000000000) hp13 hs13 (by norm_num)
  have hS13 : (-53444757/400000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-870612937/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (41223377/2500000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (335154613/5000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (1732603/8388608) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (3501117/16777216) := rpow_mid 14 (by norm_num) rp213 rp214 h1 h2
  have hx14r : (472028391618141311/12800000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (18890042483226213997/512000000000000000) := imul_nn (472028391618141311/12800000000000000) (18890042483226213997/512000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (5726575/1048576) (5745297/1048576) hx14r (by norm_num)
  have hd14 := dtrig _ (11203/2048) (9361/1048576) (by norm_num) hx14
  have hc14r : (6808323183/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (867285179/1250000000) := cos_encl2 _ (11203/2048) (isub (6808323183/10000000000) (867285179/1250000000) (imul_nn (3436582679/5000000000) (6873439257/10000000000) pt212.1 hd14.1 (by norm_num)) (imul_nx (-2593687/400000000) (2593687/400000000) pt212.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-58597461/80000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7201670057/10000000000) := sin_encl2 _ (11203/2048) (iadd (-58597461/80000000) (-7201670057/10000000000) (imul_py (-7263321059/10000000000) (-7263031623/10000000000) pt212.2 hd14.1 (by norm_num)) (imul_px (-30680783/5000000000) (30680783/5000000000) pt212.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (6808323183/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (867285179/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-58597461/80000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-7201670057/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (175775903/1250000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (18098753/125000000) := imul_nn (175775903/1250000000) (18098753/125000000) hp14 hc14 (by norm_num)
  have hi14 : (-1528535537/10000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-1487450021/10000000000) := imul_px (-1528535537/10000000000) (-1487450021/10000000000) hp14 hs14 (by norm_num)
  have hS14 : (70088299/10000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (577287303/10000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-1363642029/10000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (-163428159/2000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (3325227/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (1680297/8388608) := rpow_mid 15 (by norm_num) rp216 rp217 h1 h2
  have hx15r : (38749490327558086739/1024000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (605746401038152517/16000000000000000) := imul_nn (38749490327558086739/1024000000000000000) (605746401038152517/16000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 6 (148595/1048576) (167821/1048576) hx15r (by norm_num)
  have hd15 := dtrig _ (309/2048) (9613/1048576) (by norm_num) hx15
  have hc15r : (493609921/500000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (4950086601/5000000000) := cos_encl2 _ (309/2048) (isub (493609921/500000000) (4950086601/5000000000) (imul_nn (4942989041/5000000000) (494319677/500000000) pt215.1 hd15.1 (by norm_num)) (imul_px (-6889831/5000000000) (6889831/5000000000) pt215.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (1412372747/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (398426581/2500000000) := sin_encl2 _ (309/2048) (iadd (1412372747/10000000000) (398426581/2500000000) (imul_nn (1503007953/10000000000) (751535559/5000000000) pt215.2 hd15.1 (by norm_num)) (imul_px (-45317603/5000000000) (45317603/5000000000) pt215.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (493609921/500000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (4950086601/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (1412372747/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (398426581/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (1956659599/10000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (1983074109/10000000000) := imul_nn (1956659599/10000000000) (1983074109/10000000000) hp15 hc15 (by norm_num)
  have hi15 : (279930829/10000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (39903819/1250000000) := imul_nn (279930829/10000000000) (39903819/1250000000) hp15 hs15 (by norm_num)
  have hS15 : (1013373949/5000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (640090353/2500000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-1354639/12500000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-497910243/10000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (3199409/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (3234253/16777216) := rpow_mid 16 (by norm_num) rp219 rp220 h1 h2
  have hx16r : (19836486013257795089/512000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (39691687000416957447/1024000000000000000) := imul_nn (19836486013257795089/512000000000000000) (39691687000416957447/1024000000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (1094735/1048576) (1114033/1048576) hx16r (by norm_num)
  have hd16 := dtrig _ (2157/2048) (9649/1048576) (by norm_num) hx16
  have hc16r : (973510737/2000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1256924519/2500000000) := cos_encl2 _ (2157/2048) (isub (973510737/2000000000) (1256924519/2500000000) (imul_nn (247376057/500000000) (4947730621/10000000000) pt218.1 hd16.1 (by norm_num)) (imul_px (-15993491/2000000000) (15993491/2000000000) pt218.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (8644325223/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (349430049/400000000) := sin_encl2 _ (2157/2048) (iadd (8644325223/10000000000) (349430049/400000000) (imul_nn (4344927129/5000000000) (869022219/1000000000) pt218.2 hd16.1 (by norm_num)) (imul_px (-9105807/2000000000) (9105807/2000000000) pt218.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (973510737/2000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (1256924519/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (8644325223/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (349430049/400000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (11603009/125000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (193844409/2000000000) := imul_nn (11603009/125000000) (193844409/2000000000) hp16 hc16 (by norm_num)
  have hi16 : (1648469681/10000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (1684047557/10000000000) := imul_nn (1648469681/10000000000) (1684047557/10000000000) hp16 hs16 (by norm_num)
  have hS16 : (1477494309/5000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (3529583457/10000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (564758481/10000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (593068657/5000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (385695/2097152) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (97497/524288) := rpow_mid 17 (by norm_num) rp222 rp223 h1 h2
  have hx17r : (10135112435021736071/256000000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (162238295720742347193/4096000000000000000) := imul_nn (10135112435021736071/256000000000000000) (162238295720742347193/4096000000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (1982779/1048576) (2002629/1048576) hx17r (by norm_num)
  have hd17 := dtrig _ (973/512) (9925/1048576) (by norm_num) hx17
  have hc17r : (-332614931/1000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3146889519/10000000000) := cos_encl2 _ (973/512) (isub (-332614931/1000000000) (-3146889519/10000000000) (imul_py (-3236591907/10000000000) (-1618223461/5000000000) pt221.1 hd17.1 (by norm_num)) (imul_px (-89557403/10000000000) (89557403/10000000000) pt221.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (9430678417/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (9492372353/10000000000) := sin_encl2 _ (973/512) (iadd (9430678417/10000000000) (9492372353/10000000000) (imul_nn (1182664183/1250000000) (4730868653/5000000000) pt221.2 hd17.1 (by norm_num)) (imul_nx (-30635047/10000000000) (30635047/10000000000) pt221.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (-332614931/1000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-3146889519/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (9430678417/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (9492372353/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (-309266643/5000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-578756119/10000000000) := imul_px (-309266643/5000000000) (-578756119/10000000000) hp17 hc17 (by norm_num)
  have hi17 : (867215517/5000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (1765208869/10000000000) := imul_nn (867215517/5000000000) (1765208869/10000000000) hp17 hs17 (by norm_num)
  have hS17 : (584113833/2500000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (1475413669/5000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (459837903/2000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (2951346183/10000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (1490967/8388608) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (1507899/8388608) := rpow_mid 18 (by norm_num) rp225 rp226 h1 h2
  have hx18r : (5169791185465345027/128000000000000000) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (8275567898622967339/204800000000000000) := imul_nn (5169791185465345027/128000000000000000) (8275567898622967339/204800000000000000) hT hL18 (by norm_num)
  have hx18 := ared 6 (705035/262144) (710133/262144) hx18r (by norm_num)
  have hd18 := dtrig _ (691/256) (2549/262144) (by norm_num) hx18
  have hc18r : (-2269751351/2500000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2248831717/2500000000) := cos_encl2 _ (691/256) (isub (-2269751351/2500000000) (-2248831717/2500000000) (imul_py (-9037379757/10000000000) (-1807390503/2000000000) pt224.1 hd18.1 (by norm_num)) (imul_px (-41625647/10000000000) (41625647/10000000000) pt224.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18r : (262048859/625000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (4368737/10000000) := sin_encl2 _ (691/256) (iadd (262048859/625000000) (4368737/10000000) (imul_nn (4280658183/10000000000) (4280860561/10000000000) pt224.2 hd18.1 (by norm_num)) (imul_nx (-87876439/10000000000) (87876439/10000000000) pt224.1 hd18.2 (by norm_num)) (by norm_num))
  have hc18 : (-2269751351/2500000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-2248831717/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc18r; exact hc18r
  have hs18 : (262048859/625000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (4368737/10000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs18r; exact hs18r
  have hr18 : (-816000889/5000000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-799401731/5000000000) := imul_px (-816000889/5000000000) (-799401731/5000000000) hp18 hc18 (by norm_num)
  have hi18 : (372606469/5000000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (196326201/2500000000) := imul_nn (372606469/5000000000) (196326201/2500000000) hp18 hs18 (by norm_num)
  have hS18 : (352226777/5000000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (338005969/2500000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (3044402453/10000000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (3736650987/10000000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (2887117/16777216) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (2920521/16777216) := rpow_mid 19 (by norm_num) rp228 rp229 h1 h2
  have hx19r : (42131977352879125191/1024000000000000000) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (21075926158007395171/512000000000000000) := imul_nn (42131977352879125191/1024000000000000000) (21075926158007395171/512000000000000000) hT hL19 (by norm_num)
  have hx19 := ared 6 (1806351/524288) (1816561/524288) hx19r (by norm_num)
  have hd19 := dtrig _ (1769/512) (5105/524288) (by norm_num) hx19
  have hc19r : (-954267177/1000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-592635473/625000000) := cos_encl2 _ (1769/512) (isub (-954267177/1000000000) (-592635473/625000000) (imul_py (-4756322571/5000000000) (-2378048549/2500000000) pt227.1 hd19.1 (by norm_num)) (imul_nx (-7506657/2500000000) (7506657/2500000000) pt227.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19r : (-3176385849/10000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2990990129/10000000000) := sin_encl2 _ (1769/512) (iadd (-3176385849/10000000000) (-2990990129/10000000000) (imul_py (-1541880541/5000000000) (-192725931/625000000) pt227.2 hd19.1 (by norm_num)) (imul_nx (-92624767/10000000000) (92624767/10000000000) pt227.1 hd19.2 (by norm_num)) (by norm_num))
  have hc19 : (-954267177/1000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-592635473/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc19r; exact hc19r
  have hs19 : (-3176385849/10000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-2990990129/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs19r; exact hs19r
  have hr19 : (-1661156017/10000000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-101984021/625000000) := imul_px (-1661156017/10000000000) (-101984021/625000000) hp19 hc19 (by norm_num)
  have hi19 : (-552934503/10000000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-12867657/250000000) := imul_px (-552934503/10000000000) (-12867657/250000000) hp19 hs19 (by norm_num)
  have hS19 : (-956702463/10000000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (-13986023/500000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (49829359/200000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (3221944707/10000000000) := SI_step 18 hI18 hi19 (by norm_num)
  have hL20 := logb20
  have hp20 : (2799953/16777216) ≤ (((20:ℕ)):ℝ)^(-σ) ∧ (((20:ℕ)):ℝ)^(-σ) ≤ (708229/4194304) := rpow_mid 20 (by norm_num) rp231 rp232 h1 h2
  have hx20r : (42865933102270578141/1024000000000000000) ≤ t * Real.log (((20:ℕ)):ℝ) ∧ t * Real.log (((20:ℕ)):ℝ) ≤ (171544617180573494281/4096000000000000000) := imul_nn (42865933102270578141/1024000000000000000) (171544617180573494281/4096000000000000000) hT hL20 (by norm_num)
  have hx20 := ared 6 (4364009/1048576) (4385047/1048576) hx20r (by norm_num)
  have hd20 := dtrig _ (267/64) (10519/1048576) (by norm_num) hx20
  have hc20r : (-1046356787/2000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-202379701/400000000) := cos_encl2 _ (267/64) (isub (-1046356787/2000000000) (-202379701/400000000) (imul_py (-1286441923/2500000000) (-160797149/312500000) pt230.1 hd20.1 (by norm_num)) (imul_nx (-86016243/10000000000) (86016243/10000000000) pt230.2 hd20.2 (by norm_num)) (by norm_num))
  have hs20r : (-4313031961/5000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4261195439/5000000000) := sin_encl2 _ (267/64) (iadd (-4313031961/5000000000) (-4261195439/5000000000) (imul_py (-8574443123/10000000000) (-8574011677/10000000000) pt230.2 hd20.1 (by norm_num)) (imul_nx (-51620799/10000000000) (51620799/10000000000) pt230.1 hd20.2 (by norm_num)) (by norm_num))
  have hc20 : (-1046356787/2000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ≤ (-202379701/400000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc20r; exact hc20r
  have hs20 : (-4313031961/5000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ≤ (-4261195439/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs20r; exact hs20r
  have hr20 : (-7067301/80000000) ≤ rr 20 σ t ∧ rr 20 σ t ≤ (-844379739/10000000000) := imul_px (-7067301/80000000) (-844379739/10000000000) hp20 hc20 (by norm_num)
  have hi20 : (-1456553609/10000000000) ≤ ii 20 σ t ∧ ii 20 σ t ≤ (-1422303551/10000000000) := imul_px (-1456553609/10000000000) (-1422303551/10000000000) hp20 hs20 (by norm_num)
  have hS20 : (-115007193/625000000) ≤ SR 20 σ t ∧ SR 20 σ t ≤ (-1124100199/10000000000) := SR_step 19 hS19 hr20 (by norm_num)
  have hI20 : (1034914341/10000000000) ≤ SI 20 σ t ∧ SI 20 σ t ≤ (449910289/2500000000) := SI_step 19 hI19 hi20 (by norm_num)
  have hL21 := logb21
  have hp21 : (1359743/8388608) ≤ (((21:ℕ)):ℝ)^(-σ) ∧ (((21:ℕ)):ℝ)^(-σ) ≤ (1376013/8388608) := rpow_mid 21 (by norm_num) rp234 rp235 h1 h2
  have hx21r : (43564071561370980629/1024000000000000000) ≤ t * Real.log (((21:ℕ)):ℝ) ∧ t * Real.log (((21:ℕ)):ℝ) ≤ (1089615552196298351/25600000000000000) := imul_nn (43564071561370980629/1024000000000000000) (1089615552196298351/25600000000000000) hT hL21 (by norm_num)
  have hx21 := ared 6 (5079221/1048576) (5100363/1048576) hx21r (by norm_num)
  have hd21 := dtrig _ (9941/2048) (10571/1048576) (by norm_num) hx21
  have hc21r : (65577257/500000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (302244857/2000000000) := cos_encl2 _ (9941/2048) (isub (65577257/500000000) (302244857/2000000000) (imul_nn (28226977/200000000) (56456823/400000000) pt233.1 hd21.1 (by norm_num)) (imul_nx (-9980371/1000000000) (9980371/1000000000) pt233.2 hd21.2 (by norm_num)) (by norm_num))
  have hs21r : (-396564899/400000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4942580757/5000000000) := sin_encl2 _ (9941/2048) (iadd (-396564899/400000000) (-4942580757/5000000000) (imul_py (-9899893533/10000000000) (-1237423807/1250000000) pt233.2 hd21.1 (by norm_num)) (imul_px (-7114471/5000000000) (7114471/5000000000) pt233.1 hd21.2 (by norm_num)) (by norm_num))
  have hc21 : (65577257/500000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ≤ (302244857/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc21r; exact hc21r
  have hs21 : (-396564899/400000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ≤ (-4942580757/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs21r; exact hs21r
  have hr21 : (212593593/10000000000) ≤ rr 21 σ t ∧ rr 21 σ t ≤ (123945729/5000000000) := imul_nn (212593593/10000000000) (123945729/5000000000) hp21 hc21 (by norm_num)
  have hi21 : (-101640533/625000000) ≤ ii 21 σ t ∧ ii 21 σ t ≤ (-80116267/500000000) := imul_px (-101640533/625000000) (-80116267/500000000) hp21 hs21 (by norm_num)
  have hS21 : (-325504299/2000000000) ≤ SR 21 σ t ∧ SR 21 σ t ≤ (-876208741/10000000000) := SR_step 20 hS20 hr21 (by norm_num)
  have hI21 : (-591334187/10000000000) ≤ SI 21 σ t ∧ SI 21 σ t ≤ (24664477/1250000000) := SI_step 20 hI20 hi21 (by norm_num)
  have hL22 := logb22
  have hp22 : (1322459/8388608) ≤ (((22:ℕ)):ℝ)^(-σ) ∧ (((22:ℕ)):ℝ)^(-σ) ≤ (669263/4194304) := rpow_mid 22 (by norm_num) rp237 rp238 h1 h2
  have hx22r : (44229726465090650257/1024000000000000000) ≤ t * Real.log (((22:ℕ)):ℝ) ∧ t * Real.log (((22:ℕ)):ℝ) ≤ (177002364006708614019/4096000000000000000) := imul_nn (44229726465090650257/1024000000000000000) (177002364006708614019/4096000000000000000) hT hL22 (by norm_num)
  have hx22 := ared 6 (5760851/1048576) (5782701/1048576) hx22r (by norm_num)
  have hd22 := dtrig _ (11273/2048) (10925/1048576) (by norm_num) hx22
  have hc22r : (7044063779/10000000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1797704677/2500000000) := cos_encl2 _ (11273/2048) (isub (7044063779/10000000000) (1797704677/2500000000) (imul_nn (3558624041/5000000000) (1423526881/2000000000) pt236.1 hd22.1 (by norm_num)) (imul_nx (-73184303/10000000000) (73184303/10000000000) pt236.2 hd22.2 (by norm_num)) (by norm_num))
  have hs22r : (-7098350379/10000000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-34748267/50000000) := sin_encl2 _ (11273/2048) (iadd (-7098350379/10000000000) (-34748267/50000000) (imul_py (-1404838503/2000000000) (-109747051/156250000) pt236.2 hd22.1 (by norm_num)) (imul_px (-9269733/1250000000) (9269733/1250000000) pt236.1 hd22.2 (by norm_num)) (by norm_num))
  have hc22 : (7044063779/10000000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ≤ (1797704677/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc22r; exact hc22r
  have hs22 : (-7098350379/10000000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ≤ (-34748267/50000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs22r; exact hs22r
  have hr22 : (1110492413/10000000000) ≤ rr 22 σ t ∧ rr 22 σ t ≤ (1147401071/10000000000) := imul_nn (1110492413/10000000000) (1147401071/10000000000) hp22 hc22 (by norm_num)
  have hi22 : (-1132646387/10000000000) ≤ ii 22 σ t ∧ ii 22 σ t ≤ (-1095608673/10000000000) := imul_px (-1132646387/10000000000) (-1095608673/10000000000) hp22 hs22 (by norm_num)
  have hS22 : (-258514541/5000000000) ≤ SR 22 σ t ∧ SR 22 σ t ≤ (27119233/1000000000) := SR_step 21 hS21 hr22 (by norm_num)
  have hI22 : (-861990287/5000000000) ≤ SI 22 σ t ∧ SI 22 σ t ≤ (-898292857/10000000000) := SI_step 21 hI21 hi22 (by norm_num)
  have e1 := imul_nx (-22034377/2000000000) (42008613/2000000000) hM hS22 (by norm_num)
  have e2 := imul_px (-24101635647/10000000000) (-12552414541/10000000000) hT hI22 (by norm_num)
  have e3 := icmul (12215416543/5000000000) (12621411781/5000000000) (((22:ℕ)):ℝ) (by positivity) hr22 (by norm_num)
  have hPR : (109512777/5000000000) ≤ PRe 22 σ t ∧ PRe 22 σ t ≤ (6450226043/5000000000) := iadd (109512777/5000000000) (6450226043/5000000000) (iadd (-6052951883/2500000000) (-3085592869/2500000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-903522837/1250000000) (1895664843/5000000000) hT hS22 (by norm_num)
  have f2 := imul_nx (90355629/2500000000) (700367109/10000000000) hM hI22 (by norm_num)
  have f3 := icmul (-12459110257/5000000000) (-12051695403/5000000000) (((22:ℕ)):ℝ) (by positivity) hi22 (by norm_num)
  have hPI : (16174841001/10000000000) ≤ PIm 22 σ t ∧ PIm 22 σ t ≤ (7087031921/2500000000) := isub (16174841001/10000000000) (7087031921/2500000000) (isub (-1585709961/2000000000) (342990717/1000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (19/32) ≤ σ ∧ σ ≤ (153/256) := ⟨h1, h2⟩
  have h2s : (3/16) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (25/128) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-233065843/5000000000) (-446799681/10000000000) hM hr22 (by norm_num)
  have u2 := imul_px (-7917325447/5000000000) (-7654816651/5000000000) hT hi22 (by norm_num)
  have hY := iadd (-815039129/500000000) (-15756432983/10000000000) u1 u2 (by norm_num)
  have v1 := imul_nn (775880661/500000000) (1604092469/1000000000) hT hr22 (by norm_num)
  have v2 := imul_nx (220405651/5000000000) (92027519/2000000000) hM hi22 (by norm_num)
  have hYI := isub (24091961/16000000) (3900028347/2500000000) v1 v2 (by norm_num)
  have hm := imul_py (-606994629/2500000000) (-477783203/2000000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-978447389901/5000000000) (-9775065279/50000000) hm hsq (by norm_num)
  have hwi := imul_nn (26200561523/10000000000) (27305126191/10000000000) hT h2s (by norm_num)
  have g1 := imul_py (-112267158309/5000000000) (-108551358289/5000000000) hw hr22 (by norm_num)
  have g2 := imul_px (-3092705253/10000000000) (-717639061/2500000000) hwi hi22 (by norm_num)
  have hZ := iadd (-227627021871/10000000000) (-109986636411/5000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (1454776239/5000000000) (195812069/625000000) hwi hr22 (by norm_num)
  have g4 := imul_nx (26774115747/1250000000) (221646980209/10000000000) hw hi22 (by norm_num)
  have hZI := isub (-218737427731/10000000000) (-26382491609/1250000000) g3 g4 (by norm_num)
  have hPR2 : (7235018477/10000000000) ≤ PRe2 22 σ t ∧ PRe2 22 σ t ≤ (10108805641/5000000000) := PRe2_encl 22 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (1886558361/2500000000) ≤ PIm2 22 σ t ∧ PIm2 22 σ t ≤ (2001992043/1000000000) := PIm2_encl 22 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (7235018477/10000000000)^2 ≤ PRe2 22 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (1886558361/2500000000)^2 ≤ PIm2 22 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 22 σ t (19/32) (153/256) (57263/4096) (669263/4194304) (7235018477/10000000000) (1886558361/2500000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp22.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile9 (σ t : ℝ) (h1 : (153/256) ≤ σ) (h2 : σ ≤ (77/128)) (h3 : (14309/1024) ≤ t) (h4 : t ≤ (57263/4096)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (14309/1024) ≤ t ∧ t ≤ (57263/4096) := ⟨h3, h4⟩
  have hM : (-103/256) ≤ σ - 1 ∧ σ - 1 ≤ (-51/128) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11056851/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5543417/8388608) := rpow_mid 2 (by norm_num) rp239 rp240 h1 h2
  have hx2r : (4959121503309465663/512000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (19845843500227518671/2048000000000000000) := imul_nn (4959121503309465663/512000000000000000) (19845843500227518671/2048000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (891919/262144) (893169/262144) hx2r (by norm_num)
  have hd2 := dtrig _ (6973/2048) (625/262144) (by norm_num) hx2
  have hc2r : (-9661846049/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9649412997/10000000000) := cos_encl2 _ (6973/2048) (isub (-9661846049/10000000000) (-9649412997/10000000000) (imul_py (-1931128649/2000000000) (-9655615801/10000000000) pt176.1 hd2.1 (by norm_num)) (imul_nx (-1550701/2500000000) (1550701/2500000000) pt176.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-65616631/250000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-644654037/2500000000) := sin_encl2 _ (6973/2048) (iadd (-65616631/250000000) (-644654037/2500000000) (imul_py (-325205549/1250000000) (-650409249/2500000000) pt176.2 hd2.1 (by norm_num)) (imul_nx (-1438803/625000000) (1438803/625000000) pt176.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-9661846049/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-9649412997/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-65616631/250000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-644654037/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-6384806829/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-198729563/312500000) := imul_px (-6384806829/10000000000) (-198729563/312500000) hp2 hc2 (by norm_num)
  have hi2 : (-867224569/5000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-1699410351/10000000000) := imul_px (-867224569/5000000000) (-1699410351/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (3615193171/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (113770437/312500000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-867224569/5000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-1699410351/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (4331831/8388608) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (8700927/16777216) := rpow_mid 3 (by norm_num) rp241 rp242 h1 h2
  have hx3r : (7860021619269325001/512000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (62909835486052889737/4096000000000000000) := imul_nn (7860021619269325001/512000000000000000) (62909835486052889737/4096000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (182533/65536) (183035/65536) hx3r (by norm_num)
  have hd3 := dtrig _ (357/128) (251/65536) (by norm_num) hx3
  have hc3r : (-9398245051/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9371728573/10000000000) := cos_encl2 _ (357/128) (isub (-9398245051/10000000000) (-9371728573/10000000000) (imul_py (-9385021229/10000000000) (-1876990479/2000000000) pt179.1 hd3.1 (by norm_num)) (imul_px (-6611911/5000000000) (6611911/5000000000) pt179.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (3416765103/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (1744339433/5000000000) := sin_encl2 _ (357/128) (iadd (3416765103/10000000000) (1744339433/5000000000) (imul_nn (1726354661/5000000000) (3452734647/10000000000) pt179.2 hd3.1 (by norm_num)) (imul_nx (-35944219/10000000000) (35944219/10000000000) pt179.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-9398245051/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-9371728573/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (3416765103/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (1744339433/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-4874077089/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-1209877263/2500000000) := imul_px (-4874077089/10000000000) (-1209877263/2500000000) hp3 hc3 (by norm_num)
  have hi3 : (1764398693/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (113080219/625000000) := imul_nn (1764398693/10000000000) (113080219/625000000) hp3 hs3 (by norm_num)
  have hS3 : (-629441959/5000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-299713767/2500000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (5989911/2000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (109873153/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (910863/2097152) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (1831619/4194304) := rpow_mid 4 (by norm_num) rp243 rp244 h1 h2
  have hx4r : (9918243006625585011/512000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (3969168700042961257/204800000000000000) := imul_nn (9918243006625585011/512000000000000000) (3969168700042961257/204800000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (136729/262144) (139239/262144) hx4r (by norm_num)
  have hd4 := dtrig _ (539/1024) (1255/262144) (by norm_num) hx4
  have hc4r : (8622227809/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (2167607681/2500000000) := cos_encl2 _ (539/1024) (isub (8622227809/10000000000) (2167607681/2500000000) (imul_nn (8646279723/10000000000) (864637881/1000000000) pt182.1 hd4.1 (by norm_num)) (imul_px (-12025957/5000000000) (12025957/5000000000) pt182.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (4982504321/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (633168753/1250000000) := sin_encl2 _ (539/1024) (iadd (4982504321/10000000000) (633168753/1250000000) (imul_nn (1004779677/2000000000) (125598899/250000000) pt182.2 hd4.1 (by norm_num)) (imul_px (-2587129/625000000) (2587129/625000000) pt182.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (8622227809/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (2167607681/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (4982504321/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (633168753/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (936230217/2500000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (3786307729/10000000000) := imul_nn (936230217/2500000000) (3786307729/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (432813533/2000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (221199783/1000000000) := imul_nn (432813533/2000000000) (221199783/1000000000) hp4 hs4 (by norm_num)
  have hS4 : (49720739/200000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (2587452661/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (109700861/500000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (2321870983/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (6371557/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (6411745/16777216) := rpow_mid 5 (by norm_num) rp245 rp246 h1 h2
  have hx5r : (23029447089006186603/1024000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (9216124317976483237/409600000000000000) := imul_nn (23029447089006186603/1024000000000000000) (9216124317976483237/409600000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3816959/1048576) (3828225/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (3733/1024) (5633/1048576) (by norm_num) hx5
  have hc5r : (-8782927483/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8730922429/10000000000) := cos_encl2 _ (3733/1024) (isub (-8782927483/10000000000) (-8730922429/10000000000) (imul_py (-1094623517/1250000000) (-547303861/625000000) pt185.1 hd5.1 (by norm_num)) (imul_nx (-25939347/10000000000) (25939347/10000000000) pt185.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-2437810131/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-191258587/400000000) := sin_encl2 _ (3733/1024) (iadd (-2437810131/5000000000) (-191258587/400000000) (imul_py (-2414288653/5000000000) (-4828507631/10000000000) pt185.2 hd5.1 (by norm_num)) (imul_nx (-11760739/2500000000) (11760739/2500000000) pt185.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-8782927483/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-8730922429/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-2437810131/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-191258587/400000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-839142373/2500000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-1657890377/5000000000) := imul_px (-839142373/2500000000) (-1657890377/5000000000) hp5 hc5 (by norm_num)
  have hi5 : (-1863314739/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-907938919/5000000000) := imul_px (-1863314739/10000000000) (-907938919/5000000000) hp5 hs5 (by norm_num)
  have hS5 : (-435266271/5000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-728328093/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (330702481/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (101198629/2000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (5709697/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (5749805/16777216) := rpow_mid 6 (by norm_num) rp247 rp248 h1 h2
  have hx6r : (25638286245170874389/1024000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (20520304497291415507/819200000000000000) := imul_nn (25638286245170874389/1024000000000000000) (20520304497291415507/819200000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (3244205/524288) (3250515/524288) hx6r (by norm_num)
  have hd6 := dtrig _ (12685/2048) (3155/524288) (by norm_num) hx6
  have hc6r : (2488642801/2500000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4982744683/5000000000) := cos_encl2 _ (12685/2048) (isub (2488642801/2500000000) (4982744683/5000000000) (imul_nn (4979970057/5000000000) (1245015057/1250000000) pt188.1 hd6.1 (by norm_num)) (imul_nx (-536891/1000000000) (536891/1000000000) pt188.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-952125479/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-832235589/10000000000) := sin_encl2 _ (12685/2048) (iadd (-952125479/10000000000) (-832235589/10000000000) (imul_py (-223047153/2500000000) (-111521557/1250000000) pt188.2 hd6.1 (by norm_num)) (imul_px (-59936867/10000000000) (59936867/10000000000) pt188.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (2488642801/2500000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (4982744683/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-952125479/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-832235589/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (846946021/2500000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (3415323531/10000000000) := imul_nn (846946021/2500000000) (3415323531/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (-65261553/2000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-17701883/625000000) := imul_px (-65261553/2000000000) (-17701883/625000000) hp6 hs6 (by norm_num)
  have hS6 : (1258625771/5000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (1343497719/5000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (1098679/2500000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (222763017/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (5204037/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (2621875/8388608) := rpow_mid 7 (by norm_num) rp249 rp250 h1 h2
  have hx7r : (27844028322819109111/1024000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (27857163216351352413/1024000000000000000) := imul_nn (27844028322819109111/1024000000000000000) (27857163216351352413/1024000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (269793/131072) (271519/131072) hx7r (by norm_num)
  have hd7 := dtrig _ (4229/2048) (863/131072) (by norm_num) hx7
  have hc7r : (-4800757077/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-585590451/1250000000) := cos_encl2 _ (4229/2048) (isub (-4800757077/10000000000) (-585590451/1250000000) (imul_py (-948558349/2000000000) (-237134447/500000000) pt191.1 hd7.1 (by norm_num)) (imul_px (-14491333/2500000000) (14491333/2500000000) pt191.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (4386163431/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (4417486181/5000000000) := sin_encl2 _ (4229/2048) (iadd (4386163431/5000000000) (4417486181/5000000000) (imul_nn (4401777099/5000000000) (4401872513/5000000000) pt191.2 hd7.1 (by norm_num)) (imul_nx (-3903417/1250000000) (3903417/1250000000) pt191.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-4800757077/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-585590451/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (4386163431/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (4417486181/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-300097107/2000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-726564973/5000000000) := imul_px (-300097107/2000000000) (-726564973/5000000000) hp7 hc7 (by norm_num)
  have hi7 : (2721042249/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (276138701/1000000000) := imul_nn (2721042249/10000000000) (276138701/1000000000) hp7 hs7 (by norm_num)
  have hS7 : (1016766007/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (308466373/2500000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (545087393/2000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (2984150027/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (4802359/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (4841531/16777216) := rpow_mid 8 (by norm_num) rp251 rp252 h1 h2
  have hx8r : (29754729019883394409/1024000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (119075061001263470201/4096000000000000000) := imul_nn (29754729019883394409/1024000000000000000) (119075061001263470201/4096000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (2057625/524288) (2064999/524288) hx8r (by norm_num)
  have hd8 := dtrig _ (2013/512) (3687/524288) (by norm_num) hx8
  have hc8r : (-7088069601/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-873497641/1250000000) := cos_encl2 _ (2013/512) (isub (-7088069601/10000000000) (-873497641/1250000000) (imul_py (-3519056191/5000000000) (-7037938347/10000000000) pt194.1 hd8.1 (by norm_num)) (imul_nx (-49957219/10000000000) (49957219/10000000000) pt194.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-894170643/1250000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7054199917/10000000000) := sin_encl2 _ (2013/512) (iadd (-894170643/1250000000) (-7054199917/10000000000) (imul_py (-7103870361/10000000000) (-71036947/100000000) pt194.2 hd8.1 (by norm_num)) (imul_nx (-49494783/10000000000) (49494783/10000000000) pt194.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-7088069601/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-873497641/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-894170643/1250000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-7054199917/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-1022729537/5000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-2000259999/10000000000) := imul_px (-1022729537/5000000000) (-2000259999/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (-1032150957/5000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-2019214657/10000000000) := imul_px (-1032150957/5000000000) (-2019214657/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (-1028693067/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-766394507/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (661135051/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (96493537/1000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (1118467/4194304) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (4512437/16777216) := rpow_mid 9 (by norm_num) rp253 rp254 h1 h2
  have hx9r : (7860021619272644689/256000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (125819670972054987193/4096000000000000000) := imul_nn (7860021619272644689/256000000000000000) (125819670972054987193/4096000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (1460225/262144) (1464063/262144) hx9r (by norm_num)
  have hd9 := dtrig _ (11423/2048) (1919/262144) (by norm_num) hx9
  have hc9r : (3782443043/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (119687947/156250000) := cos_encl2 _ (11423/2048) (isub (3782443043/5000000000) (119687947/156250000) (imul_nn (47577221/62500000) (3806279667/5000000000) pt197.1 hd9.1 (by norm_num)) (imul_nx (-23734637/5000000000) (23734637/5000000000) pt197.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-1635060611/2500000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6428614673/10000000000) := sin_encl2 _ (11423/2048) (iadd (-1635060611/2500000000) (-6428614673/10000000000) (imul_py (-6484515433/10000000000) (-1621085421/2500000000) pt197.2 hd9.1 (by norm_num)) (imul_px (-55727011/10000000000) (55727011/10000000000) pt197.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (3782443043/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (119687947/156250000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-1635060611/2500000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-6428614673/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (403455517/2000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (2060258181/10000000000) := imul_nn (403455517/2000000000) (2060258181/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (-879539013/5000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-857137843/5000000000) := imul_px (-879539013/5000000000) (-857137843/5000000000) hp9 hs9 (by norm_num)
  have hS9 : (494292259/5000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (646931837/5000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-43917719/400000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-187335079/2500000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (4199109/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (4237053/16777216) := rpow_mid 10 (by norm_num) rp255 rp256 h1 h2
  have hx10r : (3294769009563841099/102400000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (65926465090084567347/2048000000000000000) := imul_nn (3294769009563841099/102400000000000000) (65926465090084567347/2048000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (796333/1048576) (812371/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (1571/2048) (8019/1048576) (by norm_num) hx10
  have hc10r : (3573023661/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (3626205967/5000000000) := cos_encl2 _ (1571/2048) (isub (3573023661/5000000000) (3626205967/5000000000) (imul_nn (1439824873/2000000000) (7199334891/10000000000) pt200.1 hd10.1 (by norm_num)) (imul_px (-53077043/10000000000) (53077043/10000000000) pt200.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (1721292661/2500000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (6995487633/10000000000) := sin_encl2 _ (1571/2048) (iadd (1721292661/2500000000) (6995487633/10000000000) (imul_nn (6940227661/10000000000) (867553827/1250000000) pt200.2 hd10.1 (by norm_num)) (imul_px (-55057017/10000000000) (55057017/10000000000) pt200.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (3573023661/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (3626205967/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (1721292661/2500000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (6995487633/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (89427923/500000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (457895603/2500000000) := imul_nn (89427923/500000000) (457895603/2500000000) hp10 hc10 (by norm_num)
  have hi10 : (26926009/156250000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (441674171/2500000000) := imul_nn (26926009/156250000) (441674171/2500000000) hp10 hs10 (by norm_num)
  have hS10 : (1388571489/5000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (1562723043/5000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (625321601/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (63584773/625000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (3965125/16777216) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4002445/16777216) := rpow_mid 11 (by norm_num) rp257 rp258 h1 h2
  have hx11r : (17155741729229241553/512000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (137310677006304197169/4096000000000000000) := imul_nn (17155741729229241553/512000000000000000) (137310677006304197169/4096000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (1096311/524288) (1104777/524288) hx11r (by norm_num)
  have hd11 := dtrig _ (4299/2048) (4233/524288) (by norm_num) hx11
  have hc11r : (-102212039/200000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2485489171/5000000000) := cos_encl2 _ (4299/2048) (isub (-102212039/200000000) (-2485489171/5000000000) (imul_py (-630109037/1250000000) (-1260176999/2500000000) pt203.1 hd11.1 (by norm_num)) (imul_px (-34864827/5000000000) (34864827/5000000000) pt203.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (4297773467/5000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1735445297/2000000000) := sin_encl2 _ (4299/2048) (iadd (4297773467/5000000000) (1735445297/2000000000) (imul_nn (8636245963/10000000000) (269891483/312500000) pt203.2 hd11.1 (by norm_num)) (imul_nx (-40699029/10000000000) (40699029/10000000000) pt203.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-102212039/200000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-2485489171/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (4297773467/5000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (1735445297/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-1219207241/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-29371009/250000000) := imul_px (-1219207241/10000000000) (-29371009/250000000) hp11 hc11 (by norm_num)
  have hi11 : (101573521/500000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (2070076571/10000000000) := imul_nn (101573521/500000000) (2070076571/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (1557935737/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (975302863/5000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (2656792021/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (3087432939/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (3762917/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (3799625/16777216) := rpow_mid 12 (by norm_num) rp259 rp260 h1 h2
  have hx12r : (35556529251803084467/1024000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (142293209486861379859/4096000000000000000) := imul_nn (35556529251803084467/1024000000000000000) (142293209486861379859/4096000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (1733939/524288) (1742541/524288) hx12r (by norm_num)
  have hd12 := dtrig _ (3395/1024) (4301/524288) (by norm_num) hx12
  have hc12r : (-1972694513/2000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1966952623/2000000000) := cos_encl2 _ (3395/1024) (isub (-1972694513/2000000000) (-1966952623/2000000000) (imul_py (-9849283549/10000000000) (-9848952131/10000000000) pt206.1 hd12.1 (by norm_num)) (imul_nx (-1773627/1250000000) (1773627/1250000000) pt206.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-452606707/2500000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1648771303/10000000000) := sin_encl2 _ (3395/1024) (iadd (-452606707/2500000000) (-1648771303/10000000000) (imul_py (-864814083/5000000000) (-345913993/2000000000) pt206.2 hd12.1 (by norm_num)) (imul_nx (-40399331/5000000000) (40399331/5000000000) pt206.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-1972694513/2000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-1966952623/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-452606707/2500000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-1648771303/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-2233832893/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-2205812771/10000000000) := imul_px (-2233832893/10000000000) (-2205812771/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (-410016957/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-73959703/2000000000) := imul_px (-410016957/10000000000) (-73959703/2000000000) hp12 hs12 (by norm_num)
  have hS12 : (-168974289/2500000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-51041409/2000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (280846883/1250000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (339704303/1250000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (3586023/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (1811069/8388608) := rpow_mid 13 (by norm_num) rp261 rp262 h1 h2
  have hx13r : (36701860355903711091/1024000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (14687669505637112909/409600000000000000) := imul_nn (36701860355903711091/1024000000000000000) (14687669505637112909/409600000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (4640489/1048576) (4658455/1048576) hx13r (by norm_num)
  have hd13 := dtrig _ (9081/2048) (8983/1048576) (by norm_num) hx13
  have hc13r : (-2829653581/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2664808357/10000000000) := cos_encl2 _ (9081/2048) (isub (-2829653581/10000000000) (-2664808357/10000000000) (imul_py (-85852543/312500000) (-1373590281/5000000000) pt209.1 hd13.1 (by norm_num)) (imul_nx (-16474441/2000000000) (16474441/2000000000) pt209.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-4819377507/5000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9591331047/10000000000) := sin_encl2 _ (9081/2048) (iadd (-4819377507/5000000000) (-9591331047/10000000000) (imul_py (-9615219449/10000000000) (-2403716653/2500000000) pt209.2 hd13.1 (by norm_num)) (imul_nx (-4707113/2000000000) (4707113/2000000000) pt209.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-2829653581/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-2664808357/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-4819377507/5000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-9591331047/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-305455797/5000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-569585803/10000000000) := imul_px (-305455797/5000000000) (-569585803/10000000000) hp13 hc13 (by norm_num)
  have hi13 : (-2080971051/10000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-1025042943/5000000000) := imul_px (-2080971051/10000000000) (-1025042943/5000000000) hp13 hs13 (by norm_num)
  have hS13 : (-1029447/8000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-51549553/625000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (165804013/10000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (333774269/5000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (3429667/16777216) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (3465211/16777216) := rpow_mid 14 (by norm_num) rp263 rp264 h1 h2
  have hx14r : (472028391618141311/12800000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (18890042483226213997/512000000000000000) := imul_nn (472028391618141311/12800000000000000) (18890042483226213997/512000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (5726575/1048576) (5745297/1048576) hx14r (by norm_num)
  have hd14 := dtrig _ (11203/2048) (9361/1048576) (by norm_num) hx14
  have hc14r : (6808323183/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (867285179/1250000000) := cos_encl2 _ (11203/2048) (isub (6808323183/10000000000) (867285179/1250000000) (imul_nn (3436582679/5000000000) (6873439257/10000000000) pt212.1 hd14.1 (by norm_num)) (imul_nx (-2593687/400000000) (2593687/400000000) pt212.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-58597461/80000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7201670057/10000000000) := sin_encl2 _ (11203/2048) (iadd (-58597461/80000000) (-7201670057/10000000000) (imul_py (-7263321059/10000000000) (-7263031623/10000000000) pt212.2 hd14.1 (by norm_num)) (imul_px (-30680783/5000000000) (30680783/5000000000) pt212.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (6808323183/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (867285179/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-58597461/80000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-7201670057/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (55671409/400000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (716525589/5000000000) := imul_nn (55671409/400000000) (716525589/5000000000) hp14 hc14 (by norm_num)
  have hi14 : (-189107439/1250000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-1472194799/10000000000) := imul_px (-189107439/1250000000) (-1472194799/10000000000) hp14 hs14 (by norm_num)
  have hS14 : (4199059/400000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (60825833/1000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-1347055499/10000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (-804646261/10000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (3290237/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (207827/1048576) := rpow_mid 15 (by norm_num) rp265 rp266 h1 h2
  have hx15r : (38749490327558086739/1024000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (605746401038152517/16000000000000000) := imul_nn (38749490327558086739/1024000000000000000) (605746401038152517/16000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 6 (148595/1048576) (167821/1048576) hx15r (by norm_num)
  have hd15 := dtrig _ (309/2048) (9613/1048576) (by norm_num) hx15
  have hc15r : (493609921/500000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (4950086601/5000000000) := cos_encl2 _ (309/2048) (isub (493609921/500000000) (4950086601/5000000000) (imul_nn (4942989041/5000000000) (494319677/500000000) pt215.1 hd15.1 (by norm_num)) (imul_px (-6889831/5000000000) (6889831/5000000000) pt215.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (1412372747/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (398426581/2500000000) := sin_encl2 _ (309/2048) (iadd (1412372747/10000000000) (398426581/2500000000) (imul_nn (1503007953/10000000000) (751535559/5000000000) pt215.2 hd15.1 (by norm_num)) (imul_px (-45317603/5000000000) (45317603/5000000000) pt215.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (493609921/500000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (4950086601/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (1412372747/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (398426581/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (242008809/1250000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (1962207123/10000000000) := imul_nn (242008809/1250000000) (1962207123/10000000000) hp15 hc15 (by norm_num)
  have hi15 : (17311577/625000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (157935717/5000000000) := imul_nn (17311577/625000000) (157935717/5000000000) hp15 hs15 (by norm_num)
  have hS15 : (2041046947/10000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (2570465453/10000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-1070070267/10000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-488774827/10000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (3164945/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (1599707/8388608) := rpow_mid 16 (by norm_num) rp267 rp268 h1 h2
  have hx16r : (19836486013257795089/512000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (39691687000416957447/1024000000000000000) := imul_nn (19836486013257795089/512000000000000000) (39691687000416957447/1024000000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (1094735/1048576) (1114033/1048576) hx16r (by norm_num)
  have hd16 := dtrig _ (2157/2048) (9649/1048576) (by norm_num) hx16
  have hc16r : (973510737/2000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1256924519/2500000000) := cos_encl2 _ (2157/2048) (isub (973510737/2000000000) (1256924519/2500000000) (imul_nn (247376057/500000000) (4947730621/10000000000) pt218.1 hd16.1 (by norm_num)) (imul_px (-15993491/2000000000) (15993491/2000000000) pt218.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (8644325223/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (349430049/400000000) := sin_encl2 _ (2157/2048) (iadd (8644325223/10000000000) (349430049/400000000) (imul_nn (4344927129/5000000000) (869022219/1000000000) pt218.2 hd16.1 (by norm_num)) (imul_px (-9105807/2000000000) (9105807/2000000000) pt218.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (973510737/2000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (1256924519/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (8644325223/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (349430049/400000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (918241721/10000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (958781697/10000000000) := imul_nn (918241721/10000000000) (958781697/10000000000) hp16 hc16 (by norm_num)
  have hi16 : (1630712383/10000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (1665907191/10000000000) := imul_nn (1630712383/10000000000) (1665907191/10000000000) hp16 hs16 (by norm_num)
  have hS16 : (739822167/2500000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (70584943/200000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (140160529/2500000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (294283091/2500000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (190725/1048576) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (3085565/16777216) := rpow_mid 17 (by norm_num) rp269 rp270 h1 h2
  have hx17r : (10135112435021736071/256000000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (162238295720742347193/4096000000000000000) := imul_nn (10135112435021736071/256000000000000000) (162238295720742347193/4096000000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (1982779/1048576) (2002629/1048576) hx17r (by norm_num)
  have hd17 := dtrig _ (973/512) (9925/1048576) (by norm_num) hx17
  have hc17r : (-332614931/1000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3146889519/10000000000) := cos_encl2 _ (973/512) (isub (-332614931/1000000000) (-3146889519/10000000000) (imul_py (-3236591907/10000000000) (-1618223461/5000000000) pt221.1 hd17.1 (by norm_num)) (imul_px (-89557403/10000000000) (89557403/10000000000) pt221.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (9430678417/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (9492372353/10000000000) := sin_encl2 _ (973/512) (iadd (9430678417/10000000000) (9492372353/10000000000) (imul_nn (1182664183/1250000000) (4730868653/5000000000) pt221.2 hd17.1 (by norm_num)) (imul_nx (-30635047/10000000000) (30635047/10000000000) pt221.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (-332614931/1000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-3146889519/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (9430678417/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (9492372353/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (-152931361/2500000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-143096567/2500000000) := imul_px (-152931361/2500000000) (-143096567/2500000000) hp17 hc17 (by norm_num)
  have hi17 : (857670851/5000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (3409727/19531250) := imul_nn (857670851/5000000000) (3409727/19531250) hp17 hs17 (by norm_num)
  have hS17 : (293445403/1250000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (1478430441/5000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (1137991909/5000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (730728147/2500000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (368557/2097152) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (2981939/16777216) := rpow_mid 18 (by norm_num) rp271 rp272 h1 h2
  have hx18r : (5169791185465345027/128000000000000000) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (8275567898622967339/204800000000000000) := imul_nn (5169791185465345027/128000000000000000) (8275567898622967339/204800000000000000) hT hL18 (by norm_num)
  have hx18 := ared 6 (705035/262144) (710133/262144) hx18r (by norm_num)
  have hd18 := dtrig _ (691/256) (2549/262144) (by norm_num) hx18
  have hc18r : (-2269751351/2500000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2248831717/2500000000) := cos_encl2 _ (691/256) (isub (-2269751351/2500000000) (-2248831717/2500000000) (imul_py (-9037379757/10000000000) (-1807390503/2000000000) pt224.1 hd18.1 (by norm_num)) (imul_px (-41625647/10000000000) (41625647/10000000000) pt224.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18r : (262048859/625000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (4368737/10000000) := sin_encl2 _ (691/256) (iadd (262048859/625000000) (4368737/10000000) (imul_nn (4280658183/10000000000) (4280860561/10000000000) pt224.2 hd18.1 (by norm_num)) (imul_nx (-87876439/10000000000) (87876439/10000000000) pt224.1 hd18.2 (by norm_num)) (by norm_num))
  have hc18 : (-2269751351/2500000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-2248831717/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc18r; exact hc18r
  have hs18 : (262048859/625000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (4368737/10000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs18r; exact hs18r
  have hr18 : (-32273579/200000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-395213447/2500000000) := imul_px (-32273579/200000000) (-395213447/2500000000) hp18 hc18 (by norm_num)
  have hi18 : (184211619/2500000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (776488021/10000000000) := imul_nn (184211619/2500000000) (776488021/10000000000) hp18 hs18 (by norm_num)
  have hS18 : (366942137/5000000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (688003547/5000000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (1506415147/5000000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (3699400609/10000000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (2854101/16777216) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (1443561/8388608) := rpow_mid 19 (by norm_num) rp273 rp274 h1 h2
  have hx19r : (42131977352879125191/1024000000000000000) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (21075926158007395171/512000000000000000) := imul_nn (42131977352879125191/1024000000000000000) (21075926158007395171/512000000000000000) hT hL19 (by norm_num)
  have hx19 := ared 6 (1806351/524288) (1816561/524288) hx19r (by norm_num)
  have hd19 := dtrig _ (1769/512) (5105/524288) (by norm_num) hx19
  have hc19r : (-954267177/1000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-592635473/625000000) := cos_encl2 _ (1769/512) (isub (-954267177/1000000000) (-592635473/625000000) (imul_py (-4756322571/5000000000) (-2378048549/2500000000) pt227.1 hd19.1 (by norm_num)) (imul_nx (-7506657/2500000000) (7506657/2500000000) pt227.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19r : (-3176385849/10000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2990990129/10000000000) := sin_encl2 _ (1769/512) (iadd (-3176385849/10000000000) (-2990990129/10000000000) (imul_py (-1541880541/5000000000) (-192725931/625000000) pt227.2 hd19.1 (by norm_num)) (imul_nx (-92624767/10000000000) (92624767/10000000000) pt227.1 hd19.2 (by norm_num)) (by norm_num))
  have hc19 : (-954267177/1000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-592635473/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc19r; exact hc19r
  have hs19 : (-3176385849/10000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-2990990129/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs19r; exact hs19r
  have hr19 : (-1642159081/10000000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-201635539/1250000000) := imul_px (-1642159081/10000000000) (-201635539/1250000000) hp19 hc19 (by norm_num)
  have hi19 : (-273305579/5000000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-50882029/1000000000) := imul_px (-273305579/5000000000) (-50882029/1000000000) hp19 hs19 (by norm_num)
  have hS19 : (-908274807/10000000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (-118538609/5000000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (19267337/78125000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (3190580319/10000000000) := SI_step 18 hI18 hi19 (by norm_num)
  have hL20 := logb20
  have hp20 : (2767379/16777216) ≤ (((20:ℕ)):ℝ)^(-σ) ∧ (((20:ℕ)):ℝ)^(-σ) ≤ (1399979/8388608) := rpow_mid 20 (by norm_num) rp275 rp276 h1 h2
  have hx20r : (42865933102270578141/1024000000000000000) ≤ t * Real.log (((20:ℕ)):ℝ) ∧ t * Real.log (((20:ℕ)):ℝ) ≤ (171544617180573494281/4096000000000000000) := imul_nn (42865933102270578141/1024000000000000000) (171544617180573494281/4096000000000000000) hT hL20 (by norm_num)
  have hx20 := ared 6 (4364009/1048576) (4385047/1048576) hx20r (by norm_num)
  have hd20 := dtrig _ (267/64) (10519/1048576) (by norm_num) hx20
  have hc20r : (-1046356787/2000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-202379701/400000000) := cos_encl2 _ (267/64) (isub (-1046356787/2000000000) (-202379701/400000000) (imul_py (-1286441923/2500000000) (-160797149/312500000) pt230.1 hd20.1 (by norm_num)) (imul_nx (-86016243/10000000000) (86016243/10000000000) pt230.2 hd20.2 (by norm_num)) (by norm_num))
  have hs20r : (-4313031961/5000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4261195439/5000000000) := sin_encl2 _ (267/64) (iadd (-4313031961/5000000000) (-4261195439/5000000000) (imul_py (-8574443123/10000000000) (-8574011677/10000000000) pt230.2 hd20.1 (by norm_num)) (imul_nx (-51620799/10000000000) (51620799/10000000000) pt230.1 hd20.2 (by norm_num)) (by norm_num))
  have hc20 : (-1046356787/2000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ≤ (-202379701/400000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc20r; exact hc20r
  have hs20 : (-4313031961/5000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ≤ (-4261195439/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs20r; exact hs20r
  have hr20 : (-109141881/1250000000) ≤ rr 20 σ t ∧ rr 20 σ t ≤ (-417278211/5000000000) := imul_px (-109141881/1250000000) (-417278211/5000000000) hp20 hc20 (by norm_num)
  have hi20 : (-1439608139/10000000000) ≤ ii 20 σ t ∧ ii 20 σ t ≤ (-351439201/2500000000) := imul_px (-1439608139/10000000000) (-351439201/2500000000) hp20 hs20 (by norm_num)
  have hS20 : (-356281971/2000000000) ≤ SR 20 σ t ∧ SR 20 σ t ≤ (-26790841/250000000) := SR_step 19 hS19 hr20 (by norm_num)
  have hI20 : (1026610997/10000000000) ≤ SI 20 σ t ∧ SI 20 σ t ≤ (356964703/2000000000) := SI_step 19 hI19 hi20 (by norm_num)
  have hL21 := logb21
  have hp21 : (335917/2097152) ≤ (((21:ℕ)):ℝ)^(-σ) ∧ (((21:ℕ)):ℝ)^(-σ) ≤ (2719491/16777216) := rpow_mid 21 (by norm_num) rp277 rp278 h1 h2
  have hx21r : (43564071561370980629/1024000000000000000) ≤ t * Real.log (((21:ℕ)):ℝ) ∧ t * Real.log (((21:ℕ)):ℝ) ≤ (1089615552196298351/25600000000000000) := imul_nn (43564071561370980629/1024000000000000000) (1089615552196298351/25600000000000000) hT hL21 (by norm_num)
  have hx21 := ared 6 (5079221/1048576) (5100363/1048576) hx21r (by norm_num)
  have hd21 := dtrig _ (9941/2048) (10571/1048576) (by norm_num) hx21
  have hc21r : (65577257/500000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (302244857/2000000000) := cos_encl2 _ (9941/2048) (isub (65577257/500000000) (302244857/2000000000) (imul_nn (28226977/200000000) (56456823/400000000) pt233.1 hd21.1 (by norm_num)) (imul_nx (-9980371/1000000000) (9980371/1000000000) pt233.2 hd21.2 (by norm_num)) (by norm_num))
  have hs21r : (-396564899/400000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4942580757/5000000000) := sin_encl2 _ (9941/2048) (iadd (-396564899/400000000) (-4942580757/5000000000) (imul_py (-9899893533/10000000000) (-1237423807/1250000000) pt233.2 hd21.1 (by norm_num)) (imul_px (-7114471/5000000000) (7114471/5000000000) pt233.1 hd21.2 (by norm_num)) (by norm_num))
  have hc21 : (65577257/500000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ≤ (302244857/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc21r; exact hc21r
  have hs21 : (-396564899/400000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ≤ (-4942580757/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs21r; exact hs21r
  have hr21 : (105040147/5000000000) ≤ rr 21 σ t ∧ rr 21 σ t ≤ (61240209/2500000000) := imul_nn (105040147/5000000000) (61240209/2500000000) hp21 hc21 (by norm_num)
  have hi21 : (-803511347/5000000000) ≤ ii 21 σ t ∧ ii 21 σ t ≤ (-1583382511/10000000000) := imul_px (-803511347/5000000000) (-1583382511/10000000000) hp21 hs21 (by norm_num)
  have hS21 : (-1571329561/10000000000) ≤ SR 21 σ t ∧ SR 21 σ t ≤ (-206668201/2500000000) := SR_step 20 hS20 hr21 (by norm_num)
  have hI21 : (-580411697/10000000000) ≤ SI 21 σ t ∧ SI 21 σ t ≤ (50360251/2500000000) := SI_step 20 hI20 hi21 (by norm_num)
  have e1 := imul_nx (65875489/2000000000) (632214629/10000000000) hM hS21 (by norm_num)
  have e2 := imul_px (-811428589/1000000000) (1408095241/5000000000) hT hI21 (by norm_num)
  have e3 := icmul (2205843087/5000000000) (1286044389/2500000000) (((21:ℕ)):ℝ) (by positivity) hr21 (by norm_num)
  have hPR : (-3373222271/10000000000) ≤ PRe 21 σ t ∧ PRe 21 σ t ≤ (8592582667/10000000000) := iadd (-3373222271/10000000000) (8592582667/10000000000) (iadd (-1556981689/2000000000) (3448405111/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-21967540199/10000000000) (-11551622219/10000000000) hT hS21 (by norm_num)
  have f2 := imul_nx (-81048529/10000000000) (233525019/10000000000) hM hI21 (by norm_num)
  have f3 := icmul (-16873738287/5000000000) (-33251032731/10000000000) (((21:ℕ)):ℝ) (by positivity) hi21 (by norm_num)
  have hPI : (11049967513/10000000000) ≤ PIm 21 σ t ∧ PIm 21 σ t ≤ (5569225721/2500000000) := isub (11049967513/10000000000) (5569225721/2500000000) (isub (-11100532609/5000000000) (-1147057369/1000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (153/256) ≤ σ ∧ σ ≤ (77/128) := ⟨h1, h2⟩
  have h2s : (25/128) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (13/64) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-49279231/5000000000) (-83703867/10000000000) hM hr21 (by norm_num)
  have u2 := imul_px (-4493307643/2000000000) (-2212560581/1000000000) hT hi21 (by norm_num)
  have hY := iadd (-22565096677/10000000000) (-22209309677/10000000000) u1 u2 (by norm_num)
  have v1 := imul_nn (2935584889/10000000000) (856151877/2500000000) hT hr21 (by norm_num)
  have v2 := imul_nx (630878969/10000000000) (323287769/5000000000) hM hi21 (by norm_num)
  have hYI := isub (2289009351/10000000000) (2793728539/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-1210174561/5000000000) (-2381286621/10000000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-244610893801/1250000000) (-977502713203/5000000000) hm hsq (by norm_num)
  have hwi := imul_nn (13646125793/5000000000) (14198665619/5000000000) hT h2s (by norm_num)
  have g1 := imul_py (-47936071233/10000000000) (-1642832459/400000000) hw hr21 (by norm_num)
  have g2 := imul_px (-182540623/400000000) (-540175923/1250000000) hwi hi21 (by norm_num)
  have hZ := iadd (-6562448351/1250000000) (-45392218859/10000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (573356423/10000000000) (695623401/10000000000) hwi hr21 (by norm_num)
  have g4 := imul_nx (77388035027/2500000000) (314476206031/10000000000) hw hi21 (by norm_num)
  have hZI := isub (-39237856201/1250000000) (-308856516707/10000000000) g3 g4 (by norm_num)
  have hPR2 : (7523100873/10000000000) ≤ PRe2 21 σ t ∧ PRe2 21 σ t ≤ (9847501577/5000000000) := PRe2_encl 21 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (4203728507/5000000000) ≤ PIm2 21 σ t ∧ PIm2 21 σ t ≤ (19906777111/10000000000) := PIm2_encl 21 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (7523100873/10000000000)^2 ≤ PRe2 21 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (4203728507/5000000000)^2 ≤ PIm2 21 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 21 σ t (153/256) (77/128) (57263/4096) (2719491/16777216) (7523100873/10000000000) (4203728507/5000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp21.2 hdR hdI (by norm_num)

end RB2_H_c88
end EM

#print axioms EM.RB2_H_c88.tile0
#print axioms EM.RB2_H_c88.tile1
#print axioms EM.RB2_H_c88.tile2
#print axioms EM.RB2_H_c88.tile3
#print axioms EM.RB2_H_c88.tile4
#print axioms EM.RB2_H_c88.tile5
#print axioms EM.RB2_H_c88.tile6
#print axioms EM.RB2_H_c88.tile7
#print axioms EM.RB2_H_c88.tile8
#print axioms EM.RB2_H_c88.tile9
