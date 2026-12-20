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
namespace RB2_H_c9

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

theorem pt0 : ((-4995896203/5000000000) ≤ Real.cos (6351/2048) ∧ Real.cos (6351/2048) ≤ (-1998358481/2000000000)) ∧ ((405073489/10000000000) ≤ Real.sin (6351/2048) ∧ Real.sin (6351/2048) ≤ (40507349/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp1 : (2840079/4194304) ≤ (((2:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 2 (by norm_num) (9/16) 18 32 (2840079/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp2 : (((2:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (1451135/2097152) :=
  rpow_hi 2 (by norm_num) (17/32) 17 32 (1451135/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt3 : ((-1678937771/2500000000) ≤ Real.cos (4725/2048) ∧ Real.cos (4725/2048) ≤ (-6715751083/10000000000)) ∧ ((7409364843/10000000000) ≤ Real.sin (4725/2048) ∧ Real.sin (4725/2048) ≤ (1852341211/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp4 : (9043553/16777216) ≤ (((3:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 3 (by norm_num) (9/16) 18 32 (9043553/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp5 : (((3:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (9359429/16777216) :=
  rpow_hi 3 (by norm_num) (17/32) 17 32 (9359429/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt6 : ((9967183093/10000000000) ≤ Real.cos (6351/1024) ∧ Real.cos (6351/1024) ≤ (4983591547/5000000000)) ∧ ((-809482043/10000000000) ≤ Real.sin (6351/1024) ∧ Real.sin (6351/1024) ≤ (-404741021/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp7 : (7692385/16777216) ≤ (((4:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 4 (by norm_num) (9/16) 18 32 (7692385/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp8 : (((4:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (8032961/16777216) :=
  rpow_hi 4 (by norm_num) (17/32) 17 32 (8032961/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt9 : ((-9797371897/10000000000) ≤ Real.cos (6021/2048) ∧ Real.cos (6021/2048) ≤ (-1224671487/1250000000)) ∧ ((400574783/2000000000) ≤ Real.sin (6021/2048) ∧ Real.sin (6021/2048) ≤ (500718479/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp10 : (1696247/4194304) ≤ (((5:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 5 (by norm_num) (9/16) 18 32 (1696247/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp11 : (((5:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (7134971/16777216) :=
  rpow_hi 5 (by norm_num) (17/32) 17 32 (7134971/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt12 : ((320505267/500000000) ≤ Real.cos (2769/512) ∧ Real.cos (2769/512) ≤ (6410105341/10000000000)) ∧ ((-767532081/1000000000) ≤ Real.sin (2769/512) ∧ Real.sin (2769/512) ≤ (-7675320809/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp13 : (765455/2097152) ≤ (((6:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 6 (by norm_num) (9/16) 18 32 (765455/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp14 : (((6:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (404769/1048576) :=
  rpow_hi 6 (by norm_num) (17/32) 17 32 (404769/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt15 : ((3512279281/10000000000) ≤ Real.cos (1241/1024) ∧ Real.cos (1241/1024) ≤ (1756139641/5000000000)) ∧ ((2340724971/2500000000) ≤ Real.sin (1241/1024) ∧ Real.sin (1241/1024) ≤ (1872579977/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp16 : (2807515/8388608) ≤ (((7:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 7 (by norm_num) (9/16) 18 32 (2807515/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp17 : (((7:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (2983539/8388608) :=
  rpow_hi 7 (by norm_num) (17/32) 17 32 (2983539/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt18 : ((-1240773857/1250000000) ≤ Real.cos (6185/2048) ∧ Real.cos (6185/2048) ≤ (-1985238171/2000000000)) ∧ ((1212738679/10000000000) ≤ Real.sin (6185/2048) ∧ Real.sin (6185/2048) ≤ (30318467/250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp19 : (5208727/16777216) ≤ (((8:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 8 (by norm_num) (9/16) 18 32 (5208727/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp20 : (((8:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (347403/1048576) :=
  rpow_hi 8 (by norm_num) (17/32) 17 32 (347403/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt21 : ((-974878039/10000000000) ≤ Real.cos (9451/2048) ∧ Real.cos (9451/2048) ≤ (-487439019/5000000000)) ∧ ((-9952367197/10000000000) ≤ Real.sin (9451/2048) ∧ Real.sin (9451/2048) ≤ (-2488091799/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp22 : (76169/262144) ≤ (((9:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 9 (by norm_num) (9/16) 18 32 (76169/262144) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp23 : (((9:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (5221301/16777216) :=
  rpow_hi 9 (by norm_num) (17/32) 17 32 (5221301/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt24 : ((4854099749/5000000000) ≤ Real.cos (3093/512) ∧ Real.cos (3093/512) ≤ (9708199499/10000000000)) ∧ ((-5995239/25000000) ≤ Real.sin (3093/512) ∧ Real.sin (3093/512) ≤ (-2398095599/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp25 : (4594303/16777216) ≤ (((10:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 10 (by norm_num) (9/16) 18 32 (4594303/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp26 : (((10:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (4937079/16777216) :=
  rpow_hi 10 (by norm_num) (17/32) 17 32 (4937079/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt27 : ((1247526049/2500000000) ≤ Real.cos (2147/2048) ∧ Real.cos (2147/2048) ≤ (4990104197/10000000000)) ∧ ((8665959849/10000000000) ≤ Real.sin (2147/2048) ∧ Real.sin (2147/2048) ≤ (173319197/200000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp28 : (272155/1048576) ≤ (((11:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 11 (by norm_num) (9/16) 18 32 (272155/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp29 : (((11:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (4693321/16777216) :=
  rpow_hi 11 (by norm_num) (17/32) 17 32 (4693321/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt30 : ((-4998739819/5000000000) ≤ Real.cos (1597/512) ∧ Real.cos (1597/512) ≤ (-9997479637/10000000000)) ∧ ((224501423/10000000000) ≤ Real.sin (1597/512) ∧ Real.sin (1597/512) ≤ (14031339/625000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt31 : ((-6929909387/10000000000) ≤ Real.cos (4785/2048) ∧ Real.cos (4785/2048) ≤ (-3464954693/5000000000)) ∧ ((360473147/500000000) ≤ Real.sin (4785/2048) ∧ Real.sin (4785/2048) ≤ (7209462941/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt32 : ((1998027563/2000000000) ≤ Real.cos (12777/2048) ∧ Real.cos (12777/2048) ≤ (1248767227/1250000000)) ∧ ((-222005869/5000000000) ≤ Real.sin (12777/2048) ∧ Real.sin (12777/2048) ≤ (-444011737/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt33 : ((-9873590541/10000000000) ≤ Real.cos (1527/512) ∧ Real.cos (1527/512) ≤ (-493679527/500000000)) ∧ ((1584995219/10000000000) ≤ Real.sin (1527/512) ∧ Real.sin (1527/512) ≤ (79249761/500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt34 : ((6766309329/10000000000) ≤ Real.cos (11173/2048) ∧ Real.cos (11173/2048) ≤ (676630933/1000000000)) ∧ ((-7363223347/10000000000) ≤ Real.sin (11173/2048) ∧ Real.sin (11173/2048) ≤ (-3681611673/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt35 : ((756960737/2500000000) ≤ Real.cos (2587/2048) ∧ Real.cos (2587/2048) ≤ (3027842949/10000000000)) ∧ ((9530591119/10000000000) ≤ Real.sin (2587/2048) ∧ Real.sin (2587/2048) ≤ (119132389/125000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt36 : ((-4988819953/5000000000) ≤ Real.cos (6297/2048) ∧ Real.cos (6297/2048) ≤ (-1995527981/2000000000)) ∧ ((334178813/5000000000) ≤ Real.sin (6297/2048) ∧ Real.sin (6297/2048) ≤ (668357627/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt37 : ((-25009383/625000000) ≤ Real.cos (9569/2048) ∧ Real.cos (9569/2048) ≤ (-400150127/10000000000)) ∧ ((-9991990787/10000000000) ≤ Real.sin (9569/2048) ∧ Real.sin (9569/2048) ≤ (-4995995393/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt38 : ((9835518669/10000000000) ≤ Real.cos (781/128) ∧ Real.cos (781/128) ≤ (983551867/1000000000)) ∧ ((-225782407/1250000000) ≤ Real.sin (781/128) ∧ Real.sin (781/128) ≤ (-361251851/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt39 : ((4434715251/10000000000) ≤ Real.cos (569/512) ∧ Real.cos (569/512) ≤ (1108678813/2500000000)) ∧ ((1120360577/1250000000) ≤ Real.sin (569/512) ∧ Real.sin (569/512) ≤ (8962884617/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt40 : ((-1649791173/2500000000) ≤ Real.cos (4693/2048) ∧ Real.cos (4693/2048) ≤ (-6599164691/10000000000)) ∧ ((7513389739/10000000000) ≤ Real.sin (4693/2048) ∧ Real.sin (4693/2048) ≤ (375669487/500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp41 : (2073243/8388608) ≤ (((12:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 12 (by norm_num) (9/16) 18 32 (2073243/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp42 : (((12:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (4481311/16777216) :=
  rpow_hi 12 (by norm_num) (17/32) 17 32 (4481311/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt43 : ((-9970262217/10000000000) ≤ Real.cos (1569/512) ∧ Real.cos (1569/512) ≤ (-1246282777/1250000000)) ∧ ((770630481/10000000000) ≤ Real.sin (1569/512) ∧ Real.sin (1569/512) ≤ (385315241/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp44 : (1389611/2097152) ≤ (((2:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 2 (by norm_num) (19/32) 19 32 (1389611/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp45 : (((2:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (11360321/16777216) :=
  rpow_hi 2 (by norm_num) (9/16) 18 32 (11360321/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt46 : ((-3138968147/5000000000) ≤ Real.cos (4607/2048) ∧ Real.cos (4607/2048) ≤ (-6277936293/10000000000)) ∧ ((1556759659/2000000000) ≤ Real.sin (4607/2048) ∧ Real.sin (4607/2048) ≤ (972974787/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp47 : (4369171/8388608) ≤ (((3:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 3 (by norm_num) (19/32) 19 32 (4369171/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp48 : (((3:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (4521779/8388608) :=
  rpow_hi 3 (by norm_num) (9/16) 18 32 (4521779/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt49 : ((2470306433/2500000000) ≤ Real.cos (1569/256) ∧ Real.cos (1569/256) ≤ (9881225733/10000000000)) ∧ ((-307335519/2000000000) ≤ Real.sin (1569/256) ∧ Real.sin (1569/256) ≤ (-768338797/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp50 : (7366253/16777216) ≤ (((4:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 4 (by norm_num) (19/32) 19 32 (7366253/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp51 : (((4:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (3846195/8388608) :=
  rpow_hi 4 (by norm_num) (9/16) 18 32 (3846195/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt52 : ((-119900891/125000000) ≤ Real.cos (5847/2048) ∧ Real.cos (5847/2048) ≤ (-9592071279/10000000000)) ∧ ((706760593/2500000000) ≤ Real.sin (5847/2048) ∧ Real.sin (5847/2048) ≤ (2827042373/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp53 : (6452177/16777216) ≤ (((5:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 5 (by norm_num) (19/32) 19 32 (6452177/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp54 : (((5:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (6784993/16777216) :=
  rpow_hi 5 (by norm_num) (9/16) 18 32 (6784993/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt55 : ((5659423879/10000000000) ≤ Real.cos (10883/2048) ∧ Real.cos (10883/2048) ≤ (141485597/250000000)) ∧ ((-8244447911/10000000000) ≤ Real.sin (10883/2048) ∧ Real.sin (10883/2048) ≤ (-824444791/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp56 : (5790185/16777216) ≤ (((6:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 6 (by norm_num) (19/32) 19 32 (5790185/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp57 : (((6:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (6123645/16777216) :=
  rpow_hi 6 (by norm_num) (9/16) 18 32 (6123645/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt58 : ((890442483/2000000000) ≤ Real.cos (71/64) ∧ Real.cos (71/64) ≤ (69565819/156250000)) ∧ ((8954205973/10000000000) ≤ Real.sin (71/64) ∧ Real.sin (71/64) ≤ (4477102987/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp59 : (1320939/4194304) ≤ (((7:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 7 (by norm_num) (19/32) 19 32 (1320939/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp60 : (((7:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (5615035/16777216) :=
  rpow_hi 7 (by norm_num) (9/16) 18 32 (5615035/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt61 : ((-973337923/1000000000) ≤ Real.cos (745/256) ∧ Real.cos (745/256) ≤ (-9733379229/10000000000)) ∧ ((2293758657/10000000000) ≤ Real.sin (745/256) ∧ Real.sin (745/256) ≤ (1146879329/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp62 : (4881013/16777216) ≤ (((8:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 8 (by norm_num) (19/32) 19 32 (4881013/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp63 : (((8:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (1302183/4194304) :=
  rpow_hi 8 (by norm_num) (9/16) 18 32 (1302183/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt64 : ((-2122275017/10000000000) ≤ Real.cos (9213/2048) ∧ Real.cos (9213/2048) ≤ (-265284377/1250000000)) ∧ ((-9772202861/10000000000) ≤ Real.sin (9213/2048) ∧ Real.sin (9213/2048) ≤ (-488610143/500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp65 : (142229/524288) ≤ (((9:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 9 (by norm_num) (19/32) 19 32 (142229/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp66 : (((9:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (4874821/16777216) :=
  rpow_hi 9 (by norm_num) (9/16) 18 32 (4874821/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt67 : ((-1996511381/2000000000) ≤ Real.cos (6313/2048) ∧ Real.cos (6313/2048) ≤ (-1247819613/1250000000)) ∧ ((59038771/1000000000) ≤ Real.sin (6313/2048) ∧ Real.sin (6313/2048) ≤ (590387711/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt68 : ((-6499540601/10000000000) ≤ Real.cos (2333/1024) ∧ Real.cos (2333/1024) ≤ (-32497703/50000000)) ∧ ((3799867497/5000000000) ≤ Real.sin (2333/1024) ∧ Real.sin (2333/1024) ≤ (1519946999/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt69 : ((9930862831/10000000000) ≤ Real.cos (12627/2048) ∧ Real.cos (12627/2048) ≤ (620678927/625000000)) ∧ ((-117386687/1000000000) ≤ Real.sin (12627/2048) ∧ Real.sin (12627/2048) ≤ (-1173866869/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt70 : ((-970347567/1000000000) ≤ Real.cos (2967/1024) ∧ Real.cos (2967/1024) ≤ (-9703475669/10000000000)) ∧ ((604284697/2500000000) ≤ Real.sin (2967/1024) ∧ Real.sin (2967/1024) ≤ (2417138789/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt71 : ((3019762187/5000000000) ≤ Real.cos (10979/2048) ∧ Real.cos (10979/2048) ≤ (9663239/16000000)) ∧ ((-3985101797/5000000000) ≤ Real.sin (10979/2048) ∧ Real.sin (10979/2048) ≤ (-7970203593/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt72 : ((1993742691/5000000000) ≤ Real.cos (2377/2048) ∧ Real.cos (2377/2048) ≤ (3987485383/10000000000)) ∧ ((9170603051/10000000000) ≤ Real.sin (2377/2048) ∧ Real.sin (2377/2048) ≤ (2292650763/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt73 : ((-30765821/31250000) ≤ Real.cos (6073/2048) ∧ Real.cos (6073/2048) ≤ (-9845062719/10000000000)) ∧ ((1753493671/10000000000) ≤ Real.sin (6073/2048) ∧ Real.sin (6073/2048) ≤ (219186709/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt74 : ((-775597199/5000000000) ≤ Real.cos (2333/512) ∧ Real.cos (2333/512) ≤ (-1551194397/10000000000)) ∧ ((-987895723/1000000000) ≤ Real.sin (2333/512) ∧ Real.sin (2333/512) ≤ (-9878957229/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt75 : ((381812067/400000000) ≤ Real.cos (1531/256) ∧ Real.cos (1531/256) ≤ (2386325419/2500000000)) ∧ ((-2981143393/10000000000) ≤ Real.sin (1531/256) ∧ Real.sin (1531/256) ≤ (-93160731/312500000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp76 : (2137665/8388608) ≤ (((10:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 10 (by norm_num) (19/32) 19 32 (2137665/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp77 : (((10:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (1148577/4194304) :=
  rpow_hi 10 (by norm_num) (9/16) 18 32 (1148577/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt78 : ((-1995396491/2000000000) ≤ Real.cos (6295/2048) ∧ Real.cos (6295/2048) ≤ (-4988491227/5000000000)) ∧ ((339050547/5000000000) ≤ Real.sin (6295/2048) ∧ Real.sin (6295/2048) ≤ (135620219/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp79 : (2719669/4194304) ≤ (((2:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 2 (by norm_num) (5/8) 20 32 (2719669/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp80 : (((2:ℕ)):ℝ)^(-((19/32):ℝ)) ≤ (11116893/16777216) :=
  rpow_hi 2 (by norm_num) (19/32) 19 32 (11116893/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt81 : ((-3193761513/5000000000) ≤ Real.cos (1159/512) ∧ Real.cos (1159/512) ≤ (-255500921/400000000)) ∧ ((1538824871/2000000000) ≤ Real.sin (1159/512) ∧ Real.sin (1159/512) ≤ (1923531089/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp82 : (8443431/16777216) ≤ (((3:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 3 (by norm_num) (5/8) 20 32 (8443431/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp83 : (((3:ℕ)):ℝ)^(-((19/32):ℝ)) ≤ (8738347/16777216) :=
  rpow_hi 3 (by norm_num) (19/32) 19 32 (8738347/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt84 : ((9908035781/10000000000) ≤ Real.cos (6295/1024) ∧ Real.cos (6295/1024) ≤ (4954017891/5000000000)) ∧ ((-676540273/5000000000) ≤ Real.sin (6295/1024) ∧ Real.sin (6295/1024) ≤ (-270616109/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp85 : (1763487/4194304) ≤ (((4:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 4 (by norm_num) (5/8) 20 32 (1763487/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp86 : (((4:ℕ)):ℝ)^(-((19/32):ℝ)) ≤ (3683129/8388608) :=
  rpow_hi 4 (by norm_num) (19/32) 19 32 (3683129/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt87 : ((-1930118037/2000000000) ≤ Real.cos (5891/2048) ∧ Real.cos (5891/2048) ≤ (-1206323773/1250000000)) ∧ ((2620326143/10000000000) ≤ Real.sin (5891/2048) ∧ Real.sin (5891/2048) ≤ (10235649/39062500)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp88 : (6135691/16777216) ≤ (((5:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 5 (by norm_num) (5/8) 20 32 (6135691/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp89 : (((5:ℕ)):ℝ)^(-((19/32):ℝ)) ≤ (3226091/8388608) :=
  rpow_hi 5 (by norm_num) (19/32) 19 32 (3226091/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt90 : ((58510811/100000000) ≤ Real.cos (10931/2048) ∧ Real.cos (10931/2048) ≤ (5851081101/10000000000)) ∧ ((-4054776503/5000000000) ≤ Real.sin (10931/2048) ∧ Real.sin (10931/2048) ≤ (-1621910601/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp91 : (5474887/16777216) ≤ (((6:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 6 (by norm_num) (5/8) 20 32 (5474887/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp92 : (((6:ℕ)):ℝ)^(-((19/32):ℝ)) ≤ (2895095/8388608) :=
  rpow_hi 6 (by norm_num) (19/32) 19 32 (2895095/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt93 : ((2109511221/5000000000) ≤ Real.cos (2325/2048) ∧ Real.cos (2325/2048) ≤ (4219022443/10000000000)) ∧ ((1133301659/1250000000) ≤ Real.sin (2325/2048) ∧ Real.sin (2325/2048) ≤ (9066413273/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp94 : (2486013/8388608) ≤ (((7:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 7 (by norm_num) (5/8) 20 32 (2486013/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp95 : (((7:ℕ)):ℝ)^(-((19/32):ℝ)) ≤ (5283761/16777216) :=
  rpow_hi 7 (by norm_num) (19/32) 19 32 (5283761/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt96 : ((-78339623/80000000) ≤ Real.cos (47/16) ∧ Real.cos (47/16) ≤ (-4896226437/5000000000)) ∧ ((2026787287/10000000000) ≤ Real.sin (47/16) ∧ Real.sin (47/16) ≤ (253348411/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp97 : (2286959/8388608) ≤ (((8:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 8 (by norm_num) (5/8) 20 32 (2286959/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp98 : (((8:ℕ)):ℝ)^(-((19/32):ℝ)) ≤ (2440509/8388608) :=
  rpow_hi 8 (by norm_num) (19/32) 19 32 (2440509/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt99 : ((-229388781/1250000000) ≤ Real.cos (9273/2048) ∧ Real.cos (9273/2048) ≤ (-1835110247/10000000000)) ∧ ((-9830176519/10000000000) ≤ Real.sin (9273/2048) ∧ Real.sin (9273/2048) ≤ (-4915088259/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp100 : (4249307/16777216) ≤ (((9:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 9 (by norm_num) (5/8) 20 32 (4249307/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp101 : (((9:ℕ)):ℝ)^(-((19/32):ℝ)) ≤ (4551333/16777216) :=
  rpow_hi 9 (by norm_num) (19/32) 19 32 (4551333/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt102 : ((9449095119/10000000000) ≤ Real.cos (12185/2048) ∧ Real.cos (12185/2048) ≤ (118113689/125000000)) ∧ ((-3273316579/10000000000) ≤ Real.sin (12185/2048) ∧ Real.sin (12185/2048) ≤ (-1636658289/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp103 : (1989251/8388608) ≤ (((10:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 10 (by norm_num) (5/8) 20 32 (1989251/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp104 : (((10:ℕ)):ℝ)^(-((19/32):ℝ)) ≤ (4275335/16777216) :=
  rpow_hi 10 (by norm_num) (19/32) 19 32 (4275335/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt105 : ((5791383299/10000000000) ≤ Real.cos (61/64) ∧ Real.cos (61/64) ≤ (57913833/100000000)) ∧ ((8152292897/10000000000) ≤ Real.sin (61/64) ∧ Real.sin (61/64) ≤ (4076146449/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp106 : (937107/4194304) ≤ (((11:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 11 (by norm_num) (5/8) 20 32 (937107/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp107 : (((11:ℕ)):ℝ)^(-((19/32):ℝ)) ≤ (4040111/16777216) :=
  rpow_hi 11 (by norm_num) (19/32) 19 32 (4040111/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt108 : ((-132188811/250000000) ≤ Real.cos (2179/1024) ∧ Real.cos (2179/1024) ≤ (-5287552439/10000000000)) ∧ ((8487743469/10000000000) ≤ Real.sin (2179/1024) ∧ Real.sin (2179/1024) ≤ (848774347/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp109 : (443753/2097152) ≤ (((12:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 12 (by norm_num) (5/8) 20 32 (443753/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp110 : (((12:ℕ)):ℝ)^(-((19/32):ℝ)) ≤ (3836687/16777216) :=
  rpow_hi 12 (by norm_num) (19/32) 19 32 (3836687/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt111 : ((-9900612849/10000000000) ≤ Real.cos (6145/2048) ∧ Real.cos (6145/2048) ≤ (-618788303/625000000)) ∧ ((351591491/2500000000) ≤ Real.sin (6145/2048) ∧ Real.sin (6145/2048) ≤ (281273193/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp112 : (651091/1048576) ≤ (((2:ℕ)):ℝ)^(-((11/16):ℝ)) :=
  rpow_lo 2 (by norm_num) (11/16) 11 16 (651091/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp113 : (((2:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (10878681/16777216) :=
  rpow_hi 2 (by norm_num) (5/8) 10 16 (10878681/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt114 : ((-2728201097/5000000000) ≤ Real.cos (4399/2048) ∧ Real.cos (4399/2048) ≤ (-5456402193/10000000000)) ∧ ((8380195409/10000000000) ≤ Real.sin (4399/2048) ∧ Real.sin (4399/2048) ≤ (838019541/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp115 : (3941567/8388608) ≤ (((3:ℕ)):ℝ)^(-((11/16):ℝ)) :=
  rpow_lo 3 (by norm_num) (11/16) 11 16 (3941567/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp116 : (((3:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (2110859/4194304) :=
  rpow_hi 3 (by norm_num) (5/8) 10 16 (2110859/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt117 : ((4802213477/5000000000) ≤ Real.cos (6145/1024) ∧ Real.cos (6145/1024) ≤ (1920885391/2000000000)) ∧ ((-2784776989/10000000000) ≤ Real.sin (6145/1024) ∧ Real.sin (6145/1024) ≤ (-696194247/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp118 : (6468499/16777216) ≤ (((4:ℕ)):ℝ)^(-((11/16):ℝ)) :=
  rpow_lo 4 (by norm_num) (11/16) 11 16 (6468499/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp119 : (((4:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (7053953/16777216) :=
  rpow_hi 4 (by norm_num) (5/8) 10 16 (7053953/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt120 : ((-1813698207/2000000000) ≤ Real.cos (5543/2048) ∧ Real.cos (5543/2048) ≤ (-4534245517/5000000000)) ∧ ((842910917/2000000000) ≤ Real.sin (5543/2048) ∧ Real.sin (5543/2048) ≤ (2107277293/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp121 : (5548529/16777216) ≤ (((5:ℕ)):ℝ)^(-((11/16):ℝ)) :=
  rpow_lo 5 (by norm_num) (11/16) 11 16 (5548529/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp122 : (((5:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (383481/1048576) :=
  rpow_hi 5 (by norm_num) (5/8) 10 16 (383481/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt123 : ((844722081/2000000000) ≤ Real.cos (659/128) ∧ Real.cos (659/128) ≤ (2111805203/5000000000)) ∧ ((-9064276869/10000000000) ≤ Real.sin (659/128) ∧ Real.sin (659/128) ≤ (-2266069217/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp124 : (4894865/16777216) ≤ (((6:ℕ)):ℝ)^(-((11/16):ℝ)) :=
  rpow_lo 6 (by norm_num) (11/16) 11 16 (4894865/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp125 : (((6:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (1368723/4194304) :=
  rpow_hi 6 (by norm_num) (5/8) 10 16 (1368723/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt126 : ((5980844593/10000000000) ≤ Real.cos (119/128) ∧ Real.cos (119/128) ≤ (2990422297/5000000000)) ∧ ((4007165393/5000000000) ≤ Real.sin (119/128) ∧ Real.sin (119/128) ≤ (8014330787/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp127 : (137583/524288) ≤ (((7:ℕ)):ℝ)^(-((11/16):ℝ)) :=
  rpow_lo 7 (by norm_num) (11/16) 11 16 (137583/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp128 : (((7:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (4972031/16777216) :=
  rpow_hi 7 (by norm_num) (5/8) 10 16 (4972031/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt129 : ((-455862827/500000000) ≤ Real.cos (5567/2048) ∧ Real.cos (5567/2048) ≤ (-9117256539/10000000000)) ∧ ((4107996251/10000000000) ≤ Real.sin (5567/2048) ∧ Real.sin (5567/2048) ≤ (1026999063/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp130 : (4016477/16777216) ≤ (((8:ℕ)):ℝ)^(-((11/16):ℝ)) :=
  rpow_lo 8 (by norm_num) (11/16) 11 16 (4016477/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp131 : (((8:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (4573923/16777216) :=
  rpow_hi 8 (by norm_num) (5/8) 10 16 (4573923/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt132 : ((-2022767511/5000000000) ≤ Real.cos (4399/1024) ∧ Real.cos (4399/1024) ≤ (-4045535021/10000000000)) ∧ ((-9145143323/10000000000) ≤ Real.sin (4399/1024) ∧ Real.sin (4399/1024) ≤ (-4572571661/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp133 : (3704059/16777216) ≤ (((9:ℕ)):ℝ)^(-((11/16):ℝ)) :=
  rpow_lo 9 (by norm_num) (11/16) 11 16 (3704059/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp134 : (((9:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (132791/524288) :=
  rpow_hi 9 (by norm_num) (5/8) 10 16 (132791/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt135 : ((1048205159/1250000000) ≤ Real.cos (1461/256) ∧ Real.cos (1461/256) ≤ (8385641273/10000000000)) ∧ ((-5448029043/10000000000) ≤ Real.sin (1461/256) ∧ Real.sin (1461/256) ≤ (-2724014521/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp136 : (3445241/16777216) ≤ (((10:ℕ)):ℝ)^(-((11/16):ℝ)) :=
  rpow_lo 10 (by norm_num) (11/16) 11 16 (3445241/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp137 : (((10:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (3978507/16777216) :=
  rpow_hi 10 (by norm_num) (5/8) 10 16 (3978507/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile0 (σ t : ℝ) (h1 : (17/32) ≤ σ) (h2 : σ ≤ (9/16)) (h3 : (6925/512) ≤ t) (h4 : t ≤ (13877/1024)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (6925/512) ≤ t ∧ t ≤ (13877/1024) := ⟨h3, h4⟩
  have hM : (-15/32) ≤ σ - 1 ∧ σ - 1 ≤ (-7/16) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2840079/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (1451135/2097152) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2r : (96000884507423439/10240000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (4809401712321346709/512000000000000000) := imul_nn (96000884507423439/10240000000000000) (4809401712321346709/512000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (810523/262144) (815333/262144) hx2r (by norm_num)
  have hd2 := dtrig _ (6351/2048) (2405/262144) (by norm_num) hx2
  have hc2r : (-9995508691/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4993827811/5000000000) := cos_encl2 _ (6351/2048) (isub (-9995508691/10000000000) (-4993827811/5000000000) (imul_py (-4995896203/5000000000) (-9991371907/10000000000) pt0.1 hd2.1 (by norm_num)) (imul_px (-743257/2000000000) (743257/2000000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (313388271/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (24837083/500000000) := sin_encl2 _ (6351/2048) (iadd (313388271/10000000000) (24837083/500000000) (imul_nn (405056441/10000000000) (40507349/1000000000) pt0.2 hd2.1 (by norm_num)) (imul_nx (-9166817/1000000000) (9166817/1000000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-9995508691/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-4993827811/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (313388271/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (24837083/500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-864555389/1250000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-3381458639/5000000000) := imul_px (-864555389/1250000000) (-3381458639/5000000000) hp2 hc2 (by norm_num)
  have hi2 : (212203847/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (8593073/250000000) := imul_nn (212203847/10000000000) (8593073/250000000) hp2 hs2 (by norm_num)
  have hS2 : (385444611/1250000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (1618541361/5000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (212203847/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (8593073/250000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9043553/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9359429/16777216) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3r : (152157801980404153/10240000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (15245442729859699123/1024000000000000000) := imul_nn (152157801980404153/10240000000000000) (15245442729859699123/1024000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (1201929/524288) (1217271/524288) hx3r (by norm_num)
  have hd3 := dtrig _ (4725/2048) (7671/524288) (by norm_num) hx3
  have hc3r : (-853019939/1250000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-330331191/500000000) := cos_encl2 _ (4725/2048) (isub (-853019939/1250000000) (-330331191/500000000) (imul_py (-1678937771/2500000000) (-839379031/1250000000) pt3.1 hd3.1 (by norm_num)) (imul_px (-27102107/2500000000) (27102107/2500000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (7310311789/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (7507624821/10000000000) := sin_encl2 _ (4725/2048) (iadd (7310311789/10000000000) (7507624821/10000000000) (imul_nn (3704285883/5000000000) (1852341211/2500000000) pt3.2 hd3.1 (by norm_num)) (imul_nx (-98259977/10000000000) (98259977/10000000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-853019939/1250000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-330331191/500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (7310311789/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (7507624821/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-761392551/2000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-890304933/2500000000) := imul_px (-761392551/2000000000) (-890304933/2500000000) hp3 hc3 (by norm_num)
  have hi3 : (3940534121/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (4188244431/10000000000) := imul_nn (3940534121/10000000000) (4188244431/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (-723405867/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-32413701/1000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (259546123/625000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (4531967351/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (7692385/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (8032961/16777216) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4r : (192001769014975683/10240000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (961880342463653203/51200000000000000) := imul_nn (192001769014975683/10240000000000000) (961880342463653203/51200000000000000) hT hL4 (by norm_num)
  have hx4 := ared 2 (6484185/1048576) (6522663/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (6351/1024) (19239/1048576) (by norm_num) hx4
  have hc4r : (9950653251/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (9982035261/10000000000) := cos_encl2 _ (6351/1024) (isub (9950653251/10000000000) (9982035261/10000000000) (imul_nn (4982752709/5000000000) (4983591547/5000000000) pt6.1 hd4.1 (by norm_num)) (imul_nx (-14852167/10000000000) (14852167/10000000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (-992357329/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-78308813/1250000000) := sin_encl2 _ (6351/1024) (iadd (-992357329/10000000000) (-78308813/1250000000) (imul_py (-809482043/10000000000) (-80934579/1000000000) pt6.2 hd4.1 (by norm_num)) (imul_px (-91437643/5000000000) (91437643/5000000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (9950653251/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (9982035261/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (-992357329/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (-78308813/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (4562393177/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (3733919/7812500) := imul_nn (4562393177/10000000000) (3733919/7812500) hp4 hc4 (by norm_num)
  have hi4 : (-475142463/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (-2872379/100000000) := imul_px (-475142463/10000000000) (-2872379/100000000) hp4 hs4 (by norm_num)
  have hS4 : (383898731/1000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (445527931/1000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (735519101/2000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (4244729451/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (1696247/4194304) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (7134971/16777216) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5r : (445814301743987259/20480000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (2233416991086035623/102400000000000000) := imul_nn (445814301743987259/20480000000000000) (2233416991086035623/102400000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (1530249/524288) (1552503/524288) hx5r (by norm_num)
  have hd5 := dtrig _ (6021/2048) (11127/524288) (by norm_num) hx5
  have hc5r : (-9839879027/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4876329153/5000000000) := cos_encl2 _ (6021/2048) (isub (-9839879027/10000000000) (-4876329153/5000000000) (imul_py (-9797371897/10000000000) (-2448791359/2500000000) pt9.1 hd5.1 (by norm_num)) (imul_px (-4250713/1000000000) (4250713/1000000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (448623139/2500000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (2210804209/10000000000) := sin_encl2 _ (6021/2048) (iadd (448623139/2500000000) (2210804209/10000000000) (imul_nn (2002422849/10000000000) (500718479/2500000000) pt9.2 hd5.1 (by norm_num)) (imul_nx (-207930293/10000000000) (207930293/10000000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-9839879027/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-4876329153/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (448623139/2500000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (2210804209/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-4184678287/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-3944138859/10000000000) := imul_px (-4184678287/10000000000) (-3944138859/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (90715367/1250000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (940205093/10000000000) := imul_nn (90715367/1250000000) (940205093/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (-345690977/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (511140451/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (4403318441/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (324058409/625000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (765455/2097152) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (404769/1048576) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6r : (496317372975912517/20480000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (4972849230898013953/204800000000000000) := imul_nn (496317372975912517/20480000000000000) (4972849230898013953/204800000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (5646023/1048576) (5695801/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (2769/512) (24889/1048576) (by norm_num) hx6
  have hc6r : (1556529551/2500000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (6592286757/10000000000) := cos_encl2 _ (2769/512) (isub (1556529551/2500000000) (6592286757/10000000000) (imul_nn (320414981/500000000) (6410105341/10000000000) pt12.1 hd6.1 (by norm_num)) (imul_nx (-22772677/1250000000) (22772677/1250000000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-7827471071/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3760504209/5000000000) := sin_encl2 _ (2769/512) (iadd (-7827471071/10000000000) (-3760504209/5000000000) (imul_py (-767532081/1000000000) (-7673158679/10000000000) pt12.2 hd6.1 (by norm_num)) (imul_px (-152150261/10000000000) (152150261/10000000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (1556529551/2500000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (6592286757/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-7827471071/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-3760504209/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (3636027/16000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (2544740027/10000000000) := imul_nn (3636027/16000000) (2544740027/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (-1510771579/5000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-2745148419/10000000000) := imul_px (-1510771579/5000000000) (-2745148419/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (963412949/5000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (1527940239/5000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (1381775283/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (19518289/80000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (2807515/8388608) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (2983539/8388608) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7r : (539017111288062983/20480000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (6750848784613235727/256000000000000000) := imul_nn (539017111288062983/20480000000000000) (6750848784613235727/256000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (1243675/1048576) (1297893/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (1241/1024) (27109/1048576) (by norm_num) hx7
  have hc7r : (163452249/500000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (938584951/2500000000) := cos_encl2 _ (1241/1024) (isub (163452249/500000000) (938584951/2500000000) (imul_nn (1755552751/5000000000) (1756139641/5000000000) pt15.1 hd7.1 (by norm_num)) (imul_px (-121030261/5000000000) (121030261/5000000000) pt15.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (9268967361/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (9453703393/10000000000) := sin_encl2 _ (1241/1024) (iadd (9268967361/10000000000) (9453703393/10000000000) (imul_nn (9359770869/10000000000) (1872579977/2000000000) pt15.2 hd7.1 (by norm_num)) (imul_px (-22700877/2500000000) (22700877/2500000000) pt15.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (163452249/500000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (938584951/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (9268967361/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (9453703393/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (547045041/5000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (667644693/5000000000) := imul_nn (547045041/5000000000) (667644693/5000000000) hp7 hc7 (by norm_num)
  have hi7 : (620431063/2000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (672471351/2000000000) := imul_nn (620431063/2000000000) (672471351/2000000000) hp7 hs7 (by norm_num)
  have hS7 : (151045799/500000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (548896233/1250000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (2241965299/5000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (36263393/62500000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5208727/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (347403/1048576) := rpow_mid 8 (by norm_num) rp19 rp20 h1 h2
  have hx8r : (576005307045055577/20480000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (28856410273903448579/1024000000000000000) := imul_nn (576005307045055577/20480000000000000) (28856410273903448579/1024000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (3137879/1048576) (3195561/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (6185/2048) (28841/1048576) (by norm_num) hx8
  have hc8r : (-4979773569/5000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-618067493/625000000) := cos_encl2 _ (6185/2048) (isub (-4979773569/5000000000) (-618067493/625000000) (imul_py (-1240773857/1250000000) (-992243617/1000000000) pt18.1 hd8.1 (by norm_num)) (imul_px (-16678141/5000000000) (16678141/5000000000) pt18.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (939260853/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (59430311/400000000) := sin_encl2 _ (6185/2048) (iadd (939260853/10000000000) (59430311/400000000) (imul_nn (303069987/2500000000) (30318467/250000000) pt18.2 hd8.1 (by norm_num)) (imul_nx (-54603819/2000000000) (54603819/2000000000) pt18.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-4979773569/5000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-618067493/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (939260853/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (59430311/400000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-412461347/1250000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-383775811/1250000000) := imul_px (-412461347/1250000000) (-383775811/1250000000) hp8 hc8 (by norm_num)
  have hi8 : (36450873/1250000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (123061349/2500000000) := imul_nn (36450873/1250000000) (123061349/2500000000) hp8 hs8 (by norm_num)
  have hS8 : (-69693699/2500000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (82560211/625000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (2387768791/5000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (1573597069/2500000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (76169/262144) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (5221301/16777216) := rpow_mid 9 (by norm_num) rp22 rp23 h1 h2
  have hx9r : (152157801980468417/5120000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (30490885459707089347/1024000000000000000) := imul_nn (152157801980468417/5120000000000000) (30490885459707089347/1024000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (4808325/1048576) (4869499/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (9451/2048) (30587/1048576) (by norm_num) hx9
  have hc9r : (-158148619/1250000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-684152367/10000000000) := cos_encl2 _ (9451/2048) (isub (-158148619/1250000000) (-684152367/10000000000) (imul_py (-974878039/10000000000) (-12180791/125000000) pt21.1 hd9.1 (by norm_num)) (imul_nx (-290310913/10000000000) (290310913/10000000000) pt21.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-399232177/400000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4959847889/5000000000) := sin_encl2 _ (9451/2048) (iadd (-399232177/400000000) (-4959847889/5000000000) (imul_py (-9952367197/10000000000) (-4974066503/5000000000) pt21.2 hd9.1 (by norm_num)) (imul_nx (-7109307/2500000000) (7109307/2500000000) pt21.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (-158148619/1250000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-684152367/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-399232177/400000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-4959847889/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (-393744251/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-99394229/5000000000) := imul_px (-393744251/10000000000) (-99394229/5000000000) hp9 hc9 (by norm_num)
  have hi9 : (-3106163987/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-288228343/1000000000) := imul_px (-3106163987/10000000000) (-288228343/1000000000) hp9 hs9 (by norm_num)
  have hS9 : (-672519047/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (561087459/5000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (333874719/2000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (1706052423/5000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (4594303/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (4937079/16777216) := rpow_mid 10 (by norm_num) rp25 rp26 h1 h2
  have hx10r : (63781607075909147/2048000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (15976486667745377313/512000000000000000) := imul_nn (63781607075909147/2048000000000000) (15976486667745377313/512000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 4 (3151295/524288) (3183169/524288) hx10r (by norm_num)
  have hd10 := dtrig _ (3093/512) (15937/524288) (by norm_num) hx10
  have hc10r : (2407704597/2500000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (9781095407/10000000000) := cos_encl2 _ (3093/512) (isub (2407704597/2500000000) (9781095407/10000000000) (imul_nn (1212964287/1250000000) (9708199499/10000000000) pt24.1 hd10.1 (by norm_num)) (imul_nx (-18223977/2500000000) (18223977/2500000000) pt24.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (-2693199771/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-131367719/625000000) := sin_encl2 _ (3093/512) (iadd (-2693199771/10000000000) (-131367719/625000000) (imul_py (-5995239/25000000) (-95879507/400000000) pt24.2 hd10.1 (by norm_num)) (imul_px (-295104171/10000000000) (295104171/10000000000) pt24.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (2407704597/2500000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (9781095407/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (-2693199771/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (-131367719/625000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (1318660313/5000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (719577681/2500000000) := imul_nn (1318660313/5000000000) (719577681/2500000000) hp10 hc10 (by norm_num)
  have hi10 : (-396267773/5000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (-287791779/5000000000) := imul_px (-396267773/5000000000) (-287791779/5000000000) hp10 hs10 (by norm_num)
  have hS10 : (1964801579/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (2000242821/5000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (876838049/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (354565161/1250000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (272155/1048576) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4693321/16777216) := rpow_mid 11 (by norm_num) rp28 rp29 h1 h2
  have hx11r : (332108495282444609/10240000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (33275592700635372651/1024000000000000000) := imul_nn (332108495282444609/10240000000000000) (33275592700635372651/1024000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (1065919/1048576) (1132609/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (2147/2048) (33345/1048576) (by norm_num) hx11
  have hc11r : (589000149/1250000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (5265684061/10000000000) := cos_encl2 _ (2147/2048) (isub (589000149/1250000000) (5265684061/10000000000) (imul_nn (38965477/78125000) (4990104197/10000000000) pt27.1 hd11.1 (by norm_num)) (imul_px (-34447483/1250000000) (34447483/1250000000) pt27.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (8502891429/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (551540407/625000000) := sin_encl2 _ (2147/2048) (iadd (8502891429/10000000000) (551540407/625000000) (imul_nn (8661578091/10000000000) (173319197/200000000) pt27.2 hd11.1 (by norm_num)) (imul_px (-79343331/5000000000) (79343331/5000000000) pt27.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (589000149/1250000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (5265684061/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (8502891429/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (551540407/625000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (611493437/5000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (736521053/5000000000) := imul_nn (611493437/5000000000) (736521053/5000000000) hp11 hc11 (by norm_num)
  have hi11 : (2206901947/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (2468639541/10000000000) := imul_nn (2206901947/10000000000) (2468639541/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (3187788453/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (1368381937/2500000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (770934999/2500000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (5305160829/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have e1 := imul_py (-641429033/2500000000) (-174332181/1250000000) hM hS11 (by norm_num)
  have e2 := imul_nn (41708788031/10000000000) (71894254711/10000000000) hT hI11 (by norm_num)
  have e3 := icmul (6726427807/5000000000) (8101731583/5000000000) (((11:ℕ)):ℝ) (by positivity) hr11 (by norm_num)
  have hPR : (52595927513/10000000000) ≤ PRe 11 σ t ∧ PRe 11 σ t ≤ (86703060429/10000000000) := iadd (52595927513/10000000000) (86703060429/10000000000) (iadd (39143071899/10000000000) (70499597263/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (5389510507/1250000000) (74175922421/10000000000) hT hS11 (by norm_num)
  have f2 := imul_py (-2486794139/10000000000) (-168642031/1250000000) hM hI11 (by norm_num)
  have f3 := icmul (24275921417/10000000000) (27155034951/10000000000) (((11:ℕ)):ℝ) (by positivity) hi11 (by norm_num)
  have hPI : (17310185353/10000000000) ≤ PIm 11 σ t ∧ PIm 11 σ t ≤ (52386795143/10000000000) := isub (17310185353/10000000000) (52386795143/10000000000) (isub (2779076269/625000000) (958283957/125000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (17/32) ≤ σ ∧ σ ≤ (9/16) := ⟨h1, h2⟩
  have h2s : (1/16) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/8) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-86311061/1250000000) (-535056757/10000000000) hM hr11 (by norm_num)
  have u2 := imul_nn (3731151363/1250000000) (16727202593/5000000000) hT hi11 (by norm_num)
  have hY := iadd (1822420151/625000000) (32919348429/10000000000) u1 u2 (by norm_num)
  have v1 := imul_nn (20676719/12500000) (19962309869/10000000000) hT hr11 (by norm_num)
  have v2 := imul_py (-231434957/2000000000) (-965519601/10000000000) hM hi11 (by norm_num)
  have hYI := isub (17506894801/10000000000) (10559742327/5000000000) v1 v2 (by norm_num)
  have hm := imul_py (-135/512) (-119/512) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-1839138116837/10000000000) (-915843067169/5000000000) hm hsq (by norm_num)
  have hwi := imul_nn (422668457/500000000) (8469848633/5000000000) hT h2s (by norm_num)
  have g1 := imul_py (-135456394243/5000000000) (-112006404979/5000000000) hw hr11 (by norm_num)
  have g2 := imul_nn (1865575681/10000000000) (4181800649/10000000000) hwi hi11 (by norm_num)
  have hZ := iadd (-53809442561/2000000000) (-219831009309/10000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (1033835949/10000000000) (1247644367/5000000000) hwi hr11 (by norm_num)
  have g4 := imul_py (-454016907659/10000000000) (-25264698101/625000000) hw hi11 (by norm_num)
  have hZI := isub (81053801113/2000000000) (456512196393/10000000000) g3 g4 (by norm_num)
  have hPR2 : (34098016837/10000000000) ≤ PRe2 11 σ t ∧ PRe2 11 σ t ≤ (70458312787/10000000000) := PRe2_encl 11 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (1964132553/2000000000) ≤ PIm2 11 σ t ∧ PIm2 11 σ t ≤ (23545886737/5000000000) := PIm2_encl 11 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (34098016837/10000000000)^2 ≤ PRe2 11 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (1964132553/2000000000)^2 ≤ PIm2 11 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 11 σ t (17/32) (9/16) (13877/1024) (4693321/16777216) (34098016837/10000000000) (1964132553/2000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp11.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile1 (σ t : ℝ) (h1 : (17/32) ≤ σ) (h2 : σ ≤ (9/16)) (h3 : (13877/1024) ≤ t) (h4 : t ≤ (869/64)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (13877/1024) ≤ t ∧ t ≤ (869/64) := ⟨h3, h4⟩
  have hM : (-15/32) ≤ σ - 1 ∧ σ - 1 ≤ (-7/16) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2840079/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (1451135/2097152) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2r : (4809401712308718639/512000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (301172449953682373/32000000000000000) := imul_nn (4809401712308718639/512000000000000000) (301172449953682373/32000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (3260889/1048576) (3280423/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (1597/512) (9767/1048576) (by norm_num) hx2
  have hc2r : (-1999914153/2000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-156171169/156250000) := cos_encl2 _ (1597/512) (isub (-1999914153/2000000000) (-156171169/156250000) (imul_py (-4998739819/5000000000) (-9997045943/10000000000) pt30.1 hd2.1 (by norm_num)) (imul_px (-2091127/10000000000) (2091127/10000000000) pt30.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (131369789/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (317623319/10000000000) := sin_encl2 _ (1597/512) (iadd (131369789/10000000000) (317623319/10000000000) (imul_nn (56122921/2500000000) (14031339/625000000) pt30.2 hd2.1 (by norm_num)) (imul_nx (-18624379/2000000000) (18624379/2000000000) pt30.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-1999914153/2000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-156171169/156250000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (131369789/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (317623319/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-1383850777/2000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-6767859763/10000000000) := imul_px (-1383850777/2000000000) (-6767859763/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (88954109/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (219781073/10000000000) := imul_nn (88954109/10000000000) (219781073/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (616149223/2000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (3232140237/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (88954109/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (219781073/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9043553/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9359429/16777216) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3r : (7622721364917214553/512000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (954694078853360131/64000000000000000) := imul_nn (7622721364917214553/512000000000000000) (954694078853360131/64000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (2434537/1048576) (2465303/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (4785/2048) (15383/1048576) (by norm_num) hx3
  have hc3r : (-7035674891/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1364679631/2000000000) := cos_encl2 _ (4785/2048) (isub (-7035674891/10000000000) (-1364679631/2000000000) (imul_py (-6929909387/10000000000) (-6929163659/10000000000) pt31.1 hd3.1 (by norm_num)) (imul_px (-826293/78125000) (826293/78125000) pt31.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (7107022781/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (731112729/1000000000) := sin_encl2 _ (4785/2048) (iadd (7107022781/10000000000) (731112729/1000000000) (imul_nn (720868713/1000000000) (7209462941/10000000000) pt31.2 hd3.1 (by norm_num)) (imul_nx (-101664349/10000000000) (101664349/10000000000) pt31.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-7035674891/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-1364679631/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (7107022781/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (731112729/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-31399679/80000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-919517321/2500000000) := imul_px (-31399679/80000000) (-919517321/2500000000) hp3 hc3 (by norm_num)
  have hi3 : (3830953669/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (4078625249/10000000000) := imul_nn (3830953669/10000000000) (4078625249/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (-329771/3906250) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-445929047/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (1959953889/5000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (2149203161/5000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (7692385/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (8032961/16777216) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4r : (9618803424623890083/512000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (60234489990697891/3200000000000000) := imul_nn (9618803424623890083/512000000000000000) (60234489990697891/3200000000000000) hT hL4 (by norm_num)
  have hx4 := ared 2 (6522513/1048576) (6561135/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (12777/2048) (19311/1048576) (by norm_num) hx4
  have hc4r : (9980266567/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (2499578729/2500000000) := cos_encl2 _ (12777/2048) (isub (9980266567/10000000000) (2499578729/2500000000) (imul_nn (9988443667/10000000000) (1248767227/1250000000) pt32.1 hd4.1 (by norm_num)) (imul_nx (-81771/100000000) (81771/100000000) pt32.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (-7849927/125000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-129977009/5000000000) := sin_encl2 _ (12777/2048) (iadd (-7849927/125000000) (-129977009/5000000000) (imul_py (-222005869/5000000000) (-11098411/250000000) pt32.2 hd4.1 (by norm_num)) (imul_px (-91991211/5000000000) (91991211/5000000000) pt32.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (9980266567/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (2499578729/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (-7849927/125000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (-129977009/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (4575970937/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (598401381/1250000000) := imul_nn (4575970937/10000000000) (598401381/1250000000) hp4 hc4 (by norm_num)
  have hi4 : (-150342363/5000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (-29797351/2500000000) := imul_px (-150342363/5000000000) (-29797351/2500000000) hp4 hs4 (by norm_num)
  have hS4 : (3731757177/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (4341282001/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (904805763/2500000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (2089608459/5000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (1696247/4194304) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (7134971/16777216) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5r : (22334169910835058459/1024000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (139860154590600631/6400000000000000) := imul_nn (22334169910835058459/1024000000000000000) (139860154590600631/6400000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3104995/1048576) (3149597/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (1527/512) (22301/1048576) (by norm_num) hx5
  have hc5r : (-9907300047/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9837648007/10000000000) := cos_encl2 _ (1527/512) (isub (-9907300047/10000000000) (-9837648007/10000000000) (imul_py (-9873590541/10000000000) (-9871357513/10000000000) pt33.1 hd5.1 (by norm_num)) (imul_px (-16854753/5000000000) (16854753/5000000000) pt33.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (687323153/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (1794985667/10000000000) := sin_encl2 _ (1527/512) (iadd (687323153/5000000000) (1794985667/10000000000) (imul_nn (1584636753/10000000000) (79249761/500000000) pt33.2 hd5.1 (by norm_num)) (imul_nx (-209990447/10000000000) (209990447/10000000000) pt33.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-9907300047/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-9837648007/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (687323153/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (1794985667/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-1053337731/2500000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-1989255061/5000000000) := imul_px (-1053337731/2500000000) (-1989255061/5000000000) hp5 hc5 (by norm_num)
  have hi5 : (555930059/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (763366859/10000000000) := imul_nn (555930059/10000000000) (763366859/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (-481593747/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (362771879/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (4175153111/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (4942583777/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (765455/2097152) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (404769/1048576) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6r : (24864246154464758117/1024000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (311407795751990641/12800000000000000) := imul_nn (24864246154464758117/1024000000000000000) (311407795751990641/12800000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (5695793/1048576) (5745359/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (11173/2048) (24783/1048576) (by norm_num) hx6
  have hc6r : (3295195171/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (867542307/1250000000) := cos_encl2 _ (11173/2048) (isub (3295195171/5000000000) (867542307/1250000000) (imul_nn (1691104867/2500000000) (676630933/1000000000) pt34.1 hd6.1 (by norm_num)) (imul_nx (-87014563/5000000000) (87014563/5000000000) pt34.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-7523144463/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-450077853/625000000) := sin_encl2 _ (11173/2048) (iadd (-7523144463/10000000000) (-450077853/625000000) (imul_py (-7363223347/10000000000) (-1840291691/2500000000) pt34.2 hd6.1 (by norm_num)) (imul_px (-39980279/2500000000) (39980279/2500000000) pt34.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (3295195171/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (867542307/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-7523144463/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-450077853/625000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (2405475253/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (1339547089/5000000000) := imul_nn (2405475253/10000000000) (1339547089/5000000000) hp6 hc6 (by norm_num)
  have hi6 : (-2904067671/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-657108961/2500000000) := imul_px (-2904067671/10000000000) (-657108961/2500000000) hp6 hs6 (by norm_num)
  have hS6 : (961940753/5000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (3041866057/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (1986071/15625000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (2314147933/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (2807515/8388608) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (2983539/8388608) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7r : (27003395138427617383/1024000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (422748979882460319/16000000000000000) := imul_nn (27003395138427617383/1024000000000000000) (422748979882460319/16000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (648697/524288) (675847/524288) hx7r (by norm_num)
  have hd7 := dtrig _ (2587/2048) (13575/524288) (by norm_num) hx7
  have hc7r : (2780059479/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (3274611471/10000000000) := cos_encl2 _ (2587/2048) (isub (2780059479/10000000000) (3274611471/10000000000) (imul_nn (3026828001/10000000000) (3027842949/10000000000) pt35.1 hd7.1 (by norm_num)) (imul_px (-123384261/5000000000) (123384261/5000000000) pt35.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (9448998731/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (960898881/1000000000) := sin_encl2 _ (2587/2048) (iadd (9448998731/10000000000) (960898881/1000000000) (imul_nn (9527396421/10000000000) (119132389/125000000) pt35.2 hd7.1 (by norm_num)) (imul_px (-7839769/1000000000) (7839769/1000000000) pt35.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (2780059479/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (3274611471/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (9448998731/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (960898881/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (930435501/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (582333269/5000000000) := imul_nn (930435501/10000000000) (582333269/5000000000) hp7 hc7 (by norm_num)
  have hi7 : (3162408551/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (341758643/1000000000) := imul_nn (3162408551/10000000000) (341758643/1000000000) hp7 hs7 (by norm_num)
  have hS7 : (2854317007/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (841306519/2000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (4433493991/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (5731734363/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5208727/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (347403/1048576) := rpow_mid 8 (by norm_num) rp19 rp20 h1 h2
  have hx8r : (28856410273878109177/1024000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (1807034699720551763/64000000000000000) := imul_nn (28856410273878109177/1024000000000000000) (1807034699720551763/64000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (3195255/1048576) (3252873/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (6297/2048) (28809/1048576) (by norm_num) hx8
  have hc8r : (-4998001317/5000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9955511401/10000000000) := cos_encl2 _ (6297/2048) (isub (-4998001317/5000000000) (-9955511401/10000000000) (imul_py (-4988819953/5000000000) (-9973874129/10000000000) pt36.1 hd8.1 (by norm_num)) (imul_px (-2295341/1250000000) (2295341/1250000000) pt36.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (393975669/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (942487331/10000000000) := sin_encl2 _ (6297/2048) (iadd (393975669/10000000000) (942487331/10000000000) (imul_nn (668105373/10000000000) (668357627/10000000000) pt36.2 hd8.1 (by norm_num)) (imul_nx (-34266213/1250000000) (34266213/1250000000) pt36.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-4998001317/5000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-9955511401/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (393975669/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (942487331/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-3311768821/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-1545415551/5000000000) := imul_px (-3311768821/10000000000) (-1545415551/5000000000) hp8 hc8 (by norm_num)
  have hi8 : (122315389/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (78063709/2500000000) := imul_nn (122315389/10000000000) (78063709/2500000000) hp8 hs8 (by norm_num)
  have hS8 : (-228725907/5000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (1115701493/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (227790469/500000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (6043989199/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (76169/262144) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (5221301/16777216) := rpow_mid 9 (by norm_num) rp22 rp23 h1 h2
  have hx9r : (7622721364920434017/256000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (1909388157705949459/64000000000000000) := imul_nn (7622721364920434017/256000000000000000) (1909388157705949459/64000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (608603/131072) (616229/131072) hx9r (by norm_num)
  have hd9 := dtrig _ (9569/2048) (3813/131072) (by norm_num) hx9
  have hc9r : (-690825947/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-27326247/2500000000) := cos_encl2 _ (9569/2048) (isub (-690825947/10000000000) (-27326247/2500000000) (imul_py (-25009383/625000000) (-399980807/10000000000) pt37.1 hd9.1 (by norm_num)) (imul_nx (-290675819/10000000000) (290675819/10000000000) pt37.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-10003631507/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4988061029/5000000000) := sin_encl2 _ (9569/2048) (iadd (-10003631507/10000000000) (-4988061029/5000000000) (imul_py (-9991990787/10000000000) (-4993881389/5000000000) pt37.2 hd9.1 (by norm_num)) (imul_nx (-145509/125000000) (145509/125000000) pt37.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (-690825947/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-27326247/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-10003631507/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-4988061029/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (-214994563/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-198499/62500000) := imul_px (-214994563/10000000000) (-198499/62500000) hp9 hc9 (by norm_num)
  have hi9 : (-3113268089/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-579735749/2000000000) := imul_px (-3113268089/10000000000) (-579735749/2000000000) hp9 hs9 (by norm_num)
  have hS9 : (-672446377/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (1083941653/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (1442541291/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (1572655227/5000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (4594303/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (4937079/16777216) := rpow_mid 10 (by norm_num) rp25 rp26 h1 h2
  have hx10r : (3195297333546538747/102400000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (1000473222906300561/32000000000000000) := imul_nn (3195297333546538747/102400000000000000) (1000473222906300561/32000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 4 (6365981/1048576) (6429923/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (781/128) (31971/1048576) (by norm_num) hx10
  have hc10r : (4887937121/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (4945295687/5000000000) := cos_encl2 _ (781/128) (isub (4887937121/5000000000) (4945295687/5000000000) (imul_nn (4915473473/5000000000) (983551867/1000000000) pt38.1 hd10.1 (by norm_num)) (imul_nx (-860511/156250000) (860511/156250000) pt38.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (-2106143449/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-37638387/250000000) := sin_encl2 _ (781/128) (iadd (-2106143449/10000000000) (-37638387/250000000) (imul_py (-225782407/1250000000) (-1805419673/10000000000) pt38.2 hd10.1 (by norm_num)) (imul_px (-299884193/10000000000) (299884193/10000000000) pt38.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (4887937121/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (4945295687/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (-2106143449/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (-37638387/250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (1338521491/5000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (1455266207/5000000000) := imul_nn (1338521491/5000000000) (1455266207/5000000000) hp10 hc10 (by norm_num)
  have hi10 : (-123956163/2000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (-412278543/10000000000) := imul_px (-123956163/2000000000) (-412278543/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (400919321/2000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (3994474067/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (205690119/2500000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (2733031911/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (272155/1048576) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4693321/16777216) := rpow_mid 11 (by norm_num) rp28 rp29 h1 h2
  have hx11r : (16637796350304995809/512000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (2083770992062559547/64000000000000000) := imul_nn (16637796350304995809/512000000000000000) (2083770992062559547/64000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (1132099/1048576) (1198525/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (569/512) (33213/1048576) (by norm_num) hx11
  have hc11r : (414859679/1000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (4718609111/10000000000) := cos_encl2 _ (569/512) (isub (414859679/1000000000) (4718609111/10000000000) (imul_nn (4432490649/10000000000) (1108678813/2500000000) pt39.1 hd11.1 (by norm_num)) (imul_px (-283893859/10000000000) (283893859/10000000000) pt39.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (1763584331/2000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1137918937/1250000000) := sin_encl2 _ (569/512) (iadd (1763584331/2000000000) (1137918937/1250000000) (imul_nn (4479194267/5000000000) (8962884617/10000000000) pt39.2 hd11.1 (by norm_num)) (imul_px (-140466879/10000000000) (140466879/10000000000) pt39.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (414859679/1000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (4718609111/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (1763584331/2000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (1137918937/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (53837841/500000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (660000659/5000000000) := imul_nn (53837841/500000000) (660000659/5000000000) hp11 hc11 (by norm_num)
  have hi11 : (2288667171/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (2546605513/10000000000) := imul_nn (2288667171/10000000000) (2546605513/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (123254137/400000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (1062895077/2000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (3111427647/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (329977339/625000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (2073243/8388608) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (4481311/16777216) := rpow_mid 12 (by norm_num) rp41 rp42 h1 h2
  have hx12r : (34483049579095073251/1024000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (2159383878666548017/64000000000000000) := imul_nn (34483049579095073251/1024000000000000000) (2159383878666548017/64000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (1184133/524288) (1218683/524288) hx12r (by norm_num)
  have hd12 := dtrig _ (4693/2048) (17275/524288) (by norm_num) hx12
  have hc12r : (-3423363367/5000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1587005101/2500000000) := cos_encl2 _ (4693/2048) (isub (-3423363367/5000000000) (-1587005101/2500000000) (imul_py (-1649791173/2500000000) (-3297791223/5000000000) pt40.1 hd12.1 (by norm_num)) (imul_px (-123781021/5000000000) (123781021/5000000000) pt40.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (729187239/1000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1932707143/2500000000) := sin_encl2 _ (4693/2048) (iadd (729187239/1000000000) (1932707143/2500000000) (imul_nn (3754655611/5000000000) (375669487/500000000) pt40.2 hd12.1 (by norm_num)) (imul_nx (-13589927/625000000) (13589927/625000000) pt40.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-3423363367/5000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-1587005101/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (729187239/1000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (1932707143/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-914404149/5000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-392228033/2500000000) := imul_px (-914404149/5000000000) (-392228033/2500000000) hp12 hc12 (by norm_num)
  have hi12 : (360436997/2000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (516239511/2500000000) := imul_nn (360436997/2000000000) (516239511/2500000000) hp12 hs12 (by norm_num)
  have hS12 : (1252545127/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (3745563253/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (614201579/1250000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (1836148867/2500000000) := SI_step 11 hI11 hi12 (by norm_num)
  have e1 := imul_py (-70229311/400000000) (-547988493/10000000000) hM hS12 (by norm_num)
  have e2 := imul_nn (66588088373/10000000000) (99725835339/10000000000) hT hI12 (by norm_num)
  have e3 := icmul (-2743212447/1250000000) (-1176684099/625000000) (((12:ℕ)):ℝ) (by positivity) hr12 (by norm_num)
  have hPR : (21443328011/5000000000) ≤ PRe 12 σ t ∧ PRe 12 σ t ≤ (40175450631/5000000000) := iadd (21443328011/5000000000) (40175450631/5000000000) (iadd (32416177799/5000000000) (49588923423/5000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (1697418821/1000000000) (10171545209/2000000000) hT hS12 (by norm_num)
  have f2 := imul_py (-1721389563/5000000000) (-1074852763/5000000000) hM hI12 (by norm_num)
  have f3 := icmul (1081310991/500000000) (1548718533/625000000) (((12:ℕ)):ℝ) (by positivity) hi12 (by norm_num)
  have hPI : (-706950349/1250000000) ≤ PIm 12 σ t ∧ PIm 12 σ t ≤ (32674285351/10000000000) := isub (-706950349/1250000000) (32674285351/10000000000) (isub (2390486717/1250000000) (54300505171/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (17/32) ≤ σ ∧ σ ≤ (9/16) := ⟨h1, h2⟩
  have h2s : (1/16) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/8) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (686399057/10000000000) (85725389/1000000000) hM hr12 (by norm_num)
  have u2 := imul_nn (488455489/200000000) (14019129221/5000000000) hT hi12 (by norm_num)
  have hY := iadd (25109173507/10000000000) (7223878083/2500000000) u1 u2 (by norm_num)
  have v1 := imul_px (-3103973459/1250000000) (-21261517241/10000000000) hT hr12 (by norm_num)
  have v2 := imul_py (-241987271/2500000000) (-78845593/1000000000) hM hi12 (by norm_num)
  have hYI := isub (-12021665871/5000000000) (-20293568157/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-135/512) (-119/512) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-1846291503907/10000000000) (-459706404209/2500000000) hm hsq (by norm_num)
  have hwi := imul_nn (1058731079/1250000000) (869/512) hT h2s (by norm_num)
  have g1 := imul_nx (4507743467/156250000) (21103207643/625000000) hw hr12 (by norm_num)
  have g2 := imul_nn (763211701/5000000000) (1752391153/5000000000) hwi hi12 (by norm_num)
  have hZ := iadd (29002200529/1000000000) (170578052297/5000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-3103973459/10000000000) (-1328844827/10000000000) hwi hr12 (by norm_num)
  have g4 := imul_py (-381251449257/10000000000) (-331390391669/10000000000) hw hi12 (by norm_num)
  have hZI := isub (32828641821/1000000000) (37992260443/1000000000) g3 g4 (by norm_num)
  have hPR2 : (30452941559/10000000000) ≤ PRe2 12 σ t ∧ PRe2 12 σ t ≤ (561323633/80000000) := PRe2_encl 12 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (6770948079/10000000000) ≤ PIm2 12 σ t ∧ PIm2 12 σ t ≤ (23667151321/5000000000) := PIm2_encl 12 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (30452941559/10000000000)^2 ≤ PRe2 12 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (6770948079/10000000000)^2 ≤ PIm2 12 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 12 σ t (17/32) (9/16) (869/64) (4481311/16777216) (30452941559/10000000000) (6770948079/10000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp12.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile2 (σ t : ℝ) (h1 : (9/16) ≤ σ) (h2 : σ ≤ (19/32)) (h3 : (3449/256) ≤ t) (h4 : t ≤ (13823/1024)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (3449/256) ≤ t ∧ t ≤ (13823/1024) := ⟨h3, h4⟩
  have hM : (-7/16) ≤ σ - 1 ∧ σ - 1 ≤ (-13/32) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (1389611/2097152) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11360321/16777216) := rpow_mid 2 (by norm_num) rp44 rp45 h1 h2
  have hx2r : (1195332312874019643/128000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (4790686738446204191/512000000000000000) := imul_nn (1195332312874019643/128000000000000000) (4790686738446204191/512000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (3203693/1048576) (3222931/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (1569/512) (9619/1048576) (by norm_num) hx2
  have hc2r : (-4988665757/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4981386707/5000000000) := cos_encl2 _ (1569/512) (isub (-4988665757/5000000000) (-4981386707/5000000000) (imul_py (-9970262217/10000000000) (-9969842711/10000000000) pt43.1 hd2.1 (by norm_num)) (imul_px (-7069297/10000000000) (7069297/10000000000) pt43.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (679136919/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (862091619/10000000000) := sin_encl2 _ (1569/512) (iadd (679136919/10000000000) (862091619/10000000000) (imul_nn (96324757/1250000000) (385315241/5000000000) pt43.2 hd2.1 (by norm_num)) (imul_nx (-91461137/10000000000) (91461137/10000000000) pt43.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-4988665757/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-4981386707/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (679136919/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (862091619/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-3377964757/5000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-660151459/1000000000) := imul_px (-3377964757/5000000000) (-660151459/1000000000) hp2 hc2 (by norm_num)
  have hi2 : (90001691/2000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (291873143/5000000000) := imul_nn (90001691/2000000000) (291873143/5000000000) hp2 hs2 (by norm_num)
  have hS2 : (1622035243/5000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (339848541/1000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (90001691/2000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (291873143/5000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (4369171/8388608) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4521779/8388608) := rpow_mid 3 (by norm_num) rp47 rp48 h1 h2
  have hx3r : (1894556891806548461/128000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (15186117666271573177/1024000000000000000) := imul_nn (1894556891806548461/128000000000000000) (15186117666271573177/1024000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (2343413/1048576) (2374155/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (4607/2048) (15371/1048576) (by norm_num) hx3
  have hc3r : (-6392038433/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6163159639/10000000000) := cos_encl2 _ (4607/2048) (isub (-6392038433/10000000000) (-6163159639/10000000000) (imul_py (-3138968147/5000000000) (-3138630889/5000000000) pt46.1 hd3.1 (by norm_num)) (imul_px (-114102139/10000000000) (114102139/10000000000) pt46.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (7690934171/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (123059783/156250000) := sin_encl2 _ (4607/2048) (iadd (7690934171/10000000000) (123059783/156250000) (imul_nn (7782961987/10000000000) (972974787/1250000000) pt46.2 hd3.1 (by norm_num)) (imul_nx (-11503477/1250000000) (11503477/1250000000) pt46.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-6392038433/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-6163159639/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (7690934171/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (123059783/156250000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-344555201/1000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-200628477/625000000) := imul_px (-344555201/1000000000) (-200628477/625000000) hp3 hc3 (by norm_num)
  have hi3 : (500723817/1250000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (849074009/2000000000) := imul_nn (500723817/1250000000) (849074009/2000000000) hp3 hs3 (by norm_num)
  have hS3 : (-50370381/2500000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (94214889/5000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (4455798991/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (4829116331/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (7366253/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (3846195/8388608) := rpow_mid 4 (by norm_num) rp50 rp51 h1 h2
  have hx4r : (2390664625749643071/128000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (958137347688627097/51200000000000000) := imul_nn (2390664625749643071/128000000000000000) (958137347688627097/51200000000000000) hT hL4 (by norm_num)
  have hx4 := ared 2 (6407387/1048576) (6445861/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (1569/256) (19237/1048576) (by norm_num) hx4
  have hc4r : (246284281/250000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (2477354341/2500000000) := cos_encl2 _ (1569/256) (isub (246284281/250000000) (2477354341/2500000000) (imul_nn (9879562871/10000000000) (9881225733/10000000000) pt49.1 hd4.1 (by norm_num)) (imul_nx (-28191631/10000000000) (28191631/10000000000) pt49.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (-1717956911/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-677569839/5000000000) := sin_encl2 _ (1569/256) (iadd (-1717956911/10000000000) (-677569839/5000000000) (imul_py (-307335519/2000000000) (-768209497/5000000000) pt49.2 hd4.1 (by norm_num)) (imul_px (-45319829/2500000000) (45319829/2500000000) pt49.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (246284281/250000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (2477354341/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (-1717956911/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (-677569839/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (108134289/250000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (4543489399/10000000000) := imul_nn (108134289/250000000) (4543489399/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (-393843489/5000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (-594991547/10000000000) := imul_px (-393843489/5000000000) (-594991547/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (1030972509/2500000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (4731919177/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (3668112013/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (264632799/625000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (6452177/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (6784993/16777216) := rpow_mid 5 (by norm_num) rp53 rp54 h1 h2
  have hx5r : (5550951359981992983/256000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (2224726026358886677/102400000000000000) := imul_nn (5550951359981992983/256000000000000000) (2224726026358886677/102400000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (2971321/1048576) (3016007/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (5847/2048) (22343/1048576) (by norm_num) hx5
  have hc5r : (-1930461949/2000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2382413819/2500000000) := cos_encl2 _ (5847/2048) (isub (-1930461949/2000000000) (-2382413819/2500000000) (imul_py (-119900891/125000000) (-9589893741/10000000000) pt52.1 hd5.1 (by norm_num)) (imul_px (-12047693/2000000000) (12047693/2000000000) pt52.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (2622013263/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (3031429703/10000000000) := sin_encl2 _ (5847/2048) (iadd (2622013263/10000000000) (3031429703/10000000000) (imul_nn (2826400593/10000000000) (2827042373/10000000000) pt52.2 hd5.1 (by norm_num)) (imul_nx (-20438733/1000000000) (20438733/1000000000) pt52.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-1930461949/2000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-2382413819/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (2622013263/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (3031429703/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-975889773/2500000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-3664912139/10000000000) := imul_px (-975889773/2500000000) (-3664912139/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (1008373121/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (612981001/5000000000) := imul_nn (1008373121/10000000000) (612981001/5000000000) hp5 hs5 (by norm_num)
  have hS5 : (3442671/156250000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (533503519/5000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (2338242567/5000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (2730043393/5000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (5790185/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6123645/16777216) := rpow_mid 6 (by norm_num) rp56 rp57 h1 h2
  have hx6r : (6179778409364340329/256000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (4953498228630341347/204800000000000000) := imul_nn (6179778409364340329/256000000000000000) (4953498228630341347/204800000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (2773589/524288) (2798507/524288) hx6r (by norm_num)
  have hd6 := dtrig _ (10883/2048) (12459/524288) (by norm_num) hx6
  have hc6r : (2730953839/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (585534211/1000000000) := cos_encl2 _ (10883/2048) (isub (2730953839/5000000000) (585534211/1000000000) (imul_nn (1414456477/2500000000) (141485597/250000000) pt55.1 hd6.1 (by norm_num)) (imul_nx (-19591823/1000000000) (19591823/1000000000) pt55.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-8378936517/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8107631437/10000000000) := sin_encl2 _ (10883/2048) (iadd (-8378936517/10000000000) (-8107631437/10000000000) (imul_py (-8244447911/10000000000) (-8242120043/10000000000) pt55.2 hd6.1 (by norm_num)) (imul_px (-67244303/5000000000) (67244303/5000000000) pt55.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (2730953839/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (585534211/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-8378936517/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-8107631437/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (377004813/2000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (427437263/2000000000) := imul_nn (377004813/2000000000) (427437263/2000000000) hp6 hc6 (by norm_num)
  have hi6 : (-191143277/625000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-2798121329/10000000000) := imul_px (-191143277/625000000) (-2798121329/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (2105355009/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (3204193353/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (809096351/5000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (2661965457/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (1320939/4194304) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (5615035/16777216) := rpow_mid 7 (by norm_num) rp59 rp60 h1 h2
  have hx7r : (6711444104088553171/256000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (6724578997600976973/256000000000000000) := imul_nn (6711444104088553171/256000000000000000) (6724578997600976973/256000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (284059/262144) (297573/262144) hx7r (by norm_num)
  have hd7 := dtrig _ (71/64) (6757/262144) (by norm_num) hx7
  have hc7r : (131872831/312500000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (4683015219/10000000000) := cos_encl2 _ (71/64) (isub (131872831/312500000) (4683015219/10000000000) (imul_nn (890146679/2000000000) (69565819/156250000) pt58.1 hd7.1 (by norm_num)) (imul_px (-230802803/10000000000) (230802803/10000000000) pt58.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (2209117893/2500000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (4534482899/5000000000) := sin_encl2 _ (71/64) (iadd (2209117893/2500000000) (4534482899/5000000000) (imul_nn (2237807849/2500000000) (4477102987/5000000000) pt58.2 hd7.1 (by norm_num)) (imul_px (-7172489/625000000) (7172489/625000000) pt58.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (131872831/312500000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (4683015219/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (2209117893/2500000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (4534482899/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (664504873/5000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (19591521/125000000) := imul_nn (664504873/5000000000) (19591521/125000000) hp7 hc7 (by norm_num)
  have hi7 : (139146327/500000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (1517610561/5000000000) := imul_nn (139146327/500000000) (1517610561/5000000000) hp7 hs7 (by norm_num)
  have hS7 : (686872951/2000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (4771515033/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (2200559621/5000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (5697186579/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (4881013/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (1302183/4194304) := rpow_mid 8 (by norm_num) rp62 rp63 h1 h2
  have hx8r : (7171993877250529549/256000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (28744120430652689321/1024000000000000000) := imul_nn (7171993877250529549/256000000000000000) (28744120430652689321/1024000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (755661/262144) (770099/262144) hx8r (by norm_num)
  have hd8 := dtrig _ (745/256) (7219/262144) (by norm_num) hx8
  have hc8r : (-2449136361/2500000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4833261161/5000000000) := cos_encl2 _ (745/256) (isub (-2449136361/2500000000) (-4833261161/5000000000) (imul_py (-973337923/1000000000) (-1216211067/1250000000) pt61.1 hd8.1 (by norm_num)) (imul_px (-31583107/5000000000) (31583107/5000000000) pt61.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (1012424099/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (2561799371/10000000000) := sin_encl2 _ (745/256) (iadd (1012424099/5000000000) (2561799371/10000000000) (imul_nn (2292888911/10000000000) (1146879329/5000000000) pt61.2 hd8.1 (by norm_num)) (imul_nx (-268040713/10000000000) (268040713/10000000000) pt61.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-2449136361/2500000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-4833261161/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (1012424099/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (2561799371/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-608296153/2000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-56245829/200000000) := imul_px (-608296153/2000000000) (-56245829/200000000) hp8 hc8 (by norm_num)
  have hi8 : (147272801/2500000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (79534807/1000000000) := imul_nn (147272801/2500000000) (79534807/1000000000) hp8 hs8 (by norm_num)
  have hS8 : (39288399/1000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (1959223583/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (2495105223/5000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (6492534649/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (142229/524288) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (4874821/16777216) := rpow_mid 9 (by norm_num) rp65 rp66 h1 h2
  have hx9r : (1894556891807348629/64000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (30372235332530885353/1024000000000000000) := imul_nn (1894556891807348629/64000000000000000) (30372235332530885353/1024000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (2343263/524288) (2373793/524288) hx9r (by norm_num)
  have hd9 := dtrig _ (9213/2048) (15265/524288) (by norm_num) hx9
  have hc9r : (-1203399659/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-459212791/2500000000) := cos_encl2 _ (9213/2048) (isub (-1203399659/5000000000) (-459212791/2500000000) (imul_py (-2122275017/10000000000) (-424275093/2000000000) pt64.1 hd9.1 (by norm_num)) (imul_nx (-284524301/10000000000) (284524301/10000000000) pt64.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-1966798867/2000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9706269327/10000000000) := sin_encl2 _ (9213/2048) (iadd (-1966798867/2000000000) (-9706269327/10000000000) (imul_py (-9772202861/10000000000) (-9768060801/10000000000) pt64.2 hd9.1 (by norm_num)) (imul_nx (-30895737/5000000000) (30895737/5000000000) pt64.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (-1203399659/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-459212791/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-1966798867/2000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-9706269327/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (-699324361/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-249150757/5000000000) := imul_px (-699324361/10000000000) (-249150757/5000000000) hp9 hc9 (by norm_num)
  have hi9 : (-2857384807/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-526623909/2000000000) := imul_px (-2857384807/10000000000) (-526623909/2000000000) hp9 hs9 (by norm_num)
  have hS9 : (-306440371/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (1460922069/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (2132825639/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (60303361/156250000) := SI_step 8 hI8 hi9 (by norm_num)
  have e1 := imul_nx (-319576703/5000000000) (134067663/10000000000) hM hS9 (by norm_num)
  have e2 := imul_nn (1149393067/400000000) (1628072967/312500000) hT hI9 (by norm_num)
  have e3 := icmul (-6293919249/10000000000) (-2242356813/5000000000) (((9:ℕ)):ℝ) (by positivity) hr9 (by norm_num)
  have hPR : (1090087701/500000000) ≤ PRe 9 σ t ∧ PRe 9 σ t ≤ (47747688981/10000000000) := iadd (1090087701/500000000) (47747688981/10000000000) (iadd (28095673269/10000000000) (52232402607/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-4136645751/10000000000) (15776817/8000000) hT hS9 (by norm_num)
  have f2 := imul_py (-422123527/2500000000) (-173292083/2000000000) hM hI9 (by norm_num)
  have f3 := icmul (-25716463263/10000000000) (-4739615181/2000000000) (((9:ℕ)):ℝ) (by positivity) hi9 (by norm_num)
  have hPI : (20427890569/10000000000) ≤ PIm 9 σ t ∧ PIm 9 σ t ≤ (47125978621/10000000000) := isub (20427890569/10000000000) (47125978621/10000000000) (isub (-408773167/1250000000) (10704757679/5000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (9/16) ≤ σ ∧ σ ≤ (19/32) := ⟨h1, h2⟩
  have h2s : (1/8) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (3/16) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (20243499/1000000000) (38244301/1250000000) hM hr9 (by norm_num)
  have u2 := imul_px (-241074403/62500000) (-17737557247/5000000000) hT hi9 (by norm_num)
  have hY := iadd (-3836946949/1000000000) (-17584580043/5000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-472009797/500000000) (-3356722503/5000000000) hT hr9 (by norm_num)
  have v2 := imul_nx (213940963/2000000000) (625052927/5000000000) hM hi9 (by norm_num)
  have hYI := isub (-5345150897/5000000000) (-7783149821/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-133/512) (-117/512) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-228104249239/1250000000) (-454352455139/2500000000) hm hsq (by norm_num)
  have hwi := imul_nn (2105102539/1250000000) (12655334473/5000000000) hT h2s (by norm_num)
  have g1 := imul_nx (45280903257/5000000000) (127615086673/10000000000) hw hr9 (by norm_num)
  have g2 := imul_px (-7232232091/10000000000) (-4434389311/10000000000) hwi hi9 (by norm_num)
  have hZ := iadd (83329574423/10000000000) (61590348681/5000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-1770036739/10000000000) (-1342689/16000000) hwi hr9 (by norm_num)
  have g4 := imul_nx (239272865989/5000000000) (521425292951/10000000000) hw hi9 (by norm_num)
  have hZI := isub (-52319532969/1000000000) (-479384912603/10000000000) g3 g4 (by norm_num)
  have hPR2 : (10039476049/2500000000) ≤ PRe2 9 σ t ∧ PRe2 9 σ t ≤ (68072985739/10000000000) := PRe2_encl 9 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (9737532139/5000000000) ≤ PIm2 9 σ t ∧ PIm2 9 σ t ≤ (6004047541/1250000000) := PIm2_encl 9 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (10039476049/2500000000)^2 ≤ PRe2 9 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (9737532139/5000000000)^2 ≤ PIm2 9 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 9 σ t (9/16) (19/32) (13823/1024) (4874821/16777216) (10039476049/2500000000) (9737532139/5000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp9.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile3 (σ t : ℝ) (h1 : (9/16) ≤ σ) (h2 : σ ≤ (19/32)) (h3 : (13823/1024) ≤ t) (h4 : t ≤ (6925/512)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (13823/1024) ≤ t ∧ t ≤ (6925/512) := ⟨h3, h4⟩
  have hM : (-7/16) ≤ σ - 1 ∧ σ - 1 ≤ (-13/32) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (1389611/2097152) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11360321/16777216) := rpow_mid 2 (by norm_num) rp44 rp45 h1 h2
  have hx2r : (4790686738433625261/512000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (96000884507675509/10240000000000000) := imul_nn (4790686738433625261/512000000000000000) (96000884507675509/10240000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (3222417/1048576) (3242095/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (6313/2048) (9839/1048576) (by norm_num) hx2
  have hc2r : (-1248512079/1250000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4988288861/5000000000) := cos_encl2 _ (6313/2048) (isub (-1248512079/1250000000) (-4988288861/5000000000) (imul_py (-1996511381/2000000000) (-9982117449/10000000000) pt67.1 hd2.1 (by norm_num)) (imul_px (-5539727/10000000000) (5539727/10000000000) pt67.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (3973547/80000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (136811211/2000000000) := sin_encl2 _ (6313/2048) (iadd (3973547/80000000) (136811211/2000000000) (imul_nn (590361719/10000000000) (590387711/10000000000) pt67.2 hd2.1 (by norm_num)) (imul_nx (-11708543/1250000000) (11708543/1250000000) pt67.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-1248512079/1250000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-4988288861/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (3973547/80000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (136811211/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-54105751/80000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-264426463/400000000) := imul_px (-54105751/80000000) (-264426463/400000000) hp2 hc2 (by norm_num)
  have hi2 : (6582361/200000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (463193439/10000000000) := imul_nn (6582361/200000000) (463193439/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (25894249/80000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (135573537/400000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (6582361/200000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (463193439/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (4369171/8388608) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4521779/8388608) := rpow_mid 3 (by norm_num) rp47 rp48 h1 h2
  have hx3r : (7593058833123200747/512000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (304315603961312723/20480000000000000) := imul_nn (7593058833123200747/512000000000000000) (304315603961312723/20480000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (593447/262144) (601049/262144) hx3r (by norm_num)
  have hd3 := dtrig _ (2333/1024) (3801/262144) (by norm_num) hx3
  have hc3r : (-103277097/156250000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-79858297/125000000) := cos_encl2 _ (2333/1024) (isub (-103277097/156250000) (-79858297/125000000) (imul_py (-6499540601/10000000000) (-6498857367/10000000000) pt68.1 hd3.1 (by norm_num)) (imul_px (-110193607/10000000000) (110193607/10000000000) pt68.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (7504694951/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (961747019/1250000000) := sin_encl2 _ (2333/1024) (iadd (7504694951/10000000000) (961747019/1250000000) (imul_nn (1899734027/2500000000) (1519946999/2000000000) pt68.2 hd3.1 (by norm_num)) (imul_nx (-94241157/10000000000) (94241157/10000000000) pt68.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-103277097/156250000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-79858297/125000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (7504694951/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (961747019/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-3562898319/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-6655017/20000000) := imul_px (-3562898319/10000000000) (-6655017/20000000) hp3 hc3 (by norm_num)
  have hi3 : (1954394313/5000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (829469199/2000000000) := imul_nn (1954394313/5000000000) (829469199/2000000000) hp3 hs3 (by norm_num)
  have hS3 : (-163058597/5000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (2473197/400000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (1059476669/2500000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (2305269717/5000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (7366253/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (3846195/8388608) := rpow_mid 4 (by norm_num) rp50 rp51 h1 h2
  have hx4r : (9581373476873678217/512000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (19200176901522803/1024000000000000) := imul_nn (9581373476873678217/512000000000000000) (19200176901522803/1024000000000000) hT hL4 (by norm_num)
  have hx4 := ared 2 (201433/32768) (202631/32768) hx4r (by norm_num)
  have hd4 := dtrig _ (12627/2048) (599/32768) (by norm_num) hx4
  have hc4r : (619234079/625000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (9952321153/10000000000) := cos_encl2 _ (12627/2048) (isub (619234079/625000000) (9952321153/10000000000) (imul_nn (1985840717/2000000000) (620678927/625000000) pt69.1 hd4.1 (by norm_num)) (imul_nx (-21458321/10000000000) (21458321/10000000000) pt69.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (-677701667/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-39685371/400000000) := sin_encl2 _ (12627/2048) (iadd (-677701667/5000000000) (-39685371/400000000) (imul_py (-117386687/1000000000) (-1173670739/10000000000) pt69.2 hd4.1 (by norm_num)) (imul_px (-11346029/625000000) (11346029/625000000) pt69.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (619234079/625000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (9952321153/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (-677701667/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (-39685371/400000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (2175061651/5000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (57039511/125000000) := imul_nn (2175061651/5000000000) (57039511/125000000) hp4 hc4 (by norm_num)
  have hi4 : (-4971643/80000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (-87121869/2000000000) := imul_px (-4971643/80000000) (-87121869/2000000000) hp4 hs4 (by norm_num)
  have hS4 : (1006001527/2500000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (924998161/2000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (3616451301/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (4174930089/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (6452177/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (6784993/16777216) := rpow_mid 5 (by norm_num) rp53 rp54 h1 h2
  have hx5r : (22247260263563667441/1024000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (44581430174449223/2048000000000000) := imul_nn (22247260263563667441/1024000000000000000) (44581430174449223/2048000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3015911/1048576) (3060505/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (2967/1024) (22297/1048576) (by norm_num) hx5
  have hc5r : (-4877436947/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4824941839/5000000000) := cos_encl2 _ (2967/1024) (isub (-4877436947/5000000000) (-4824941839/5000000000) (imul_py (-970347567/1000000000) (-4850640951/5000000000) pt70.1 hd5.1 (by norm_num)) (imul_px (-3212389/625000000) (3212389/625000000) pt70.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (2210256873/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (655868559/2500000000) := sin_encl2 _ (2967/1024) (iadd (2210256873/10000000000) (655868559/2500000000) (imul_nn (7551851/31250000) (2417138789/10000000000) pt70.2 hd5.1 (by norm_num)) (imul_nx (-206335447/10000000000) (206335447/10000000000) pt70.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-4877436947/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-4824941839/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (2210256873/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (655868559/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-986259447/2500000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-463893693/1250000000) := imul_px (-986259447/2500000000) (-463893693/1250000000) hp5 hc5 (by norm_num)
  have hi5 : (170003993/2000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (1060977837/10000000000) := imul_nn (170003993/2000000000) (1060977837/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (30847/3906250) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (913841261/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (2233235633/5000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (2617953963/5000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (5790185/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6123645/16777216) := rpow_mid 6 (by norm_num) rp56 rp57 h1 h2
  have hx6r : (24767491143126493583/1024000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (99263474595283553/4096000000000000) := imul_nn (24767491143126493583/1024000000000000000) (99263474595283553/4096000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (2798117/524288) (2823131/524288) hx6r (by norm_num)
  have hd6 := dtrig _ (10979/2048) (12507/524288) (by norm_num) hx6
  have hc6r : (2923837519/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (6229655251/10000000000) := cos_encl2 _ (10979/2048) (isub (2923837519/5000000000) (6229655251/10000000000) (imul_nn (3018902957/5000000000) (9663239/16000000) pt71.1 hd6.1 (by norm_num)) (imul_nx (-47532719/2500000000) (47532719/2500000000) pt71.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-8114277713/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1955965417/2500000000) := sin_encl2 _ (10979/2048) (iadd (-8114277713/10000000000) (-1955965417/2500000000) (imul_py (-3985101797/5000000000) (-7967935787/10000000000) pt71.2 hd6.1 (by norm_num)) (imul_px (-144074119/10000000000) (144074119/10000000000) pt71.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (2923837519/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (6229655251/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-8114277713/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-1955965417/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (2018160837/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (454761949/2000000000) := imul_nn (2018160837/10000000000) (454761949/2000000000) hp6 hc6 (by norm_num)
  have hi6 : (-2961692581/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-2700186161/10000000000) := imul_px (-2961692581/10000000000) (-2700186161/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (2097129157/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (1593825503/5000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (300955737/2000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (507144353/2000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (1320939/4194304) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (5615035/16777216) := rpow_mid 7 (by norm_num) rp59 rp60 h1 h2
  have hx7r : (26898315990378680917/1024000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (134754277822142127/5120000000000000) := imul_nn (26898315990378680917/1024000000000000000) (134754277822142127/5120000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (1189955/1048576) (1244093/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (2377/2048) (27069/1048576) (by norm_num) hx7
  have hc7r : (3749417511/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (2112112297/5000000000) := cos_encl2 _ (2377/2048) (isub (3749417511/10000000000) (2112112297/5000000000) (imul_nn (1993078361/5000000000) (3987485383/10000000000) pt72.1 hd7.1 (by norm_num)) (imul_px (-236739211/10000000000) (236739211/10000000000) pt72.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (4532305181/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (2318385007/2500000000) := sin_encl2 _ (2377/2048) (iadd (4532305181/5000000000) (2318385007/2500000000) (imul_nn (4583773669/5000000000) (2292650763/2500000000) pt72.2 hd7.1 (by norm_num)) (imul_px (-6433561/625000000) (6433561/625000000) pt72.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (3749417511/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (2112112297/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (4532305181/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (2318385007/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (23616561/200000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (8836079/62500000) := imul_nn (23616561/200000000) (8836079/62500000) hp7 hc7 (by norm_num)
  have hi7 : (2854775749/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (3103688469/10000000000) := imul_nn (2854775749/10000000000) (3103688469/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (3277957207/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (2300711823/5000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (2179777217/5000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (2819705117/5000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (4881013/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (1302183/4194304) := rpow_mid 8 (by norm_num) rp62 rp63 h1 h2
  have hx8r : (28744120430627448523/1024000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (576005307045561379/20480000000000000) := imul_nn (28744120430627448523/1024000000000000000) (576005307045561379/20480000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (3080387/1048576) (3138365/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (6073/2048) (28989/1048576) (by norm_num) hx8
  have hc8r : (-123669249/125000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2448205801/2500000000) := cos_encl2 _ (6073/2048) (isub (-123669249/125000000) (-2448205801/2500000000) (imul_py (-30765821/31250000) (-2460325101/2500000000) pt73.1 hd8.1 (by norm_num)) (imul_px (-121193/25000000) (121193/25000000) pt73.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (1480646327/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (1012835457/5000000000) := sin_encl2 _ (6073/2048) (iadd (1480646327/10000000000) (1012835457/5000000000) (imul_nn (1752823569/10000000000) (219186709/1250000000) pt73.2 hd8.1 (by norm_num)) (imul_nx (-136088621/5000000000) (136088621/5000000000) pt73.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-123669249/125000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-2448205801/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (1480646327/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (1012835457/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-1535797059/5000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-1424518149/5000000000) := imul_px (-1535797059/5000000000) (-1424518149/5000000000) hp8 hc8 (by norm_num)
  have hi8 : (13461437/312500000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (39306197/625000000) := imul_nn (13461437/312500000) (39306197/625000000) hp8 hs8 (by norm_num)
  have hS8 : (206363089/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (438096837/2500000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (2395160209/5000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (3134154693/5000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (142229/524288) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (4874821/16777216) := rpow_mid 9 (by norm_num) rp65 rp66 h1 h2
  have hx9r : (7593058833126407683/256000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (608631207922379747/20480000000000000) := imul_nn (7593058833126407683/256000000000000000) (608631207922379747/20480000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (593447/131072) (601049/131072) hx9r (by norm_num)
  have hd9 := dtrig _ (2333/512) (3801/131072) (by norm_num) hx9
  have hc9r : (-918838763/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1264059021/10000000000) := cos_encl2 _ (2333/512) (isub (-918838763/5000000000) (-1264059021/10000000000) (imul_py (-775597199/5000000000) (-1550542149/10000000000) pt74.1 hd9.1 (by norm_num)) (imul_nx (-35810391/1250000000) (35810391/1250000000) pt74.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-9923940827/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4914909861/5000000000) := sin_encl2 _ (2333/512) (iadd (-9923940827/10000000000) (-4914909861/5000000000) (imul_py (-987895723/1000000000) (-9874803319/10000000000) pt74.2 hd9.1 (by norm_num)) (imul_nx (-44983597/10000000000) (44983597/10000000000) pt74.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (-918838763/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-1264059021/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-9923940827/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-4914909861/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (-53395921/1000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-42864287/1250000000) := imul_px (-53395921/1000000000) (-42864287/1250000000) hp9 hc9 (by norm_num)
  have hi9 : (-1441759919/5000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-666659083/2500000000) := imul_px (-1441759919/5000000000) (-666659083/2500000000) hp9 hs9 (by norm_num)
  have hS9 : (-327596121/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (352368263/2500000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (95340029/500000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (1800836527/5000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2137665/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (1148577/4194304) := rpow_mid 10 (by norm_num) rp76 rp77 h1 h2
  have hx10r : (3182863374044375953/102400000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (318908035379798913/10240000000000000) := imul_nn (3182863374044375953/102400000000000000) (318908035379798913/10240000000000000) hT hL10 (by norm_num)
  have hx10 := ared 4 (389933/65536) (393939/65536) hx10r (by norm_num)
  have hd10 := dtrig _ (1531/256) (2003/65536) (by norm_num) hx10
  have hc10r : (9449729709/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (9636415419/10000000000) := cos_encl2 _ (1531/256) (isub (9449729709/10000000000) (9636415419/10000000000) (imul_nn (2385210863/2500000000) (2386325419/2500000000) pt75.1 hd10.1 (by norm_num)) (imul_nx (-91113743/10000000000) (91113743/10000000000) pt75.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (-409109979/1250000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1344007291/5000000000) := sin_encl2 _ (1531/256) (iadd (-409109979/1250000000) (-1344007291/5000000000) (imul_py (-2981143393/10000000000) (-2979751021/10000000000) pt75.2 hd10.1 (by norm_num)) (imul_px (-291736439/10000000000) (291736439/10000000000) pt75.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (9449729709/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (9636415419/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (-409109979/1250000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (-1344007291/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (1204035071/5000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (13194281/50000000) := imul_nn (1204035071/5000000000) (13194281/50000000) hp10 hc10 (by norm_num)
  have hi10 : (-35850091/400000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (-684985481/10000000000) := imul_px (-35850091/400000000) (-684985481/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (2080474021/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (1012082313/2500000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (202109661/2000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (2916687573/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have e1 := imul_py (-110696503/625000000) (-845192571/10000000000) hM hS10 (by norm_num)
  have e2 := imul_nn (13641415253/10000000000) (9862334689/2500000000) hT hI10 (by norm_num)
  have e3 := icmul (1204035071/500000000) (13194281/5000000) (((10:ℕ)):ℝ) (by positivity) hr10 (by norm_num)
  have hPR : (287607781/80000000) ≤ PRe 10 σ t ∧ PRe 10 σ t ≤ (12998541637/2000000000) := iadd (287607781/80000000) (12998541637/2000000000) (iadd (2374054241/2000000000) (7720829237/2000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (2808436757/1000000000) (3422202157/625000000) hT hS10 (by norm_num)
  have f2 := imul_py (-638025407/5000000000) (-25658453/625000000) hM hI10 (by norm_num)
  have f3 := icmul (-35850091/40000000) (-684985481/1000000000) (((10:ℕ)):ℝ) (by positivity) hi10 (by norm_num)
  have hPI : (8836189407/2500000000) ≤ PIm 10 σ t ∧ PIm 10 σ t ≤ (16248452019/2500000000) := isub (8836189407/2500000000) (16248452019/2500000000) (isub (14247451409/5000000000) (28015642663/5000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (9/16) ≤ σ ∧ σ ≤ (19/32) := ⟨h1, h2⟩
  have h2s : (1/8) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (3/16) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-288624897/2500000000) (-195655699/2000000000) hM hr10 (by norm_num)
  have u2 := imul_px (-6061081059/5000000000) (-4623317531/5000000000) hT hi10 (by norm_num)
  have hY := iadd (-6638330853/5000000000) (-10224913557/10000000000) u1 u2 (by norm_num)
  have v1 := imul_nn (16253297643/5000000000) (35691560909/10000000000) hT hr10 (by norm_num)
  have v2 := imul_nx (278275351/10000000000) (392110371/10000000000) hM hi10 (by norm_num)
  have hYI := isub (6422896983/2000000000) (17706642779/5000000000) v1 v2 (by norm_num)
  have hm := imul_py (-133/512) (-117/512) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-1831959571839/10000000000) (-1824521493911/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (527305603/312500000) (12680053711/5000000000) hT h2s (by norm_num)
  have g1 := imul_py (-48342778743/1000000000) (-109839393323/2500000000) hw hr10 (by norm_num)
  have g2 := imul_px (-1136452699/5000000000) (-577914691/5000000000) hwi hi10 (by norm_num)
  have hZ := iadd (-121425173207/2500000000) (-220256701337/5000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (406332441/1000000000) (6692167671/10000000000) hwi hr10 (by norm_num)
  have g4 := imul_nx (12497707331/1000000000) (164189793397/10000000000) hw hi10 (by norm_num)
  have hZI := isub (-160126468987/10000000000) (-118284905639/10000000000) g3 g4 (by norm_num)
  have hPR2 : (37015923629/10000000000) ≤ PRe2 10 σ t ∧ PRe2 10 σ t ≤ (1061876469/156250000) := PRe2_encl 10 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (16303727607/10000000000) ≤ PIm2 10 σ t ∧ PIm2 10 σ t ≤ (47950858073/10000000000) := PIm2_encl 10 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (37015923629/10000000000)^2 ≤ PRe2 10 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (16303727607/10000000000)^2 ≤ PIm2 10 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 10 σ t (9/16) (19/32) (6925/512) (1148577/4194304) (37015923629/10000000000) (16303727607/10000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp10.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile4 (σ t : ℝ) (h1 : (19/32) ≤ σ) (h2 : σ ≤ (5/8)) (h3 : (3449/256) ≤ t) (h4 : t ≤ (6925/512)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (3449/256) ≤ t ∧ t ≤ (6925/512) := ⟨h3, h4⟩
  have hM : (-13/32) ≤ σ - 1 ∧ σ - 1 ≤ (-3/8) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2719669/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11116893/16777216) := rpow_mid 2 (by norm_num) rp79 rp80 h1 h2
  have hx2r : (1195332312874019643/128000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (96000884507675509/10240000000000000) := imul_nn (1195332312874019643/128000000000000000) (96000884507675509/10240000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (800941/262144) (810579/262144) hx2r (by norm_num)
  have hd2 := dtrig _ (6295/2048) (4819/262144) (by norm_num) hx2
  have hc2r : (-4994724003/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9962831113/10000000000) := cos_encl2 _ (6295/2048) (isub (-4994724003/5000000000) (-9962831113/10000000000) (imul_py (-1995396491/2000000000) (-1246912083/1250000000) pt78.1 hd2.1 (by norm_num)) (imul_px (-12465551/10000000000) (12465551/10000000000) pt78.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (247289693/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (34460329/400000000) := sin_encl2 _ (6295/2048) (iadd (247289693/5000000000) (34460329/400000000) (imul_nn (169496629/2500000000) (135620219/2000000000) pt78.2 hd2.1 (by norm_num)) (imul_nx (-18340713/1000000000) (18340713/1000000000) pt78.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-4994724003/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-9962831113/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (247289693/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (34460329/400000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-6619192637/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-129201903/200000000) := imul_px (-6619192637/10000000000) (-129201903/200000000) hp2 hc2 (by norm_num)
  have hi2 : (5010859/156250000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (142712813/2500000000) := imul_nn (5010859/156250000) (142712813/2500000000) hp2 hs2 (by norm_num)
  have hS2 : (3380807363/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (70798097/200000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (5010859/156250000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (142712813/2500000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (8443431/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (8738347/16777216) := rpow_mid 3 (by norm_num) rp82 rp83 h1 h2
  have hx3r : (1894556891806548461/128000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (304315603961312723/20480000000000000) := imul_nn (1894556891806548461/128000000000000000) (304315603961312723/20480000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (292887/131072) (300521/131072) hx3r (by norm_num)
  have hd3 := dtrig _ (1159/512) (3817/131072) (by norm_num) hx3
  have hc3r : (-6611586691/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6160750871/10000000000) := cos_encl2 _ (1159/512) (isub (-6611586691/10000000000) (-6160750871/10000000000) (imul_py (-3193761513/5000000000) (-798101817/1250000000) pt81.1 hd3.1 (by norm_num)) (imul_px (-44812733/2000000000) (44812733/2000000000) pt81.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (234526507/312500000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (7880137963/10000000000) := sin_encl2 _ (1159/512) (iadd (234526507/312500000) (7880137963/10000000000) (imul_nn (7690861831/10000000000) (1923531089/2500000000) pt81.2 hd3.1 (by norm_num)) (imul_nx (-186013607/10000000000) (186013607/10000000000) pt81.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-6611586691/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-6160750871/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (234526507/312500000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (7880137963/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-3443618937/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-1550253477/5000000000) := imul_px (-3443618937/10000000000) (-1550253477/5000000000) hp3 hc3 (by norm_num)
  have hi3 : (755389549/2000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (4104338881/10000000000) := imul_nn (755389549/2000000000) (4104338881/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (-31405787/5000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (54924737/1250000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (4097642721/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (4675190133/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (1763487/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (3683129/8388608) := rpow_mid 4 (by norm_num) rp85 rp86 h1 h2
  have hx4r : (2390664625749643071/128000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (19200176901522803/1024000000000000) := imul_nn (2390664625749643071/128000000000000000) (19200176901522803/1024000000000000) hT hL4 (by norm_num)
  have hx4 := ared 2 (800941/131072) (810579/131072) hx4r (by norm_num)
  have hd4 := dtrig _ (6295/1024) (4819/131072) (by norm_num) hx4
  have hc4r : (615724487/625000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (9957783213/10000000000) := cos_encl2 _ (6295/1024) (isub (615724487/625000000) (9957783213/10000000000) (imul_nn (9901339223/10000000000) (4954017891/5000000000) pt84.1 hd4.1 (by norm_num)) (imul_nx (-49747431/10000000000) (49747431/10000000000) pt84.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (-429339977/2500000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-493943337/5000000000) := sin_encl2 _ (6295/1024) (iadd (-429339977/2500000000) (-493943337/5000000000) (imul_py (-676540273/5000000000) (-338041509/2500000000) pt84.2 hd4.1 (by norm_num)) (imul_px (-182139681/5000000000) (182139681/5000000000) pt84.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (615724487/625000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (9957783213/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (-429339977/2500000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (-493943337/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (258880169/625000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (4372096077/10000000000) := imul_nn (258880169/625000000) (4372096077/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (-754029523/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (-2595969/62500000) := imul_px (-754029523/10000000000) (-2595969/62500000) hp4 hs4 (by norm_num)
  have hS4 : (407927113/1000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (4811493973/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (1671806599/5000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (4259835093/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (6135691/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3226091/8388608) := rpow_mid 5 (by norm_num) rp88 rp89 h1 h2
  have hx5r : (5550951359981992983/256000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (44581430174449223/2048000000000000) := imul_nn (5550951359981992983/256000000000000000) (44581430174449223/2048000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (1485751/524288) (1530441/524288) hx5r (by norm_num)
  have hd5 := dtrig _ (5891/2048) (22345/524288) (by norm_num) hx5
  have hc5r : (-9762267713/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-47650739/50000000) := cos_encl2 _ (5891/2048) (isub (-9762267713/10000000000) (-47650739/50000000) (imul_py (-1930118037/2000000000) (-602614083/625000000) pt87.1 hd5.1 (by norm_num)) (imul_px (-13959691/1250000000) (13959691/1250000000) pt87.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (1103320501/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (3031631453/10000000000) := sin_encl2 _ (5891/2048) (iadd (1103320501/5000000000) (3031631453/10000000000) (imul_nn (2617946311/10000000000) (10235649/39062500) pt87.2 hd5.1 (by norm_num)) (imul_nx (-411305309/10000000000) (411305309/10000000000) pt87.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-9762267713/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-47650739/50000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (1103320501/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (3031631453/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-150174923/400000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-3485324507/10000000000) := imul_px (-150174923/400000000) (-3485324507/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (40350161/500000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (582952437/5000000000) := imul_nn (40350161/500000000) (582952437/5000000000) hp5 hs5 (by norm_num)
  have hS5 : (64979611/2000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (663084733/5000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (2075308209/5000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (5425739967/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (5474887/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (2895095/8388608) := rpow_mid 6 (by norm_num) rp91 rp92 h1 h2
  have hx6r : (6179778409364340329/256000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (99263474595283553/4096000000000000) := imul_nn (6179778409364340329/256000000000000000) (99263474595283553/4096000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (2773541/524288) (2823131/524288) hx6r (by norm_num)
  have hd6 := dtrig _ (10931/2048) (24795/524288) (by norm_num) hx6
  have hc6r : (54610151/100000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (1246920767/2000000000) := cos_encl2 _ (10931/2048) (isub (54610151/100000000) (1246920767/2000000000) (imul_nn (2922268917/5000000000) (5851081101/10000000000) pt90.1 hd6.1 (by norm_num)) (imul_nx (-191761367/5000000000) (191761367/5000000000) pt90.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-2096566621/2500000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1955942653/2500000000) := sin_encl2 _ (10931/2048) (iadd (-2096566621/2500000000) (-1955942653/2500000000) (imul_py (-4054776503/5000000000) (-810048409/1000000000) pt90.2 hd6.1 (by norm_num)) (imul_px (-138356739/5000000000) (138356739/5000000000) pt90.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (54610151/100000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (1246920767/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-2096566621/2500000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-1955942653/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (1782085929/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (430340061/2000000000) := imul_nn (1782085929/10000000000) (430340061/2000000000) hp6 hc6 (by norm_num)
  have hi6 : (-2894286891/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-638280213/2500000000) := imul_px (-2894286891/10000000000) (-638280213/2500000000) hp6 hs6 (by norm_num)
  have hS6 : (131686499/625000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (3477869771/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (1256329527/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (574523823/2000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (2486013/8388608) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (5283761/16777216) := rpow_mid 7 (by norm_num) rp94 rp95 h1 h2
  have hx7r : (6711444104088553171/256000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (134754277822142127/5120000000000000) := imul_nn (6711444104088553171/256000000000000000) (134754277822142127/5120000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (568241/524288) (622159/524288) hx7r (by norm_num)
  have hd7 := dtrig _ (2325/2048) (26959/524288) (by norm_num) hx7
  have hc7r : (1873623961/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (2342609667/5000000000) := cos_encl2 _ (2325/2048) (isub (1873623961/5000000000) (2342609667/5000000000) (imul_nn (4213444813/10000000000) (4219022443/10000000000) pt93.1 hd7.1 (by norm_num)) (imul_px (-466196891/10000000000) (466196891/10000000000) pt93.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (552342767/625000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (9283356301/10000000000) := sin_encl2 _ (2325/2048) (iadd (552342767/625000000) (9283356301/10000000000) (imul_nn (90544273/100000000) (9066413273/10000000000) pt93.2 hd7.1 (by norm_num)) (imul_px (-54235757/2500000000) (54235757/2500000000) pt93.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (1873623961/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (2342609667/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (552342767/625000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (9283356301/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (555259409/5000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (295109501/2000000000) := imul_nn (555259409/5000000000) (295109501/2000000000) hp7 hc7 (by norm_num)
  have hi7 : (1309520053/5000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (116946783/400000000) := imul_nn (1309520053/5000000000) (116946783/400000000) hp7 hs7 (by norm_num)
  have hS7 : (1608751401/5000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (1238354319/2500000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (3875369633/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (579628869/1000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (2286959/8388608) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (2440509/8388608) := rpow_mid 8 (by norm_num) rp97 rp98 h1 h2
  have hx8r : (7171993877250529549/256000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (576005307045561379/20480000000000000) := imul_nn (7171993877250529549/256000000000000000) (576005307045561379/20480000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (94453/32768) (98059/32768) hx8r (by norm_num)
  have hd8 := dtrig _ (47/16) (1803/32768) (by norm_num) hx8
  have hc8r : (-154749581/156250000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1933221797/2000000000) := cos_encl2 _ (47/16) (isub (-154749581/156250000) (-1933221797/2000000000) (imul_py (-78339623/80000000) (-4888814647/5000000000) pt96.1 hd8.1 (by norm_num)) (imul_px (-111520309/10000000000) (111520309/10000000000) pt96.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (371226789/2500000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (2565599317/10000000000) := sin_encl2 _ (47/16) (iadd (371226789/2500000000) (2565599317/10000000000) (imul_nn (404743837/2000000000) (253348411/1250000000) pt96.2 hd8.1 (by norm_num)) (imul_nx (-538812029/10000000000) (538812029/10000000000) pt96.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-154749581/156250000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-1933221797/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (371226789/2500000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (2565599317/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-288137623/1000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-2635239951/10000000000) := imul_px (-288137623/1000000000) (-2635239951/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (404825423/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (373206629/5000000000) := imul_nn (404825423/10000000000) (373206629/5000000000) hp8 hs8 (by norm_num)
  have hS8 : (84031643/2500000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (92727093/400000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (267512191/625000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (1635675487/2500000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (4249307/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (4551333/16777216) := rpow_mid 9 (by norm_num) rp100 rp101 h1 h2
  have hx9r : (1894556891807348629/64000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (608631207922379747/20480000000000000) := imul_nn (1894556891807348629/64000000000000000) (608631207922379747/20480000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (4686827/1048576) (4808725/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (9273/2048) (60949/1048576) (by norm_num) hx9
  have hc9r : (-1203247067/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1260626333/10000000000) := cos_encl2 _ (9273/2048) (isub (-1203247067/5000000000) (-1260626333/10000000000) (imul_py (-229388781/1250000000) (-1832010219/10000000000) pt99.1 hd9.1 (by norm_num)) (imul_nx (-285691943/5000000000) (285691943/5000000000) pt99.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-9936843213/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4853451919/5000000000) := sin_encl2 _ (9273/2048) (iadd (-9936843213/10000000000) (-4853451919/5000000000) (imul_py (-9830176519/10000000000) (-2453392633/2500000000) pt99.2 hd9.1 (by norm_num)) (imul_nx (-53333347/5000000000) (53333347/5000000000) pt99.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (-1203247067/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-1260626333/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-9936843213/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-4853451919/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (-652835141/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-319289463/10000000000) := imul_px (-652835141/10000000000) (-319289463/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (-2695672657/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-491709881/2000000000) := imul_px (-2695672657/10000000000) (-491709881/2000000000) hp9 hs9 (by norm_num)
  have hS9 : (-316708569/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (999443931/5000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (1584522399/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (4084152543/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (1989251/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (4275335/16777216) := rpow_mid 10 (by norm_num) rp103 rp104 h1 h2
  have hx10r : (794161598573323639/25600000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (318908035379798913/10240000000000000) := imul_nn (794161598573323639/25600000000000000) (318908035379798913/10240000000000000) hT hL10 (by norm_num)
  have hx10 := ared 4 (771855/131072) (787825/131072) hx10r (by norm_num)
  have hd10 := dtrig _ (12185/2048) (7985/131072) (by norm_num) hx10
  have hc10r : (9232147959/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (2412126977/2500000000) := cos_encl2 _ (12185/2048) (isub (9232147959/10000000000) (2412126977/2500000000) (imul_nn (9431560747/10000000000) (118113689/125000000) pt102.1 hd10.1 (by norm_num)) (imul_nx (-49853197/2500000000) (49853197/2500000000) pt102.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (-3848962213/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2691596759/10000000000) := sin_encl2 _ (12185/2048) (iadd (-3848962213/10000000000) (-2691596759/10000000000) (imul_py (-3273316579/10000000000) (-3267242393/10000000000) pt102.2 hd10.1 (by norm_num)) (imul_px (-287822817/5000000000) (287822817/5000000000) pt102.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (9232147959/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (2412126977/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (-3848962213/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (-2691596759/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (1094642851/5000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (614681893/2500000000) := imul_nn (1094642851/5000000000) (614681893/2500000000) hp10 hc10 (by norm_num)
  have hi10 : (-245207591/2500000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (-319138857/5000000000) := imul_px (-245207591/2500000000) (-319138857/5000000000) hp10 hs10 (by norm_num)
  have hS10 : (1872577133/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (2228807717/5000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (120738407/2000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (3445874829/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (937107/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4040111/16777216) := rpow_mid 11 (by norm_num) rp106 rp107 h1 h2
  have hx11r : (4135170397939174933/128000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (664216990565395851/20480000000000000) := imul_nn (4135170397939174933/128000000000000000) (664216990565395851/20480000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (932917/1048576) (1065931/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (61/64) (66507/1048576) (by norm_num) hx11
  have hc11r : (2631333431/5000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (252338031/400000000) := cos_encl2 _ (61/64) (isub (2631333431/5000000000) (252338031/400000000) (imul_nn (5779734337/10000000000) (57913833/100000000) pt105.1 hd11.1 (by norm_num)) (imul_px (-20682699/400000000) (20682699/400000000) pt105.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (31074283/40000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (8519617279/10000000000) := sin_encl2 _ (61/64) (iadd (31074283/40000000) (8519617279/10000000000) (imul_nn (8135895131/10000000000) (4076146449/5000000000) pt105.2 hd11.1 (by norm_num)) (imul_px (-367324381/10000000000) (367324381/10000000000) pt105.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (2631333431/5000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (252338031/400000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (31074283/40000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (8519617279/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (293951151/2500000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (1519134127/10000000000) := imul_nn (293951151/2500000000) (1519134127/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (1735682971/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (512900941/2500000000) := imul_nn (1735682971/10000000000) (512900941/2500000000) hp11 hs11 (by norm_num)
  have hS11 : (3048381737/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (5976749561/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (1169687503/5000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (5497478593/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (443753/2097152) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (3836687/16777216) := rpow_mid 12 (by norm_num) rp109 rp110 h1 h2
  have hx12r : (8570443035115580287/256000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (688319141991523361/20480000000000000) := imul_nn (8570443035115580287/256000000000000000) (688319141991523361/20480000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (135159/65536) (143753/65536) hx12r (by norm_num)
  have hd12 := dtrig _ (2179/1024) (4297/65536) (by norm_num) hx12
  have hc12r : (-2922034229/5000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2359835369/5000000000) := cos_encl2 _ (2179/1024) (isub (-2922034229/5000000000) (-2359835369/5000000000) (imul_py (-132188811/250000000) (-1319046689/2500000000) pt108.1 hd12.1 (by norm_num)) (imul_px (-278258009/5000000000) (278258009/5000000000) pt108.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (4061404941/5000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (8834432509/10000000000) := sin_encl2 _ (2179/1024) (iadd (4061404941/5000000000) (8834432509/10000000000) (imul_nn (8469498921/10000000000) (848774347/1000000000) pt108.2 hd12.1 (by norm_num)) (imul_nx (-346689039/10000000000) (346689039/10000000000) pt108.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-2922034229/5000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-2359835369/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (4061404941/5000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (8834432509/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-1336447089/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-249668127/2500000000) := imul_px (-1336447089/10000000000) (-249668127/2500000000) hp12 hc12 (by norm_num)
  have hi12 : (1718769671/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (505074149/2500000000) := imul_nn (1718769671/10000000000) (505074149/2500000000) hp12 hs12 (by norm_num)
  have hS12 : (213991831/1250000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (4978077053/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (4058144677/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (7517775189/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have e1 := imul_py (-2022343803/10000000000) (-641975493/10000000000) hM hS12 (by norm_num)
  have e2 := imul_nn (10934797649/2000000000) (101680846063/10000000000) hT hI12 (by norm_num)
  have e3 := icmul (-4009341267/2500000000) (-749004381/625000000) (((12:ℕ)):ℝ) (by positivity) hr12 (by norm_num)
  have hPR : (18307139687/5000000000) ≤ PRe 12 σ t ∧ PRe 12 σ t ≤ (44527400237/5000000000) := iadd (18307139687/5000000000) (44527400237/5000000000) (iadd (26325822221/5000000000) (10103887057/1000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (11532153517/5000000000) (2104076147/312500000) hT hS12 (by norm_num)
  have f2 := imul_py (-3054096171/10000000000) (-1521804253/10000000000) hM hI12 (by norm_num)
  have f3 := icmul (5156309013/2500000000) (1515222447/625000000) (((12:ℕ)):ℝ) (by positivity) hi12 (by norm_num)
  have hPI : (68510427/2000000000) ≤ PIm 12 σ t ∧ PIm 12 σ t ≤ (49759296823/10000000000) := isub (68510427/2000000000) (49759296823/10000000000) (isub (24586111287/10000000000) (563076263/80000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (19/32) ≤ σ ∧ σ ≤ (5/8) := ⟨h1, h2⟩
  have h2s : (3/16) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/4) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (37450219/1000000000) (54293163/1000000000) hM hr12 (by norm_num)
  have u2 := imul_nn (463127859/200000000) (170783129/62500000) hT hi12 (by norm_num)
  have hY := iadd (1176544757/500000000) (2786823227/1000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-18075968929/10000000000) (-6727385703/5000000000) hT hr12 (by norm_num)
  have v2 := imul_py (-820745493/10000000000) (-322269313/5000000000) hM hi12 (by norm_num)
  have hYI := isub (-17431430303/10000000000) (-12634025913/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-65/256) (-57/256) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-1831900978089/10000000000) (-908675613403/5000000000) hm hsq (by norm_num)
  have hwi := imul_nn (6315307617/2500000000) (33813476563/10000000000) hT h2s (by norm_num)
  have g1 := imul_nx (181493870759/10000000000) (244823872951/10000000000) hw hr12 (by norm_num)
  have g2 := imul_nn (2170911839/5000000000) (170783129/250000000) hwi hi12 (by norm_num)
  have hZ := iadd (185835694437/10000000000) (251655198111/10000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-4518992233/10000000000) (-1261384819/5000000000) hwi hr12 (by norm_num)
  have g4 := imul_py (-14803933241/400000000) (-156180408509/5000000000) hw hi12 (by norm_num)
  have hZI := isub (61568364957/2000000000) (367575561387/10000000000) g3 g4 (by norm_num)
  have hPR2 : (11985344447/5000000000) ≤ PRe2 12 σ t ∧ PRe2 12 σ t ≤ (79036958447/10000000000) := PRe2_encl 12 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (439867777/500000000) ≤ PIm2 12 σ t ∧ PIm2 12 σ t ≤ (61027620041/10000000000) := PIm2_encl 12 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (11985344447/5000000000)^2 ≤ PRe2 12 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (439867777/500000000)^2 ≤ PIm2 12 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 12 σ t (19/32) (5/8) (6925/512) (3836687/16777216) (11985344447/5000000000) (439867777/500000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp12.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile5 (σ t : ℝ) (h1 : (9/16) ≤ σ) (h2 : σ ≤ (19/32)) (h3 : (6925/512) ≤ t) (h4 : t ≤ (13877/1024)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (6925/512) ≤ t ∧ t ≤ (13877/1024) := ⟨h3, h4⟩
  have hM : (-7/16) ≤ σ - 1 ∧ σ - 1 ≤ (-13/32) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (1389611/2097152) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11360321/16777216) := rpow_mid 2 (by norm_num) rp44 rp45 h1 h2
  have hx2r : (96000884507423439/10240000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (4809401712321346709/512000000000000000) := imul_nn (96000884507423439/10240000000000000) (4809401712321346709/512000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (810523/262144) (815333/262144) hx2r (by norm_num)
  have hd2 := dtrig _ (6351/2048) (2405/262144) (by norm_num) hx2
  have hc2r : (-9995508691/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4993827811/5000000000) := cos_encl2 _ (6351/2048) (isub (-9995508691/10000000000) (-4993827811/5000000000) (imul_py (-4995896203/5000000000) (-9991371907/10000000000) pt0.1 hd2.1 (by norm_num)) (imul_px (-743257/2000000000) (743257/2000000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (313388271/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (24837083/500000000) := sin_encl2 _ (6351/2048) (iadd (313388271/10000000000) (24837083/500000000) (imul_nn (405056441/10000000000) (40507349/1000000000) pt0.2 hd2.1 (by norm_num)) (imul_nx (-9166817/1000000000) (9166817/1000000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-9995508691/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-4993827811/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (313388271/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (24837083/500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-6768237787/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-6618001993/10000000000) := imul_px (-6768237787/10000000000) (-6618001993/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (207656759/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (84089409/2500000000) := imul_nn (207656759/10000000000) (84089409/2500000000) hp2 hs2 (by norm_num)
  have hS2 : (3231762213/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (3381998007/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (207656759/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (84089409/2500000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (4369171/8388608) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4521779/8388608) := rpow_mid 3 (by norm_num) rp47 rp48 h1 h2
  have hx3r : (152157801980404153/10240000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (15245442729859699123/1024000000000000000) := imul_nn (152157801980404153/10240000000000000) (15245442729859699123/1024000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (1201929/524288) (1217271/524288) hx3r (by norm_num)
  have hd3 := dtrig _ (4725/2048) (7671/524288) (by norm_num) hx3
  have hc3r : (-853019939/1250000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-330331191/500000000) := cos_encl2 _ (4725/2048) (isub (-853019939/1250000000) (-330331191/500000000) (imul_py (-1678937771/2500000000) (-839379031/1250000000) pt3.1 hd3.1 (by norm_num)) (imul_px (-27102107/2500000000) (27102107/2500000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (7310311789/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (7507624821/10000000000) := sin_encl2 _ (4725/2048) (iadd (7310311789/10000000000) (7507624821/10000000000) (imul_nn (3704285883/5000000000) (1852341211/2500000000) pt3.2 hd3.1 (by norm_num)) (imul_nx (-98259977/10000000000) (98259977/10000000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-853019939/1250000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-330331191/500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (7310311789/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (7507624821/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-3678481719/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-860258019/2500000000) := imul_px (-3678481719/10000000000) (-860258019/2500000000) hp3 hc3 (by norm_num)
  have hi3 : (1903772489/5000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (809379107/2000000000) := imul_nn (1903772489/5000000000) (809379107/2000000000) hp3 hs3 (by norm_num)
  have hS3 : (-223359753/5000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-59034069/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (4015201737/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (4383253171/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (7366253/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (3846195/8388608) := rpow_mid 4 (by norm_num) rp50 rp51 h1 h2
  have hx4r : (192001769014975683/10240000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (961880342463653203/51200000000000000) := imul_nn (192001769014975683/10240000000000000) (961880342463653203/51200000000000000) hT hL4 (by norm_num)
  have hx4 := ared 2 (6484185/1048576) (6522663/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (6351/1024) (19239/1048576) (by norm_num) hx4
  have hc4r : (9950653251/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (9982035261/10000000000) := cos_encl2 _ (6351/1024) (isub (9950653251/10000000000) (9982035261/10000000000) (imul_nn (4982752709/5000000000) (4983591547/5000000000) pt6.1 hd4.1 (by norm_num)) (imul_nx (-14852167/10000000000) (14852167/10000000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (-992357329/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-78308813/1250000000) := sin_encl2 _ (6351/1024) (iadd (-992357329/10000000000) (-78308813/1250000000) (imul_py (-809482043/10000000000) (-80934579/1000000000) pt6.2 hd4.1 (by norm_num)) (imul_px (-91437643/5000000000) (91437643/5000000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (9950653251/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (9982035261/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (-992357329/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (-78308813/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (4368962607/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (4576784863/10000000000) := imul_nn (4368962607/10000000000) (4576784863/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (-454997993/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (-17191247/625000000) := imul_px (-454997993/10000000000) (-17191247/625000000) hp4 hs4 (by norm_num)
  have hS4 : (3922243101/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (2258875397/5000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (111256367/312500000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (4108193219/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (6452177/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (6784993/16777216) := rpow_mid 5 (by norm_num) rp53 rp54 h1 h2
  have hx5r : (445814301743987259/20480000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (2233416991086035623/102400000000000000) := imul_nn (445814301743987259/20480000000000000) (2233416991086035623/102400000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (1530249/524288) (1552503/524288) hx5r (by norm_num)
  have hd5 := dtrig _ (6021/2048) (11127/524288) (by norm_num) hx5
  have hc5r : (-9839879027/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4876329153/5000000000) := cos_encl2 _ (6021/2048) (isub (-9839879027/10000000000) (-4876329153/5000000000) (imul_py (-9797371897/10000000000) (-2448791359/2500000000) pt9.1 hd5.1 (by norm_num)) (imul_px (-4250713/1000000000) (4250713/1000000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (448623139/2500000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (2210804209/10000000000) := sin_encl2 _ (6021/2048) (iadd (448623139/2500000000) (2210804209/10000000000) (imul_nn (2002422849/10000000000) (500718479/2500000000) pt9.2 hd5.1 (by norm_num)) (imul_nx (-207930293/10000000000) (207930293/10000000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-9839879027/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-4876329153/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (448623139/2500000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (2210804209/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-3979415317/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-1875337291/5000000000) := imul_px (-3979415317/10000000000) (-1875337291/5000000000) hp5 hc5 (by norm_num)
  have hi5 : (690125441/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (447043511/5000000000) := imul_nn (690125441/10000000000) (447043511/5000000000) hp5 hs5 (by norm_num)
  have hS5 : (-7146527/1250000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (191769053/2500000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (850065837/2000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (5002280241/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (5790185/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6123645/16777216) := rpow_mid 6 (by norm_num) rp56 rp57 h1 h2
  have hx6r : (496317372975912517/20480000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (4972849230898013953/204800000000000000) := imul_nn (496317372975912517/20480000000000000) (4972849230898013953/204800000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (5646023/1048576) (5695801/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (2769/512) (24889/1048576) (by norm_num) hx6
  have hc6r : (1556529551/2500000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (6592286757/10000000000) := cos_encl2 _ (2769/512) (isub (1556529551/2500000000) (6592286757/10000000000) (imul_nn (320414981/500000000) (6410105341/10000000000) pt12.1 hd6.1 (by norm_num)) (imul_nx (-22772677/1250000000) (22772677/1250000000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-7827471071/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3760504209/5000000000) := sin_encl2 _ (2769/512) (iadd (-7827471071/10000000000) (-3760504209/5000000000) (imul_py (-767532081/1000000000) (-7673158679/10000000000) pt12.2 hd6.1 (by norm_num)) (imul_px (-152150261/10000000000) (152150261/10000000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (1556529551/2500000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (6592286757/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-7827471071/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-3760504209/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (2148769869/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (481233881/2000000000) := imul_nn (2148769869/10000000000) (481233881/2000000000) hp6 hc6 (by norm_num)
  have hi6 : (-142850441/500000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-1297832433/5000000000) := imul_px (-142850441/500000000) (-1297832433/5000000000) hp6 hs6 (by norm_num)
  have hS6 : (2091597653/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (3173245617/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (278664073/2000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (19252923/80000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (1320939/4194304) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (5615035/16777216) := rpow_mid 7 (by norm_num) rp59 rp60 h1 h2
  have hx7r : (539017111288062983/20480000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (6750848784613235727/256000000000000000) := imul_nn (539017111288062983/20480000000000000) (6750848784613235727/256000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (1243675/1048576) (1297893/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (1241/1024) (27109/1048576) (by norm_num) hx7
  have hc7r : (163452249/500000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (938584951/2500000000) := cos_encl2 _ (1241/1024) (isub (163452249/500000000) (938584951/2500000000) (imul_nn (1755552751/5000000000) (1756139641/5000000000) pt15.1 hd7.1 (by norm_num)) (imul_px (-121030261/5000000000) (121030261/5000000000) pt15.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (9268967361/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (9453703393/10000000000) := sin_encl2 _ (1241/1024) (iadd (9268967361/10000000000) (9453703393/10000000000) (imul_nn (9359770869/10000000000) (1872579977/2000000000) pt15.2 hd7.1 (by norm_num)) (imul_px (-22700877/2500000000) (22700877/2500000000) pt15.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (163452249/500000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (938584951/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (9268967361/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (9453703393/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (205908251/2000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (62825529/500000000) := imul_nn (205908251/2000000000) (62825529/500000000) hp7 hc7 (by norm_num)
  have hi7 : (2919135207/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (1581992967/5000000000) := imul_nn (2919135207/10000000000) (1581992967/5000000000) hp7 hs7 (by norm_num)
  have hS7 : (780284727/2500000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (4429756197/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (1078113893/2500000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (5570601309/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (4881013/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (1302183/4194304) := rpow_mid 8 (by norm_num) rp62 rp63 h1 h2
  have hx8r : (576005307045055577/20480000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (28856410273903448579/1024000000000000000) := imul_nn (576005307045055577/20480000000000000) (28856410273903448579/1024000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (3137879/1048576) (3195561/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (6185/2048) (28841/1048576) (by norm_num) hx8
  have hc8r : (-4979773569/5000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-618067493/625000000) := cos_encl2 _ (6185/2048) (isub (-4979773569/5000000000) (-618067493/625000000) (imul_py (-1240773857/1250000000) (-992243617/1000000000) pt18.1 hd8.1 (by norm_num)) (imul_px (-16678141/5000000000) (16678141/5000000000) pt18.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (939260853/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (59430311/400000000) := sin_encl2 _ (6185/2048) (iadd (939260853/10000000000) (59430311/400000000) (imul_nn (303069987/2500000000) (30318467/250000000) pt18.2 hd8.1 (by norm_num)) (imul_nx (-54603819/2000000000) (54603819/2000000000) pt18.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-4979773569/5000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-618067493/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (939260853/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (59430311/400000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-193255439/625000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-575408071/2000000000) := imul_px (-193255439/625000000) (-575408071/2000000000) hp8 hc8 (by norm_num)
  have hi8 : (136630071/5000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (57659403/1250000000) := imul_nn (136630071/5000000000) (57659403/1250000000) hp8 hs8 (by norm_num)
  have hS8 : (7262971/2500000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (776357921/5000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (2292857857/5000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (6031876533/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (142229/524288) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (4874821/16777216) := rpow_mid 9 (by norm_num) rp65 rp66 h1 h2
  have hx9r : (152157801980468417/5120000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (30490885459707089347/1024000000000000000) := imul_nn (152157801980468417/5120000000000000) (30490885459707089347/1024000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (4808325/1048576) (4869499/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (9451/2048) (30587/1048576) (by norm_num) hx9
  have hc9r : (-158148619/1250000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-684152367/10000000000) := cos_encl2 _ (9451/2048) (isub (-158148619/1250000000) (-684152367/10000000000) (imul_py (-974878039/10000000000) (-12180791/125000000) pt21.1 hd9.1 (by norm_num)) (imul_nx (-290310913/10000000000) (290310913/10000000000) pt21.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-399232177/400000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4959847889/5000000000) := sin_encl2 _ (9451/2048) (iadd (-399232177/400000000) (-4959847889/5000000000) (imul_py (-9952367197/10000000000) (-4974066503/5000000000) pt21.2 hd9.1 (by norm_num)) (imul_nx (-7109307/2500000000) (7109307/2500000000) pt21.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (-158148619/1250000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-684152367/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-399232177/400000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-4959847889/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (-1838079/50000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-185597051/10000000000) := imul_px (-1838079/50000000) (-185597051/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (-2900042237/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-1345508967/5000000000) := imul_px (-2900042237/10000000000) (-1345508967/5000000000) hp9 hs9 (by norm_num)
  have hS9 : (-84640979/2500000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (1367118791/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (1685673477/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (3340858599/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2137665/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (1148577/4194304) := rpow_mid 10 (by norm_num) rp76 rp77 h1 h2
  have hx10r : (63781607075909147/2048000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (15976486667745377313/512000000000000000) := imul_nn (63781607075909147/2048000000000000) (15976486667745377313/512000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 4 (3151295/524288) (3183169/524288) hx10r (by norm_num)
  have hd10 := dtrig _ (3093/512) (15937/524288) (by norm_num) hx10
  have hc10r : (2407704597/2500000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (9781095407/10000000000) := cos_encl2 _ (3093/512) (isub (2407704597/2500000000) (9781095407/10000000000) (imul_nn (1212964287/1250000000) (9708199499/10000000000) pt24.1 hd10.1 (by norm_num)) (imul_nx (-18223977/2500000000) (18223977/2500000000) pt24.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (-2693199771/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-131367719/625000000) := sin_encl2 _ (3093/512) (iadd (-2693199771/10000000000) (-131367719/625000000) (imul_py (-5995239/25000000) (-95879507/400000000) pt24.2 hd10.1 (by norm_num)) (imul_px (-295104171/10000000000) (295104171/10000000000) pt24.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (2407704597/2500000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (9781095407/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (-2693199771/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (-131367719/625000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (613554221/2500000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (2678475671/10000000000) := imul_nn (613554221/2500000000) (2678475671/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (-46094467/625000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (-66952747/1250000000) := imul_px (-46094467/625000000) (-66952747/1250000000) hp10 hs10 (by norm_num)
  have hS10 : (264456621/1250000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (2022797231/5000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (189632401/2000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (2805236623/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have e1 := imul_py (-884973789/5000000000) (-429742009/5000000000) hM hS10 (by norm_num)
  have e2 := imul_nn (12824261493/10000000000) (19007943661/5000000000) hT hI10 (by norm_num)
  have e3 := icmul (613554221/250000000) (2678475671/1000000000) (((10:ℕ)):ℝ) (by positivity) hr10 (by norm_num)
  have hPR : (7119296551/2000000000) ≤ PRe 10 σ t ∧ PRe 10 σ t ≤ (31970580007/5000000000) := iadd (7119296551/2000000000) (31970580007/5000000000) (iadd (2210862783/2000000000) (4644550413/1250000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (28615032819/10000000000) (54824916357/10000000000) hT hS10 (by norm_num)
  have f2 := imul_py (-1227291023/10000000000) (-192595407/5000000000) hM hI10 (by norm_num)
  have f3 := icmul (-46094467/62500000) (-66952747/125000000) (((10:ℕ)):ℝ) (by positivity) hi10 (by norm_num)
  have hPI : (34356443393/10000000000) ≤ PIm 10 σ t ∧ PIm 10 σ t ≤ (634273221/100000000) := isub (34356443393/10000000000) (634273221/100000000) (isub (29000223633/10000000000) (2802610369/500000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (9/16) ≤ σ ∧ σ ≤ (19/32) := ⟨h1, h2⟩
  have h2s : (1/8) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (3/16) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-1171833107/10000000000) (-997025609/10000000000) hM hr10 (by norm_num)
  have u2 := imul_px (-9994576853/10000000000) (-1811124113/2500000000) hT hi10 (by norm_num)
  have hY := iadd (-279160249/250000000) (-8241522061/10000000000) u1 u2 (by norm_num)
  have v1 := imul_nn (16597121017/5000000000) (36298053601/10000000000) hT hr10 (by norm_num)
  have v2 := imul_nx (217596427/10000000000) (322661269/10000000000) hM hi10 (by norm_num)
  have hYI := isub (6574316153/2000000000) (18040228587/5000000000) v1 v2 (by norm_num)
  have hm := imul_py (-133/512) (-117/512) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-1839099054337/10000000000) (-915823535919/5000000000) hm hsq (by norm_num)
  have hwi := imul_nn (16906738281/10000000000) (25409545899/10000000000) hT h2s (by norm_num)
  have g1 := imul_py (-492598207361/10000000000) (-449525916923/10000000000) hw hr10 (by norm_num)
  have g2 := imul_px (-46849579/250000000) (-113195257/1250000000) hwi hi10 (by norm_num)
  have hZ := iadd (-494472190521/10000000000) (-450431478979/10000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (2074640127/5000000000) (6805885051/10000000000) hwi hr10 (by norm_num)
  have g4 := imul_nx (19621408479/2000000000) (8477229067/625000000) hw hi10 (by norm_num)
  have hZI := isub (-65743192409/5000000000) (-2853161167/312500000) g3 g4 (by norm_num)
  have hPR2 : (35596642197/10000000000) ≤ PRe2 10 σ t ∧ PRe2 10 σ t ≤ (8221346167/1250000000) := PRe2_encl 10 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (3805123733/2500000000) ≤ PIm2 10 σ t ∧ PIm2 10 σ t ≤ (46230688741/10000000000) := PIm2_encl 10 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (35596642197/10000000000)^2 ≤ PRe2 10 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (3805123733/2500000000)^2 ≤ PIm2 10 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 10 σ t (9/16) (19/32) (13877/1024) (1148577/4194304) (35596642197/10000000000) (3805123733/2500000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp10.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile6 (σ t : ℝ) (h1 : (9/16) ≤ σ) (h2 : σ ≤ (19/32)) (h3 : (13877/1024) ≤ t) (h4 : t ≤ (869/64)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (13877/1024) ≤ t ∧ t ≤ (869/64) := ⟨h3, h4⟩
  have hM : (-7/16) ≤ σ - 1 ∧ σ - 1 ≤ (-13/32) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (1389611/2097152) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11360321/16777216) := rpow_mid 2 (by norm_num) rp44 rp45 h1 h2
  have hx2r : (4809401712308718639/512000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (301172449953682373/32000000000000000) := imul_nn (4809401712308718639/512000000000000000) (301172449953682373/32000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (3260889/1048576) (3280423/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (1597/512) (9767/1048576) (by norm_num) hx2
  have hc2r : (-1999914153/2000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-156171169/156250000) := cos_encl2 _ (1597/512) (isub (-1999914153/2000000000) (-156171169/156250000) (imul_py (-4998739819/5000000000) (-9997045943/10000000000) pt30.1 hd2.1 (by norm_num)) (imul_px (-2091127/10000000000) (2091127/10000000000) pt30.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (131369789/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (317623319/10000000000) := sin_encl2 _ (1597/512) (iadd (131369789/10000000000) (317623319/10000000000) (imul_nn (56122921/2500000000) (14031339/625000000) pt30.2 hd2.1 (by norm_num)) (imul_nx (-18624379/2000000000) (18624379/2000000000) pt30.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-1999914153/2000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-156171169/156250000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (131369789/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (317623319/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-6770988331/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-6622838571/10000000000) := imul_px (-6770988331/10000000000) (-6622838571/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (87048007/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (215071611/10000000000) := imul_nn (87048007/10000000000) (215071611/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (3229011669/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (3377161429/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (87048007/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (215071611/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (4369171/8388608) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4521779/8388608) := rpow_mid 3 (by norm_num) rp47 rp48 h1 h2
  have hx3r : (7622721364917214553/512000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (954694078853360131/64000000000000000) := imul_nn (7622721364917214553/512000000000000000) (954694078853360131/64000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (2434537/1048576) (2465303/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (4785/2048) (15383/1048576) (by norm_num) hx3
  have hc3r : (-7035674891/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1364679631/2000000000) := cos_encl2 _ (4785/2048) (isub (-7035674891/10000000000) (-1364679631/2000000000) (imul_py (-6929909387/10000000000) (-6929163659/10000000000) pt31.1 hd3.1 (by norm_num)) (imul_px (-826293/78125000) (826293/78125000) pt31.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (7107022781/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (731112729/1000000000) := sin_encl2 _ (4785/2048) (iadd (7107022781/10000000000) (731112729/1000000000) (imul_nn (720868713/1000000000) (7209462941/10000000000) pt31.2 hd3.1 (by norm_num)) (imul_nx (-101664349/10000000000) (101664349/10000000000) pt31.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-7035674891/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-1364679631/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (7107022781/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (731112729/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-3792496559/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-3553938071/10000000000) := imul_px (-3792496559/10000000000) (-3553938071/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (1850831379/5000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (3940975887/10000000000) := imul_nn (1850831379/5000000000) (3940975887/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (-56348489/1000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-88388321/5000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (757742153/2000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (2078023749/5000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (7366253/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (3846195/8388608) := rpow_mid 4 (by norm_num) rp50 rp51 h1 h2
  have hx4r : (9618803424623890083/512000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (60234489990697891/3200000000000000) := imul_nn (9618803424623890083/512000000000000000) (60234489990697891/3200000000000000) hT hL4 (by norm_num)
  have hx4 := ared 2 (6522513/1048576) (6561135/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (12777/2048) (19311/1048576) (by norm_num) hx4
  have hc4r : (9980266567/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (2499578729/2500000000) := cos_encl2 _ (12777/2048) (isub (9980266567/10000000000) (2499578729/2500000000) (imul_nn (9988443667/10000000000) (1248767227/1250000000) pt32.1 hd4.1 (by norm_num)) (imul_nx (-81771/100000000) (81771/100000000) pt32.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (-7849927/125000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-129977009/5000000000) := sin_encl2 _ (12777/2048) (iadd (-7849927/125000000) (-129977009/5000000000) (imul_py (-222005869/5000000000) (-11098411/250000000) pt32.2 hd4.1 (by norm_num)) (imul_px (-91991211/5000000000) (91991211/5000000000) pt32.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (9980266567/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (2499578729/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (-7849927/125000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (-129977009/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (876392943/2000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (28651557/62500000) := imul_nn (876392943/2000000000) (28651557/62500000) hp4 hc4 (by norm_num)
  have hi4 : (-17996043/625000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (-114136163/10000000000) := imul_px (-17996043/625000000) (-114136163/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (152739193/400000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (2203736239/5000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (3500774077/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (808382267/2000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (6452177/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (6784993/16777216) := rpow_mid 5 (by norm_num) rp53 rp54 h1 h2
  have hx5r : (22334169910835058459/1024000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (139860154590600631/6400000000000000) := imul_nn (22334169910835058459/1024000000000000000) (139860154590600631/6400000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3104995/1048576) (3149597/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (1527/512) (22301/1048576) (by norm_num) hx5
  have hc5r : (-9907300047/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9837648007/10000000000) := cos_encl2 _ (1527/512) (isub (-9907300047/10000000000) (-9837648007/10000000000) (imul_py (-9873590541/10000000000) (-9871357513/10000000000) pt33.1 hd5.1 (by norm_num)) (imul_px (-16854753/5000000000) (16854753/5000000000) pt33.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (687323153/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (1794985667/10000000000) := sin_encl2 _ (1527/512) (iadd (687323153/5000000000) (1794985667/10000000000) (imul_nn (1584636753/10000000000) (79249761/500000000) pt33.2 hd5.1 (by norm_num)) (imul_nx (-209990447/10000000000) (209990447/10000000000) pt33.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-9907300047/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-9837648007/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (687323153/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (1794985667/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-400668153/1000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-3783359897/10000000000) := imul_px (-400668153/1000000000) (-3783359897/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (16520659/312500000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (362961447/5000000000) := imul_nn (16520659/312500000) (362961447/5000000000) hp5 hs5 (by norm_num)
  have hS5 : (-37640341/2000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (624112581/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (805887033/2000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (4767834229/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (5790185/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6123645/16777216) := rpow_mid 6 (by norm_num) rp56 rp57 h1 h2
  have hx6r : (24864246154464758117/1024000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (311407795751990641/12800000000000000) := imul_nn (24864246154464758117/1024000000000000000) (311407795751990641/12800000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (5695793/1048576) (5745359/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (11173/2048) (24783/1048576) (by norm_num) hx6
  have hc6r : (3295195171/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (867542307/1250000000) := cos_encl2 _ (11173/2048) (isub (3295195171/5000000000) (867542307/1250000000) (imul_nn (1691104867/2500000000) (676630933/1000000000) pt34.1 hd6.1 (by norm_num)) (imul_nx (-87014563/5000000000) (87014563/5000000000) pt34.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-7523144463/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-450077853/625000000) := sin_encl2 _ (11173/2048) (iadd (-7523144463/10000000000) (-450077853/625000000) (imul_py (-7363223347/10000000000) (-1840291691/2500000000) pt34.2 hd6.1 (by norm_num)) (imul_px (-39980279/2500000000) (39980279/2500000000) pt34.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (3295195171/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (867542307/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-7523144463/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-450077853/625000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (2274488169/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (253320747/1000000000) := imul_nn (2274488169/10000000000) (253320747/1000000000) hp6 hc6 (by norm_num)
  have hi6 : (-2745930313/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-99412309/400000000) := imul_px (-2745930313/10000000000) (-99412309/400000000) hp6 hs6 (by norm_num)
  have hS6 : (16299113/78125000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (3157320051/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (320876213/2500000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (285315813/1250000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (1320939/4194304) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (5615035/16777216) := rpow_mid 7 (by norm_num) rp59 rp60 h1 h2
  have hx7r : (27003395138427617383/1024000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (422748979882460319/16000000000000000) := imul_nn (27003395138427617383/1024000000000000000) (422748979882460319/16000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (648697/524288) (675847/524288) hx7r (by norm_num)
  have hd7 := dtrig _ (2587/2048) (13575/524288) (by norm_num) hx7
  have hc7r : (2780059479/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (3274611471/10000000000) := cos_encl2 _ (2587/2048) (isub (2780059479/10000000000) (3274611471/10000000000) (imul_nn (3026828001/10000000000) (3027842949/10000000000) pt35.1 hd7.1 (by norm_num)) (imul_px (-123384261/5000000000) (123384261/5000000000) pt35.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (9448998731/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (960898881/1000000000) := sin_encl2 _ (2587/2048) (iadd (9448998731/10000000000) (960898881/1000000000) (imul_nn (9527396421/10000000000) (119132389/125000000) pt35.2 hd7.1 (by norm_num)) (imul_px (-7839769/1000000000) (7839769/1000000000) pt35.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (2780059479/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (3274611471/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (9448998731/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (960898881/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (437770961/5000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (547977031/5000000000) := imul_nn (437770961/5000000000) (547977031/5000000000) hp7 hc7 (by norm_num)
  have hi7 : (1487916819/5000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (1607978597/5000000000) := imul_nn (1487916819/5000000000) (1607978597/5000000000) hp7 hs7 (by norm_num)
  have hS7 : (1480914193/5000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (4253274113/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (425933849/1000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (2749241849/5000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (4881013/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (1302183/4194304) := rpow_mid 8 (by norm_num) rp62 rp63 h1 h2
  have hx8r : (28856410273878109177/1024000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (1807034699720551763/64000000000000000) := imul_nn (28856410273878109177/1024000000000000000) (1807034699720551763/64000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (3195255/1048576) (3252873/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (6297/2048) (28809/1048576) (by norm_num) hx8
  have hc8r : (-4998001317/5000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9955511401/10000000000) := cos_encl2 _ (6297/2048) (isub (-4998001317/5000000000) (-9955511401/10000000000) (imul_py (-4988819953/5000000000) (-9973874129/10000000000) pt36.1 hd8.1 (by norm_num)) (imul_px (-2295341/1250000000) (2295341/1250000000) pt36.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (393975669/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (942487331/10000000000) := sin_encl2 _ (6297/2048) (iadd (393975669/10000000000) (942487331/10000000000) (imul_nn (668105373/10000000000) (668357627/10000000000) pt36.2 hd8.1 (by norm_num)) (imul_nx (-34266213/1250000000) (34266213/1250000000) pt36.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-4998001317/5000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-9955511401/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (393975669/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (942487331/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-1551702583/5000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-579273469/2000000000) := imul_px (-1551702583/5000000000) (-579273469/2000000000) hp8 hc8 (by norm_num)
  have hi8 : (114619753/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (73152243/2500000000) := imul_nn (114619753/10000000000) (73152243/2500000000) hp8 hs8 (by norm_num)
  have hS8 : (-7078839/500000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (84806673/625000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (4373958243/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (579109267/1000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (142229/524288) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (4874821/16777216) := rpow_mid 9 (by norm_num) rp65 rp66 h1 h2
  have hx9r : (7622721364920434017/256000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (1909388157705949459/64000000000000000) := imul_nn (7622721364920434017/256000000000000000) (1909388157705949459/64000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (608603/131072) (616229/131072) hx9r (by norm_num)
  have hd9 := dtrig _ (9569/2048) (3813/131072) (by norm_num) hx9
  have hc9r : (-690825947/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-27326247/2500000000) := cos_encl2 _ (9569/2048) (isub (-690825947/10000000000) (-27326247/2500000000) (imul_py (-25009383/625000000) (-399980807/10000000000) pt37.1 hd9.1 (by norm_num)) (imul_nx (-290675819/10000000000) (290675819/10000000000) pt37.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-10003631507/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4988061029/5000000000) := sin_encl2 _ (9569/2048) (iadd (-10003631507/10000000000) (-4988061029/5000000000) (imul_py (-9991990787/10000000000) (-4993881389/5000000000) pt37.2 hd9.1 (by norm_num)) (imul_nx (-145509/125000000) (145509/125000000) pt37.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (-690825947/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-27326247/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-10003631507/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-4988061029/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (-200727751/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-463317/156250000) := imul_px (-200727751/10000000000) (-463317/156250000) hp9 hc9 (by norm_num)
  have hi9 : (-2906674919/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-2706325271/10000000000) := imul_px (-2906674919/10000000000) (-2706325271/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (-342304531/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (16590681/125000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (366820831/2500000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (3084767399/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2137665/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (1148577/4194304) := rpow_mid 10 (by norm_num) rp76 rp77 h1 h2
  have hx10r : (3195297333546538747/102400000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (1000473222906300561/32000000000000000) := imul_nn (3195297333546538747/102400000000000000) (1000473222906300561/32000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 4 (6365981/1048576) (6429923/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (781/128) (31971/1048576) (by norm_num) hx10
  have hc10r : (4887937121/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (4945295687/5000000000) := cos_encl2 _ (781/128) (isub (4887937121/5000000000) (4945295687/5000000000) (imul_nn (4915473473/5000000000) (983551867/1000000000) pt38.1 hd10.1 (by norm_num)) (imul_nx (-860511/156250000) (860511/156250000) pt38.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (-2106143449/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-37638387/250000000) := sin_encl2 _ (781/128) (iadd (-2106143449/10000000000) (-37638387/250000000) (imul_py (-225782407/1250000000) (-1805419673/10000000000) pt38.2 hd10.1 (by norm_num)) (imul_px (-299884193/10000000000) (299884193/10000000000) pt38.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (4887937121/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (4945295687/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (-2106143449/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (-37638387/250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (1245590699/5000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (677115069/2500000000) := imul_nn (1245590699/5000000000) (677115069/2500000000) hp10 hc10 (by norm_num)
  have hi10 : (-288375369/5000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (-95913723/2500000000) := imul_px (-288375369/5000000000) (-95913723/2500000000) hp10 hs10 (by norm_num)
  have hS10 : (2148876867/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (1008928689/2500000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (445266293/5000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (2701112507/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have e1 := imul_py (-882812603/5000000000) (-872981227/10000000000) hM hS10 (by norm_num)
  have e2 := imul_nn (12068281929/10000000000) (1833802163/500000000) hT hI10 (by norm_num)
  have e3 := icmul (1245590699/500000000) (677115069/250000000) (((10:ℕ)):ℝ) (by positivity) hr10 (by norm_num)
  have hPR : (35214470703/10000000000) ≤ PRe 10 σ t ∧ PRe 10 σ t ≤ (62887664793/10000000000) := iadd (35214470703/10000000000) (62887664793/10000000000) (iadd (10302656723/10000000000) (35803062033/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (2912105887/1000000000) (27398719711/5000000000) hT hS10 (by norm_num)
  have f2 := imul_py (-590868361/5000000000) (-361778863/10000000000) hM hI10 (by norm_num)
  have f3 := icmul (-288375369/500000000) (-95913723/250000000) (((10:ℕ)):ℝ) (by positivity) hi10 (by norm_num)
  have hPI : (33319386653/10000000000) ≤ PIm 10 σ t ∧ PIm 10 σ t ≤ (15436670881/2500000000) := isub (33319386653/10000000000) (15436670881/2500000000) (isub (29482837733/10000000000) (3498698509/625000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (9/16) ≤ σ ∧ σ ≤ (19/32) := ⟨h1, h2⟩
  have h2s : (1/8) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (3/16) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-1184951371/10000000000) (-506021221/5000000000) hM hr10 (by norm_num)
  have u2 := imul_px (-1566238723/2000000000) (-5199198179/10000000000) hT hi10 (by norm_num)
  have hY := iadd (-4508072493/5000000000) (-6211240621/10000000000) u1 u2 (by norm_num)
  have v1 := imul_nn (8439971743/2500000000) (18387906093/5000000000) hT hr10 (by norm_num)
  have v2 := imul_nx (155859799/10000000000) (492829/19531250) hM hi10 (by norm_num)
  have hYI := isub (8376889631/2500000000) (36619952387/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-133/512) (-117/512) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-1846252441407/10000000000) (-57462079823/312500000) hm hsq (by norm_num)
  have hwi := imul_nn (3387939453/2000000000) (2607/1024) hT h2s (by norm_num)
  have g1 := imul_py (-250025069851/5000000000) (-91615017181/2000000000) hw hr10 (by norm_num)
  have g2 := imul_px (-1468348803/10000000000) (-162474943/2500000000) hwi hi10 (by norm_num)
  have hZ := iadd (-100303697701/2000000000) (-458724985677/10000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (4219985871/10000000000) (1379092957/2000000000) hwi hr10 (by norm_num)
  have g4 := imul_nx (70545945691/10000000000) (26620686453/2500000000) hw hi10 (by norm_num)
  have hZI := isub (-102262759941/10000000000) (-31825240453/5000000000) g3 g4 (by norm_num)
  have hPR2 : (1365630811/400000000) ≤ PRe2 10 σ t ∧ PRe2 10 σ t ≤ (63573029073/10000000000) := PRe2_encl 10 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (1769652599/1250000000) ≤ PIm2 10 σ t ∧ PIm2 10 σ t ≤ (11115620897/2500000000) := PIm2_encl 10 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (1365630811/400000000)^2 ≤ PRe2 10 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (1769652599/1250000000)^2 ≤ PIm2 10 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 10 σ t (9/16) (19/32) (869/64) (1148577/4194304) (1365630811/400000000) (1769652599/1250000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp10.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile7 (σ t : ℝ) (h1 : (19/32) ≤ σ) (h2 : σ ≤ (5/8)) (h3 : (6925/512) ≤ t) (h4 : t ≤ (13877/1024)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (6925/512) ≤ t ∧ t ≤ (13877/1024) := ⟨h3, h4⟩
  have hM : (-13/32) ≤ σ - 1 ∧ σ - 1 ≤ (-3/8) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2719669/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11116893/16777216) := rpow_mid 2 (by norm_num) rp79 rp80 h1 h2
  have hx2r : (96000884507423439/10240000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (4809401712321346709/512000000000000000) := imul_nn (96000884507423439/10240000000000000) (4809401712321346709/512000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (810523/262144) (815333/262144) hx2r (by norm_num)
  have hd2 := dtrig _ (6351/2048) (2405/262144) (by norm_num) hx2
  have hc2r : (-9995508691/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4993827811/5000000000) := cos_encl2 _ (6351/2048) (isub (-9995508691/10000000000) (-4993827811/5000000000) (imul_py (-4995896203/5000000000) (-9991371907/10000000000) pt0.1 hd2.1 (by norm_num)) (imul_px (-743257/2000000000) (743257/2000000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (313388271/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (24837083/500000000) := sin_encl2 _ (6351/2048) (iadd (313388271/10000000000) (24837083/500000000) (imul_nn (405056441/10000000000) (40507349/1000000000) pt0.2 hd2.1 (by norm_num)) (imul_nx (-9166817/1000000000) (9166817/1000000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-9995508691/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-4993827811/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (313388271/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (24837083/500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-6623208559/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-6476191849/10000000000) := imul_px (-6623208559/10000000000) (-6476191849/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (203207103/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (329150193/10000000000) := imul_nn (203207103/10000000000) (329150193/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (3376791441/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (3523808151/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (203207103/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (329150193/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (8443431/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (8738347/16777216) := rpow_mid 3 (by norm_num) rp82 rp83 h1 h2
  have hx3r : (152157801980404153/10240000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (15245442729859699123/1024000000000000000) := imul_nn (152157801980404153/10240000000000000) (15245442729859699123/1024000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (1201929/524288) (1217271/524288) hx3r (by norm_num)
  have hd3 := dtrig _ (4725/2048) (7671/524288) (by norm_num) hx3
  have hc3r : (-853019939/1250000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-330331191/500000000) := cos_encl2 _ (4725/2048) (isub (-853019939/1250000000) (-330331191/500000000) (imul_py (-1678937771/2500000000) (-839379031/1250000000) pt3.1 hd3.1 (by norm_num)) (imul_px (-27102107/2500000000) (27102107/2500000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (7310311789/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (7507624821/10000000000) := sin_encl2 _ (4725/2048) (iadd (7310311789/10000000000) (7507624821/10000000000) (imul_nn (3704285883/5000000000) (1852341211/2500000000) pt3.2 hd3.1 (by norm_num)) (imul_nx (-98259977/10000000000) (98259977/10000000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-853019939/1250000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-330331191/500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (7310311789/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (7507624821/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-222146041/625000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-332490041/1000000000) := imul_px (-222146041/625000000) (-332490041/1000000000) hp3 hc3 (by norm_num)
  have hi3 : (2874253/7812500) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (6256507/16000000) := imul_nn (2874253/7812500) (6256507/16000000) hp3 hs3 (by norm_num)
  have hS3 : (-35509043/2000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (198907741/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (3882250943/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (1059866767/2500000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (1763487/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (3683129/8388608) := rpow_mid 4 (by norm_num) rp85 rp86 h1 h2
  have hx4r : (192001769014975683/10240000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (961880342463653203/51200000000000000) := imul_nn (192001769014975683/10240000000000000) (961880342463653203/51200000000000000) hT hL4 (by norm_num)
  have hx4 := ared 2 (6484185/1048576) (6522663/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (6351/1024) (19239/1048576) (by norm_num) hx4
  have hc4r : (9950653251/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (9982035261/10000000000) := cos_encl2 _ (6351/1024) (isub (9950653251/10000000000) (9982035261/10000000000) (imul_nn (4982752709/5000000000) (4983591547/5000000000) pt6.1 hd4.1 (by norm_num)) (imul_nx (-14852167/10000000000) (14852167/10000000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (-992357329/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-78308813/1250000000) := sin_encl2 _ (6351/1024) (iadd (-992357329/10000000000) (-78308813/1250000000) (imul_py (-809482043/10000000000) (-80934579/1000000000) pt6.2 hd4.1 (by norm_num)) (imul_px (-91437643/5000000000) (91437643/5000000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (9950653251/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (9982035261/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (-992357329/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (-78308813/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (2091866451/5000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (4382744259/10000000000) := imul_nn (2091866451/5000000000) (4382744259/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (-54463447/1250000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (-263398311/10000000000) := imul_px (-54463447/1250000000) (-263398311/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (4006187687/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (1145413/2500000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (3446543367/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (3976068757/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (6135691/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3226091/8388608) := rpow_mid 5 (by norm_num) rp88 rp89 h1 h2
  have hx5r : (445814301743987259/20480000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (2233416991086035623/102400000000000000) := imul_nn (445814301743987259/20480000000000000) (2233416991086035623/102400000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (1530249/524288) (1552503/524288) hx5r (by norm_num)
  have hd5 := dtrig _ (6021/2048) (11127/524288) (by norm_num) hx5
  have hc5r : (-9839879027/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4876329153/5000000000) := cos_encl2 _ (6021/2048) (isub (-9839879027/10000000000) (-4876329153/5000000000) (imul_py (-9797371897/10000000000) (-2448791359/2500000000) pt9.1 hd5.1 (by norm_num)) (imul_px (-4250713/1000000000) (4250713/1000000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (448623139/2500000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (2210804209/10000000000) := sin_encl2 _ (6021/2048) (iadd (448623139/2500000000) (2210804209/10000000000) (imul_nn (2002422849/10000000000) (500718479/2500000000) pt9.2 hd5.1 (by norm_num)) (imul_nx (-207930293/10000000000) (207930293/10000000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-9839879027/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-4876329153/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (448623139/2500000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (2210804209/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-756844167/2000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-445837511/1250000000) := imul_px (-756844167/2000000000) (-445837511/1250000000) hp5 hc5 (by norm_num)
  have hi5 : (656274069/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (850231119/10000000000) := imul_nn (656274069/10000000000) (850231119/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (55491713/2500000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (126868989/1250000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (1025704359/2500000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (1206574969/2500000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (5474887/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (2895095/8388608) := rpow_mid 6 (by norm_num) rp91 rp92 h1 h2
  have hx6r : (496317372975912517/20480000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (4972849230898013953/204800000000000000) := imul_nn (496317372975912517/20480000000000000) (4972849230898013953/204800000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (5646023/1048576) (5695801/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (2769/512) (24889/1048576) (by norm_num) hx6
  have hc6r : (1556529551/2500000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (6592286757/10000000000) := cos_encl2 _ (2769/512) (isub (1556529551/2500000000) (6592286757/10000000000) (imul_nn (320414981/500000000) (6410105341/10000000000) pt12.1 hd6.1 (by norm_num)) (imul_nx (-22772677/1250000000) (22772677/1250000000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-7827471071/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3760504209/5000000000) := sin_encl2 _ (2769/512) (iadd (-7827471071/10000000000) (-3760504209/5000000000) (imul_py (-767532081/1000000000) (-7673158679/10000000000) pt12.2 hd6.1 (by norm_num)) (imul_px (-152150261/10000000000) (152150261/10000000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (1556529551/2500000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (6592286757/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-7827471071/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-3760504209/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (2031761027/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (2275144629/10000000000) := imul_nn (2031761027/10000000000) (2275144629/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (-2701434179/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-122716043/500000000) := imul_px (-2701434179/10000000000) (-122716043/500000000) hp6 hs6 (by norm_num)
  have hS6 : (2253727879/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (3290096541/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (1401383257/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (296497377/1250000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (2486013/8388608) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (5283761/16777216) := rpow_mid 7 (by norm_num) rp94 rp95 h1 h2
  have hx7r : (539017111288062983/20480000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (6750848784613235727/256000000000000000) := imul_nn (539017111288062983/20480000000000000) (6750848784613235727/256000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (1243675/1048576) (1297893/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (1241/1024) (27109/1048576) (by norm_num) hx7
  have hc7r : (163452249/500000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (938584951/2500000000) := cos_encl2 _ (1241/1024) (isub (163452249/500000000) (938584951/2500000000) (imul_nn (1755552751/5000000000) (1756139641/5000000000) pt15.1 hd7.1 (by norm_num)) (imul_px (-121030261/5000000000) (121030261/5000000000) pt15.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (9268967361/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (9453703393/10000000000) := sin_encl2 _ (1241/1024) (iadd (9268967361/10000000000) (9453703393/10000000000) (imul_nn (9359770869/10000000000) (1872579977/2000000000) pt15.2 hd7.1 (by norm_num)) (imul_px (-22700877/2500000000) (22700877/2500000000) pt15.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (163452249/500000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (938584951/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (9268967361/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (9453703393/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (484400291/5000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (59118969/500000000) := imul_nn (484400291/5000000000) (59118969/500000000) hp7 hc7 (by norm_num)
  have hi7 : (2746912641/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (1488659063/5000000000) := imul_nn (2746912641/10000000000) (1488659063/5000000000) hp7 hs7 (by norm_num)
  have hS7 : (3222528461/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (4472475921/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (2074147949/5000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (2674648571/5000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (2286959/8388608) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (2440509/8388608) := rpow_mid 8 (by norm_num) rp97 rp98 h1 h2
  have hx8r : (576005307045055577/20480000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (28856410273903448579/1024000000000000000) := imul_nn (576005307045055577/20480000000000000) (28856410273903448579/1024000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (3137879/1048576) (3195561/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (6185/2048) (28841/1048576) (by norm_num) hx8
  have hc8r : (-4979773569/5000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-618067493/625000000) := cos_encl2 _ (6185/2048) (isub (-4979773569/5000000000) (-618067493/625000000) (imul_py (-1240773857/1250000000) (-992243617/1000000000) pt18.1 hd8.1 (by norm_num)) (imul_px (-16678141/5000000000) (16678141/5000000000) pt18.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (939260853/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (59430311/400000000) := sin_encl2 _ (6185/2048) (iadd (939260853/10000000000) (59430311/400000000) (imul_nn (303069987/2500000000) (30318467/250000000) pt18.2 hd8.1 (by norm_num)) (imul_nx (-54603819/2000000000) (54603819/2000000000) pt18.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-4979773569/5000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-618067493/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (939260853/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (59430311/400000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-579508887/2000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-539205557/2000000000) := imul_px (-579508887/2000000000) (-539205557/2000000000) hp8 hc8 (by norm_num)
  have hi8 : (6401691/250000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (432253507/10000000000) := imul_nn (6401691/250000000) (432253507/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (162492013/5000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (222056017/1250000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (2202181769/5000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (5781550649/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (4249307/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (4551333/16777216) := rpow_mid 9 (by norm_num) rp100 rp101 h1 h2
  have hx9r : (152157801980468417/5120000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (30490885459707089347/1024000000000000000) := imul_nn (152157801980468417/5120000000000000) (30490885459707089347/1024000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (4808325/1048576) (4869499/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (9451/2048) (30587/1048576) (by norm_num) hx9
  have hc9r : (-158148619/1250000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-684152367/10000000000) := cos_encl2 _ (9451/2048) (isub (-158148619/1250000000) (-684152367/10000000000) (imul_py (-974878039/10000000000) (-12180791/125000000) pt21.1 hd9.1 (by norm_num)) (imul_nx (-290310913/10000000000) (290310913/10000000000) pt21.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-399232177/400000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4959847889/5000000000) := sin_encl2 _ (9451/2048) (iadd (-399232177/400000000) (-4959847889/5000000000) (imul_py (-9952367197/10000000000) (-4974066503/5000000000) pt21.2 hd9.1 (by norm_num)) (imul_nx (-7109307/2500000000) (7109307/2500000000) pt21.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (-158148619/1250000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-684152367/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-399232177/400000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-4959847889/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (-171610601/5000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-2166013/125000000) := imul_px (-171610601/5000000000) (-2166013/125000000) hp9 hc9 (by norm_num)
  have hi9 : (-2707598481/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-502489003/2000000000) := imul_px (-2707598481/10000000000) (-502489003/2000000000) hp9 hs9 (by norm_num)
  have hS9 : (-2279647/1250000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (200395887/1250000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (1696765057/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (1634552817/5000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have e1 := imul_nx (-651286633/10000000000) (7408853/10000000000) hM hS9 (by norm_num)
  have e2 := imul_nn (11474705097/5000000000) (5537765977/1250000000) hT hI9 (by norm_num)
  have e3 := icmul (-1544495409/5000000000) (-19494117/125000000) (((9:ℕ)):ℝ) (by positivity) hr9 (by norm_num)
  have hPR : (19209132743/10000000000) ≤ PRe 9 σ t ∧ PRe 9 σ t ≤ (42750007309/10000000000) := iadd (19209132743/10000000000) (42750007309/10000000000) (iadd (22298123561/10000000000) (44309536669/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-247145793/10000000000) (10862866109/5000000000) hT hS9 (by norm_num)
  have f2 := imul_py (-332018541/2500000000) (-39767931/625000000) hM hI9 (by norm_num)
  have f3 := icmul (-24368386329/10000000000) (-4522401027/2000000000) (((9:ℕ)):ℝ) (by positivity) hi9 (by norm_num)
  have hPI : (11500573119/5000000000) ≤ PIm 9 σ t ∧ PIm 9 σ t ≤ (47422192711/10000000000) := isub (11500573119/5000000000) (47422192711/10000000000) (isub (389141103/10000000000) (11526903191/5000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (19/32) ≤ σ ∧ σ ≤ (5/8) := ⟨h1, h2⟩
  have h2s : (3/16) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/4) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (6498039/1000000000) (69716807/5000000000) hM hr9 (by norm_num)
  have u2 := imul_px (-36692718869/10000000000) (-33981800251/10000000000) hT hi9 (by norm_num)
  have hY := iadd (-36627738479/10000000000) (-33842366637/10000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-2325625303/5000000000) (-2343693753/10000000000) hT hr9 (by norm_num)
  have v2 := imul_nx (5888543/62500000) (1099961883/10000000000) hM hi9 (by norm_num)
  have hYI := isub (-5751212489/10000000000) (-3285860633/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-65/256) (-57/256) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-1839040460587/10000000000) (-228948559761/1250000000) hm hsq (by norm_num)
  have hwi := imul_nn (25360107421/10000000000) (8469848633/2500000000) hT h2s (by norm_num)
  have g1 := imul_nx (31737955633/10000000000) (63119767741/10000000000) hw hr9 (by norm_num)
  have g2 := imul_px (-4586589859/5000000000) (-3185793773/5000000000) hwi hi9 (by norm_num)
  have hZ := iadd (4512955183/2000000000) (11349636039/2000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-290703163/2500000000) (-219721289/5000000000) hwi hr9 (by norm_num)
  have g4 := imul_nx (46017653413/1000000000) (497938315759/10000000000) hw hi9 (by norm_num)
  have hZI := isub (-499101128411/10000000000) (-115153994177/2500000000) g3 g4 (by norm_num)
  have hPR2 : (36339249171/10000000000) ≤ PRe2 9 σ t ∧ PRe2 9 σ t ≤ (30794661331/5000000000) := PRe2_encl 9 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (20022769809/10000000000) ≤ PIm2 9 σ t ∧ PIm2 9 σ t ≤ (46032836209/10000000000) := PIm2_encl 9 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (36339249171/10000000000)^2 ≤ PRe2 9 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (20022769809/10000000000)^2 ≤ PIm2 9 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 9 σ t (19/32) (5/8) (13877/1024) (4551333/16777216) (36339249171/10000000000) (20022769809/10000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp9.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile8 (σ t : ℝ) (h1 : (19/32) ≤ σ) (h2 : σ ≤ (5/8)) (h3 : (13877/1024) ≤ t) (h4 : t ≤ (869/64)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (13877/1024) ≤ t ∧ t ≤ (869/64) := ⟨h3, h4⟩
  have hM : (-13/32) ≤ σ - 1 ∧ σ - 1 ≤ (-3/8) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2719669/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11116893/16777216) := rpow_mid 2 (by norm_num) rp79 rp80 h1 h2
  have hx2r : (4809401712308718639/512000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (301172449953682373/32000000000000000) := imul_nn (4809401712308718639/512000000000000000) (301172449953682373/32000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (3260889/1048576) (3280423/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (1597/512) (9767/1048576) (by norm_num) hx2
  have hc2r : (-1999914153/2000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-156171169/156250000) := cos_encl2 _ (1597/512) (isub (-1999914153/2000000000) (-156171169/156250000) (imul_py (-4998739819/5000000000) (-9997045943/10000000000) pt30.1 hd2.1 (by norm_num)) (imul_px (-2091127/10000000000) (2091127/10000000000) pt30.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (131369789/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (317623319/10000000000) := sin_encl2 _ (1597/512) (iadd (131369789/10000000000) (317623319/10000000000) (imul_nn (56122921/2500000000) (14031339/625000000) pt30.2 hd2.1 (by norm_num)) (imul_nx (-18624379/2000000000) (18624379/2000000000) pt30.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-1999914153/2000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-156171169/156250000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (131369789/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (317623319/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-1656475041/2500000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-6480924789/10000000000) := imul_px (-1656475041/2500000000) (-6480924789/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (21295687/2500000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (105231537/5000000000) := imul_nn (21295687/2500000000) (105231537/5000000000) hp2 hs2 (by norm_num)
  have hS2 : (843524959/2500000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (3519075211/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (21295687/2500000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (105231537/5000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (8443431/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (8738347/16777216) := rpow_mid 3 (by norm_num) rp82 rp83 h1 h2
  have hx3r : (7622721364917214553/512000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (954694078853360131/64000000000000000) := imul_nn (7622721364917214553/512000000000000000) (954694078853360131/64000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (2434537/1048576) (2465303/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (4785/2048) (15383/1048576) (by norm_num) hx3
  have hc3r : (-7035674891/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1364679631/2000000000) := cos_encl2 _ (4785/2048) (isub (-7035674891/10000000000) (-1364679631/2000000000) (imul_py (-6929909387/10000000000) (-6929163659/10000000000) pt31.1 hd3.1 (by norm_num)) (imul_px (-826293/78125000) (826293/78125000) pt31.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (7107022781/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (731112729/1000000000) := sin_encl2 _ (4785/2048) (iadd (7107022781/10000000000) (731112729/1000000000) (imul_nn (720868713/1000000000) (7209462941/10000000000) pt31.2 hd3.1 (by norm_num)) (imul_nx (-101664349/10000000000) (101664349/10000000000) pt31.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-7035674891/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-1364679631/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (7107022781/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (731112729/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-3664503609/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-858498983/2500000000) := imul_px (-3664503609/10000000000) (-858498983/2500000000) hp3 hc3 (by norm_num)
  have hi3 : (3576735047/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (951992977/2500000000) := imul_nn (3576735047/10000000000) (951992977/2500000000) hp3 hs3 (by norm_num)
  have hS3 : (-290403773/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (85079279/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (732383559/2000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (2009217491/5000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (1763487/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (3683129/8388608) := rpow_mid 4 (by norm_num) rp85 rp86 h1 h2
  have hx4r : (9618803424623890083/512000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (60234489990697891/3200000000000000) := imul_nn (9618803424623890083/512000000000000000) (60234489990697891/3200000000000000) hT hL4 (by norm_num)
  have hx4 := ared 2 (6522513/1048576) (6561135/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (12777/2048) (19311/1048576) (by norm_num) hx4
  have hc4r : (9980266567/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (2499578729/2500000000) := cos_encl2 _ (12777/2048) (isub (9980266567/10000000000) (2499578729/2500000000) (imul_nn (9988443667/10000000000) (1248767227/1250000000) pt32.1 hd4.1 (by norm_num)) (imul_nx (-81771/100000000) (81771/100000000) pt32.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (-7849927/125000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-129977009/5000000000) := sin_encl2 _ (12777/2048) (iadd (-7849927/125000000) (-129977009/5000000000) (imul_py (-222005869/5000000000) (-11098411/250000000) pt32.2 hd4.1 (by norm_num)) (imul_px (-91991211/5000000000) (91991211/5000000000) pt32.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (9980266567/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (2499578729/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (-7849927/125000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (-129977009/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (1049045941/2500000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (548736507/1250000000) := imul_nn (1049045941/2500000000) (548736507/1250000000) hp4 hc4 (by norm_num)
  have hi4 : (-275729121/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (-109297163/10000000000) := imul_px (-275729121/10000000000) (-109297163/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (3905779991/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (894994267/2000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (1693094337/5000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (3909137819/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (6135691/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3226091/8388608) := rpow_mid 5 (by norm_num) rp88 rp89 h1 h2
  have hx5r : (22334169910835058459/1024000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (139860154590600631/6400000000000000) := imul_nn (22334169910835058459/1024000000000000000) (139860154590600631/6400000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3104995/1048576) (3149597/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (1527/512) (22301/1048576) (by norm_num) hx5
  have hc5r : (-9907300047/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9837648007/10000000000) := cos_encl2 _ (1527/512) (isub (-9907300047/10000000000) (-9837648007/10000000000) (imul_py (-9873590541/10000000000) (-9871357513/10000000000) pt33.1 hd5.1 (by norm_num)) (imul_px (-16854753/5000000000) (16854753/5000000000) pt33.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (687323153/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (1794985667/10000000000) := sin_encl2 _ (1527/512) (iadd (687323153/5000000000) (1794985667/10000000000) (imul_nn (1584636753/10000000000) (79249761/500000000) pt33.2 hd5.1 (by norm_num)) (imul_nx (-209990447/10000000000) (209990447/10000000000) pt33.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-9907300047/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-9837648007/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (687323153/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (1794985667/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-952537403/2500000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-719556431/2000000000) := imul_px (-952537403/2500000000) (-719556431/2000000000) hp5 hc5 (by norm_num)
  have hi5 : (31420607/625000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (690315617/10000000000) := imul_nn (31420607/625000000) (690315617/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (95630379/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (43859459/500000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (1944459193/5000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (1149863359/2500000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (5474887/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (2895095/8388608) := rpow_mid 6 (by norm_num) rp91 rp92 h1 h2
  have hx6r : (24864246154464758117/1024000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (311407795751990641/12800000000000000) := imul_nn (24864246154464758117/1024000000000000000) (311407795751990641/12800000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (5695793/1048576) (5745359/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (11173/2048) (24783/1048576) (by norm_num) hx6
  have hc6r : (3295195171/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (867542307/1250000000) := cos_encl2 _ (11173/2048) (isub (3295195171/5000000000) (867542307/1250000000) (imul_nn (1691104867/2500000000) (676630933/1000000000) pt34.1 hd6.1 (by norm_num)) (imul_nx (-87014563/5000000000) (87014563/5000000000) pt34.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-7523144463/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-450077853/625000000) := sin_encl2 _ (11173/2048) (iadd (-7523144463/10000000000) (-450077853/625000000) (imul_py (-7363223347/10000000000) (-1840291691/2500000000) pt34.2 hd6.1 (by norm_num)) (imul_px (-39980279/2500000000) (39980279/2500000000) pt34.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (3295195171/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (867542307/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-7523144463/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-450077853/625000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (1075316739/5000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (2395265003/10000000000) := imul_nn (1075316739/5000000000) (2395265003/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (-519280861/2000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-2349973093/10000000000) := imul_px (-519280861/2000000000) (-2349973093/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (2246263857/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (3272454183/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (1292514081/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (2249480343/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (2486013/8388608) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (5283761/16777216) := rpow_mid 7 (by norm_num) rp94 rp95 h1 h2
  have hx7r : (27003395138427617383/1024000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (422748979882460319/16000000000000000) := imul_nn (27003395138427617383/1024000000000000000) (422748979882460319/16000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (648697/524288) (675847/524288) hx7r (by norm_num)
  have hd7 := dtrig _ (2587/2048) (13575/524288) (by norm_num) hx7
  have hc7r : (2780059479/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (3274611471/10000000000) := cos_encl2 _ (2587/2048) (isub (2780059479/10000000000) (3274611471/10000000000) (imul_nn (3026828001/10000000000) (3027842949/10000000000) pt35.1 hd7.1 (by norm_num)) (imul_px (-123384261/5000000000) (123384261/5000000000) pt35.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (9448998731/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (960898881/1000000000) := sin_encl2 _ (2587/2048) (iadd (9448998731/10000000000) (960898881/1000000000) (imul_nn (9527396421/10000000000) (119132389/125000000) pt35.2 hd7.1 (by norm_num)) (imul_px (-7839769/1000000000) (7839769/1000000000) pt35.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (2780059479/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (3274611471/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (9448998731/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (960898881/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (102985859/1250000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (1031295323/10000000000) := imul_nn (102985859/1250000000) (1031295323/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (2800265989/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (1513111601/5000000000) := imul_nn (2800265989/10000000000) (1513111601/5000000000) hp7 hs7 (by norm_num)
  have hS7 : (3070150729/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (2151874753/5000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (409278007/1000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (1055140709/2000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (2286959/8388608) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (2440509/8388608) := rpow_mid 8 (by norm_num) rp97 rp98 h1 h2
  have hx8r : (28856410273878109177/1024000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (1807034699720551763/64000000000000000) := imul_nn (28856410273878109177/1024000000000000000) (1807034699720551763/64000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (3195255/1048576) (3252873/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (6297/2048) (28809/1048576) (by norm_num) hx8
  have hc8r : (-4998001317/5000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9955511401/10000000000) := cos_encl2 _ (6297/2048) (isub (-4998001317/5000000000) (-9955511401/10000000000) (imul_py (-4988819953/5000000000) (-9973874129/10000000000) pt36.1 hd8.1 (by norm_num)) (imul_px (-2295341/1250000000) (2295341/1250000000) pt36.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (393975669/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (942487331/10000000000) := sin_encl2 _ (6297/2048) (iadd (393975669/10000000000) (942487331/10000000000) (imul_nn (668105373/10000000000) (668357627/10000000000) pt36.2 hd8.1 (by norm_num)) (imul_nx (-34266213/1250000000) (34266213/1250000000) pt36.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-4998001317/5000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-9955511401/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (393975669/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (942487331/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-1454075241/5000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-2714138793/10000000000) := imul_px (-1454075241/5000000000) (-2714138793/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (107408309/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (137099553/5000000000) := imul_nn (107408309/10000000000) (137099553/5000000000) hp8 hs8 (by norm_num)
  have hS8 : (162000247/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (1589610713/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (4200188379/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (5549902651/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (4249307/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (4551333/16777216) := rpow_mid 9 (by norm_num) rp100 rp101 h1 h2
  have hx9r : (7622721364920434017/256000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (1909388157705949459/64000000000000000) := imul_nn (7622721364920434017/256000000000000000) (1909388157705949459/64000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (608603/131072) (616229/131072) hx9r (by norm_num)
  have hd9 := dtrig _ (9569/2048) (3813/131072) (by norm_num) hx9
  have hc9r : (-690825947/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-27326247/2500000000) := cos_encl2 _ (9569/2048) (isub (-690825947/10000000000) (-27326247/2500000000) (imul_py (-25009383/625000000) (-399980807/10000000000) pt37.1 hd9.1 (by norm_num)) (imul_nx (-290675819/10000000000) (290675819/10000000000) pt37.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-10003631507/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4988061029/5000000000) := sin_encl2 _ (9569/2048) (iadd (-10003631507/10000000000) (-4988061029/5000000000) (imul_py (-9991990787/10000000000) (-4993881389/5000000000) pt37.2 hd9.1 (by norm_num)) (imul_nx (-145509/125000000) (145509/125000000) pt37.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (-690825947/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-27326247/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-10003631507/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-4988061029/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (-187407669/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-6921149/2500000000) := imul_px (-187407669/10000000000) (-6921149/2500000000) hp9 hc9 (by norm_num)
  have hi9 : (-108551641/400000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-101069463/400000000) := imul_px (-108551641/400000000) (-101069463/400000000) hp9 hs9 (by norm_num)
  have hS9 : (-12703711/5000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (1561926117/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (743198677/5000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (755791519/2500000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (1989251/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (4275335/16777216) := rpow_mid 10 (by norm_num) rp103 rp104 h1 h2
  have hx10r : (3195297333546538747/102400000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (1000473222906300561/32000000000000000) := imul_nn (3195297333546538747/102400000000000000) (1000473222906300561/32000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 4 (6365981/1048576) (6429923/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (781/128) (31971/1048576) (by norm_num) hx10
  have hc10r : (4887937121/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (4945295687/5000000000) := cos_encl2 _ (781/128) (isub (4887937121/5000000000) (4945295687/5000000000) (imul_nn (4915473473/5000000000) (983551867/1000000000) pt38.1 hd10.1 (by norm_num)) (imul_nx (-860511/156250000) (860511/156250000) pt38.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (-2106143449/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-37638387/250000000) := sin_encl2 _ (781/128) (iadd (-2106143449/10000000000) (-37638387/250000000) (imul_py (-225782407/1250000000) (-1805419673/10000000000) pt38.2 hd10.1 (by norm_num)) (imul_px (-299884193/10000000000) (299884193/10000000000) pt38.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (4887937121/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (4945295687/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (-2106143449/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (-37638387/250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (231822343/1000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (2520417659/10000000000) := imul_nn (231822343/1000000000) (2520417659/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (-107341633/2000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (-71403693/2000000000) := imul_px (-107341633/2000000000) (-71403693/2000000000) hp10 hs10 (by norm_num)
  have hS10 : (286602001/1250000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (127573243/312500000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (949689189/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (2666147611/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have e1 := imul_py (-1658452159/10000000000) (-859806003/10000000000) hM hS10 (by norm_num)
  have e2 := imul_nn (6434978943/5000000000) (36201285531/10000000000) hT hI10 (by norm_num)
  have e3 := icmul (231822343/100000000) (2520417659/1000000000) (((10:ℕ)):ℝ) (by positivity) hr10 (by norm_num)
  have hPR : (34393740027/10000000000) ≤ PRe 10 σ t ∧ PRe 10 σ t ≤ (30272828059/5000000000) := iadd (34393740027/10000000000) (30272828059/5000000000) (iadd (11211505727/10000000000) (4417684941/1250000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (31071687249/10000000000) (13857643521/2500000000) hT hS10 (by norm_num)
  have f2 := imul_py (-1083122467/10000000000) (-71226689/2000000000) hM hI10 (by norm_num)
  have f3 := icmul (-107341633/200000000) (-71403693/200000000) (((10:ℕ)):ℝ) (by positivity) hi10 (by norm_num)
  have hPI : (1093687667/312500000) ≤ PIm 10 σ t ∧ PIm 10 σ t ≤ (61880778201/10000000000) := isub (1093687667/312500000) (61880778201/10000000000) (isub (15713910347/5000000000) (56513696551/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (19/32) ≤ σ ∧ σ ≤ (5/8) := ⟨h1, h2⟩
  have h2s : (3/16) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/4) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-511959837/5000000000) (-434666893/5000000000) hM hr10 (by norm_num)
  have u2 := imul_px (-7287490553/10000000000) (-1209556943/2500000000) hT hi10 (by norm_num)
  have hY := iadd (-8311410227/10000000000) (-2853780779/5000000000) u1 u2 (by norm_num)
  have v1 := imul_nn (15708001239/5000000000) (34222546027/10000000000) hT hr10 (by norm_num)
  have v2 := imul_nx (33470481/2500000000) (218037693/10000000000) hM hi10 (by norm_num)
  have hYI := isub (6239592957/2000000000) (34088664103/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-65/256) (-57/256) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-1846193847657/10000000000) (-919363980293/5000000000) hm hsq (by norm_num)
  have hwi := imul_nn (12704772949/5000000000) (869/256) hT h2s (by norm_num)
  have g1 := imul_py (-232658978779/5000000000) (-213129111981/5000000000) hw hr10 (by norm_num)
  have g2 := imul_px (-1821872639/10000000000) (-907167707/10000000000) hwi hi10 (by norm_num)
  have hZ := iadd (-467139830197/10000000000) (-427165391669/10000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (368156279/625000000) (8555636507/10000000000) hwi hr10 (by norm_num)
  have g4 := imul_nx (16411495851/2500000000) (49543365611/5000000000) hw hi10 (by norm_num)
  have hZI := isub (-46598115379/5000000000) (-57090346897/10000000000) g3 g4 (by norm_num)
  have hPR2 : (33354688887/10000000000) ≤ PRe2 10 σ t ∧ PRe2 10 σ t ≤ (12228329927/2000000000) := PRe2_encl 10 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (3435407607/2000000000) ≤ PIm2 10 σ t ∧ PIm2 10 σ t ≤ (45806042919/10000000000) := PIm2_encl 10 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (33354688887/10000000000)^2 ≤ PRe2 10 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (3435407607/2000000000)^2 ≤ PIm2 10 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 10 σ t (19/32) (5/8) (869/64) (4275335/16777216) (33354688887/10000000000) (3435407607/2000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp10.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile9 (σ t : ℝ) (h1 : (5/8) ≤ σ) (h2 : σ ≤ (11/16)) (h3 : (1711/128) ≤ t) (h4 : t ≤ (6871/512)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (1711/128) ≤ t ∧ t ≤ (6871/512) := ⟨h3, h4⟩
  have hM : (-3/8) ≤ σ - 1 ∧ σ - 1 ≤ (-5/16) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (651091/1048576) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (10878681/16777216) := rpow_mid 2 (by norm_num) rp112 rp113 h1 h2
  have hx2r : (592987412968236477/64000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (2381307138816745207/256000000000000000) := imul_nn (592987412968236477/64000000000000000) (2381307138816745207/256000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (3127041/1048576) (3165439/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (6145/2048) (19199/1048576) (by norm_num) hx2
  have hc2r : (-4963181419/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-617075207/625000000) := cos_encl2 _ (6145/2048) (isub (-4963181419/5000000000) (-617075207/625000000) (imul_py (-9900612849/10000000000) (-9898953301/10000000000) pt111.1 hd2.1 (by norm_num)) (imul_px (-25749989/10000000000) (25749989/10000000000) pt111.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (612427017/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (1587642159/10000000000) := sin_encl2 _ (6145/2048) (iadd (612427017/5000000000) (1587642159/10000000000) (imul_nn (351532557/2500000000) (281273193/2000000000) pt111.2 hd2.1 (by norm_num)) (imul_nx (-90638097/5000000000) (90638097/5000000000) pt111.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-4963181419/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-617075207/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (612427017/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (1587642159/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-1609112841/2500000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-1532638983/2500000000) := imul_px (-1609112841/2500000000) (-1532638983/2500000000) hp2 hc2 (by norm_num)
  have hi2 : (760547101/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (1029458797/10000000000) := imul_nn (760547101/10000000000) (1029458797/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (890887159/2500000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (967361017/2500000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (760547101/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (1029458797/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (3941567/8388608) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (2110859/4194304) := rpow_mid 3 (by norm_num) rp115 rp116 h1 h2
  have hx3r : (939862812954770779/64000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (7548565035444692129/512000000000000000) := imul_nn (939862812954770779/64000000000000000) (7548565035444692129/512000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (1110953/524288) (1141335/524288) hx3r (by norm_num)
  have hd3 := dtrig _ (4399/2048) (15191/524288) (by norm_num) hx3
  have hc3r : (-1424803611/2500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-5211299553/10000000000) := cos_encl2 _ (4399/2048) (isub (-1424803611/2500000000) (-5211299553/10000000000) (imul_py (-2728201097/5000000000) (-5454111803/10000000000) pt114.1 hd3.1 (by norm_num)) (imul_px (-971249/40000000) (971249/40000000) pt114.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (8218581017/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (2134573029/2500000000) := sin_encl2 _ (4399/2048) (iadd (8218581017/10000000000) (2134573029/2500000000) (imul_nn (8376677723/10000000000) (838019541/1000000000) pt114.2 hd3.1 (by norm_num)) (imul_nx (-79048353/5000000000) (79048353/5000000000) pt114.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-1424803611/2500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-5211299553/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (8218581017/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (2134573029/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-114729291/400000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-1224320313/5000000000) := imul_px (-114729291/400000000) (-1224320313/5000000000) hp3 hc3 (by norm_num)
  have hi3 : (3861676183/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (4297049227/10000000000) := imul_nn (3861676183/10000000000) (4297049227/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (695316361/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (710401721/5000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (1155555821/2500000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (665813503/1250000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (6468499/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (7053953/16777216) := rpow_mid 4 (by norm_num) rp118 rp119 h1 h2
  have hx4r : (1185974825937268569/64000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (476261427763043969/25600000000000000) := imul_nn (1185974825937268569/64000000000000000) (476261427763043969/25600000000000000) hT hL4 (by norm_num)
  have hx4 := ared 2 (6254083/1048576) (6330877/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (6145/1024) (38397/1048576) (by norm_num) hx4
  have hc4r : (4748007039/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (9706400567/10000000000) := cos_encl2 _ (6145/1024) (isub (4748007039/5000000000) (9706400567/10000000000) (imul_nn (959798769/1000000000) (1920885391/2000000000) pt117.1 hd4.1 (by norm_num)) (imul_nx (-25493403/2500000000) (25493403/2500000000) pt117.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (-3136474131/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2431212799/10000000000) := sin_encl2 _ (6145/1024) (iadd (-3136474131/10000000000) (-2431212799/10000000000) (imul_py (-2784776989/10000000000) (-2782909941/10000000000) pt117.2 hd4.1 (by norm_num)) (imul_px (-175848571/5000000000) (175848571/5000000000) pt117.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (4748007039/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (9706400567/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (-3136474131/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (-2431212799/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (457651597/1250000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (1020260057/2500000000) := imul_nn (457651597/1250000000) (1020260057/2500000000) hp4 hc4 (by norm_num)
  have hi4 : (-659362707/5000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (-937360379/10000000000) := imul_px (-659362707/5000000000) (-937360379/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (4356529137/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (550184367/1000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (330349787/1000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (877829529/2000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (5548529/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (383481/1048576) := rpow_mid 5 (by norm_num) rp121 rp122 h1 h2
  have hx5r : (2753748268173148737/128000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1105844789634081629/51200000000000000) := imul_nn (2753748268173148737/128000000000000000) (1105844789634081629/51200000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (2793511/1048576) (2882521/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (5543/2048) (44505/1048576) (by norm_num) hx5
  have hc5r : (-9247370537/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4440721699/5000000000) := cos_encl2 _ (5543/2048) (isub (-9247370537/10000000000) (-4440721699/5000000000) (imul_py (-1813698207/2000000000) (-90603229/100000000) pt120.1 hd5.1 (by norm_num)) (imul_px (-89439751/5000000000) (89439751/5000000000) pt120.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (1912931003/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4599451049/10000000000) := sin_encl2 _ (5543/2048) (iadd (1912931003/5000000000) (4599451049/10000000000) (imul_nn (4210758469/10000000000) (2107277293/5000000000) pt120.2 hd5.1 (by norm_num)) (imul_nx (-384896463/10000000000) (384896463/10000000000) pt120.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-9247370537/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-4440721699/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (1912931003/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (4599451049/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-211369449/625000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-1468627043/5000000000) := imul_px (-211369449/625000000) (-1468627043/5000000000) hp5 hc5 (by norm_num)
  have hi5 : (1265281813/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (1682092751/10000000000) := imul_nn (1265281813/10000000000) (1682092751/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (974617953/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (160286849/625000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (4568779683/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (1517810099/2500000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (4894865/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (1368723/4194304) := rpow_mid 6 (by norm_num) rp124 rp125 h1 h2
  have hx6r : (3065700451847604031/128000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (2462235862614416219/102400000000000000) := imul_nn (3065700451847604031/128000000000000000) (2462235862614416219/102400000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (1337237/262144) (1362027/262144) hx6r (by norm_num)
  have hd6 := dtrig _ (659/128) (12395/262144) (by norm_num) hx6
  have hc6r : (3790301277/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (2326099087/5000000000) := cos_encl2 _ (659/128) (isub (3790301277/10000000000) (2326099087/5000000000) (imul_nn (843777809/2000000000) (2111805203/5000000000) pt123.1 hd6.1 (by norm_num)) (imul_nx (-53573471/1250000000) (53573471/1250000000) pt123.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-9263982569/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8854438673/10000000000) := sin_encl2 _ (659/128) (iadd (-9263982569/10000000000) (-8854438673/10000000000) (imul_py (-9064276869/10000000000) (-9054144373/10000000000) pt123.2 hd6.1 (by norm_num)) (imul_px (-1997057/100000000) (1997057/100000000) pt123.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (3790301277/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (2326099087/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-9263982569/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-8854438673/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (138230719/1250000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (303629429/2000000000) := imul_nn (138230719/1250000000) (303629429/2000000000) hp6 hc6 (by norm_num)
  have hi6 : (-1511553051/5000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-516668343/2000000000) := imul_px (-1511553051/5000000000) (-516668343/2000000000) hp6 hs6 (by norm_num)
  have hS6 : (416092741/2000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (4082736729/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (1545673581/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (3487898681/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (137583/524288) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (4972031/16777216) := rpow_mid 7 (by norm_num) rp127 rp128 h1 h2
  have hx7r : (3329452265032042469/128000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (3342587158541294421/128000000000000000) := imul_nn (3329452265032042469/128000000000000000) (3342587158541294421/128000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (920805/1048576) (1028891/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (119/128) (54043/1048576) (by norm_num) hx7
  have hc7r : (694980891/1250000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (1598474641/2500000000) := cos_encl2 _ (119/128) (isub (694980891/1250000000) (1598474641/2500000000) (imul_nn (2986450549/5000000000) (2990422297/5000000000) pt126.1 hd7.1 (by norm_num)) (imul_px (-41305397/1000000000) (41305397/1000000000) pt126.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (1923859309/2500000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (1664516011/2000000000) := sin_encl2 _ (119/128) (iadd (1923859309/2500000000) (1664516011/2000000000) (imul_nn (1000460813/1250000000) (8014330787/10000000000) pt126.2 hd7.1 (by norm_num)) (imul_px (-77062317/2500000000) (77062317/2500000000) pt126.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (694980891/1250000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (1598474641/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (1923859309/2500000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (1664516011/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (364752029/2500000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (473717777/2500000000) := imul_nn (364752029/2500000000) (473717777/2500000000) hp7 hc7 (by norm_num)
  have hi7 : (504856749/2500000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (2466447713/10000000000) := imul_nn (504856749/2500000000) (2466447713/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (3539471821/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (5977607837/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (3565100577/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (2977173197/5000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (4016477/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (4573923/16777216) := rpow_mid 8 (by norm_num) rp130 rp131 h1 h2
  have hx8r : (3557924477812599611/128000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (14287842832888275217/512000000000000000) := imul_nn (3557924477812599611/128000000000000000) (14287842832888275217/512000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (2792689/1048576) (2907919/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (5567/2048) (57615/1048576) (by norm_num) hx8
  have hc8r : (-233574357/250000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-221944401/250000000) := cos_encl2 _ (5567/2048) (isub (-233574357/250000000) (-221944401/250000000) (imul_py (-455862827/500000000) (-455174689/500000000) pt129.1 hd8.1 (by norm_num)) (imul_px (-11285887/500000000) (11285887/500000000) pt129.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (3600838829/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (576119067/1250000000) := sin_encl2 _ (5567/2048) (iadd (3600838829/10000000000) (576119067/1250000000) (imul_nn (4101795113/10000000000) (1026999063/2500000000) pt129.2 hd8.1 (by norm_num)) (imul_nx (-125239071/2500000000) (125239071/2500000000) pt129.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-233574357/250000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-221944401/250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (3600838829/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (576119067/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-2547147569/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-2125345663/10000000000) := imul_px (-2547147569/10000000000) (-2125345663/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (862043281/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (31413129/250000000) := imul_nn (862043281/10000000000) (31413129/250000000) hp8 hs8 (by norm_num)
  have hS8 : (248081063/2500000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (1926131087/5000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (2213571929/5000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (3605435777/5000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (3704059/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (132791/524288) := rpow_mid 9 (by norm_num) rp133 rp134 h1 h2
  have hx9r : (939862812955167731/32000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (15097130070883289681/512000000000000000) := imul_nn (939862812955167731/32000000000000000) (15097130070883289681/512000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (4443813/1048576) (4565339/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (4399/1024) (60763/1048576) (by norm_num) hx9
  have hc9r : (-142983713/312500000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1754399403/5000000000) := cos_encl2 _ (4399/1024) (isub (-142983713/312500000) (-1754399403/5000000000) (imul_py (-2022767511/5000000000) (-20193713/50000000) pt132.1 hd9.1 (by norm_num)) (imul_nx (-264971897/5000000000) (264971897/5000000000) pt132.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-4689787221/5000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8895357581/10000000000) := sin_encl2 _ (4399/1024) (iadd (-4689787221/5000000000) (-8895357581/10000000000) (imul_py (-9145143323/10000000000) (-91297887/100000000) pt132.2 hd9.1 (by norm_num)) (imul_nx (-234431119/10000000000) (234431119/10000000000) pt132.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (-142983713/312500000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-1754399403/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-4689787221/5000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-8895357581/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (-46354859/400000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-154933903/2000000000) := imul_px (-46354859/400000000) (-154933903/2000000000) hp9 hc9 (by norm_num)
  have hi9 : (-95025869/400000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-1963909227/10000000000) := imul_px (-95025869/400000000) (-1963909227/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (-166547223/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (3077592659/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (2051497133/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (5246962327/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (3445241/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (3978507/16777216) := rpow_mid 10 (by norm_num) rp136 rp137 h1 h2
  have hx10r : (393972309411121121/12800000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (7910531086984109499/256000000000000000) := imul_nn (393972309411121121/12800000000000000) (7910531086984109499/256000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 4 (370035/65536) (377997/65536) hx10r (by norm_num)
  have hd10 := dtrig _ (1461/256) (3981/65536) (by norm_num) hx10
  have hc10r : (4019614001/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (8716583101/10000000000) := cos_encl2 _ (1461/256) (isub (4019614001/5000000000) (8716583101/10000000000) (imul_nn (837016983/1000000000) (8385641273/10000000000) pt135.1 hd10.1 (by norm_num)) (imul_nx (-82735457/2500000000) (82735457/2500000000) pt135.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (-5957416829/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-985717937/2000000000) := sin_encl2 _ (1461/256) (iadd (-5957416829/10000000000) (-985717937/2000000000) (imul_py (-5448029043/10000000000) (-5437977471/10000000000) pt135.2 hd10.1 (by norm_num)) (imul_px (-254693893/5000000000) (254693893/5000000000) pt135.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (4019614001/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (8716583101/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (-5957416829/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (-985717937/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (165087449/1000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (413405739/2000000000) := imul_nn (165087449/1000000000) (413405739/2000000000) hp10 hc10 (by norm_num)
  have hi10 : (-1412726913/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (-63256097/625000000) := imul_px (-1412726913/10000000000) (-63256097/625000000) hp10 hs10 (by norm_num)
  have hS10 : (1484327267/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (2572310677/5000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (31938511/500000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (169394591/400000000) := SI_step 9 hI9 hi10 (by norm_num)
  have e1 := imul_py (-120577063/625000000) (-46385227/1000000000) hM hS10 (by norm_num)
  have e2 := imul_nn (85385613/100000000) (443996519/78125000) hT hI10 (by norm_num)
  have e3 := icmul (165087449/100000000) (413405739/200000000) (((10:ℕ)):ℝ) (by positivity) hr10 (by norm_num)
  have hPR : (2889759149/1250000000) ≤ PRe 10 σ t ∧ PRe 10 σ t ≤ (9629748639/1250000000) := iadd (2889759149/1250000000) (9629748639/1250000000) (iadd (1652332073/2500000000) (28183851081/5000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (19841280889/10000000000) (8630052081/1250000000) hT hS10 (by norm_num)
  have f2 := imul_py (-1588074291/10000000000) (-199615693/10000000000) hM hI10 (by norm_num)
  have f3 := icmul (-1412726913/1000000000) (-63256097/62500000) (((10:ℕ)):ℝ) (by positivity) hi10 (by norm_num)
  have hPI : (15080936051/5000000000) ≤ PIm 10 σ t ∧ PIm 10 σ t ≤ (84755760069/10000000000) := isub (15080936051/5000000000) (84755760069/10000000000) (isub (10020448291/5000000000) (70628490939/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (5/8) ≤ σ ∧ σ ≤ (11/16) := ⟨h1, h2⟩
  have h2s : (1/4) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (3/8) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-775135761/10000000000) (-257949139/5000000000) hM hr10 (by norm_num)
  have u2 := imul_px (-4739671201/2500000000) (-2705779549/2000000000) hT hi10 (by norm_num)
  have hY := iadd (-3946764113/2000000000) (-14044796023/10000000000) u1 u2 (by norm_num)
  have v1 := imul_nn (11033774423/5000000000) (27739363601/10000000000) hT hr10 (by norm_num)
  have v2 := imul_nx (63256097/2000000000) (529772593/10000000000) hM hi10 (by norm_num)
  have hYI := isub (21537776253/10000000000) (6855770779/2500000000) v1 v2 (by norm_num)
  have hm := imul_py (-33/128) (-25/128) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-225440144539/1250000000) (-1788770141601/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (1711/512) (6290588379/1250000000) hT h2s (by norm_num)
  have g1 := imul_py (-186396499107/5000000000) (-73825874881/2500000000) hw hr10 (by norm_num)
  have g2 := imul_px (-3554753401/5000000000) (-845556109/2500000000) hwi hi10 (by norm_num)
  have hZ := iadd (-47487813127/1250000000) (-7467143099/250000000) g1 g2 (by norm_num)
  have g3 := imul_nn (5516887211/10000000000) (10402261351/10000000000) hwi hr10 (by norm_num)
  have g4 := imul_nx (9052049407/500000000) (254788287569/10000000000) hw hi10 (by norm_num)
  have hZI := isub (-124635700179/5000000000) (-170638726789/10000000000) g3 g4 (by norm_num)
  have hPR2 : (13487308497/5000000000) ≤ PRe2 10 σ t ∧ PRe2 10 σ t ≤ (5275990731/625000000) := PRe2_encl 10 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (7186534437/5000000000) ≤ PIm2 10 σ t ∧ PIm2 10 σ t ≤ (36282441277/5000000000) := PIm2_encl 10 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (13487308497/5000000000)^2 ≤ PRe2 10 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (7186534437/5000000000)^2 ≤ PIm2 10 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 10 σ t (5/8) (11/16) (6871/512) (3978507/16777216) (13487308497/5000000000) (7186534437/5000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp10.2 hdR hdI (by norm_num)

end RB2_H_c9
end EM

#print axioms EM.RB2_H_c9.tile0
#print axioms EM.RB2_H_c9.tile1
#print axioms EM.RB2_H_c9.tile2
#print axioms EM.RB2_H_c9.tile3
#print axioms EM.RB2_H_c9.tile4
#print axioms EM.RB2_H_c9.tile5
#print axioms EM.RB2_H_c9.tile6
#print axioms EM.RB2_H_c9.tile7
#print axioms EM.RB2_H_c9.tile8
#print axioms EM.RB2_H_c9.tile9
