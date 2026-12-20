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
namespace RB2_H_c91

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

theorem pt0 : ((-4815545859/5000000000) ≤ Real.cos (437/128) ∧ Real.cos (437/128) ≤ (-9631091717/10000000000)) ∧ ((-2691109869/10000000000) ≤ Real.sin (437/128) ∧ Real.sin (437/128) ≤ (-672777467/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp1 : (5483701/8388608) ≤ (((2:ℕ)):ℝ)^(-((157/256):ℝ)) :=
  rpow_lo 2 (by norm_num) (157/256) 157 256 (5483701/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp2 : (((2:ℕ)):ℝ)^(-((39/64):ℝ)) ≤ (5498571/8388608) :=
  rpow_hi 2 (by norm_num) (39/64) 156 256 (5498571/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt3 : ((-4716484989/5000000000) ≤ Real.cos (5741/2048) ∧ Real.cos (5741/2048) ≤ (-9432969977/10000000000)) ∧ ((3319499571/10000000000) ≤ Real.sin (5741/2048) ∧ Real.sin (5741/2048) ≤ (829874893/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp4 : (4276419/8388608) ≤ (((3:ℕ)):ℝ)^(-((157/256):ℝ)) :=
  rpow_lo 3 (by norm_num) (157/256) 157 256 (4276419/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp5 : (((3:ℕ)):ℝ)^(-((39/64):ℝ)) ≤ (4294813/8388608) :=
  rpow_hi 3 (by norm_num) (39/64) 156 256 (4294813/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt6 : ((1710335579/2000000000) ≤ Real.cos (279/512) ∧ Real.cos (279/512) ≤ (1068959737/1250000000)) ∧ ((5183512821/10000000000) ≤ Real.sin (279/512) ∧ Real.sin (279/512) ≤ (2591756411/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp7 : (896185/2097152) ≤ (((4:ℕ)):ℝ)^(-((157/256):ℝ)) :=
  rpow_lo 4 (by norm_num) (157/256) 157 256 (896185/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp8 : (((4:ℕ)):ℝ)^(-((39/64):ℝ)) ≤ (3604207/8388608) :=
  rpow_hi 4 (by norm_num) (39/64) 156 256 (3604207/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt9 : ((-2163421049/2500000000) ≤ Real.cos (7509/2048) ∧ Real.cos (7509/2048) ≤ (-1730736839/2000000000)) ∧ ((-1252840519/2500000000) ≤ Real.sin (7509/2048) ∧ Real.sin (7509/2048) ≤ (-200454483/400000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp10 : (195391/524288) ≤ (((5:ℕ)):ℝ)^(-((157/256):ℝ)) :=
  rpow_lo 5 (by norm_num) (157/256) 157 256 (195391/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp11 : (((5:ℕ)):ℝ)^(-((39/64):ℝ)) ≤ (6291949/16777216) :=
  rpow_hi 5 (by norm_num) (39/64) 156 256 (6291949/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt12 : ((9978293707/10000000000) ≤ Real.cos (12733/2048) ∧ Real.cos (12733/2048) ≤ (2494573427/2500000000)) ∧ ((-5268197/80000000) ≤ Real.sin (12733/2048) ∧ Real.sin (12733/2048) ≤ (-41157789/625000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp13 : (1397765/4194304) ≤ (((6:ℕ)):ℝ)^(-((157/256):ℝ)) :=
  rpow_lo 6 (by norm_num) (157/256) 157 256 (1397765/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp14 : (((6:ℕ)):ℝ)^(-((39/64):ℝ)) ≤ (2815167/8388608) :=
  rpow_hi 6 (by norm_num) (39/64) 156 256 (2815167/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt15 : ((-496900953/1000000000) ≤ Real.cos (2141/1024) ∧ Real.cos (2141/1024) ≤ (-4969009529/10000000000)) ∧ ((4339036307/5000000000) ≤ Real.sin (2141/1024) ∧ Real.sin (2141/1024) ≤ (1735614523/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp16 : (5086709/16777216) ≤ (((7:ℕ)):ℝ)^(-((157/256):ℝ)) :=
  rpow_lo 7 (by norm_num) (157/256) 157 256 (5086709/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp17 : (((7:ℕ)):ℝ)^(-((39/64):ℝ)) ≤ (5125527/16777216) :=
  rpow_hi 7 (by norm_num) (39/64) 156 256 (5125527/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt18 : ((-3420629583/5000000000) ≤ Real.cos (2027/512) ∧ Real.cos (2027/512) ≤ (-1368251833/2000000000)) ∧ ((-3646819609/5000000000) ≤ Real.sin (2027/512) ∧ Real.sin (2027/512) ≤ (-7293639217/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp19 : (4686747/16777216) ≤ (((8:ℕ)):ℝ)^(-((157/256):ℝ)) :=
  rpow_lo 8 (by norm_num) (157/256) 157 256 (4686747/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp20 : (((8:ℕ)):ℝ)^(-((39/64):ℝ)) ≤ (4724977/16777216) :=
  rpow_hi 8 (by norm_num) (39/64) 156 256 (4724977/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt21 : ((3898092259/5000000000) ≤ Real.cos (5741/1024) ∧ Real.cos (5741/1024) ≤ (7796184519/10000000000)) ∧ ((-6262547961/10000000000) ≤ Real.sin (5741/1024) ∧ Real.sin (5741/1024) ≤ (-156563699/250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp22 : (2180071/8388608) ≤ (((9:ℕ)):ℝ)^(-((157/256):ℝ)) :=
  rpow_lo 9 (by norm_num) (157/256) 157 256 (2180071/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp23 : (((9:ℕ)):ℝ)^(-((39/64):ℝ)) ≤ (4397731/16777216) :=
  rpow_hi 9 (by norm_num) (39/64) 156 256 (4397731/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt24 : ((1397191503/2000000000) ≤ Real.cos (1633/2048) ∧ Real.cos (1633/2048) ≤ (1746489379/2500000000)) ∧ ((7155165797/10000000000) ≤ Real.sin (1633/2048) ∧ Real.sin (1633/2048) ≤ (3577582899/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp25 : (2043659/8388608) ≤ (((10:ℕ)):ℝ)^(-((157/256):ℝ)) :=
  rpow_lo 10 (by norm_num) (157/256) 157 256 (2043659/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp26 : (((10:ℕ)):ℝ)^(-((39/64):ℝ)) ≤ (1031063/4194304) :=
  rpow_hi 10 (by norm_num) (39/64) 156 256 (1031063/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt27 : ((-1328099037/2500000000) ≤ Real.cos (1091/512) ∧ Real.cos (1091/512) ≤ (-5312396147/10000000000)) ∧ ((8472216189/10000000000) ≤ Real.sin (1091/512) ∧ Real.sin (1091/512) ≤ (847221619/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp28 : (1927627/8388608) ≤ (((11:ℕ)):ℝ)^(-((157/256):ℝ)) :=
  rpow_lo 11 (by norm_num) (157/256) 157 256 (1927627/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp29 : (((11:ℕ)):ℝ)^(-((39/64):ℝ)) ≤ (972885/4194304) :=
  rpow_hi 11 (by norm_num) (39/64) 156 256 (972885/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt30 : ((-305857467/312500000) ≤ Real.cos (6857/2048) ∧ Real.cos (6857/2048) ≤ (-9787438943/10000000000)) ∧ ((-2050862971/10000000000) ≤ Real.sin (6857/2048) ∧ Real.sin (6857/2048) ≤ (-205086297/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp31 : (3654921/16777216) ≤ (((12:ℕ)):ℝ)^(-((157/256):ℝ)) :=
  rpow_lo 12 (by norm_num) (157/256) 157 256 (3654921/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp32 : (((12:ℕ)):ℝ)^(-((39/64):ℝ)) ≤ (230661/1048576) :=
  rpow_hi 12 (by norm_num) (39/64) 156 256 (230661/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt33 : ((-2421833307/10000000000) ≤ Real.cos (4575/1024) ∧ Real.cos (4575/1024) ≤ (-1210916653/5000000000)) ∧ ((-4851152529/5000000000) ≤ Real.sin (4575/1024) ∧ Real.sin (4575/1024) ≤ (-9702305057/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp34 : (1739919/8388608) ≤ (((13:ℕ)):ℝ)^(-((157/256):ℝ)) :=
  rpow_lo 13 (by norm_num) (157/256) 157 256 (1739919/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp35 : (((13:ℕ)):ℝ)^(-((39/64):ℝ)) ≤ (878721/4194304) :=
  rpow_hi 13 (by norm_num) (39/64) 156 256 (878721/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt36 : ((7121063337/10000000000) ≤ Real.cos (5637/1024) ∧ Real.cos (5637/1024) ≤ (3560531669/5000000000)) ∧ ((-7020716271/10000000000) ≤ Real.sin (5637/1024) ∧ Real.sin (5637/1024) ≤ (-702071627/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp37 : (3325223/16777216) ≤ (((14:ℕ)):ℝ)^(-((157/256):ℝ)) :=
  rpow_lo 14 (by norm_num) (157/256) 157 256 (3325223/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp38 : (((14:ℕ)):ℝ)^(-((39/64):ℝ)) ≤ (839921/4194304) :=
  rpow_hi 14 (by norm_num) (39/64) 156 256 (839921/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt39 : ((2456410533/2500000000) ≤ Real.cos (383/2048) ∧ Real.cos (383/2048) ≤ (9825642133/10000000000)) ∧ ((232404439/1250000000) ≤ Real.sin (383/2048) ∧ Real.sin (383/2048) ≤ (1859235513/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp40 : (3187461/16777216) ≤ (((15:ℕ)):ℝ)^(-((157/256):ℝ)) :=
  rpow_lo 15 (by norm_num) (157/256) 157 256 (3187461/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp41 : (((15:ℕ)):ℝ)^(-((39/64):ℝ)) ≤ (3221363/16777216) :=
  rpow_hi 15 (by norm_num) (39/64) 156 256 (3221363/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt42 : ((2313119483/5000000000) ≤ Real.cos (279/256) ∧ Real.cos (279/256) ≤ (4626238967/10000000000)) ∧ ((4432773201/5000000000) ≤ Real.sin (279/256) ∧ Real.sin (279/256) ≤ (8865546403/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp43 : (765941/4194304) ≤ (((16:ℕ)):ℝ)^(-((157/256):ℝ)) :=
  rpow_lo 16 (by norm_num) (157/256) 157 256 (765941/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp44 : (((16:ℕ)):ℝ)^(-((39/64):ℝ)) ≤ (3097131/16777216) :=
  rpow_hi 16 (by norm_num) (39/64) 156 256 (3097131/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt45 : ((-3589959921/10000000000) ≤ Real.cos (3969/2048) ∧ Real.cos (3969/2048) ≤ (-44874499/125000000)) ∧ ((9333391011/10000000000) ≤ Real.sin (3969/2048) ∧ Real.sin (3969/2048) ≤ (2333347753/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp46 : (2951945/16777216) ≤ (((17:ℕ)):ℝ)^(-((157/256):ℝ)) :=
  rpow_lo 17 (by norm_num) (157/256) 157 256 (2951945/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp47 : (((17:ℕ)):ℝ)^(-((39/64):ℝ)) ≤ (2984801/16777216) :=
  rpow_hi 17 (by norm_num) (39/64) 156 256 (2984801/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt48 : ((-9193827189/10000000000) ≤ Real.cos (2803/1024) ∧ Real.cos (2803/1024) ≤ (-2298456797/2500000000)) ∧ ((983410571/2500000000) ≤ Real.sin (2803/1024) ∧ Real.sin (2803/1024) ≤ (786728457/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp49 : (712565/4194304) ≤ (((18:ℕ)):ℝ)^(-((157/256):ℝ)) :=
  rpow_lo 18 (by norm_num) (157/256) 157 256 (712565/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp50 : (((18:ℕ)):ℝ)^(-((39/64):ℝ)) ≤ (720657/4194304) :=
  rpow_hi 18 (by norm_num) (39/64) 156 256 (720657/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt51 : ((-2346239927/2500000000) ≤ Real.cos (1789/512) ∧ Real.cos (1789/512) ≤ (-9384959707/10000000000)) ∧ ((-3452901867/10000000000) ≤ Real.sin (1789/512) ∧ Real.sin (1789/512) ≤ (-1726450933/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp52 : (2757299/16777216) ≤ (((19:ℕ)):ℝ)^(-((157/256):ℝ)) :=
  rpow_lo 19 (by norm_num) (157/256) 157 256 (2757299/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp53 : (((19:ℕ)):ℝ)^(-((39/64):ℝ)) ≤ (2789201/16777216) :=
  rpow_hi 19 (by norm_num) (39/64) 156 256 (2789201/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt54 : ((-4802706029/10000000000) ≤ Real.cos (8625/2048) ∧ Real.cos (8625/2048) ≤ (-1200676507/2500000000)) ∧ ((-8771203727/10000000000) ≤ Real.sin (8625/2048) ∧ Real.sin (8625/2048) ≤ (-4385601863/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp55 : (333989/2097152) ≤ (((20:ℕ)):ℝ)^(-((157/256):ℝ)) :=
  rpow_lo 20 (by norm_num) (157/256) 157 256 (333989/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp56 : (((20:ℕ)):ℝ)^(-((39/64):ℝ)) ≤ (337921/2097152) :=
  rpow_hi 20 (by norm_num) (39/64) 156 256 (337921/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt57 : ((903282969/5000000000) ≤ Real.cos (10023/2048) ∧ Real.cos (10023/2048) ≤ (1806565939/10000000000)) ∧ ((-1229432793/1250000000) ≤ Real.sin (10023/2048) ∧ Real.sin (10023/2048) ≤ (-9835462343/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp58 : (2593147/16777216) ≤ (((21:ℕ)):ℝ)^(-((157/256):ℝ)) :=
  rpow_lo 21 (by norm_num) (157/256) 157 256 (2593147/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp59 : (((21:ℕ)):ℝ)^(-((39/64):ℝ)) ≤ (164011/1048576) :=
  rpow_hi 21 (by norm_num) (39/64) 156 256 (164011/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp60 : (5468873/8388608) ≤ (((2:ℕ)):ℝ)^(-((79/128):ℝ)) :=
  rpow_lo 2 (by norm_num) (79/128) 158 256 (5468873/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp61 : (((2:ℕ)):ℝ)^(-((157/256):ℝ)) ≤ (10967407/16777216) :=
  rpow_hi 2 (by norm_num) (157/256) 157 256 (10967407/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp62 : (8516213/16777216) ≤ (((3:ℕ)):ℝ)^(-((79/128):ℝ)) :=
  rpow_lo 3 (by norm_num) (79/128) 158 256 (8516213/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp63 : (((3:ℕ)):ℝ)^(-((157/256):ℝ)) ≤ (8552843/16777216) :=
  rpow_hi 3 (by norm_num) (157/256) 157 256 (8552843/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp64 : (891345/2097152) ≤ (((4:ℕ)):ℝ)^(-((79/128):ℝ)) :=
  rpow_lo 4 (by norm_num) (79/128) 158 256 (891345/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp65 : (((4:ℕ)):ℝ)^(-((157/256):ℝ)) ≤ (7169485/16777216) :=
  rpow_hi 4 (by norm_num) (157/256) 157 256 (7169485/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp66 : (3106663/8388608) ≤ (((5:ℕ)):ℝ)^(-((79/128):ℝ)) :=
  rpow_lo 5 (by norm_num) (79/128) 158 256 (3106663/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp67 : (((5:ℕ)):ℝ)^(-((157/256):ℝ)) ≤ (6252517/16777216) :=
  rpow_hi 5 (by norm_num) (157/256) 157 256 (6252517/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp68 : (86751/262144) ≤ (((6:ℕ)):ℝ)^(-((79/128):ℝ)) :=
  rpow_lo 6 (by norm_num) (79/128) 158 256 (86751/262144) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp69 : (((6:ℕ)):ℝ)^(-((157/256):ℝ)) ≤ (5591065/16777216) :=
  rpow_hi 6 (by norm_num) (157/256) 157 256 (5591065/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp70 : (2524095/8388608) ≤ (((7:ℕ)):ℝ)^(-((79/128):ℝ)) :=
  rpow_lo 7 (by norm_num) (79/128) 158 256 (2524095/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp71 : (((7:ℕ)):ℝ)^(-((157/256):ℝ)) ≤ (2543357/8388608) :=
  rpow_hi 7 (by norm_num) (157/256) 157 256 (2543357/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp72 : (36319/131072) ≤ (((8:ℕ)):ℝ)^(-((79/128):ℝ)) :=
  rpow_lo 8 (by norm_num) (79/128) 158 256 (36319/131072) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp73 : (((8:ℕ)):ℝ)^(-((157/256):ℝ)) ≤ (146461/524288) :=
  rpow_hi 8 (by norm_num) (157/256) 157 256 (146461/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp74 : (4322879/16777216) ≤ (((9:ℕ)):ℝ)^(-((79/128):ℝ)) :=
  rpow_lo 9 (by norm_num) (79/128) 158 256 (4322879/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp75 : (((9:ℕ)):ℝ)^(-((157/256):ℝ)) ≤ (4360147/16777216) :=
  rpow_hi 9 (by norm_num) (157/256) 157 256 (4360147/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp76 : (4050719/16777216) ≤ (((10:ℕ)):ℝ)^(-((79/128):ℝ)) :=
  rpow_lo 10 (by norm_num) (79/128) 158 256 (4050719/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp77 : (((10:ℕ)):ℝ)^(-((157/256):ℝ)) ≤ (4087323/16777216) :=
  rpow_hi 10 (by norm_num) (157/256) 157 256 (4087323/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp78 : (3819311/16777216) ≤ (((11:ℕ)):ℝ)^(-((79/128):ℝ)) :=
  rpow_lo 11 (by norm_num) (79/128) 158 256 (3819311/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp79 : (((11:ℕ)):ℝ)^(-((157/256):ℝ)) ≤ (3855259/16777216) :=
  rpow_hi 11 (by norm_num) (157/256) 157 256 (3855259/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp80 : (3619615/16777216) ≤ (((12:ℕ)):ℝ)^(-((79/128):ℝ)) :=
  rpow_lo 12 (by norm_num) (79/128) 158 256 (3619615/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp81 : (((12:ℕ)):ℝ)^(-((157/256):ℝ)) ≤ (1827463/8388608) :=
  rpow_hi 12 (by norm_num) (157/256) 157 256 (1827463/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp82 : (1722573/8388608) ≤ (((13:ℕ)):ℝ)^(-((79/128):ℝ)) :=
  rpow_lo 13 (by norm_num) (79/128) 158 256 (1722573/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp83 : (((13:ℕ)):ℝ)^(-((157/256):ℝ)) ≤ (3479843/16777216) :=
  rpow_hi 13 (by norm_num) (157/256) 157 256 (3479843/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp84 : (205695/1048576) ≤ (((14:ℕ)):ℝ)^(-((79/128):ℝ)) :=
  rpow_lo 14 (by norm_num) (79/128) 158 256 (205695/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp85 : (((14:ℕ)):ℝ)^(-((157/256):ℝ)) ≤ (831307/4194304) :=
  rpow_hi 14 (by norm_num) (157/256) 157 256 (831307/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp86 : (385/2048) ≤ (((15:ℕ)):ℝ)^(-((79/128):ℝ)) :=
  rpow_lo 15 (by norm_num) (79/128) 158 256 (385/2048) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp87 : (((15:ℕ)):ℝ)^(-((157/256):ℝ)) ≤ (1593733/8388608) :=
  rpow_hi 15 (by norm_num) (157/256) 157 256 (1593733/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp88 : (3030761/16777216) ≤ (((16:ℕ)):ℝ)^(-((79/128):ℝ)) :=
  rpow_lo 16 (by norm_num) (79/128) 158 256 (3030761/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp89 : (((16:ℕ)):ℝ)^(-((157/256):ℝ)) ≤ (3063769/16777216) :=
  rpow_hi 16 (by norm_num) (157/256) 157 256 (3063769/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp90 : (2919455/16777216) ≤ (((17:ℕ)):ℝ)^(-((79/128):ℝ)) :=
  rpow_lo 17 (by norm_num) (79/128) 158 256 (2919455/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp91 : (((17:ℕ)):ℝ)^(-((157/256):ℝ)) ≤ (1475975/8388608) :=
  rpow_hi 17 (by norm_num) (157/256) 157 256 (1475975/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp92 : (704565/4194304) ≤ (((18:ℕ)):ℝ)^(-((79/128):ℝ)) :=
  rpow_lo 18 (by norm_num) (79/128) 158 256 (704565/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp93 : (((18:ℕ)):ℝ)^(-((157/256):ℝ)) ≤ (2850265/16777216) :=
  rpow_hi 18 (by norm_num) (157/256) 157 256 (2850265/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp94 : (2725767/16777216) ≤ (((19:ℕ)):ℝ)^(-((79/128):ℝ)) :=
  rpow_lo 19 (by norm_num) (79/128) 158 256 (2725767/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp95 : (((19:ℕ)):ℝ)^(-((157/256):ℝ)) ≤ (344663/2097152) :=
  rpow_hi 19 (by norm_num) (157/256) 157 256 (344663/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp96 : (660207/4194304) ≤ (((20:ℕ)):ℝ)^(-((79/128):ℝ)) :=
  rpow_lo 20 (by norm_num) (79/128) 158 256 (660207/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp97 : (((20:ℕ)):ℝ)^(-((157/256):ℝ)) ≤ (2671917/16777216) :=
  rpow_hi 20 (by norm_num) (157/256) 157 256 (2671917/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt98 : ((-9619172593/10000000000) ≤ Real.cos (7001/2048) ∧ Real.cos (7001/2048) ≤ (-601198287/625000000)) ∧ ((-2733407881/10000000000) ≤ Real.sin (7001/2048) ∧ Real.sin (7001/2048) ≤ (-68335197/250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt99 : ((-9457029491/10000000000) ≤ Real.cos (1439/512) ∧ Real.cos (1439/512) ≤ (-945702949/1000000000)) ∧ ((1625161009/5000000000) ≤ Real.sin (1439/512) ∧ Real.sin (1439/512) ≤ (3250322019/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt100 : ((425161067/500000000) ≤ Real.cos (1135/2048) ∧ Real.cos (1135/2048) ≤ (8503221341/10000000000)) ∧ ((5262625469/10000000000) ≤ Real.sin (1135/2048) ∧ Real.sin (1135/2048) ≤ (526262547/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt101 : ((-8599352951/10000000000) ≤ Real.cos (7531/2048) ∧ Real.cos (7531/2048) ≤ (-171987059/200000000)) ∧ ((-5104030647/10000000000) ≤ Real.sin (7531/2048) ∧ Real.sin (7531/2048) ≤ (-2552015323/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt102 : ((9985325469/10000000000) ≤ Real.cos (12757/2048) ∧ Real.cos (12757/2048) ≤ (998532547/1000000000)) ∧ ((-108309791/2000000000) ≤ Real.sin (12757/2048) ∧ Real.sin (12757/2048) ≤ (-270774477/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt103 : ((-507877699/1000000000) ≤ Real.cos (1077/512) ∧ Real.cos (1077/512) ≤ (-5078776989/10000000000)) ∧ ((4307145931/5000000000) ≤ Real.sin (1077/512) ∧ Real.sin (1077/512) ≤ (8614291863/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt104 : ((-3370452587/5000000000) ≤ Real.cos (1017/256) ∧ Real.cos (1017/256) ≤ (-6740905173/10000000000)) ∧ ((-7386487491/10000000000) ≤ Real.sin (1017/256) ∧ Real.sin (1017/256) ≤ (-738648749/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt105 : ((1577416271/2000000000) ≤ Real.cos (1439/256) ∧ Real.cos (1439/256) ≤ (1971770339/2500000000)) ∧ ((-6147678237/10000000000) ≤ Real.sin (1439/256) ∧ Real.sin (1439/256) ≤ (-1536919559/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt106 : ((3438427811/5000000000) ≤ Real.cos (13/16) ∧ Real.cos (13/16) ≤ (6876855623/10000000000)) ∧ ((907510819/1250000000) ≤ Real.sin (13/16) ∧ Real.sin (13/16) ≤ (7260086553/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt107 : ((-5444120667/10000000000) ≤ Real.cos (1099/512) ∧ Real.cos (1099/512) ≤ (-2722060333/5000000000)) ∧ ((1048522399/1250000000) ≤ Real.sin (1099/512) ∧ Real.sin (1099/512) ≤ (8388179193/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt108 : ((-4876022121/5000000000) ≤ Real.cos (6891/2048) ∧ Real.cos (6891/2048) ≤ (-9752044241/10000000000)) ∧ ((-276632459/1250000000) ≤ Real.sin (6891/2048) ∧ Real.sin (6891/2048) ≤ (-2213059671/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt109 : ((-1127838423/5000000000) ≤ Real.cos (9185/2048) ∧ Real.cos (9185/2048) ≤ (-451135369/2000000000)) ∧ ((-974227499/1000000000) ≤ Real.sin (9185/2048) ∧ Real.sin (9185/2048) ≤ (-9742274989/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt110 : ((7240000567/10000000000) ≤ Real.cos (11309/2048) ∧ Real.cos (11309/2048) ≤ (905000071/1250000000)) ∧ ((-1379599823/2000000000) ≤ Real.sin (11309/2048) ∧ Real.sin (11309/2048) ≤ (-3448999557/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt111 : ((1958288793/2000000000) ≤ Real.cos (419/2048) ∧ Real.cos (419/2048) ≤ (4895721983/5000000000)) ∧ ((507913937/2500000000) ≤ Real.sin (419/2048) ∧ Real.sin (419/2048) ≤ (2031655749/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt112 : ((2232662073/5000000000) ≤ Real.cos (2269/2048) ∧ Real.cos (2269/2048) ≤ (4465324147/10000000000)) ∧ ((8947674573/10000000000) ≤ Real.sin (2269/2048) ∧ Real.sin (2269/2048) ≤ (4473837287/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt113 : ((-1881255093/5000000000) ≤ Real.cos (4007/2048) ∧ Real.cos (4007/2048) ≤ (-752502037/2000000000)) ∧ ((9265177661/10000000000) ≤ Real.sin (4007/2048) ∧ Real.sin (4007/2048) ≤ (4632588831/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt114 : ((-9267063939/10000000000) ≤ Real.cos (5645/2048) ∧ Real.cos (5645/2048) ≤ (-4633531969/5000000000)) ∧ ((1878930943/5000000000) ≤ Real.sin (5645/2048) ∧ Real.sin (5645/2048) ≤ (3757861887/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt115 : ((-372700343/400000000) ≤ Real.cos (7195/2048) ∧ Real.cos (7195/2048) ≤ (-4658754287/5000000000)) ∧ ((-907745627/2500000000) ≤ Real.sin (7195/2048) ∧ Real.sin (7195/2048) ≤ (-3630982507/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt116 : ((-925231997/2000000000) ≤ Real.cos (4333/1024) ∧ Real.cos (4333/1024) ≤ (-289134999/625000000)) ∧ ((-4432793809/5000000000) ≤ Real.sin (4333/1024) ∧ Real.sin (4333/1024) ≤ (-8865587617/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt117 : ((500773031/2500000000) ≤ Real.cos (629/128) ∧ Real.cos (629/128) ≤ (16024737/80000000)) ∧ ((-4898663643/5000000000) ≤ Real.sin (629/128) ∧ Real.sin (629/128) ≤ (-1959465457/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt118 : ((7532837443/10000000000) ≤ Real.cos (5699/1024) ∧ Real.cos (5699/1024) ≤ (1883209361/2500000000)) ∧ ((-6576956747/10000000000) ≤ Real.sin (5699/1024) ∧ Real.sin (5699/1024) ≤ (-3288478373/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp119 : (1260105/8388608) ≤ (((22:ℕ)):ℝ)^(-((157/256):ℝ)) :=
  rpow_lo 22 (by norm_num) (157/256) 157 256 (1260105/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp120 : (((22:ℕ)):ℝ)^(-((39/64):ℝ)) ≤ (1275415/8388608) :=
  rpow_hi 22 (by norm_num) (39/64) 156 256 (1275415/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp121 : (1281245/8388608) ≤ (((21:ℕ)):ℝ)^(-((79/128):ℝ)) :=
  rpow_lo 21 (by norm_num) (79/128) 158 256 (1281245/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp122 : (((21:ℕ)):ℝ)^(-((157/256):ℝ)) ≤ (20259/131072) :=
  rpow_hi 21 (by norm_num) (157/256) 157 256 (20259/131072) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp123 : (10908171/16777216) ≤ (((2:ℕ)):ℝ)^(-((159/256):ℝ)) :=
  rpow_lo 2 (by norm_num) (159/256) 159 256 (10908171/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp124 : (((2:ℕ)):ℝ)^(-((79/128):ℝ)) ≤ (10937751/16777216) :=
  rpow_hi 2 (by norm_num) (79/128) 158 256 (10937751/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp125 : (8281/16384) ≤ (((3:ℕ)):ℝ)^(-((159/256):ℝ)) :=
  rpow_lo 3 (by norm_num) (159/256) 159 256 (8281/16384) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp126 : (((3:ℕ)):ℝ)^(-((79/128):ℝ)) ≤ (4258109/8388608) :=
  rpow_hi 3 (by norm_num) (79/128) 158 256 (4258109/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp127 : (3546125/8388608) ≤ (((4:ℕ)):ℝ)^(-((159/256):ℝ)) :=
  rpow_lo 4 (by norm_num) (159/256) 159 256 (3546125/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp128 : (((4:ℕ)):ℝ)^(-((79/128):ℝ)) ≤ (7130765/16777216) :=
  rpow_hi 4 (by norm_num) (79/128) 158 256 (7130765/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp129 : (6174387/16777216) ≤ (((5:ℕ)):ℝ)^(-((159/256):ℝ)) :=
  rpow_lo 5 (by norm_num) (159/256) 159 256 (6174387/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp130 : (((5:ℕ)):ℝ)^(-((79/128):ℝ)) ≤ (6213331/16777216) :=
  rpow_hi 5 (by norm_num) (79/128) 158 256 (6213331/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp131 : (5513341/16777216) ≤ (((6:ℕ)):ℝ)^(-((159/256):ℝ)) :=
  rpow_lo 6 (by norm_num) (159/256) 159 256 (5513341/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp132 : (((6:ℕ)):ℝ)^(-((79/128):ℝ)) ≤ (5552069/16777216) :=
  rpow_hi 6 (by norm_num) (79/128) 158 256 (5552069/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp133 : (1252491/4194304) ≤ (((7:ℕ)):ℝ)^(-((159/256):ℝ)) :=
  rpow_lo 7 (by norm_num) (159/256) 159 256 (1252491/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp134 : (((7:ℕ)):ℝ)^(-((79/128):ℝ)) ≤ (5048195/16777216) :=
  rpow_hi 7 (by norm_num) (79/128) 158 256 (5048195/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp135 : (4611223/16777216) ≤ (((8:ℕ)):ℝ)^(-((159/256):ℝ)) :=
  rpow_lo 8 (by norm_num) (159/256) 159 256 (4611223/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp136 : (((8:ℕ)):ℝ)^(-((79/128):ℝ)) ≤ (4648837/16777216) :=
  rpow_hi 8 (by norm_num) (79/128) 158 256 (4648837/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp137 : (4285935/16777216) ≤ (((9:ℕ)):ℝ)^(-((159/256):ℝ)) :=
  rpow_lo 9 (by norm_num) (159/256) 159 256 (4285935/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp138 : (((9:ℕ)):ℝ)^(-((79/128):ℝ)) ≤ (1080721/4194304) :=
  rpow_hi 9 (by norm_num) (79/128) 158 256 (1080721/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp139 : (250903/1048576) ≤ (((10:ℕ)):ℝ)^(-((159/256):ℝ)) :=
  rpow_lo 10 (by norm_num) (159/256) 159 256 (250903/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp140 : (((10:ℕ)):ℝ)^(-((79/128):ℝ)) ≤ (1012681/4194304) :=
  rpow_hi 10 (by norm_num) (79/128) 158 256 (1012681/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp141 : (472963/2097152) ≤ (((11:ℕ)):ℝ)^(-((159/256):ℝ)) :=
  rpow_lo 11 (by norm_num) (159/256) 159 256 (472963/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp142 : (((11:ℕ)):ℝ)^(-((79/128):ℝ)) ≤ (954829/4194304) :=
  rpow_hi 11 (by norm_num) (79/128) 158 256 (954829/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp143 : (3584651/16777216) ≤ (((12:ℕ)):ℝ)^(-((159/256):ℝ)) :=
  rpow_lo 12 (by norm_num) (159/256) 159 256 (3584651/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp144 : (((12:ℕ)):ℝ)^(-((79/128):ℝ)) ≤ (904905/4194304) :=
  rpow_hi 12 (by norm_num) (79/128) 158 256 (904905/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp145 : (3410801/16777216) ≤ (((13:ℕ)):ℝ)^(-((159/256):ℝ)) :=
  rpow_lo 13 (by norm_num) (159/256) 159 256 (3410801/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp146 : (((13:ℕ)):ℝ)^(-((79/128):ℝ)) ≤ (3445151/16777216) :=
  rpow_hi 13 (by norm_num) (79/128) 158 256 (3445151/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp147 : (1628683/8388608) ≤ (((14:ℕ)):ℝ)^(-((159/256):ℝ)) :=
  rpow_lo 14 (by norm_num) (159/256) 159 256 (1628683/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp148 : (((14:ℕ)):ℝ)^(-((79/128):ℝ)) ≤ (3291125/16777216) :=
  rpow_hi 14 (by norm_num) (79/128) 158 256 (3291125/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp149 : (3120733/16777216) ≤ (((15:ℕ)):ℝ)^(-((159/256):ℝ)) :=
  rpow_lo 15 (by norm_num) (159/256) 159 256 (3120733/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp150 : (((15:ℕ)):ℝ)^(-((79/128):ℝ)) ≤ (3153925/16777216) :=
  rpow_hi 15 (by norm_num) (79/128) 158 256 (3153925/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp151 : (1499057/8388608) ≤ (((16:ℕ)):ℝ)^(-((159/256):ℝ)) :=
  rpow_lo 16 (by norm_num) (159/256) 159 256 (1499057/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp152 : (((16:ℕ)):ℝ)^(-((79/128):ℝ)) ≤ (1515383/8388608) :=
  rpow_hi 16 (by norm_num) (79/128) 158 256 (1515383/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp153 : (2887323/16777216) ≤ (((17:ℕ)):ℝ)^(-((159/256):ℝ)) :=
  rpow_lo 17 (by norm_num) (159/256) 159 256 (2887323/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp154 : (((17:ℕ)):ℝ)^(-((79/128):ℝ)) ≤ (729865/4194304) :=
  rpow_hi 17 (by norm_num) (79/128) 158 256 (729865/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp155 : (2786619/16777216) ≤ (((18:ℕ)):ℝ)^(-((159/256):ℝ)) :=
  rpow_lo 18 (by norm_num) (159/256) 159 256 (2786619/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp156 : (((18:ℕ)):ℝ)^(-((79/128):ℝ)) ≤ (2818265/16777216) :=
  rpow_hi 18 (by norm_num) (79/128) 158 256 (2818265/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp157 : (673649/4194304) ≤ (((19:ℕ)):ℝ)^(-((159/256):ℝ)) :=
  rpow_lo 19 (by norm_num) (159/256) 159 256 (673649/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp158 : (((19:ℕ)):ℝ)^(-((79/128):ℝ)) ≤ (681443/4194304) :=
  rpow_hi 19 (by norm_num) (79/128) 158 256 (681443/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp159 : (2719669/4194304) ≤ (((2:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 2 (by norm_num) (5/8) 160 256 (2719669/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp160 : (((2:ℕ)):ℝ)^(-((159/256):ℝ)) ≤ (681761/1048576) :=
  rpow_hi 2 (by norm_num) (159/256) 159 256 (681761/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp161 : (8443431/16777216) ≤ (((3:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 3 (by norm_num) (5/8) 160 256 (8443431/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp162 : (((3:ℕ)):ℝ)^(-((159/256):ℝ)) ≤ (8479749/16777216) :=
  rpow_hi 3 (by norm_num) (159/256) 159 256 (8479749/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp163 : (1763487/4194304) ≤ (((4:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 4 (by norm_num) (5/8) 160 256 (1763487/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp164 : (((4:ℕ)):ℝ)^(-((159/256):ℝ)) ≤ (7092255/16777216) :=
  rpow_hi 4 (by norm_num) (159/256) 159 256 (7092255/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp165 : (6135691/16777216) ≤ (((5:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 5 (by norm_num) (5/8) 160 256 (6135691/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp166 : (((5:ℕ)):ℝ)^(-((159/256):ℝ)) ≤ (771799/2097152) :=
  rpow_hi 5 (by norm_num) (159/256) 159 256 (771799/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp167 : (5474887/16777216) ≤ (((6:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 6 (by norm_num) (5/8) 160 256 (5474887/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp168 : (((6:ℕ)):ℝ)^(-((159/256):ℝ)) ≤ (2756673/8388608) :=
  rpow_hi 6 (by norm_num) (159/256) 159 256 (2756673/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp169 : (2486013/8388608) ≤ (((7:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 7 (by norm_num) (5/8) 160 256 (2486013/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp170 : (((7:ℕ)):ℝ)^(-((159/256):ℝ)) ≤ (5009969/16777216) :=
  rpow_hi 7 (by norm_num) (159/256) 159 256 (5009969/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp171 : (2286959/8388608) ≤ (((8:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 8 (by norm_num) (5/8) 160 256 (2286959/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp172 : (((8:ℕ)):ℝ)^(-((159/256):ℝ)) ≤ (1152807/4194304) :=
  rpow_hi 8 (by norm_num) (159/256) 159 256 (1152807/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp173 : (4249307/16777216) ≤ (((9:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 9 (by norm_num) (5/8) 160 256 (4249307/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp174 : (((9:ℕ)):ℝ)^(-((159/256):ℝ)) ≤ (1071485/4194304) :=
  rpow_hi 9 (by norm_num) (159/256) 159 256 (1071485/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp175 : (1989251/8388608) ≤ (((10:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 10 (by norm_num) (5/8) 160 256 (1989251/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp176 : (((10:ℕ)):ℝ)^(-((159/256):ℝ)) ≤ (4014453/16777216) :=
  rpow_hi 10 (by norm_num) (159/256) 159 256 (4014453/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp177 : (937107/4194304) ≤ (((11:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 11 (by norm_num) (5/8) 160 256 (937107/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp178 : (((11:ℕ)):ℝ)^(-((159/256):ℝ)) ≤ (3783709/16777216) :=
  rpow_hi 11 (by norm_num) (159/256) 159 256 (3783709/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp179 : (443753/2097152) ≤ (((12:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 12 (by norm_num) (5/8) 160 256 (443753/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp180 : (((12:ℕ)):ℝ)^(-((159/256):ℝ)) ≤ (224041/1048576) :=
  rpow_hi 12 (by norm_num) (159/256) 159 256 (224041/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp181 : (3376797/16777216) ≤ (((13:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 13 (by norm_num) (5/8) 160 256 (3376797/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp182 : (((13:ℕ)):ℝ)^(-((159/256):ℝ)) ≤ (1705403/8388608) :=
  rpow_hi 13 (by norm_num) (159/256) 159 256 (1705403/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp183 : (3223959/16777216) ≤ (((14:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 14 (by norm_num) (5/8) 160 256 (3223959/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp184 : (((14:ℕ)):ℝ)^(-((159/256):ℝ)) ≤ (3257371/16777216) :=
  rpow_hi 14 (by norm_num) (159/256) 159 256 (3257371/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp185 : (3087895/16777216) ≤ (((15:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 15 (by norm_num) (5/8) 160 256 (3087895/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp186 : (((15:ℕ)):ℝ)^(-((159/256):ℝ)) ≤ (1560369/8388608) :=
  rpow_hi 15 (by norm_num) (159/256) 159 256 (1560369/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp187 : (1482909/8388608) ≤ (((16:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 16 (by norm_num) (5/8) 160 256 (1482909/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp188 : (((16:ℕ)):ℝ)^(-((159/256):ℝ)) ≤ (2998119/16777216) :=
  rpow_hi 16 (by norm_num) (159/256) 159 256 (2998119/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp189 : (2855545/16777216) ≤ (((17:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 17 (by norm_num) (5/8) 160 256 (2855545/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp190 : (((17:ℕ)):ℝ)^(-((159/256):ℝ)) ≤ (90229/524288) :=
  rpow_hi 17 (by norm_num) (159/256) 159 256 (90229/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp191 : (1377667/8388608) ≤ (((18:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 18 (by norm_num) (5/8) 160 256 (1377667/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp192 : (((18:ℕ)):ℝ)^(-((159/256):ℝ)) ≤ (43541/262144) :=
  rpow_hi 18 (by norm_num) (159/256) 159 256 (43541/262144) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp193 : (2663781/16777216) ≤ (((19:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 19 (by norm_num) (5/8) 160 256 (2663781/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp194 : (((19:ℕ)):ℝ)^(-((159/256):ℝ)) ≤ (2694601/16777216) :=
  rpow_hi 19 (by norm_num) (159/256) 159 256 (2694601/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp195 : (326263/2097152) ≤ (((20:ℕ)):ℝ)^(-((159/256):ℝ)) :=
  rpow_lo 20 (by norm_num) (159/256) 159 256 (326263/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp196 : (((20:ℕ)):ℝ)^(-((79/128):ℝ)) ≤ (2640833/16777216) :=
  rpow_hi 20 (by norm_num) (79/128) 158 256 (2640833/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt197 : ((-4952668733/5000000000) ≤ Real.cos (1679/512) ∧ Real.cos (1679/512) ≤ (-1981067493/2000000000)) ∧ ((-1372694323/10000000000) ≤ Real.sin (1679/512) ∧ Real.sin (1679/512) ≤ (-686347161/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp198 : (10761491/16777216) ≤ (((2:ℕ)):ℝ)^(-((41/64):ℝ)) :=
  rpow_lo 2 (by norm_num) (41/64) 41 64 (10761491/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp199 : (((2:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (10878681/16777216) :=
  rpow_hi 2 (by norm_num) (5/8) 40 64 (10878681/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt200 : ((-2129022723/2500000000) ≤ Real.cos (663/256) ∧ Real.cos (663/256) ≤ (-8516090891/10000000000)) ∧ ((131044353/250000000) ≤ Real.sin (663/256) ∧ Real.sin (663/256) ≤ (5241774121/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp201 : (4149865/8388608) ≤ (((3:ℕ)):ℝ)^(-((41/64):ℝ)) :=
  rpow_lo 3 (by norm_num) (41/64) 41 64 (4149865/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp202 : (((3:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (2110859/4194304) :=
  rpow_hi 3 (by norm_num) (5/8) 40 64 (2110859/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt203 : ((9623190511/10000000000) ≤ Real.cos (141/512) ∧ Real.cos (141/512) ≤ (601449407/625000000)) ∧ ((543845727/2000000000) ≤ Real.sin (141/512) ∧ Real.sin (141/512) ≤ (679807159/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp204 : (1725699/4194304) ≤ (((4:ℕ)):ℝ)^(-((41/64):ℝ)) :=
  rpow_lo 4 (by norm_num) (41/64) 41 64 (1725699/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp205 : (((4:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (7053953/16777216) :=
  rpow_hi 4 (by norm_num) (5/8) 40 64 (7053953/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt206 : ((-9776282443/10000000000) ≤ Real.cos (1717/512) ∧ Real.cos (1717/512) ≤ (-4888141221/5000000000)) ∧ ((-525850597/2500000000) ≤ Real.sin (1717/512) ∧ Real.sin (1717/512) ≤ (-2103402387/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp207 : (2991659/8388608) ≤ (((5:ℕ)):ℝ)^(-((41/64):ℝ)) :=
  rpow_lo 5 (by norm_num) (41/64) 41 64 (2991659/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp208 : (((5:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (383481/1048576) :=
  rpow_hi 5 (by norm_num) (5/8) 40 64 (383481/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt209 : ((9155010773/10000000000) ≤ Real.cos (3005/512) ∧ Real.cos (3005/512) ≤ (4577505387/5000000000)) ∧ ((-4023155197/10000000000) ≤ Real.sin (3005/512) ∧ Real.sin (3005/512) ≤ (-1005788799/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp210 : (665467/2097152) ≤ (((6:ℕ)):ℝ)^(-((41/64):ℝ)) :=
  rpow_lo 6 (by norm_num) (41/64) 41 64 (665467/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp211 : (((6:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (1368723/4194304) :=
  rpow_hi 6 (by norm_num) (5/8) 40 64 (1368723/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt212 : ((-1411332377/10000000000) ≤ Real.cos (3507/2048) ∧ Real.cos (3507/2048) ≤ (-176416547/1250000000)) ∧ ((4949953053/5000000000) ≤ Real.sin (3507/2048) ∧ Real.sin (3507/2048) ≤ (9899906107/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp213 : (4823127/16777216) ≤ (((7:ℕ)):ℝ)^(-((41/64):ℝ)) :=
  rpow_lo 7 (by norm_num) (41/64) 41 64 (4823127/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp214 : (((7:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (4972031/16777216) :=
  rpow_hi 7 (by norm_num) (5/8) 40 64 (4972031/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt215 : ((-9158827981/10000000000) ≤ Real.cos (455/128) ∧ Real.cos (455/128) ≤ (-457941399/500000000)) ∧ ((-2007228813/5000000000) ≤ Real.sin (455/128) ∧ Real.sin (455/128) ≤ (-32115661/80000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp216 : (2213847/8388608) ≤ (((8:ℕ)):ℝ)^(-((41/64):ℝ)) :=
  rpow_lo 8 (by norm_num) (41/64) 41 64 (2213847/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp217 : (((8:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (4573923/16777216) :=
  rpow_hi 8 (by norm_num) (5/8) 40 64 (4573923/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt218 : ((4500400959/10000000000) ≤ Real.cos (10607/2048) ∧ Real.cos (10607/2048) ≤ (14063753/31250000)) ∧ ((-4465041747/5000000000) ≤ Real.sin (10607/2048) ∧ Real.sin (10607/2048) ≤ (-8930083493/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp219 : (4105897/16777216) ≤ (((9:ℕ)):ℝ)^(-((41/64):ℝ)) :=
  rpow_lo 9 (by norm_num) (41/64) 41 64 (4105897/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp220 : (((9:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (132791/524288) :=
  rpow_hi 9 (by norm_num) (5/8) 40 64 (132791/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt221 : ((9174869/9765625) ≤ Real.cos (179/512) ∧ Real.cos (179/512) ≤ (9395065857/10000000000)) ∧ ((856327097/2500000000) ≤ Real.sin (179/512) ∧ Real.sin (179/512) ≤ (3425308389/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp222 : (959477/4194304) ≤ (((10:ℕ)):ℝ)^(-((41/64):ℝ)) :=
  rpow_lo 10 (by norm_num) (41/64) 41 64 (959477/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp223 : (((10:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (3978507/16777216) :=
  rpow_hi 10 (by norm_num) (5/8) 40 64 (3978507/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt224 : ((-468085831/5000000000) ≤ Real.cos (3409/2048) ∧ Real.cos (3409/2048) ≤ (-936171661/10000000000)) ∧ ((4978041347/5000000000) ≤ Real.sin (3409/2048) ∧ Real.sin (3409/2048) ≤ (1991216539/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp225 : (451323/2097152) ≤ (((11:ℕ)):ℝ)^(-((41/64):ℝ)) :=
  rpow_lo 11 (by norm_num) (41/64) 41 64 (451323/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp226 : (((11:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (3748433/16777216) :=
  rpow_hi 11 (by norm_num) (5/8) 40 64 (3748433/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt227 : ((-1923844259/2000000000) ≤ Real.cos (5867/2048) ∧ Real.cos (5867/2048) ≤ (-4809610647/5000000000)) ∧ ((2733236487/10000000000) ≤ Real.sin (5867/2048) ∧ Real.sin (5867/2048) ≤ (341654561/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp228 : (1707415/8388608) ≤ (((12:ℕ)):ℝ)^(-((41/64):ℝ)) :=
  rpow_lo 12 (by norm_num) (41/64) 41 64 (1707415/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp229 : (((12:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (3550029/16777216) :=
  rpow_hi 12 (by norm_num) (5/8) 40 64 (3550029/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt230 : ((-4946088211/5000000000) ≤ Real.cos (6735/2048) ∧ Real.cos (6735/2048) ≤ (-9892176421/10000000000)) ∧ ((-5720817/39062500) ≤ Real.sin (6735/2048) ∧ Real.sin (6735/2048) ≤ (-1464529151/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt231 : ((-4294729493/5000000000) ≤ Real.cos (5333/2048) ∧ Real.cos (5333/2048) ≤ (-1717891797/2000000000)) ∧ ((2560331733/5000000000) ≤ Real.sin (5333/2048) ∧ Real.sin (5333/2048) ≤ (5120663467/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt232 : ((1196562007/1250000000) ≤ Real.cos (601/2048) ∧ Real.cos (601/2048) ≤ (9572496057/10000000000)) ∧ ((180789493/625000000) ≤ Real.sin (601/2048) ∧ Real.sin (601/2048) ≤ (2892631889/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt233 : ((-486441973/500000000) ≤ Real.cos (27/8) ∧ Real.cos (27/8) ≤ (-9728839459/10000000000)) ∧ ((-3700701/16000000) ≤ Real.sin (27/8) ∧ Real.sin (27/8) ≤ (-578234531/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt234 : ((9246780457/10000000000) ≤ Real.cos (3017/512) ∧ Real.cos (3017/512) ≤ (4623390229/5000000000)) ∧ ((-1903749667/5000000000) ≤ Real.sin (3017/512) ∧ Real.sin (3017/512) ≤ (-3807499333/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt235 : ((-831107633/5000000000) ≤ Real.cos (3559/2048) ∧ Real.cos (3559/2048) ≤ (-332443053/2000000000)) ∧ ((4930442181/5000000000) ≤ Real.sin (3559/2048) ∧ Real.sin (3559/2048) ≤ (9860884363/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt236 : ((-9045647607/10000000000) ≤ Real.cos (917/256) ∧ Real.cos (917/256) ≤ (-4522823803/5000000000)) ∧ ((-85267249/200000000) ≤ Real.sin (917/256) ∧ Real.sin (917/256) ≤ (-4263362449/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt237 : ((95201117/200000000) ≤ Real.cos (10667/2048) ∧ Real.cos (10667/2048) ≤ (4760055851/10000000000)) ∧ ((-1099302821/1250000000) ≤ Real.sin (10667/2048) ∧ Real.sin (10667/2048) ≤ (-8794422567/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt238 : ((2321770241/2500000000) ≤ Real.cos (389/1024) ∧ Real.cos (389/1024) ≤ (1857416193/2000000000)) ∧ ((3708116389/10000000000) ≤ Real.sin (389/1024) ∧ Real.sin (389/1024) ≤ (370811639/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt239 : ((-250327219/2000000000) ≤ Real.cos (1737/1024) ∧ Real.cos (1737/1024) ≤ (-625818047/5000000000)) ∧ ((198427223/200000000) ≤ Real.sin (1737/1024) ∧ Real.sin (1737/1024) ≤ (9921361151/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt240 : ((-9704654757/10000000000) ≤ Real.cos (5935/2048) ∧ Real.cos (5935/2048) ≤ (-2426163689/2500000000)) ∧ ((96496019/400000000) ≤ Real.sin (5935/2048) ∧ Real.sin (5935/2048) ≤ (603100119/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt241 : ((-6514236241/10000000000) ≤ Real.cos (4099/1024) ∧ Real.cos (4099/1024) ≤ (-81427953/125000000)) ∧ ((-7587142163/10000000000) ≤ Real.sin (4099/1024) ∧ Real.sin (4099/1024) ≤ (-3793571081/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp242 : (811035/4194304) ≤ (((13:ℕ)):ℝ)^(-((41/64):ℝ)) :=
  rpow_lo 13 (by norm_num) (41/64) 41 64 (811035/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp243 : (((13:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (1688401/8388608) :=
  rpow_hi 13 (by norm_num) (5/8) 40 64 (1688401/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile0 (σ t : ℝ) (h1 : (39/64) ≤ σ) (h2 : σ ≤ (157/256)) (h3 : (28645/2048) ≤ t) (h4 : t ≤ (57317/4096)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (28645/2048) ≤ t ∧ t ≤ (57317/4096) := ⟨h3, h4⟩
  have hM : (-25/64) ≤ σ - 1 ∧ σ - 1 ≤ (-99/256) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (5483701/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5498571/8388608) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2r : (1985520098711295603/204800000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (19864558474102661189/2048000000000000000) := imul_nn (1985520098711295603/204800000000000000) (19864558474102661189/2048000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (447183/131072) (447793/131072) hx2r (by norm_num)
  have hd2 := dtrig _ (437/128) (305/131072) (by norm_num) hx2
  have hc2r : (-4818676919/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9624803521/10000000000) := cos_encl2 _ (437/128) (isub (-4818676919/5000000000) (-9624803521/10000000000) (imul_py (-4815545859/5000000000) (-9631065641/10000000000) pt0.1 hd2.1 (by norm_num)) (imul_nx (-156553/250000000) (156553/250000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-1356760543/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-533738273/2000000000) := sin_encl2 _ (437/128) (iadd (-1356760543/5000000000) (-533738273/2000000000) (imul_py (-2691109869/10000000000) (-1345551291/5000000000) pt0.2 hd2.1 (by norm_num)) (imul_nx (-22411217/10000000000) (22411217/10000000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-4818676919/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-9624803521/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-1356760543/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-533738273/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-126341997/200000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-251672481/400000000) := imul_px (-126341997/200000000) (-251672481/400000000) hp2 hc2 (by norm_num)
  have hi2 : (-1778660817/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-872272581/5000000000) := imul_px (-1778660817/10000000000) (-872272581/5000000000) hp2 hs2 (by norm_num)
  have hS2 : (73658003/200000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (148327519/400000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-1778660817/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-872272581/5000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (4276419/8388608) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4294813/8388608) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3r : (3146974900887131381/204800000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (62969160549641015683/4096000000000000000) := imul_nn (3146974900887131381/204800000000000000) (62969160549641015683/4096000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (1467735/524288) (1471657/524288) hx3r (by norm_num)
  have hd3 := dtrig _ (5741/2048) (1961/524288) (by norm_num) hx3
  have hc3r : (-4722692969/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9420488033/10000000000) := cos_encl2 _ (5741/2048) (isub (-4722692969/5000000000) (-9420488033/10000000000) (imul_py (-4716484989/5000000000) (-9432903993/10000000000) pt3.1 hd3.1 (by norm_num)) (imul_px (-310399/250000000) (310399/250000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (51315533/156250000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (3354781811/10000000000) := sin_encl2 _ (5741/2048) (iadd (51315533/156250000) (3354781811/10000000000) (imul_nn (3319476351/10000000000) (829874893/2500000000) pt3.2 hd3.1 (by norm_num)) (imul_nx (-35282239/10000000000) (35282239/10000000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-4722692969/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-9420488033/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (51315533/156250000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (3354781811/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-4835863867/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-1200614989/2500000000) := imul_px (-4835863867/10000000000) (-1200614989/2500000000) hp3 hc3 (by norm_num)
  have hi3 : (1674245607/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (1717586581/10000000000) := imul_nn (1674245607/10000000000) (1717586581/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (-1152963717/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-1094271981/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (-10441521/1000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (-26958581/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (896185/2097152) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (3604207/8388608) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4r : (3971040197425255191/204800000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (3972911694817987363/204800000000000000) := imul_nn (3971040197425255191/204800000000000000) (3972911694817987363/204800000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (566531/1048576) (576253/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (279/512) (4861/1048576) (by norm_num) hx4
  have hc4r : (8527556219/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (8575707681/10000000000) := cos_encl2 _ (279/512) (isub (8527556219/10000000000) (8575707681/10000000000) (imul_nn (2137896501/2500000000) (1068959737/1250000000) pt6.1 hd4.1 (by norm_num)) (imul_px (-4805957/2000000000) (4805957/2000000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (128595329/250000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (326447299/625000000) := sin_encl2 _ (279/512) (iadd (128595329/250000000) (326447299/625000000) (imul_nn (2591728561/5000000000) (2591756411/5000000000) pt6.2 hd4.1 (by norm_num)) (imul_px (-19821981/5000000000) (19821981/5000000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (8527556219/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (8575707681/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (128595329/250000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (326447299/625000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (3644117341/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (1842297653/5000000000) := imul_nn (3644117341/10000000000) (1842297653/5000000000) hp4 hc4 (by norm_num)
  have hi4 : (13738299/62500000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (1122077599/5000000000) := imul_nn (13738299/62500000) (1122077599/5000000000) hp4 hs4 (by norm_num)
  have hS4 : (311394203/1250000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (103612933/400000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (209371263/1000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (2217196617/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (195391/524288) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (6291949/16777216) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5r : (9220469800329613743/409600000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (9224815282703632183/409600000000000000) := imul_nn (9220469800329613743/409600000000000000) (9224815282703632183/409600000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (959719/262144) (962585/262144) hx5r (by norm_num)
  have hd5 := dtrig _ (7509/2048) (1433/262144) (by norm_num) hx5
  have hc5r : (-8681078613/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4313080241/5000000000) := cos_encl2 _ (7509/2048) (isub (-8681078613/10000000000) (-4313080241/5000000000) (imul_py (-2163421049/2500000000) (-8653554899/10000000000) pt9.1 hd5.1 (by norm_num)) (imul_nx (-27394417/10000000000) (27394417/10000000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-1011733421/2000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-496398217/1000000000) := sin_encl2 _ (7509/2048) (iadd (-1011733421/2000000000) (-496398217/1000000000) (imul_py (-1252840519/2500000000) (-5011287199/10000000000) pt9.2 hd5.1 (by norm_num)) (imul_nx (-47305029/10000000000) (47305029/10000000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-8681078613/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-4313080241/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-1011733421/2000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-496398217/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-130226383/400000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-3214786763/10000000000) := imul_px (-130226383/400000000) (-3214786763/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (-948574407/5000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-1849970703/10000000000) := imul_px (-948574407/5000000000) (-1849970703/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (-764505951/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-312231719/5000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (24570477/1250000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (183612957/5000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (1397765/4194304) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (2815167/8388608) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6r : (10264989999202176209/409600000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (20539655499559088113/819200000000000000) := imul_nn (10264989999202176209/409600000000000000) (20539655499559088113/819200000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (1628255/262144) (1631393/262144) hx6r (by norm_num)
  have hd6 := dtrig _ (12733/2048) (1569/262144) (by norm_num) hx6
  have hc6r : (9974173537/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (199644703/200000000) := cos_encl2 _ (12733/2048) (isub (9974173537/10000000000) (199644703/200000000) (imul_nn (9978114979/10000000000) (2494573427/2500000000) pt12.1 hd6.1 (by norm_num)) (imul_nx (-1970721/5000000000) (1970721/5000000000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-179561827/2500000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-119758029/2000000000) := sin_encl2 _ (12733/2048) (iadd (-179561827/2500000000) (-119758029/2000000000) (imul_py (-5268197/80000000) (-164628207/2500000000) pt12.2 hd6.1 (by norm_num)) (imul_px (-59722683/10000000000) (59722683/10000000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (9974173537/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (199644703/200000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-179561827/2500000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-119758029/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (1661962351/5000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (3349978803/10000000000) := imul_nn (1661962351/5000000000) (3349978803/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (-241039529/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-199548699/10000000000) := imul_px (-241039529/10000000000) (-199548699/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (2559418751/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (545103073/2000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (-44475713/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (33535443/2000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (5086709/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (5125527/16777216) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7r : (11148119243932537291/409600000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (27883433003363611167/1024000000000000000) := imul_nn (11148119243932537291/409600000000000000) (27883433003363611167/1024000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (2185593/1048576) (2199175/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (2141/1024) (6791/1048576) (by norm_num) hx7
  have hc7r : (-251260611/500000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4912702629/10000000000) := cos_encl2 _ (2141/1024) (isub (-251260611/500000000) (-4912702629/10000000000) (imul_py (-496900953/1000000000) (-4968905319/10000000000) pt15.1 hd7.1 (by norm_num)) (imul_px (-5620269/1000000000) (5620269/1000000000) pt15.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (8645709313/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (54439087/62500000) := sin_encl2 _ (2141/1024) (iadd (8645709313/10000000000) (54439087/62500000) (imul_nn (4338945309/5000000000) (1735614523/2000000000) pt15.2 hd7.1 (by norm_num)) (imul_nx (-6436261/2000000000) (6436261/2000000000) pt15.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-251260611/500000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-4912702629/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (8645709313/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (54439087/62500000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-767614273/5000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-297897919/2000000000) := imul_px (-767614273/5000000000) (-297897919/2000000000) hp7 hc7 (by norm_num)
  have hi7 : (655326357/2500000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (2661028007/10000000000) := imul_nn (655326357/2500000000) (2661028007/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (204838041/2000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (123602577/1000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (515365943/2000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (1414352611/5000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (4686747/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (4724977/16777216) := rpow_mid 8 (by norm_num) rp19 rp20 h1 h2
  have hx8r : (11913120592278423829/409600000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (119187350844514229459/4096000000000000000) := imul_nn (11913120592278423829/409600000000000000) (119187350844514229459/4096000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (1035999/262144) (1039649/262144) hx8r (by norm_num)
  have hd8 := dtrig _ (2027/512) (1825/262144) (by norm_num) hx8
  have hc8r : (-1723009047/2500000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1358063271/2000000000) := cos_encl2 _ (2027/512) (isub (-1723009047/2500000000) (-1358063271/2000000000) (imul_py (-3420629583/5000000000) (-6841093377/10000000000) pt18.1 hd8.1 (by norm_num)) (imul_nx (-25388511/5000000000) (25388511/5000000000) pt18.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-7341266851/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7245834833/10000000000) := sin_encl2 _ (2027/512) (iadd (-7341266851/10000000000) (-7245834833/10000000000) (imul_py (-3646819609/5000000000) (-3646731233/5000000000) pt18.2 hd8.1 (by norm_num)) (imul_nx (-47627633/10000000000) (47627633/10000000000) pt18.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-1723009047/2500000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-1358063271/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-7341266851/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-7245834833/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-48525203/250000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-474221927/2500000000) := imul_px (-48525203/250000000) (-474221927/2500000000) hp8 hc8 (by norm_num)
  have hi8 : (-206752521/1000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-404827531/2000000000) := imul_px (-206752521/1000000000) (-404827531/2000000000) hp8 hs8 (by norm_num)
  have hS8 : (-183363583/2000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-330430969/5000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (101860901/2000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (804567567/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (2180071/8388608) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (4397731/16777216) := rpow_mid 9 (by norm_num) rp22 rp23 h1 h2
  have hx9r : (3146974900888460509/102400000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (125938321099231191187/4096000000000000000) := imul_nn (3146974900888460509/102400000000000000) (125938321099231191187/4096000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (5870941/1048576) (5886627/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (5741/1024) (7843/1048576) (by norm_num) hx9
  have hc9r : (7749124659/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (7843026297/10000000000) := cos_encl2 _ (5741/1024) (isub (7749124659/10000000000) (7843026297/10000000000) (imul_nn (7795966437/10000000000) (7796184519/10000000000) pt21.1 hd9.1 (by norm_num)) (imul_nx (-23420889/5000000000) (23420889/5000000000) pt21.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-6320860831/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6204059909/10000000000) := sin_encl2 _ (5741/1024) (iadd (-6320860831/10000000000) (-6204059909/10000000000) (imul_py (-6262547961/10000000000) (-6262372779/10000000000) pt21.2 hd9.1 (by norm_num)) (imul_px (-5831287/1000000000) (5831287/1000000000) pt21.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (7749124659/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (7843026297/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-6320860831/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-6204059909/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (1006939527/5000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (2055854791/10000000000) := imul_nn (1006939527/5000000000) (2055854791/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (-1656856873/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-1612340341/10000000000) := imul_px (-1656856873/10000000000) (-1612340341/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (1097061139/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (1394992853/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-71722023/625000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-403886387/5000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2043659/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (1031063/4194304) := rpow_mid 10 (by norm_num) rp25 rp26 h1 h2
  have hx10r : (1319150999775752719/40960000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (65988634887595430673/2048000000000000000) := imul_nn (1319150999775752719/40960000000000000) (65988634887595430673/2048000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (413995/524288) (422101/524288) hx10r (by norm_num)
  have hd10 := dtrig _ (1633/2048) (4053/524288) (by norm_num) hx10
  have hc10r : (3465217939/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (7041270411/10000000000) := cos_encl2 _ (1633/2048) (isub (3465217939/5000000000) (7041270411/10000000000) (imul_nn (6985748773/10000000000) (1746489379/2500000000) pt24.1 hd10.1 (by norm_num)) (imul_px (-11062579/2000000000) (11062579/2000000000) pt24.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (3550473583/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (7209170631/10000000000) := sin_encl2 _ (1633/2048) (iadd (3550473583/5000000000) (7209170631/10000000000) (imul_nn (7154951999/10000000000) (3577582899/5000000000) pt24.2 hd10.1 (by norm_num)) (imul_px (-54004833/10000000000) (54004833/10000000000) pt24.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (3465217939/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (7041270411/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (3550473583/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (7209170631/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (422103633/2500000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (173091731/1000000000) := imul_nn (422103633/2500000000) (173091731/1000000000) hp10 hc10 (by norm_num)
  have hi10 : (1729955027/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (177219131/1000000000) := imul_nn (1729955027/10000000000) (177219131/1000000000) hp10 hs10 (by norm_num)
  have hS10 : (2785475671/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (3125910163/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (582402659/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (120552317/1250000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1927627/8388608) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (972885/4194304) := rpow_mid 11 (by norm_num) rp28 rp29 h1 h2
  have hx11r : (6868771008928249693/204800000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (137440163351035357371/4096000000000000000) := imul_nn (6868771008928249693/204800000000000000) (137440163351035357371/4096000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (2226033/1048576) (2242703/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (1091/512) (8335/1048576) (by norm_num) hx11
  have hc11r : (-268987037/500000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1311220931/2500000000) := cos_encl2 _ (1091/512) (isub (-268987037/500000000) (-1311220931/2500000000) (imul_py (-1328099037/2500000000) (-1328057079/2500000000) pt27.1 hd11.1 (by norm_num)) (imul_px (-4209037/625000000) (4209037/625000000) pt27.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (2107430239/2500000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (4257221883/5000000000) := sin_encl2 _ (1091/512) (iadd (2107430239/2500000000) (4257221883/5000000000) (imul_nn (2117987133/2500000000) (847221619/1000000000) pt27.2 hd11.1 (by norm_num)) (imul_nx (-5278447/1250000000) (5278447/1250000000) pt27.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-268987037/500000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-1311220931/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (2107430239/2500000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (4257221883/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-1247851627/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-75326707/625000000) := imul_px (-1247851627/10000000000) (-75326707/625000000) hp11 hc11 (by norm_num)
  have hi11 : (1937074389/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (493739523/2500000000) := imul_nn (1937074389/10000000000) (493739523/2500000000) hp11 hs11 (by norm_num)
  have hS11 : (384406011/2500000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (1920682851/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (314934631/1250000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (734844157/2500000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (3654921/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (230661/1048576) := rpow_mid 12 (by norm_num) rp31 rp32 h1 h2
  have hx12r : (14236030196630083927/409600000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (142427394445949980081/4096000000000000000) := imul_nn (14236030196630083927/409600000000000000) (142427394445949980081/4096000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (1751067/524288) (1759717/524288) hx12r (by norm_num)
  have hd12 := dtrig _ (6857/2048) (4325/524288) (by norm_num) hx12
  have hc12r : (-9804357093/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9770187773/10000000000) := cos_encl2 _ (6857/2048) (isub (-9804357093/10000000000) (-9770187773/10000000000) (imul_py (-305857467/312500000) (-4893552961/5000000000) pt30.1 hd12.1 (by norm_num)) (imul_nx (-16918149/10000000000) (16918149/10000000000) pt30.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-532900581/2500000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-394010767/2000000000) := sin_encl2 _ (6857/2048) (iadd (-532900581/2500000000) (-394010767/2000000000) (imul_py (-2050862971/10000000000) (-512698297/2500000000) pt30.2 hd12.1 (by norm_num)) (imul_nx (-80739353/10000000000) (80739353/10000000000) pt30.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-9804357093/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-9770187773/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-532900581/2500000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-394010767/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-86268723/400000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-2128438023/10000000000) := imul_px (-86268723/400000000) (-2128438023/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (-468900227/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-85835351/2000000000) := imul_px (-468900227/10000000000) (-85835351/2000000000) hp12 hs12 (by norm_num)
  have hS12 : (-619094031/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-51938793/2500000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (2050576821/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (2510199873/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (1739919/8388608) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (878721/4194304) := rpow_mid 13 (by norm_num) rp34 rp35 h1 h2
  have hx13r : (14694594868891771671/409600000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (14701520232167410031/409600000000000000) := imul_nn (14694594868891771671/409600000000000000) (14701520232167410031/409600000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (4675687/1048576) (4693913/1048576) hx13r (by norm_num)
  have hd13 := dtrig _ (4575/1024) (9113/1048576) (by norm_num) hx13
  have hc13r : (-2506154431/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-29217759/125000000) := cos_encl2 _ (4575/1024) (isub (-2506154431/10000000000) (-29217759/125000000) (imul_py (-2421833307/10000000000) (-605435461/2500000000) pt33.1 hd13.1 (by norm_num)) (imul_nx (-21080281/2500000000) (21080281/2500000000) pt33.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-972335281/1000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4840445447/5000000000) := sin_encl2 _ (4575/1024) (iadd (-972335281/1000000000) (-4840445447/5000000000) (imul_py (-4851152529/5000000000) (-4850969323/5000000000) pt33.2 hd13.1 (by norm_num)) (imul_nx (-2630969/1250000000) (2630969/1250000000) pt33.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-2506154431/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-29217759/125000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-972335281/1000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-4840445447/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-105009581/2000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-60601871/1250000000) := imul_px (-105009581/2000000000) (-60601871/1250000000) hp13 hc13 (by norm_num)
  have hi13 : (-2037075593/10000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-100397861/500000000) := imul_px (-2037075593/10000000000) (-100397861/500000000) hp13 hs13 (by norm_num)
  have hS13 : (-71508871/625000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-34628507/500000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (3375307/2500000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (502242653/10000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (3325223/16777216) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (839921/4194304) := rpow_mid 14 (by norm_num) rp37 rp38 h1 h2
  have hx14r : (188989493017005491/5120000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (18907856120201123023/512000000000000000) := imul_nn (188989493017005491/5120000000000000) (18907856120201123023/512000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (5763057/1048576) (5781519/1048576) hx14r (by norm_num)
  have hd14 := dtrig _ (5637/1024) (9231/1048576) (by norm_num) hx14
  have hc14r : (7058981451/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1436573857/2000000000) := cos_encl2 _ (5637/1024) (isub (7058981451/10000000000) (1436573857/2000000000) (imul_nn (3560393699/5000000000) (3560531669/5000000000) pt36.1 hd14.1 (by norm_num)) (imul_nx (-61805947/10000000000) (61805947/10000000000) pt36.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-708340561/1000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2717873/3906250) := sin_encl2 _ (5637/1024) (iadd (-708340561/1000000000) (-2717873/3906250) (imul_py (-7020716271/10000000000) (-7020444219/10000000000) pt36.2 hd14.1 (by norm_num)) (imul_px (-62689339/10000000000) (62689339/10000000000) pt36.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (7058981451/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (1436573857/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-708340561/1000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-2717873/3906250) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (1399081199/10000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (1438389481/10000000000) := imul_nn (1399081199/10000000000) (1438389481/10000000000) hp14 hc14 (by norm_num)
  have hi14 : (-283694321/2000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-68950911/500000000) := imul_px (-283694321/2000000000) (-68950911/500000000) hp14 hs14 (by norm_num)
  have hS14 : (254939263/10000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (745819341/10000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-1404970377/10000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (-876775567/10000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (3187461/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (3221363/16777216) := rpow_mid 15 (by norm_num) rp40 rp41 h1 h2
  have hx15r : (15514419602109181559/409600000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (606317630377447703/16000000000000000) := imul_nn (15514419602109181559/409600000000000000) (606317630377447703/16000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 6 (186525/1048576) (205667/1048576) hx15r (by norm_num)
  have hd15 := dtrig _ (383/2048) (9571/1048576) (by norm_num) hx15
  have hc15r : (4904131219/5000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (9842612523/10000000000) := cos_encl2 _ (383/2048) (isub (4904131219/5000000000) (9842612523/10000000000) (imul_nn (2456308207/2500000000) (9825642133/10000000000) pt39.1 hd15.1 (by norm_num)) (imul_px (-1697039/1000000000) (1697039/1000000000) pt39.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (442368341/2500000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1948920211/10000000000) := sin_encl2 _ (383/2048) (iadd (442368341/2500000000) (1948920211/10000000000) (imul_nn (929579031/5000000000) (1859235513/10000000000) pt39.2 hd15.1 (by norm_num)) (imul_px (-44842349/5000000000) (44842349/5000000000) pt39.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (4904131219/5000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (9842612523/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (442368341/2500000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (1948920211/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (186344707/1000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (118116393/625000000) := imul_nn (186344707/1000000000) (118116393/625000000) hp15 hc15 (by norm_num)
  have hi15 : (168088893/5000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (374208657/10000000000) := imul_nn (168088893/5000000000) (374208657/10000000000) hp15 hs15 (by norm_num)
  have hS15 : (2118386333/10000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (2635681629/10000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-1068792591/10000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-50256691/1000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (765941/4194304) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (3097131/16777216) := rpow_mid 16 (by norm_num) rp43 rp44 h1 h2
  have hx16r : (7942080394853162909/204800000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (39729116948167206573/1024000000000000000) := imul_nn (7942080394853162909/204800000000000000) (39729116948167206573/1024000000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (1133063/1048576) (1152505/1048576) hx16r (by norm_num)
  have hd16 := dtrig _ (279/256) (9721/1048576) (by norm_num) hx16
  have hc16r : (2271925313/5000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (941685701/2000000000) := cos_encl2 _ (279/256) (isub (2271925313/5000000000) (941685701/2000000000) (imul_nn (1156510041/2500000000) (4626238967/10000000000) pt42.1 hd16.1 (by norm_num)) (imul_px (-41094769/5000000000) (41094769/5000000000) pt42.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (88222771/100000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (8908434729/10000000000) := sin_encl2 _ (279/256) (iadd (88222771/100000000) (8908434729/10000000000) (imul_nn (4432582713/5000000000) (8865546403/10000000000) pt42.2 hd16.1 (by norm_num)) (imul_px (-21444163/5000000000) (21444163/5000000000) pt42.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (2271925313/5000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (941685701/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (88222771/100000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (8908434729/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (165954661/2000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (869191879/10000000000) := imul_nn (165954661/2000000000) (869191879/10000000000) hp16 hc16 (by norm_num)
  have hi16 : (805538147/5000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (822263639/5000000000) := imul_nn (805538147/5000000000) (822263639/5000000000) hp16 hs16 (by norm_num)
  have hS16 : (1474079819/5000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (876218377/2500000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (542283703/10000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (71372523/625000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (2951945/16777216) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (2984801/16777216) := rpow_mid 17 (by norm_num) rp46 rp47 h1 h2
  have hx17r : (4057869812023169051/102400000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (162391289241321431187/4096000000000000000) := imul_nn (4057869812023169051/102400000000000000) (162391289241321431187/4096000000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (1011099/524288) (1021029/524288) hx17r (by norm_num)
  have hd17 := dtrig _ (3969/2048) (4965/524288) (by norm_num) hx17
  have hc17r : (-3678347003/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3501411863/10000000000) := cos_encl2 _ (3969/2048) (isub (-3678347003/10000000000) (-3501411863/10000000000) (imul_py (-3589959921/10000000000) (-717959789/2000000000) pt45.1 hd17.1 (by norm_num)) (imul_px (-44193541/5000000000) (44193541/5000000000) pt45.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (9298975627/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (9367387883/10000000000) := sin_encl2 _ (3969/2048) (iadd (9298975627/10000000000) (9367387883/10000000000) (imul_nn (4666486249/5000000000) (2333347753/2500000000) pt45.2 hd17.1 (by norm_num)) (imul_nx (-33996871/10000000000) (33996871/10000000000) pt45.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (-3678347003/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-3501411863/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (9298975627/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (9367387883/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (-654407371/10000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-154018033/2500000000) := imul_px (-654407371/10000000000) (-154018033/2500000000) hp17 hc17 (by norm_num)
  have hi17 : (1636151349/10000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (66661331/400000000) := imul_nn (1636151349/10000000000) (66661331/400000000) hp17 hs17 (by norm_num)
  have hS17 : (2293752267/10000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (90275043/312500000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (544608763/2500000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (2808493643/10000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (712565/4194304) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (720657/4194304) := rpow_mid 18 (by norm_num) rp49 rp50 h1 h2
  have hx18r : (2069867475122717287/51200000000000000) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (8283371902369289401/204800000000000000) := imul_nn (2069867475122717287/51200000000000000) (8283371902369289401/204800000000000000) hT hL18 (by norm_num)
  have hx18 := ared 6 (2860055/1048576) (2880489/1048576) hx18r (by norm_num)
  have hd18 := dtrig _ (2803/1024) (10217/1048576) (by norm_num) hx18
  have hc18r : (-4616077691/5000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4577531283/5000000000) := cos_encl2 _ (2803/1024) (isub (-4616077691/5000000000) (-4577531283/5000000000) (imul_py (-9193827189/10000000000) (-9193390759/10000000000) pt48.1 hd18.1 (by norm_num)) (imul_px (-38328193/10000000000) (38328193/10000000000) pt48.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18r : (3843873747/10000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1005806023/2500000000) := sin_encl2 _ (2803/1024) (iadd (3843873747/10000000000) (1005806023/2500000000) (imul_nn (1966727777/5000000000) (786728457/2000000000) pt48.2 hd18.1 (by norm_num)) (imul_nx (-89581807/10000000000) (89581807/10000000000) pt48.1 hd18.2 (by norm_num)) (by norm_num))
  have hc18 : (-4616077691/5000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-4577531283/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc18r; exact hc18r
  have hs18 : (3843873747/10000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (1005806023/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs18r; exact hs18r
  have hr18 : (-19828133/125000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-388835499/2500000000) := imul_px (-19828133/125000000) (-388835499/2500000000) hp18 hc18 (by norm_num)
  have hi18 : (653030847/10000000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (69126239/1000000000) := imul_nn (653030847/10000000000) (69126239/1000000000) hp18 hs18 (by norm_num)
  have hS18 : (707501627/10000000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (66672969/500000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (2831465899/10000000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (3499756033/10000000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (2757299/16777216) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (2789201/16777216) := rpow_mid 19 (by norm_num) rp52 rp53 h1 h2
  have hx19r : (16868690911639143771/409600000000000000) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (21095801121116774689/512000000000000000) := imul_nn (16868690911639143771/409600000000000000) (21095801121116774689/512000000000000000) hT hL19 (by norm_num)
  have hx19 := ared 6 (913365/262144) (918571/262144) hx19r (by norm_num)
  have hd19 := dtrig _ (1789/512) (2603/262144) (by norm_num) hx19
  have hc19r : (-117740573/125000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1870042181/2000000000) := cos_encl2 _ (1789/512) (isub (-117740573/125000000) (-1870042181/2000000000) (imul_py (-2346239927/2500000000) (-9384497037/10000000000) pt51.1 hd19.1 (by norm_num)) (imul_nx (-8571533/2500000000) (8571533/2500000000) pt51.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19r : (-1773045649/5000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-335954221/1000000000) := sin_encl2 _ (1789/512) (iadd (-1773045649/5000000000) (-335954221/1000000000) (imul_py (-3452901867/10000000000) (-3452731641/10000000000) pt51.2 hd19.1 (by norm_num)) (imul_nx (-93189431/10000000000) (93189431/10000000000) pt51.1 hd19.2 (by norm_num)) (by norm_num))
  have hc19 : (-117740573/125000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-1870042181/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc19r; exact hc19r
  have hs19 : (-1773045649/5000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-335954221/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs19r; exact hs19r
  have hr19 : (-391485839/2500000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-6002683/39062500) := imul_px (-391485839/2500000000) (-6002683/39062500) hp19 hc19 (by norm_num)
  have hi19 : (-14738383/250000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-552133463/10000000000) := imul_px (-14738383/250000000) (-552133463/10000000000) hp19 hs19 (by norm_num)
  have hS19 : (-858441729/10000000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (-50806867/2500000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (2241930579/10000000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (294762257/1000000000) := SI_step 18 hI18 hi19 (by norm_num)
  have hL20 := logb20
  have hp20 : (333989/2097152) ≤ (((20:ℕ)):ℝ)^(-σ) ∧ (((20:ℕ)):ℝ)^(-σ) ≤ (337921/2097152) := rpow_mid 20 (by norm_num) rp55 rp56 h1 h2
  have hx20r : (17162550195185417721/409600000000000000) ≤ t * Real.log (((20:ℕ)):ℝ) ∧ t * Real.log (((20:ℕ)):ℝ) ≤ (171706386723345458179/4096000000000000000) := imul_nn (17162550195185417721/409600000000000000) (171706386723345458179/4096000000000000000) hT hL20 (by norm_num)
  have hx20 := ared 6 (1101385/262144) (1106615/262144) hx20r (by norm_num)
  have hd20 := dtrig _ (8625/2048) (2615/262144) (by norm_num) hx20
  have hc20r : (-1222550647/2500000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-294685657/625000000) := cos_encl2 _ (8625/2048) (isub (-1222550647/2500000000) (-294685657/625000000) (imul_py (-4802706029/10000000000) (-4802467071/10000000000) pt54.1 hd20.1 (by norm_num)) (imul_nx (-87496559/10000000000) (87496559/10000000000) pt54.2 hd20.2 (by norm_num)) (by norm_num))
  have hs20r : (-8819112801/10000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8722858243/10000000000) := sin_encl2 _ (8625/2048) (iadd (-8819112801/10000000000) (-8722858243/10000000000) (imul_py (-8771203727/10000000000) (-8770767317/10000000000) pt54.2 hd20.1 (by norm_num)) (imul_nx (-23954537/5000000000) (23954537/5000000000) pt54.1 hd20.2 (by norm_num)) (by norm_num))
  have hc20 : (-1222550647/2500000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ≤ (-294685657/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc20r; exact hc20r
  have hs20 : (-8819112801/10000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ≤ (-8722858243/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs20r; exact hs20r
  have hr20 : (-787974429/10000000000) ≤ rr 20 σ t ∧ rr 20 σ t ≤ (-750898497/10000000000) := imul_px (-787974429/10000000000) (-750898497/10000000000) hp20 hc20 (by norm_num)
  have hi20 : (-284210531/2000000000) ≤ ii 20 σ t ∧ ii 20 σ t ≤ (-1389188147/10000000000) := imul_px (-284210531/2000000000) (-1389188147/10000000000) hp20 hs20 (by norm_num)
  have hS20 : (-823208079/5000000000) ≤ SR 20 σ t ∧ SR 20 σ t ≤ (-190825193/2000000000) := SR_step 19 hS19 hr20 (by norm_num)
  have hI20 : (205219481/2500000000) ≤ SI 20 σ t ∧ SI 20 σ t ≤ (1558434423/10000000000) := SI_step 19 hI19 hi20 (by norm_num)
  have hL21 := logb21
  have hp21 : (2593147/16777216) ≤ (((21:ℕ)):ℝ)^(-σ) ∧ (((21:ℕ)):ℝ)^(-σ) ≤ (164011/1048576) := rpow_mid 21 (by norm_num) rp58 rp59 h1 h2
  have hx21r : (17442069045712093649/409600000000000000) ≤ t * Real.log (((21:ℕ)):ℝ) ∧ t * Real.log (((21:ℕ)):ℝ) ≤ (1090643078519030309/25600000000000000) := imul_nn (17442069045712093649/409600000000000000) (1090643078519030309/25600000000000000) hT hL21 (by norm_num)
  have hx21 := ared 6 (5121187/1048576) (5142365/1048576) hx21r (by norm_num)
  have hd21 := dtrig _ (10023/2048) (10589/1048576) (by norm_num) hx21
  have hc21r : (68286033/400000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (238236117/1250000000) := cos_encl2 _ (10023/2048) (isub (68286033/400000000) (238236117/1250000000) (imul_nn (903236911/5000000000) (1806565939/10000000000) pt57.1 hd21.1 (by norm_num)) (imul_nx (-99322997/10000000000) (99322997/10000000000) pt57.2 hd21.2 (by norm_num)) (by norm_num))
  have hs21r : (-4926852937/5000000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2454179327/2500000000) := sin_encl2 _ (10023/2048) (iadd (-4926852937/5000000000) (-2454179327/2500000000) (imul_py (-1229432793/1250000000) (-4917480419/5000000000) pt57.2 hd21.1 (by norm_num)) (imul_px (-1824353/1000000000) (1824353/1000000000) pt57.1 hd21.2 (by norm_num)) (by norm_num))
  have hc21 : (68286033/400000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ≤ (238236117/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc21r; exact hc21r
  have hs21 : (-4926852937/5000000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ≤ (-2454179327/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs21r; exact hs21r
  have hr21 : (263863387/10000000000) ≤ rr 21 σ t ∧ rr 21 σ t ≤ (74526489/2500000000) := imul_nn (263863387/10000000000) (74526489/2500000000) hp21 hc21 (by norm_num)
  have hi21 : (-1541248469/10000000000) ≤ ii 21 σ t ∧ ii 21 σ t ≤ (-189663403/1250000000) := imul_px (-1541248469/10000000000) (-189663403/1250000000) hp21 hs21 (by norm_num)
  have hS21 : (-1382552771/10000000000) ≤ SR 21 σ t ∧ SR 21 σ t ≤ (-656020009/10000000000) := SR_step 20 hS20 hr21 (by norm_num)
  have hI21 : (-144074109/2000000000) ≤ SI 21 σ t ∧ SI 21 σ t ≤ (41127199/10000000000) := SI_step 20 hI20 hi21 (by norm_num)
  have e1 := imul_nx (253695237/10000000000) (540059677/10000000000) hM hS21 (by norm_num)
  have e2 := imul_px (-5040219547/5000000000) (143877421/2500000000) hT hI21 (by norm_num)
  have e3 := icmul (5541131127/10000000000) (1565056269/2500000000) (((21:ℕ)):ℝ) (by positivity) hr21 (by norm_num)
  have hPR : (-428561273/1000000000) ≤ PRe 21 σ t ∧ PRe 21 σ t ≤ (7375794437/10000000000) := iadd (-428561273/1000000000) (7375794437/10000000000) (iadd (-9826743857/10000000000) (1115569361/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-19346625287/10000000000) (-143369241/156250000) hT hS21 (by norm_num)
  have f2 := imul_nx (-16065313/10000000000) (56278949/2000000000) hM hI21 (by norm_num)
  have f3 := icmul (-32366217849/10000000000) (-3982931463/1250000000) (((21:ℕ)):ℝ) (by positivity) hi21 (by norm_num)
  have hPI : (1529428959/1250000000) ≤ PIm 21 σ t ∧ PIm 21 σ t ≤ (11603325869/5000000000) := isub (1529428959/1250000000) (11603325869/5000000000) (isub (-306687813/156250000) (-9159566111/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (39/64) ≤ σ ∧ σ ≤ (157/256) := ⟨h1, h2⟩
  have h2s : (7/32) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (29/128) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-2911191/250000000) (-102040919/10000000000) hM hr21 (by norm_num)
  have u2 := imul_px (-2156731897/1000000000) (-21222297573/10000000000) hT hi21 (by norm_num)
  have hY := iadd (-2168376661/1000000000) (-5331084623/2500000000) u1 u2 (by norm_num)
  have v1 := imul_nn (2952487/8000000) (4171518331/10000000000) hT hr21 (by norm_num)
  have v2 := imul_nx (586771153/10000000000) (75256273/1250000000) hM hi21 (by norm_num)
  have hYI := isub (1544279283/5000000000) (1792373589/5000000000) v1 v2 (by norm_num)
  have hm := imul_py (-2395629883/10000000000) (-1178283691/5000000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-490137590319/2500000000) (-1958666899203/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (3824520111/1250000000) (31703815461/10000000000) hT h2s (by norm_num)
  have g1 := imul_py (-29222586987/5000000000) (-25841024101/5000000000) hw hr21 (by norm_num)
  have g2 := imul_px (-977269141/2000000000) (-2321188797/5000000000) hwi hi21 (by norm_num)
  have hZ := iadd (-63331519679/10000000000) (-14081106449/2500000000) g1 g2 (by norm_num)
  have g3 := imul_nn (100915083/1250000000) (472554811/5000000000) hwi hr21 (by norm_num)
  have g4 := imul_nx (297189943557/10000000000) (18885595267/625000000) hw hi21 (by norm_num)
  have hZI := isub (-37670275451/1250000000) (-59248966787/2000000000) g3 g4 (by norm_num)
  have hPR2 : (6125240961/10000000000) ≤ PRe2 21 σ t ∧ PRe2 21 σ t ≤ (4498542029/2500000000) := PRe2_encl 21 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (4623588161/5000000000) ≤ PIm2 21 σ t ∧ PIm2 21 σ t ≤ (10243398859/5000000000) := PIm2_encl 21 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (6125240961/10000000000)^2 ≤ PRe2 21 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (4623588161/5000000000)^2 ≤ PIm2 21 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 21 σ t (39/64) (157/256) (57317/4096) (164011/1048576) (6125240961/10000000000) (4623588161/5000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp21.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile1 (σ t : ℝ) (h1 : (157/256) ≤ σ) (h2 : σ ≤ (79/128)) (h3 : (28645/2048) ≤ t) (h4 : t ≤ (57317/4096)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (28645/2048) ≤ t ∧ t ≤ (57317/4096) := ⟨h3, h4⟩
  have hM : (-99/256) ≤ σ - 1 ∧ σ - 1 ≤ (-49/128) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (5468873/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (10967407/16777216) := rpow_mid 2 (by norm_num) rp60 rp61 h1 h2
  have hx2r : (1985520098711295603/204800000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (19864558474102661189/2048000000000000000) := imul_nn (1985520098711295603/204800000000000000) (19864558474102661189/2048000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (447183/131072) (447793/131072) hx2r (by norm_num)
  have hd2 := dtrig _ (437/128) (305/131072) (by norm_num) hx2
  have hc2r : (-4818676919/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9624803521/10000000000) := cos_encl2 _ (437/128) (isub (-4818676919/5000000000) (-9624803521/10000000000) (imul_py (-4815545859/5000000000) (-9631065641/10000000000) pt0.1 hd2.1 (by norm_num)) (imul_nx (-156553/250000000) (156553/250000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-1356760543/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-533738273/2000000000) := sin_encl2 _ (437/128) (iadd (-1356760543/5000000000) (-533738273/2000000000) (imul_py (-2691109869/10000000000) (-1345551291/5000000000) pt0.2 hd2.1 (by norm_num)) (imul_nx (-22411217/10000000000) (22411217/10000000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-4818676919/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-9624803521/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-1356760543/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-533738273/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-3150009571/5000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-3137399441/5000000000) := imul_px (-3150009571/5000000000) (-3137399441/5000000000) hp2 hc2 (by norm_num)
  have hi2 : (-1773851523/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-1739827889/10000000000) := imul_px (-1773851523/10000000000) (-1739827889/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (1849990429/5000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (1862600559/5000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-1773851523/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-1739827889/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (8516213/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (8552843/16777216) := rpow_mid 3 (by norm_num) rp62 rp63 h1 h2
  have hx3r : (3146974900887131381/204800000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (62969160549641015683/4096000000000000000) := imul_nn (3146974900887131381/204800000000000000) (62969160549641015683/4096000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (1467735/524288) (1471657/524288) hx3r (by norm_num)
  have hd3 := dtrig _ (5741/2048) (1961/524288) (by norm_num) hx3
  have hc3r : (-4722692969/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9420488033/10000000000) := cos_encl2 _ (5741/2048) (isub (-4722692969/5000000000) (-9420488033/10000000000) (imul_py (-4716484989/5000000000) (-9432903993/10000000000) pt3.1 hd3.1 (by norm_num)) (imul_px (-310399/250000000) (310399/250000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (51315533/156250000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (3354781811/10000000000) := sin_encl2 _ (5741/2048) (iadd (51315533/156250000) (3354781811/10000000000) (imul_nn (3319476351/10000000000) (829874893/2500000000) pt3.2 hd3.1 (by norm_num)) (imul_nx (-35282239/10000000000) (35282239/10000000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-4722692969/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-9420488033/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (51315533/156250000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (3354781811/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-4815155447/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-4781894841/10000000000) := imul_px (-4815155447/10000000000) (-4781894841/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (833538073/5000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (213778929/1250000000) := imul_nn (833538073/5000000000) (213778929/1250000000) hp3 hs3 (by norm_num)
  have hS3 : (-1115174589/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-1056693723/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (-106775377/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (-29596457/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (891345/2097152) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (7169485/16777216) := rpow_mid 4 (by norm_num) rp64 rp65 h1 h2
  have hx4r : (3971040197425255191/204800000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (3972911694817987363/204800000000000000) := imul_nn (3971040197425255191/204800000000000000) (3972911694817987363/204800000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (566531/1048576) (576253/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (279/512) (4861/1048576) (by norm_num) hx4
  have hc4r : (8527556219/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (8575707681/10000000000) := cos_encl2 _ (279/512) (isub (8527556219/10000000000) (8575707681/10000000000) (imul_nn (2137896501/2500000000) (1068959737/1250000000) pt6.1 hd4.1 (by norm_num)) (imul_px (-4805957/2000000000) (4805957/2000000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (128595329/250000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (326447299/625000000) := sin_encl2 _ (279/512) (iadd (128595329/250000000) (326447299/625000000) (imul_nn (2591728561/5000000000) (2591756411/5000000000) pt6.2 hd4.1 (by norm_num)) (imul_px (-19821981/5000000000) (19821981/5000000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (8527556219/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (8575707681/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (128595329/250000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (326447299/625000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (3624436663/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (3664696669/10000000000) := imul_nn (3624436663/10000000000) (3664696669/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (87450259/400000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (44640713/200000000) := imul_nn (87450259/400000000) (44640713/200000000) hp4 hs4 (by norm_num)
  have hS4 : (1254631037/5000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (1304001473/5000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (1039740549/5000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (2202439193/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (3106663/8388608) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (6252517/16777216) := rpow_mid 5 (by norm_num) rp66 rp67 h1 h2
  have hx5r : (9220469800329613743/409600000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (9224815282703632183/409600000000000000) := imul_nn (9220469800329613743/409600000000000000) (9224815282703632183/409600000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (959719/262144) (962585/262144) hx5r (by norm_num)
  have hd5 := dtrig _ (7509/2048) (1433/262144) (by norm_num) hx5
  have hc5r : (-8681078613/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4313080241/5000000000) := cos_encl2 _ (7509/2048) (isub (-8681078613/10000000000) (-4313080241/5000000000) (imul_py (-2163421049/2500000000) (-8653554899/10000000000) pt9.1 hd5.1 (by norm_num)) (imul_nx (-27394417/10000000000) (27394417/10000000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-1011733421/2000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-496398217/1000000000) := sin_encl2 _ (7509/2048) (iadd (-1011733421/2000000000) (-496398217/1000000000) (imul_py (-1252840519/2500000000) (-5011287199/10000000000) pt9.2 hd5.1 (by norm_num)) (imul_nx (-47305029/10000000000) (47305029/10000000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-8681078613/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-4313080241/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-1011733421/2000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-496398217/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-808814043/2500000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-79865973/250000000) := imul_px (-808814043/2500000000) (-79865973/250000000) hp5 hc5 (by norm_num)
  have hi5 : (-75410371/400000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-1838376491/10000000000) := imul_px (-75410371/400000000) (-1838376491/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (-362997049/5000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-293317987/5000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (194221823/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (182031351/5000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (86751/262144) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (5591065/16777216) := rpow_mid 6 (by norm_num) rp68 rp69 h1 h2
  have hx6r : (10264989999202176209/409600000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (20539655499559088113/819200000000000000) := imul_nn (10264989999202176209/409600000000000000) (20539655499559088113/819200000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (1628255/262144) (1631393/262144) hx6r (by norm_num)
  have hd6 := dtrig _ (12733/2048) (1569/262144) (by norm_num) hx6
  have hc6r : (9974173537/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (199644703/200000000) := cos_encl2 _ (12733/2048) (isub (9974173537/10000000000) (199644703/200000000) (imul_nn (9978114979/10000000000) (2494573427/2500000000) pt12.1 hd6.1 (by norm_num)) (imul_nx (-1970721/5000000000) (1970721/5000000000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-179561827/2500000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-119758029/2000000000) := sin_encl2 _ (12733/2048) (iadd (-179561827/2500000000) (-119758029/2000000000) (imul_py (-5268197/80000000) (-164628207/2500000000) pt12.2 hd6.1 (by norm_num)) (imul_px (-59722683/10000000000) (59722683/10000000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (9974173537/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (199644703/200000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-179561827/2500000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-119758029/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (412592663/1250000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (665322847/2000000000) := imul_nn (412592663/1250000000) (665322847/2000000000) hp6 hc6 (by norm_num)
  have hi6 : (-239358389/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-39631381/2000000000) := imul_px (-239358389/10000000000) (-39631381/2000000000) hp6 hs6 (by norm_num)
  have hS6 : (1287373603/5000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (2739978261/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (-22568283/5000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (165905797/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (2524095/8388608) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (2543357/8388608) := rpow_mid 7 (by norm_num) rp70 rp71 h1 h2
  have hx7r : (11148119243932537291/409600000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (27883433003363611167/1024000000000000000) := imul_nn (11148119243932537291/409600000000000000) (27883433003363611167/1024000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (2185593/1048576) (2199175/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (2141/1024) (6791/1048576) (by norm_num) hx7
  have hc7r : (-251260611/500000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4912702629/10000000000) := cos_encl2 _ (2141/1024) (isub (-251260611/500000000) (-4912702629/10000000000) (imul_py (-496900953/1000000000) (-4968905319/10000000000) pt15.1 hd7.1 (by norm_num)) (imul_px (-5620269/1000000000) (5620269/1000000000) pt15.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (8645709313/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (54439087/62500000) := sin_encl2 _ (2141/1024) (iadd (8645709313/10000000000) (54439087/62500000) (imul_nn (4338945309/5000000000) (1735614523/2000000000) pt15.2 hd7.1 (by norm_num)) (imul_nx (-6436261/2000000000) (6436261/2000000000) pt15.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-251260611/500000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-4912702629/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (8645709313/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (54439087/62500000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-380900761/2500000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-739105233/5000000000) := imul_px (-380900761/2500000000) (-739105233/5000000000) hp7 hc7 (by norm_num)
  have hi7 : (1300727823/5000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (13204387/50000000) := imul_nn (1300727823/5000000000) (13204387/50000000) hp7 hs7 (by norm_num)
  have hS7 : (525572081/5000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (252353559/2000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (63907977/250000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (2806783197/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (36319/131072) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (146461/524288) := rpow_mid 8 (by norm_num) rp72 rp73 h1 h2
  have hx8r : (11913120592278423829/409600000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (119187350844514229459/4096000000000000000) := imul_nn (11913120592278423829/409600000000000000) (119187350844514229459/4096000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (1035999/262144) (1039649/262144) hx8r (by norm_num)
  have hd8 := dtrig _ (2027/512) (1825/262144) (by norm_num) hx8
  have hc8r : (-1723009047/2500000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1358063271/2000000000) := cos_encl2 _ (2027/512) (isub (-1723009047/2500000000) (-1358063271/2000000000) (imul_py (-3420629583/5000000000) (-6841093377/10000000000) pt18.1 hd8.1 (by norm_num)) (imul_nx (-25388511/5000000000) (25388511/5000000000) pt18.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-7341266851/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7245834833/10000000000) := sin_encl2 _ (2027/512) (iadd (-7341266851/10000000000) (-7245834833/10000000000) (imul_py (-3646819609/5000000000) (-3646731233/5000000000) pt18.2 hd8.1 (by norm_num)) (imul_nx (-47627633/10000000000) (47627633/10000000000) pt18.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-1723009047/2500000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-1358063271/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-7341266851/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-7245834833/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-192530539/1000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-1881542203/10000000000) := imul_px (-192530539/1000000000) (-1881542203/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (-2050798959/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-12548517/62500000) := imul_px (-2050798959/10000000000) (-12548517/62500000) hp8 hs8 (by norm_num)
  have hS8 : (-218540307/2500000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-77471801/1250000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (505520121/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (799020477/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (4322879/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (4360147/16777216) := rpow_mid 9 (by norm_num) rp74 rp75 h1 h2
  have hx9r : (3146974900888460509/102400000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (125938321099231191187/4096000000000000000) := imul_nn (3146974900888460509/102400000000000000) (125938321099231191187/4096000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (5870941/1048576) (5886627/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (5741/1024) (7843/1048576) (by norm_num) hx9
  have hc9r : (7749124659/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (7843026297/10000000000) := cos_encl2 _ (5741/1024) (isub (7749124659/10000000000) (7843026297/10000000000) (imul_nn (7795966437/10000000000) (7796184519/10000000000) pt21.1 hd9.1 (by norm_num)) (imul_nx (-23420889/5000000000) (23420889/5000000000) pt21.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-6320860831/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6204059909/10000000000) := sin_encl2 _ (5741/1024) (iadd (-6320860831/10000000000) (-6204059909/10000000000) (imul_py (-6262547961/10000000000) (-6262372779/10000000000) pt21.2 hd9.1 (by norm_num)) (imul_px (-5831287/1000000000) (5831287/1000000000) pt21.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (7749124659/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (7843026297/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-6320860831/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-6204059909/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (1996667877/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (31848203/156250000) := imul_nn (1996667877/10000000000) (31848203/156250000) hp9 hc9 (by norm_num)
  have hi9 : (-1642697/10000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-1598560827/10000000000) := imul_px (-1642697/10000000) (-1598560827/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (1122506649/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (177313823/1250000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-1137176879/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-15990807/200000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (4050719/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (4087323/16777216) := rpow_mid 10 (by norm_num) rp76 rp77 h1 h2
  have hx10r : (1319150999775752719/40960000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (65988634887595430673/2048000000000000000) := imul_nn (1319150999775752719/40960000000000000) (65988634887595430673/2048000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (413995/524288) (422101/524288) hx10r (by norm_num)
  have hd10 := dtrig _ (1633/2048) (4053/524288) (by norm_num) hx10
  have hc10r : (3465217939/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (7041270411/10000000000) := cos_encl2 _ (1633/2048) (isub (3465217939/5000000000) (7041270411/10000000000) (imul_nn (6985748773/10000000000) (1746489379/2500000000) pt24.1 hd10.1 (by norm_num)) (imul_px (-11062579/2000000000) (11062579/2000000000) pt24.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (3550473583/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (7209170631/10000000000) := sin_encl2 _ (1633/2048) (iadd (3550473583/5000000000) (7209170631/10000000000) (imul_nn (7154951999/10000000000) (3577582899/5000000000) pt24.2 hd10.1 (by norm_num)) (imul_px (-54004833/10000000000) (54004833/10000000000) pt24.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (3465217939/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (7041270411/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (3550473583/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (7209170631/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (1673295991/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (214427311/1250000000) := imul_nn (1673295991/10000000000) (214427311/1250000000) hp10 hc10 (by norm_num)
  have hi10 : (1714464521/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (1756322917/10000000000) := imul_nn (1714464521/10000000000) (1756322917/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (34947533/125000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (195870567/625000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (288643821/5000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (956782567/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (3819311/16777216) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (3855259/16777216) := rpow_mid 11 (by norm_num) rp78 rp79 h1 h2
  have hx11r : (6868771008928249693/204800000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (137440163351035357371/4096000000000000000) := imul_nn (6868771008928249693/204800000000000000) (137440163351035357371/4096000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (2226033/1048576) (2242703/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (1091/512) (8335/1048576) (by norm_num) hx11
  have hc11r : (-268987037/500000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1311220931/2500000000) := cos_encl2 _ (1091/512) (isub (-268987037/500000000) (-1311220931/2500000000) (imul_py (-1328099037/2500000000) (-1328057079/2500000000) pt27.1 hd11.1 (by norm_num)) (imul_px (-4209037/625000000) (4209037/625000000) pt27.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (2107430239/2500000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (4257221883/5000000000) := sin_encl2 _ (1091/512) (iadd (2107430239/2500000000) (4257221883/5000000000) (imul_nn (2117987133/2500000000) (847221619/1000000000) pt27.2 hd11.1 (by norm_num)) (imul_nx (-5278447/1250000000) (5278447/1250000000) pt27.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-268987037/500000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-1311220931/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (2107430239/2500000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (4257221883/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-1236217851/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-74624427/625000000) := imul_px (-1236217851/10000000000) (-74624427/625000000) hp11 hc11 (by norm_num)
  have hi11 : (1919014809/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (195654547/1000000000) := imul_nn (1919014809/10000000000) (195654547/1000000000) hp11 hs11 (by norm_num)
  have hS11 : (1559584789/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (6062307/31250000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (2496302451/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (2913328037/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (3619615/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (1827463/8388608) := rpow_mid 12 (by norm_num) rp80 rp81 h1 h2
  have hx12r : (14236030196630083927/409600000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (142427394445949980081/4096000000000000000) := imul_nn (14236030196630083927/409600000000000000) (142427394445949980081/4096000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (1751067/524288) (1759717/524288) hx12r (by norm_num)
  have hd12 := dtrig _ (6857/2048) (4325/524288) (by norm_num) hx12
  have hc12r : (-9804357093/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9770187773/10000000000) := cos_encl2 _ (6857/2048) (isub (-9804357093/10000000000) (-9770187773/10000000000) (imul_py (-305857467/312500000) (-4893552961/5000000000) pt30.1 hd12.1 (by norm_num)) (imul_nx (-16918149/10000000000) (16918149/10000000000) pt30.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-532900581/2500000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-394010767/2000000000) := sin_encl2 _ (6857/2048) (iadd (-532900581/2500000000) (-394010767/2000000000) (imul_py (-2050862971/10000000000) (-512698297/2500000000) pt30.2 hd12.1 (by norm_num)) (imul_nx (-80739353/10000000000) (80739353/10000000000) pt30.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-9804357093/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-9770187773/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-532900581/2500000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-394010767/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-1067942371/5000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-263484703/1250000000) := imul_px (-1067942371/5000000000) (-263484703/1250000000) hp12 hc12 (by norm_num)
  have hi12 : (-464370773/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-425030971/10000000000) := imul_px (-464370773/10000000000) (-425030971/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (-576299953/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-20992423/1250000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (1015965839/5000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (1244148533/5000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (1722573/8388608) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (3479843/16777216) := rpow_mid 13 (by norm_num) rp82 rp83 h1 h2
  have hx13r : (14694594868891771671/409600000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (14701520232167410031/409600000000000000) := imul_nn (14694594868891771671/409600000000000000) (14701520232167410031/409600000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (4675687/1048576) (4693913/1048576) hx13r (by norm_num)
  have hd13 := dtrig _ (4575/1024) (9113/1048576) (by norm_num) hx13
  have hc13r : (-2506154431/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-29217759/125000000) := cos_encl2 _ (4575/1024) (isub (-2506154431/10000000000) (-29217759/125000000) (imul_py (-2421833307/10000000000) (-605435461/2500000000) pt33.1 hd13.1 (by norm_num)) (imul_nx (-21080281/2500000000) (21080281/2500000000) pt33.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-972335281/1000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4840445447/5000000000) := sin_encl2 _ (4575/1024) (iadd (-972335281/1000000000) (-4840445447/5000000000) (imul_py (-4851152529/5000000000) (-4850969323/5000000000) pt33.2 hd13.1 (by norm_num)) (imul_nx (-2630969/1250000000) (2630969/1250000000) pt33.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-2506154431/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-29217759/125000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-972335281/1000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-4840445447/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-103962707/2000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-479981639/10000000000) := imul_px (-103962707/2000000000) (-479981639/10000000000) hp13 hc13 (by norm_num)
  have hi13 : (-252095917/1250000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-248492379/1250000000) := imul_px (-252095917/1250000000) (-248492379/1250000000) hp13 hs13 (by norm_num)
  have hS13 : (-68507093/625000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-647921023/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (7582171/5000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (250179017/5000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (205695/1048576) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (831307/4194304) := rpow_mid 14 (by norm_num) rp84 rp85 h1 h2
  have hx14r : (188989493017005491/5120000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (18907856120201123023/512000000000000000) := imul_nn (188989493017005491/5120000000000000) (18907856120201123023/512000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (5763057/1048576) (5781519/1048576) hx14r (by norm_num)
  have hd14 := dtrig _ (5637/1024) (9231/1048576) (by norm_num) hx14
  have hc14r : (7058981451/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1436573857/2000000000) := cos_encl2 _ (5637/1024) (isub (7058981451/10000000000) (1436573857/2000000000) (imul_nn (3560393699/5000000000) (3560531669/5000000000) pt36.1 hd14.1 (by norm_num)) (imul_nx (-61805947/10000000000) (61805947/10000000000) pt36.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-708340561/1000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2717873/3906250) := sin_encl2 _ (5637/1024) (iadd (-708340561/1000000000) (-2717873/3906250) (imul_py (-7020716271/10000000000) (-7020444219/10000000000) pt36.2 hd14.1 (by norm_num)) (imul_px (-62689339/10000000000) (62689339/10000000000) pt36.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (7058981451/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (1436573857/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-708340561/1000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-2717873/3906250) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (1384732427/10000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (177954719/1250000000) := imul_nn (1384732427/10000000000) (177954719/1250000000) hp14 hc14 (by norm_num)
  have hi14 : (-350981037/2500000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-1364875211/10000000000) := imul_px (-350981037/2500000000) (-1364875211/10000000000) hp14 hs14 (by norm_num)
  have hS14 : (288618939/10000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (775716729/10000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-694379903/5000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (-864517177/10000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (385/2048) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (1593733/8388608) := rpow_mid 15 (by norm_num) rp86 rp87 h1 h2
  have hx15r : (15514419602109181559/409600000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (606317630377447703/16000000000000000) := imul_nn (15514419602109181559/409600000000000000) (606317630377447703/16000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 6 (186525/1048576) (205667/1048576) hx15r (by norm_num)
  have hd15 := dtrig _ (383/2048) (9571/1048576) (by norm_num) hx15
  have hc15r : (4904131219/5000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (9842612523/10000000000) := cos_encl2 _ (383/2048) (isub (4904131219/5000000000) (9842612523/10000000000) (imul_nn (2456308207/2500000000) (9825642133/10000000000) pt39.1 hd15.1 (by norm_num)) (imul_px (-1697039/1000000000) (1697039/1000000000) pt39.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (442368341/2500000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1948920211/10000000000) := sin_encl2 _ (383/2048) (iadd (442368341/2500000000) (1948920211/10000000000) (imul_nn (929579031/5000000000) (1859235513/10000000000) pt39.2 hd15.1 (by norm_num)) (imul_px (-44842349/5000000000) (44842349/5000000000) pt39.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (4904131219/5000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (9842612523/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (442368341/2500000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (1948920211/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (1843838397/10000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (186997609/1000000000) := imul_nn (1843838397/10000000000) (186997609/1000000000) hp15 hc15 (by norm_num)
  have hi15 : (324844/9765625) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (185135511/5000000000) := imul_nn (324844/9765625) (185135511/5000000000) hp15 hs15 (by norm_num)
  have hS15 : (266557167/1250000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (2645692819/10000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-21122391/200000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-98849231/2000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (3030761/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (3063769/16777216) := rpow_mid 16 (by norm_num) rp88 rp89 h1 h2
  have hx16r : (7942080394853162909/204800000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (39729116948167206573/1024000000000000000) := imul_nn (7942080394853162909/204800000000000000) (39729116948167206573/1024000000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (1133063/1048576) (1152505/1048576) hx16r (by norm_num)
  have hd16 := dtrig _ (279/256) (9721/1048576) (by norm_num) hx16
  have hc16r : (2271925313/5000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (941685701/2000000000) := cos_encl2 _ (279/256) (isub (2271925313/5000000000) (941685701/2000000000) (imul_nn (1156510041/2500000000) (4626238967/10000000000) pt42.1 hd16.1 (by norm_num)) (imul_px (-41094769/5000000000) (41094769/5000000000) pt42.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (88222771/100000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (8908434729/10000000000) := sin_encl2 _ (279/256) (iadd (88222771/100000000) (8908434729/10000000000) (imul_nn (4432582713/5000000000) (8865546403/10000000000) pt42.2 hd16.1 (by norm_num)) (imul_px (-21444163/5000000000) (21444163/5000000000) pt42.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (2271925313/5000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (941685701/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (88222771/100000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (8908434729/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (16416699/200000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (859829027/10000000000) := imul_nn (16416699/200000000) (859829027/10000000000) hp16 hc16 (by norm_num)
  have hi16 : (1593721709/10000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (1626812587/10000000000) := imul_nn (1593721709/10000000000) (1626812587/10000000000) hp16 hs16 (by norm_num)
  have hS16 : (1476646143/5000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (1752760923/5000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (537602159/10000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (35392701/312500000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (2919455/16777216) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (1475975/8388608) := rpow_mid 17 (by norm_num) rp90 rp91 h1 h2
  have hx17r : (4057869812023169051/102400000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (162391289241321431187/4096000000000000000) := imul_nn (4057869812023169051/102400000000000000) (162391289241321431187/4096000000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (1011099/524288) (1021029/524288) hx17r (by norm_num)
  have hd17 := dtrig _ (3969/2048) (4965/524288) (by norm_num) hx17
  have hc17r : (-3678347003/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3501411863/10000000000) := cos_encl2 _ (3969/2048) (isub (-3678347003/10000000000) (-3501411863/10000000000) (imul_py (-3589959921/10000000000) (-717959789/2000000000) pt45.1 hd17.1 (by norm_num)) (imul_px (-44193541/5000000000) (44193541/5000000000) pt45.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (9298975627/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (9367387883/10000000000) := sin_encl2 _ (3969/2048) (iadd (9298975627/10000000000) (9367387883/10000000000) (imul_nn (4666486249/5000000000) (2333347753/2500000000) pt45.2 hd17.1 (by norm_num)) (imul_nx (-33996871/10000000000) (33996871/10000000000) pt45.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (-3678347003/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-3501411863/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (9298975627/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (9367387883/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (-323602451/5000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-9520179/156250000) := imul_px (-323602451/5000000000) (-9520179/156250000) hp17 hc17 (by norm_num)
  have hi17 : (1618143373/10000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (824095627/5000000000) := imul_nn (1618143373/10000000000) (824095627/5000000000) hp17 hs17 (by norm_num)
  have hS17 : (288260923/1250000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (289623039/1000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (538936383/2500000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (1390378843/5000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (704565/4194304) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (2850265/16777216) := rpow_mid 18 (by norm_num) rp92 rp93 h1 h2
  have hx18r : (2069867475122717287/51200000000000000) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (8283371902369289401/204800000000000000) := imul_nn (2069867475122717287/51200000000000000) (8283371902369289401/204800000000000000) hT hL18 (by norm_num)
  have hx18 := ared 6 (2860055/1048576) (2880489/1048576) hx18r (by norm_num)
  have hd18 := dtrig _ (2803/1024) (10217/1048576) (by norm_num) hx18
  have hc18r : (-4616077691/5000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4577531283/5000000000) := cos_encl2 _ (2803/1024) (isub (-4616077691/5000000000) (-4577531283/5000000000) (imul_py (-9193827189/10000000000) (-9193390759/10000000000) pt48.1 hd18.1 (by norm_num)) (imul_px (-38328193/10000000000) (38328193/10000000000) pt48.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18r : (3843873747/10000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1005806023/2500000000) := sin_encl2 _ (2803/1024) (iadd (3843873747/10000000000) (1005806023/2500000000) (imul_nn (1966727777/5000000000) (786728457/2000000000) pt48.2 hd18.1 (by norm_num)) (imul_nx (-89581807/10000000000) (89581807/10000000000) pt48.1 hd18.2 (by norm_num)) (by norm_num))
  have hc18 : (-4616077691/5000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-4577531283/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc18r; exact hc18r
  have hs18 : (3843873747/10000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (1005806023/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs18r; exact hs18r
  have hr18 : (-1568441949/10000000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-15378801/100000000) := imul_px (-1568441949/10000000000) (-15378801/100000000) hp18 hc18 (by norm_num)
  have hi18 : (16142481/250000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (13670033/200000000) := imul_nn (16142481/250000000) (13670033/200000000) hp18 hs18 (by norm_num)
  have hS18 : (147529087/2000000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (135835029/1000000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (700361193/2500000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (433032417/1250000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (2725767/16777216) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (344663/2097152) := rpow_mid 19 (by norm_num) rp94 rp95 h1 h2
  have hx19r : (16868690911639143771/409600000000000000) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (21095801121116774689/512000000000000000) := imul_nn (16868690911639143771/409600000000000000) (21095801121116774689/512000000000000000) hT hL19 (by norm_num)
  have hx19 := ared 6 (913365/262144) (918571/262144) hx19r (by norm_num)
  have hd19 := dtrig _ (1789/512) (2603/262144) (by norm_num) hx19
  have hc19r : (-117740573/125000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1870042181/2000000000) := cos_encl2 _ (1789/512) (isub (-117740573/125000000) (-1870042181/2000000000) (imul_py (-2346239927/2500000000) (-9384497037/10000000000) pt51.1 hd19.1 (by norm_num)) (imul_nx (-8571533/2500000000) (8571533/2500000000) pt51.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19r : (-1773045649/5000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-335954221/1000000000) := sin_encl2 _ (1789/512) (iadd (-1773045649/5000000000) (-335954221/1000000000) (imul_py (-3452901867/10000000000) (-3452731641/10000000000) pt51.2 hd19.1 (by norm_num)) (imul_nx (-93189431/10000000000) (93189431/10000000000) pt51.1 hd19.2 (by norm_num)) (by norm_num))
  have hc19 : (-117740573/125000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-1870042181/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc19r; exact hc19r
  have hs19 : (-1773045649/5000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-335954221/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs19r; exact hs19r
  have hr19 : (-774017699/5000000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-37977839/250000000) := imul_px (-774017699/5000000000) (-37977839/250000000) hp19 hc19 (by norm_num)
  have hi19 : (-291396729/5000000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-545819359/10000000000) := imul_px (-291396729/5000000000) (-545819359/10000000000) hp19 hs19 (by norm_num)
  have hS19 : (-810389963/10000000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (-16076327/1000000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (1109325657/5000000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (2918439977/10000000000) := SI_step 18 hI18 hi19 (by norm_num)
  have hL20 := logb20
  have hp20 : (660207/4194304) ≤ (((20:ℕ)):ℝ)^(-σ) ∧ (((20:ℕ)):ℝ)^(-σ) ≤ (2671917/16777216) := rpow_mid 20 (by norm_num) rp96 rp97 h1 h2
  have hx20r : (17162550195185417721/409600000000000000) ≤ t * Real.log (((20:ℕ)):ℝ) ∧ t * Real.log (((20:ℕ)):ℝ) ≤ (171706386723345458179/4096000000000000000) := imul_nn (17162550195185417721/409600000000000000) (171706386723345458179/4096000000000000000) hT hL20 (by norm_num)
  have hx20 := ared 6 (1101385/262144) (1106615/262144) hx20r (by norm_num)
  have hd20 := dtrig _ (8625/2048) (2615/262144) (by norm_num) hx20
  have hc20r : (-1222550647/2500000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-294685657/625000000) := cos_encl2 _ (8625/2048) (isub (-1222550647/2500000000) (-294685657/625000000) (imul_py (-4802706029/10000000000) (-4802467071/10000000000) pt54.1 hd20.1 (by norm_num)) (imul_nx (-87496559/10000000000) (87496559/10000000000) pt54.2 hd20.2 (by norm_num)) (by norm_num))
  have hs20r : (-8819112801/10000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8722858243/10000000000) := sin_encl2 _ (8625/2048) (iadd (-8819112801/10000000000) (-8722858243/10000000000) (imul_py (-8771203727/10000000000) (-8770767317/10000000000) pt54.2 hd20.1 (by norm_num)) (imul_nx (-23954537/5000000000) (23954537/5000000000) pt54.1 hd20.2 (by norm_num)) (by norm_num))
  have hc20 : (-1222550647/2500000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ≤ (-294685657/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc20r; exact hc20r
  have hs20 : (-8819112801/10000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ≤ (-8722858243/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs20r; exact hs20r
  have hr20 : (-77880713/1000000000) ≤ rr 20 σ t ∧ rr 20 σ t ≤ (-46385177/625000000) := imul_px (-77880713/1000000000) (-46385177/625000000) hp20 hc20 (by norm_num)
  have hi20 : (-35113003/250000000) ≤ ii 20 σ t ∧ ii 20 σ t ≤ (-274605373/2000000000) := imul_px (-35113003/250000000) (-274605373/2000000000) hp20 hs20 (by norm_num)
  have hS20 : (-1589197093/10000000000) ≤ SR 20 σ t ∧ SR 20 σ t ≤ (-451463051/5000000000) := SR_step 19 hS19 hr20 (by norm_num)
  have hI20 : (407065597/5000000000) ≤ SI 20 σ t ∧ SI 20 σ t ≤ (193176639/1250000000) := SI_step 19 hI19 hi20 (by norm_num)
  have e1 := imul_nx (172825699/5000000000) (307286157/5000000000) hM hS20 (by norm_num)
  have e2 := imul_nn (11387103541/10000000000) (21625596519/10000000000) hT hI20 (by norm_num)
  have e3 := icmul (-77880713/50000000) (-46385177/31250000) (((20:ℕ)):ℝ) (by positivity) hr20 (by norm_num)
  have hPR : (-3843387661/10000000000) ≤ PRe 20 σ t ∧ PRe 20 σ t ≤ (7396912193/10000000000) := iadd (-3843387661/10000000000) (7396912193/10000000000) (iadd (11732754939/10000000000) (22240168833/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-11119141819/5000000000) (-12629061617/10000000000) hT hS20 (by norm_num)
  have f2 := imul_py (-597640227/10000000000) (-311659597/10000000000) hM hI20 (by norm_num)
  have f3 := icmul (-35113003/12500000) (-274605373/100000000) (((20:ℕ)):ℝ) (by positivity) hi20 (by norm_num)
  have hPI : (5533913259/10000000000) ≤ PIm 20 σ t ∧ PIm 20 σ t ≤ (1605898101/1000000000) := isub (5533913259/10000000000) (1605898101/1000000000) (isub (-21926624041/10000000000) (-1203142139/1000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (157/256) ≤ σ ∧ σ ≤ (79/128) := ⟨h1, h2⟩
  have h2s : (29/128) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (15/64) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (284109209/10000000000) (7529483/250000000) hM hr20 (by norm_num)
  have u2 := imul_px (-19654023369/10000000000) (-19204274681/10000000000) hT hi20 (by norm_num)
  have hY := iadd (-242123927/125000000) (-18903095361/10000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-5449083041/5000000000) (-5190247637/5000000000) hT hr20 (by norm_num)
  have v2 := imul_nx (262805923/5000000000) (271577133/5000000000) hM hi20 (by norm_num)
  have hYI := isub (-2860330087/2500000000) (-136326339/125000000) v1 v2 (by norm_num)
  have hm := imul_py (-1193389893/5000000000) (-469543457/2000000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-1960541511179/10000000000) (-979329024553/5000000000) hm hsq (by norm_num)
  have hwi := imul_nn (792222023/250000000) (32797050477/10000000000) hT h2s (by norm_num)
  have g1 := imul_nx (9085270029/625000000) (152688370757/10000000000) hw hr20 (by norm_num)
  have g2 := imul_px (-287900733/625000000) (-2175484241/5000000000) hwi hi20 (by norm_num)
  have hZ := iadd (549835581/39062500) (5933496091/400000000) g1 g2 (by norm_num)
  have g3 := imul_px (-638564419/2500000000) (-29397887/125000000) hwi hr20 (by norm_num)
  have g4 := imul_nx (268929012077/10000000000) (55072399971/2000000000) hw hi20 (by norm_num)
  have hZI := isub (-277916257531/10000000000) (-271280843037/10000000000) g3 g4 (by norm_num)
  have hPR2 : (1238930261/2000000000) ≤ PRe2 20 σ t ∧ PRe2 20 σ t ≤ (17699941783/10000000000) := PRe2_encl 20 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (2457245603/2500000000) ≤ PIm2 20 σ t ∧ PIm2 20 σ t ≤ (20649304339/10000000000) := PIm2_encl 20 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (1238930261/2000000000)^2 ≤ PRe2 20 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (2457245603/2500000000)^2 ≤ PIm2 20 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 20 σ t (157/256) (79/128) (57317/4096) (2671917/16777216) (1238930261/2000000000) (2457245603/2500000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp20.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile2 (σ t : ℝ) (h1 : (39/64) ≤ σ) (h2 : σ ≤ (157/256)) (h3 : (57317/4096) ≤ t) (h4 : t ≤ (14)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (57317/4096) ≤ t ∧ t ≤ (14) := ⟨h3, h4⟩
  have hM : (-25/64) ≤ σ - 1 ∧ σ - 1 ≤ (-99/256) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (5483701/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5498571/8388608) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2r : (19864558474050502719/2048000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (2426015131962919/250000000000000) := imul_nn (19864558474050502719/2048000000000000000) (2426015131962919/250000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (1790987/524288) (1793525/524288) hx2r (by norm_num)
  have hd2 := dtrig _ (7001/2048) (1269/524288) (by norm_num) hx2
  have hc2r : (-9625788603/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1922505681/2000000000) := cos_encl2 _ (7001/2048) (isub (-9625788603/10000000000) (-1922505681/2000000000) (imul_py (-9619172593/10000000000) (-1923828883/2000000000) pt98.1 hd2.1 (by norm_num)) (imul_nx (-661601/1000000000) (661601/1000000000) pt98.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-2756690371/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2710117383/10000000000) := sin_encl2 _ (7001/2048) (iadd (-2756690371/10000000000) (-2710117383/10000000000) (imul_py (-2733407881/10000000000) (-2733399873/10000000000) pt98.2 hd2.1 (by norm_num)) (imul_nx (-2328249/1000000000) (2328249/1000000000) pt98.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-9625788603/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-1922505681/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-2756690371/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-2710117383/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-6309519061/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-3141893841/5000000000) := imul_px (-6309519061/10000000000) (-3141893841/5000000000) hp2 hc2 (by norm_num)
  have hi2 : (-451739363/2500000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-885812843/5000000000) := imul_px (-451739363/2500000000) (-885812843/5000000000) hp2 hs2 (by norm_num)
  have hS2 : (3690480939/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (1858106159/5000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-451739363/2500000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-885812843/5000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (4276419/8388608) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4294813/8388608) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3r : (31484580274768320713/2048000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (7690286020682993/500000000000000) := imul_nn (31484580274768320713/2048000000000000000) (7690286020682993/500000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (2943237/1048576) (2950907/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (1439/512) (3835/1048576) (by norm_num) hx3
  have hc3r : (-9468917027/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-590317419/625000000) := cos_encl2 _ (1439/512) (isub (-9468917027/10000000000) (-590317419/625000000) (imul_py (-9457029491/10000000000) (-59106039/62500000) pt99.1 hd3.1 (by norm_num)) (imul_px (-742971/625000000) (742971/625000000) pt99.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (3215712697/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (3284909601/10000000000) := sin_encl2 _ (1439/512) (iadd (3215712697/10000000000) (3284909601/10000000000) (imul_nn (3250300279/10000000000) (3250322019/10000000000) pt99.2 hd3.1 (by norm_num)) (imul_nx (-17293791/5000000000) (17293791/5000000000) pt99.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-9468917027/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-590317419/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (3215712697/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (3284909601/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-605988919/1250000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-4814996007/10000000000) := imul_px (-605988919/1250000000) (-4814996007/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (102458409/625000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (336362659/2000000000) := imul_nn (102458409/625000000) (336362659/2000000000) hp3 hs3 (by norm_num)
  have hS3 : (-1157430413/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-1098783689/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (-41905727/2500000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (-89812391/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (896185/2097152) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (3604207/8388608) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4r : (39729116948127657843/2048000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (485203026392273/25000000000000) := imul_nn (39729116948127657843/2048000000000000000) (485203026392273/25000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (576113/1048576) (586127/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (1135/2048) (5007/1048576) (by norm_num) hx4
  have hc4r : (1059749389/1250000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (8528350627/10000000000) := cos_encl2 _ (1135/2048) (isub (1059749389/1250000000) (8528350627/10000000000) (imul_nn (4251562199/5000000000) (8503221341/10000000000) pt100.1 hd4.1 (by norm_num)) (imul_px (-12564643/5000000000) (12564643/5000000000) pt100.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (5221962187/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (1060645751/2000000000) := sin_encl2 _ (1135/2048) (iadd (5221962187/10000000000) (1060645751/2000000000) (imul_nn (164455171/312500000) (526262547/1000000000) pt100.2 hd4.1 (by norm_num)) (imul_px (-8120657/2000000000) (8120657/2000000000) pt100.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (1059749389/1250000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (8528350627/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (5221962187/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (1060645751/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (3622938179/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (3664248113/10000000000) := imul_nn (3622938179/10000000000) (3664248113/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (5578809/25000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (2278558517/10000000000) := imul_nn (5578809/25000000) (2278558517/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (1232753883/5000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (320683053/1250000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (515975173/2500000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (1094373063/5000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (195391/524288) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (6291949/16777216) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5r : (92248152826931832939/4096000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1126606538704493/50000000000000) := imul_nn (92248152826931832939/4096000000000000000) (1126606538704493/50000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (481285/131072) (482683/131072) hx5r (by norm_num)
  have hd5 := dtrig _ (7531/2048) (699/131072) (by norm_num) hx5
  have hc5r : (-345062899/400000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8572011141/10000000000) := cos_encl2 _ (7531/2048) (isub (-345062899/400000000) (-8572011141/10000000000) (imul_py (-8599352951/10000000000) (-1719846133/2000000000) pt101.1 hd5.1 (by norm_num)) (imul_nx (-6804881/2500000000) (6804881/2500000000) pt101.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-5149890539/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-5058098173/10000000000) := sin_encl2 _ (7531/2048) (iadd (-5149890539/10000000000) (-5058098173/10000000000) (imul_py (-5104030647/10000000000) (-1020791613/2000000000) pt101.2 hd5.1 (by norm_num)) (imul_nx (-11464973/2500000000) (11464973/2500000000) pt101.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-345062899/400000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-8572011141/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-5149890539/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-5058098173/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-3235218171/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-1597303227/5000000000) := imul_px (-3235218171/10000000000) (-1597303227/5000000000) hp5 hc5 (by norm_num)
  have hi5 : (-1931360283/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-942522869/5000000000) := imul_px (-1931360283/10000000000) (-942522869/5000000000) hp5 hs5 (by norm_num)
  have hS5 : (-153942081/2000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-62914203/1000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (132540409/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (75925097/2500000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (1397765/4194304) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (2815167/8388608) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6r : (102698277497690894357/4096000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (2508463256920523/100000000000000) := imul_nn (102698277497690894357/4096000000000000000) (2508463256920523/100000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (1631303/262144) (1634489/262144) hx6r (by norm_num)
  have hd6 := dtrig _ (12757/2048) (1593/262144) (by norm_num) hx6
  have hc6r : (9981850209/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4994308181/5000000000) := cos_encl2 _ (12757/2048) (isub (9981850209/10000000000) (4994308181/5000000000) (imul_nn (9985141101/10000000000) (998532547/1000000000) pt102.1 hd6.1 (by norm_num)) (imul_nx (-822723/2500000000) (822723/2500000000) pt102.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-602227909/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-24043/500000) := sin_encl2 _ (12757/2048) (iadd (-602227909/10000000000) (-24043/500000) (imul_py (-108309791/2000000000) (-270769477/5000000000) pt102.2 hd6.1 (by norm_num)) (imul_px (-30339477/5000000000) (30339477/5000000000) pt102.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (9981850209/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (4994308181/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-602227909/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-24043/500000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (3326482977/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (33521203/100000000) := imul_nn (3326482977/10000000000) (33521203/100000000) hp6 hc6 (by norm_num)
  have hi6 : (-50526027/2500000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-160248107/10000000000) := imul_px (-50526027/2500000000) (-160248107/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (639193143/2500000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (272297827/1000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (-69563699/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (143452281/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (5086709/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (5125527/16777216) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7r : (111533732013349841143/4096000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (3405342760848357/125000000000000) := imul_nn (111533732013349841143/4096000000000000000) (3405342760848357/125000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (1099445/524288) (1106251/524288) hx7r (by norm_num)
  have hd7 := dtrig _ (1077/512) (3403/524288) (by norm_num) hx7
  have hc7r : (-2567344919/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2511378579/5000000000) := cos_encl2 _ (1077/512) (isub (-2567344919/5000000000) (-2511378579/5000000000) (imul_py (-507877699/1000000000) (-2539335003/5000000000) pt103.1 hd7.1 (by norm_num)) (imul_px (-3494553/625000000) (3494553/625000000) pt103.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (8581145549/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (8647256719/10000000000) := sin_encl2 _ (1077/512) (iadd (8581145549/10000000000) (8647256719/10000000000) (imul_nn (1722822081/2000000000) (8614291863/10000000000) pt103.2 hd7.1 (by norm_num)) (imul_nx (-4120607/1250000000) (4120607/1250000000) pt103.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-2567344919/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-2511378579/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (8581145549/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (8647256719/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-1568674529/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-1522857191/10000000000) := imul_px (-1568674529/10000000000) (-1522857191/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (520346049/2000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (2641782033/10000000000) := imul_nn (520346049/2000000000) (2641782033/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (988098043/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (1200121079/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (1266083273/5000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (1392617157/5000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (4686747/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (4724977/16777216) := rpow_mid 8 (by norm_num) rp19 rp20 h1 h2
  have hx8r : (119187350844409568617/4096000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (14556090791765089/500000000000000) := imul_nn (119187350844409568617/4096000000000000000) (14556090791765089/500000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (4158369/1048576) (4172895/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (1017/256) (7263/1048576) (by norm_num) hx8
  have hc8r : (-135841359/200000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6689580693/10000000000) := cos_encl2 _ (1017/256) (isub (-135841359/200000000) (-6689580693/10000000000) (imul_py (-3370452587/5000000000) (-6740743469/10000000000) pt104.1 hd8.1 (by norm_num)) (imul_nx (-6395347/1250000000) (6395347/1250000000) pt104.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-3716589309/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1834904793/2500000000) := sin_encl2 _ (1017/256) (iadd (-3716589309/5000000000) (-1834904793/2500000000) (imul_py (-7386487491/10000000000) (-7386310299/10000000000) pt104.2 hd8.1 (by norm_num)) (imul_nx (-46691127/10000000000) (46691127/10000000000) pt104.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-135841359/200000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-6689580693/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-3716589309/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-1834904793/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-1912854007/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-186874701/1000000000) := imul_px (-1912854007/10000000000) (-186874701/1000000000) hp8 hc8 (by norm_num)
  have hi8 : (-1046705187/5000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-256292061/1250000000) := imul_px (-1046705187/5000000000) (-256292061/1250000000) hp8 hs8 (by norm_num)
  have hS8 : (-231188991/2500000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-668625931/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (109689043/2500000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (367448913/5000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (2180071/8388608) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (4397731/16777216) := rpow_mid 9 (by norm_num) rp22 rp23 h1 h2
  have hx9r : (31484580274781618257/1024000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (15380572041359777/500000000000000) := imul_nn (31484580274781618257/1024000000000000000) (15380572041359777/500000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (2943237/524288) (2950907/524288) hx9r (by norm_num)
  have hd9 := dtrig _ (1439/256) (3835/524288) (by norm_num) hx9
  have hc9r : (1568380409/2000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (1983012417/2500000000) := cos_encl2 _ (1439/256) (isub (1568380409/2000000000) (1983012417/2500000000) (imul_nn (7886870357/10000000000) (1971770339/2500000000) pt105.1 hd9.1 (by norm_num)) (imul_nx (-5621039/1250000000) (5621039/1250000000) pt105.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-620536973/1000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3044911139/5000000000) := sin_encl2 _ (1439/256) (iadd (-620536973/1000000000) (-3044911139/5000000000) (imul_py (-6147678237/10000000000) (-6147513771/10000000000) pt105.2 hd9.1 (by norm_num)) (imul_px (-57691493/10000000000) (57691493/10000000000) pt105.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (1568380409/2000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (1983012417/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-620536973/1000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-3044911139/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (1018995239/5000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (2079190059/10000000000) := imul_nn (1018995239/5000000000) (2079190059/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (-325316749/2000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-1582651727/10000000000) := imul_px (-325316749/2000000000) (-1582651727/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (556617257/5000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (44080129/312500000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-1187827573/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-847753901/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2043659/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (1031063/4194304) := rpow_mid 10 (by norm_num) rp25 rp26 h1 h2
  have hx10r : (13197726977508608587/409600000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (8059047825482283/250000000000000) := imul_nn (13197726977508608587/409600000000000000) (8059047825482283/250000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (843819/1048576) (860117/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (13/16) (8149/1048576) (by norm_num) hx10
  have hc10r : (6820226249/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (433329833/625000000) := cos_encl2 _ (13/16) (isub (6820226249/10000000000) (433329833/625000000) (imul_nn (3438323977/5000000000) (6876855623/10000000000) pt106.1 hd10.1 (by norm_num)) (imul_px (-11284341/2000000000) (11284341/2000000000) pt106.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (3603211941/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (3656764991/5000000000) := sin_encl2 _ (13/16) (iadd (3603211941/5000000000) (3656764991/5000000000) (imul_nn (7259867311/10000000000) (7260086553/10000000000) pt106.2 hd10.1 (by norm_num)) (imul_px (-53443429/10000000000) (53443429/10000000000) pt106.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (6820226249/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (433329833/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (3603211941/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (3656764991/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (1661564917/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (426092489/2500000000) := imul_nn (1661564917/10000000000) (426092489/2500000000) hp10 hc10 (by norm_num)
  have hi10 : (438912899/2500000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (1797845403/10000000000) := imul_nn (438912899/2500000000) (1797845403/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (2774799431/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (778733521/2500000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (567824023/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (475045751/5000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1927627/8388608) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (972885/4194304) := rpow_mid 11 (by norm_num) rp28 rp29 h1 h2
  have hx11r : (68720081675465262289/2048000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (16785266909594841/500000000000000) := imul_nn (68720081675465262289/2048000000000000000) (16785266909594841/500000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (2242227/1048576) (2259277/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (1099/512) (8525/1048576) (by norm_num) hx11
  have hc11r : (-5512317181/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1343936057/2500000000) := cos_encl2 _ (1099/512) (isub (-5512317181/10000000000) (-1343936057/2500000000) (imul_py (-5444120667/10000000000) (-2721970371/5000000000) pt107.1 hd11.1 (by norm_num)) (imul_px (-34098257/5000000000) (34098257/5000000000) pt107.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (2085910217/2500000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1686488059/2000000000) := sin_encl2 _ (1099/512) (iadd (2085910217/2500000000) (1686488059/2000000000) (imul_nn (838790197/1000000000) (8388179193/10000000000) pt107.2 hd11.1 (by norm_num)) (imul_nx (-22130551/5000000000) (22130551/5000000000) pt107.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-5512317181/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-1343936057/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (2085910217/2500000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (1686488059/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-319650811/2500000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-308824471/2500000000) := imul_px (-319650811/2500000000) (-308824471/2500000000) hp11 hc11 (by norm_num)
  have hi11 : (383458791/2000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (195593707/1000000000) := imul_nn (383458791/2000000000) (195593707/1000000000) hp11 hs11 (by norm_num)
  have hS11 : (1496196187/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (9398181/50000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (1242558989/5000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (726507143/2500000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (3654921/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (230661/1048576) := rpow_mid 12 (by norm_num) rp31 rp32 h1 h2
  have hx12r : (142427394445845089971/4096000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (17394346548522251/500000000000000) := imul_nn (142427394445845089971/4096000000000000000) (17394346548522251/500000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (1759711/524288) (1768481/524288) hx12r (by norm_num)
  have hd12 := dtrig _ (6891/2048) (4385/524288) (by norm_num) hx12
  have hc12r : (-4885276831/5000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4866596867/5000000000) := cos_encl2 _ (6891/2048) (isub (-4885276831/5000000000) (-4866596867/5000000000) (imul_py (-4876022121/5000000000) (-4875851577/5000000000) pt108.1 hd12.1 (by norm_num)) (imul_nx (-925471/500000000) (925471/500000000) pt108.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-2294623077/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1065709431/5000000000) := sin_encl2 _ (6891/2048) (iadd (-2294623077/10000000000) (-1065709431/5000000000) (imul_py (-276632459/1250000000) (-2212982267/10000000000) pt108.2 hd12.1 (by norm_num)) (imul_nx (-16312681/2000000000) (16312681/2000000000) pt108.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-4885276831/5000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-4866596867/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-2294623077/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-1065709431/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-2149282149/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-1060189431/5000000000) := imul_px (-2149282149/10000000000) (-1060189431/5000000000) hp12 hc12 (by norm_num)
  have hi12 : (-252380397/5000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-46433017/1000000000) := imul_px (-252380397/5000000000) (-46433017/1000000000) hp12 hs12 (by norm_num)
  have hS12 : (-326542981/5000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-120371331/5000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (30943081/156250000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (1220849201/5000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (1739919/8388608) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (878721/4194304) := rpow_mid 13 (by norm_num) rp34 rp35 h1 h2
  have hx13r : (147015202321569152883/4096000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (1795464550223701/50000000000000) := imul_nn (147015202321569152883/4096000000000000000) (1795464550223701/50000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (4693799/1048576) (4711641/1048576) hx13r (by norm_num)
  have hd13 := dtrig _ (9185/2048) (8921/1048576) (by norm_num) hx13
  have hc13r : (-1169280739/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1086355289/5000000000) := cos_encl2 _ (9185/2048) (isub (-1169280739/5000000000) (-1086355289/5000000000) (imul_py (-1127838423/5000000000) (-225559521/1000000000) pt109.1 hd13.1 (by norm_num)) (imul_nx (-10360579/1250000000) (10360579/1250000000) pt109.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-9761465677/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4861365861/5000000000) := sin_encl2 _ (9185/2048) (iadd (-9761465677/10000000000) (-4861365861/5000000000) (imul_py (-974227499/1000000000) (-9741922409/10000000000) pt109.2 hd13.1 (by norm_num)) (imul_nx (-19190687/10000000000) (19190687/10000000000) pt109.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-1169280739/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-1086355289/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-9761465677/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-4861365861/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-48993661/1000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-90130339/2000000000) := imul_px (-48993661/1000000000) (-90130339/2000000000) hp13 hc13 (by norm_num)
  have hi13 : (-127816273/625000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-403327123/2000000000) := imul_px (-127816273/625000000) (-403327123/2000000000) hp13 hs13 (by norm_num)
  have hS13 : (-285755643/2500000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-691394357/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (-4043949/625000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (425062787/10000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (3325223/16777216) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (839921/4194304) := rpow_mid 14 (by norm_num) rp37 rp38 h1 h2
  have hx14r : (1890785612018799743/51200000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (2309175163414133/62500000000000) := imul_nn (1890785612018799743/51200000000000000) (2309175163414133/62500000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (5780865/1048576) (5799551/1048576) hx14r (by norm_num)
  have hd14 := dtrig _ (11309/2048) (9343/1048576) (by norm_num) hx14
  have hc14r : (3589125381/5000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (114085359/156250000) := cos_encl2 _ (11309/2048) (isub (3589125381/5000000000) (114085359/156250000) (imul_nn (723971317/1000000000) (905000071/1250000000) pt110.1 hd14.1 (by norm_num)) (imul_nx (-7682801/1250000000) (7682801/1250000000) pt110.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-3481254409/5000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-683321559/1000000000) := sin_encl2 _ (11309/2048) (iadd (-3481254409/5000000000) (-683321559/1000000000) (imul_py (-1379599823/2000000000) (-6897725293/10000000000) pt110.2 hd14.1 (by norm_num)) (imul_px (-64509703/10000000000) (64509703/10000000000) pt110.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (3589125381/5000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (114085359/156250000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-3481254409/5000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-683321559/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (56908809/400000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (1462138197/10000000000) := imul_nn (56908809/400000000) (1462138197/10000000000) hp14 hc14 (by norm_num)
  have hi14 : (-1394261687/10000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-135433469/1000000000) := imul_px (-1394261687/10000000000) (-135433469/1000000000) hp14 hs14 (by norm_num)
  have hS14 : (279697653/10000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (4817149/62500000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-1458964871/10000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (-929271903/10000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (3187461/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (3221363/16777216) := rpow_mid 15 (by norm_num) rp40 rp41 h1 h2
  have hx15r : (155217313376521549907/4096000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (74048247686413/1953125000000) := imul_nn (155217313376521549907/4096000000000000000) (74048247686413/1953125000000) hT hL15 (by norm_num)
  have hx15 := ared 6 (205081/1048576) (223975/1048576) hx15r (by norm_num)
  have hd15 := dtrig _ (419/2048) (9447/1048576) (by norm_num) hx15
  have hc15r : (1954548533/2000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (9809747887/10000000000) := cos_encl2 _ (419/2048) (isub (1954548533/2000000000) (9809747887/10000000000) (imul_nn (4895523293/5000000000) (4895721983/5000000000) pt111.1 hd15.1 (by norm_num)) (imul_px (-18303921/10000000000) (18303921/10000000000) pt111.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (1943358637/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1059935203/5000000000) := sin_encl2 _ (419/2048) (iadd (1943358637/10000000000) (1059935203/5000000000) (imul_nn (1015786647/5000000000) (2031655749/10000000000) pt111.2 hd15.1 (by norm_num)) (imul_px (-88214657/10000000000) (88214657/10000000000) pt111.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (1954548533/2000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (9809747887/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (1943358637/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (1059935203/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (1856698757/10000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (235444001/1250000000) := imul_nn (1856698757/10000000000) (235444001/1250000000) hp15 hc15 (by norm_num)
  have hi15 : (369213811/10000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (25439531/625000000) := imul_nn (369213811/10000000000) (25439531/625000000) hp15 hs15 (by norm_num)
  have hS15 : (213639641/1000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (331786981/1250000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-54487553/500000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-522239407/10000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (765941/4194304) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (3097131/16777216) := rpow_mid 16 (by norm_num) rp43 rp44 h1 h2
  have hx16r : (79458233896281853457/2048000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (4852030263921183/125000000000000) := imul_nn (79458233896281853457/2048000000000000000) (4852030263921183/125000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (1152051/1048576) (1171405/1048576) hx16r (by norm_num)
  have hd16 := dtrig _ (2269/2048) (9677/1048576) (by norm_num) hx16
  have hc16r : (438255853/1000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (4547899609/10000000000) := cos_encl2 _ (2269/2048) (isub (438255853/1000000000) (4547899609/10000000000) (imul_nn (558141749/1250000000) (4465324147/10000000000) pt112.1 hd16.1 (by norm_num)) (imul_px (-41287731/5000000000) (41287731/5000000000) pt112.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (4453042187/5000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (449444187/500000000) := sin_encl2 _ (2269/2048) (iadd (4453042187/5000000000) (449444187/500000000) (imul_nn (447364677/500000000) (4473837287/5000000000) pt112.2 hd16.1 (by norm_num)) (imul_px (-20604583/5000000000) (20604583/5000000000) pt112.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (438255853/1000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (4547899609/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (4453042187/5000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (449444187/500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (800319019/10000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (8395577/100000000) := imul_nn (800319019/10000000000) (8395577/100000000) hp16 hc16 (by norm_num)
  have hi16 : (813190361/5000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (1659378439/10000000000) := imul_nn (813190361/5000000000) (1659378439/10000000000) hp16 hs16 (by norm_num)
  have hS16 : (2936715429/10000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (873463387/2500000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (268314831/5000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (142142379/1250000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (2951945/16777216) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (2984801/16777216) := rpow_mid 17 (by norm_num) rp46 rp47 h1 h2
  have hx17r : (40597822310304063623/1024000000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (19832493408399777/500000000000000) := imul_nn (40597822310304063623/1024000000000000000) (19832493408399777/500000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (2041781/1048576) (2061387/1048576) hx17r (by norm_num)
  have hd17 := dtrig _ (4007/2048) (9803/1048576) (by norm_num) hx17
  have hc17r : (-1924564561/5000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-459465853/1250000000) := cos_encl2 _ (4007/2048) (isub (-1924564561/5000000000) (-459465853/1250000000) (imul_py (-1881255093/5000000000) (-23514661/62500000) pt113.1 hd17.1 (by norm_num)) (imul_px (-10827367/1250000000) (10827367/1250000000) pt113.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (9229597549/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (9300352879/10000000000) := sin_encl2 _ (4007/2048) (iadd (9229597549/10000000000) (9300352879/10000000000) (imul_nn (4632386383/5000000000) (4632588831/5000000000) pt113.2 hd17.1 (by norm_num)) (imul_nx (-35175217/10000000000) (35175217/10000000000) pt113.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (-1924564561/5000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-459465853/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (9229597549/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (9300352879/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (-684790877/10000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-323371393/5000000000) := imul_px (-684790877/10000000000) (-323371393/5000000000) hp17 hc17 (by norm_num)
  have hi17 : (811972151/5000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (1654607211/10000000000) := imul_nn (811972151/5000000000) (1654607211/10000000000) hp17 hs17 (by norm_num)
  have hS17 : (281490569/1250000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (1423555381/5000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (540143491/2500000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (2791746243/10000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (712565/4194304) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (720657/4194304) := rpow_mid 18 (by norm_num) rp49 rp50 h1 h2
  have hx18r : (20708429755910069251/512000000000000000) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (1011630115263971/25000000000000) := imul_nn (20708429755910069251/512000000000000000) (1011630115263971/25000000000000) hT hL18 (by norm_num)
  have hx18 := ared 6 (2880013/1048576) (2900467/1048576) hx18r (by norm_num)
  have hd18 := dtrig _ (5645/2048) (10227/1048576) (by norm_num) hx18
  have hc18r : (-465185761/500000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-922997189/1000000000) := cos_encl2 _ (5645/2048) (isub (-465185761/500000000) (-922997189/1000000000) (imul_py (-9267063939/10000000000) (-9266623171/10000000000) pt114.1 hd18.1 (by norm_num)) (imul_px (-36651281/10000000000) (36651281/10000000000) pt114.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18r : (366729937/1000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (962061417/2500000000) := sin_encl2 _ (5645/2048) (iadd (366729937/1000000000) (962061417/2500000000) (imul_nn (3757683151/10000000000) (3757861887/10000000000) pt114.2 hd18.1 (by norm_num)) (imul_nx (-90383781/10000000000) (90383781/10000000000) pt114.1 hd18.2 (by norm_num)) (by norm_num))
  have hc18 : (-465185761/500000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-922997189/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc18r; exact hc18r
  have hs18 : (366729937/1000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (962061417/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs18r; exact hs18r
  have hr18 : (-1598545909/10000000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-784034123/5000000000) := imul_px (-1598545909/10000000000) (-784034123/5000000000) hp18 hc18 (by norm_num)
  have hi18 : (12460657/200000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (82649743/1250000000) := imul_nn (12460657/200000000) (82649743/1250000000) hp18 hs18 (by norm_num)
  have hS18 : (653378643/10000000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (319760629/2500000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (1391803407/5000000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (3452944187/10000000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (2757299/16777216) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (2789201/16777216) := rpow_mid 19 (by norm_num) rp52 rp53 h1 h2
  have hx19r : (168766408968828906183/4096000000000000000) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (2576384106771419/62500000000000) := imul_nn (168766408968828906183/4096000000000000000) (2576384106771419/62500000000000) hT hL19 (by norm_num)
  have hx19 := ared 6 (3673503/1048576) (3694177/1048576) hx19r (by norm_num)
  have hd19 := dtrig _ (7195/2048) (10337/1048576) (by norm_num) hx19
  have hc19r : (-4676651639/5000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-29003941/31250000) := cos_encl2 _ (7195/2048) (isub (-4676651639/5000000000) (-29003941/31250000) (imul_py (-372700343/400000000) (-9317055823/10000000000) pt115.1 hd19.1 (by norm_num)) (imul_nx (-35794703/10000000000) (35794703/10000000000) pt115.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19r : (-930708933/2500000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-221184553/625000000) := sin_encl2 _ (7195/2048) (iadd (-930708933/2500000000) (-221184553/625000000) (imul_py (-907745627/2500000000) (-453850759/1250000000) pt115.2 hd19.1 (by norm_num)) (imul_nx (-11481653/1250000000) (11481653/1250000000) pt115.1 hd19.2 (by norm_num)) (by norm_num))
  have hc19 : (-4676651639/5000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-29003941/31250000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc19r; exact hc19r
  have hs19 : (-930708933/2500000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-221184553/625000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs19r; exact hs19r
  have hr19 : (-1554980449/10000000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-15253551/100000000) := imul_px (-1554980449/10000000000) (-15253551/100000000) hp19 hc19 (by norm_num)
  have hi19 : (-123783793/2000000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-581619211/10000000000) := imul_px (-123783793/2000000000) (-581619211/10000000000) hp19 hs19 (by norm_num)
  have hS19 : (-450800903/5000000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (-30789073/1250000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (2164687849/10000000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (179457811/625000000) := SI_step 18 hI18 hi19 (by norm_num)
  have hL20 := logb20
  have hp20 : (333989/2097152) ≤ (((20:ℕ)):ℝ)^(-σ) ∧ (((20:ℕ)):ℝ)^(-σ) ≤ (337921/2097152) := rpow_mid 20 (by norm_num) rp55 rp56 h1 h2
  have hx20r : (171706386723240109533/4096000000000000000) ≤ t * Real.log (((20:ℕ)):ℝ) ∧ t * Real.log (((20:ℕ)):ℝ) ≤ (20970125914884209/500000000000000) := imul_nn (171706386723240109533/4096000000000000000) (20970125914884209/500000000000000) hT hL20 (by norm_num)
  have hx20 := ared 6 (2213223/524288) (2223769/524288) hx20r (by norm_num)
  have hd20 := dtrig _ (4333/1024) (5273/524288) (by norm_num) hx20
  have hc20r : (-18419239/39062500) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4536760811/10000000000) := cos_encl2 _ (4333/1024) (isub (-18419239/39062500) (-4536760811/10000000000) (imul_py (-925231997/2000000000) (-462592601/1000000000) pt116.1 hd20.1 (by norm_num)) (imul_nx (-89165199/10000000000) (89165199/10000000000) pt116.2 hd20.2 (by norm_num)) (by norm_num))
  have hs20r : (-2228028747/2500000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8818611859/10000000000) := sin_encl2 _ (4333/1024) (iadd (-2228028747/2500000000) (-8818611859/10000000000) (imul_py (-4432793809/5000000000) (-8865139229/10000000000) pt116.2 hd20.1 (by norm_num)) (imul_nx (-4652737/1000000000) (4652737/1000000000) pt116.1 hd20.2 (by norm_num)) (by norm_num))
  have hc20 : (-18419239/39062500) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ≤ (-4536760811/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc20r; exact hc20r
  have hs20 : (-2228028747/2500000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ≤ (-8818611859/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs20r; exact hs20r
  have hr20 : (-379897929/5000000000) ≤ rr 20 σ t ∧ rr 20 σ t ≤ (-90314639/1250000000) := imul_px (-379897929/5000000000) (-90314639/1250000000) hp20 hc20 (by norm_num)
  have hi20 : (-1436038403/10000000000) ≤ ii 20 σ t ∧ ii 20 σ t ≤ (-1404437711/10000000000) := imul_px (-1436038403/10000000000) (-1404437711/10000000000) hp20 hs20 (by norm_num)
  have hS20 : (-51918677/312500000) ≤ SR 20 σ t ∧ SR 20 σ t ≤ (-3784491/39062500) := SR_step 19 hS19 hr20 (by norm_num)
  have hI20 : (364324723/5000000000) ≤ SI 20 σ t ∧ SI 20 σ t ≤ (293377453/2000000000) := SI_step 19 hI19 hi20 (by norm_num)
  have hL21 := logb21
  have hp21 : (2593147/16777216) ≤ (((21:ℕ)):ℝ)^(-σ) ∧ (((21:ℕ)):ℝ)^(-σ) ≤ (164011/1048576) := rpow_mid 21 (by norm_num) rp58 rp59 h1 h2
  have hx21r : (174502892562939443477/4096000000000000000) ≤ t * Real.log (((21:ℕ)):ℝ) ∧ t * Real.log (((21:ℕ)):ℝ) ≤ (133197856650439/3125000000000) := imul_nn (174502892562939443477/4096000000000000000) (133197856650439/3125000000000) hT hL21 (by norm_num)
  have hx21 := ared 6 (5142127/1048576) (5163409/1048576) hx21r (by norm_num)
  have hd21 := dtrig _ (629/128) (10641/1048576) (by norm_num) hx21
  have hc21r : (1903565229/10000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (2102515877/10000000000) := cos_encl2 _ (629/128) (isub (1903565229/10000000000) (2102515877/10000000000) (imul_nn (2002988981/10000000000) (16024737/80000000) pt117.1 hd21.1 (by norm_num)) (imul_nx (-12427969/1250000000) (12427969/1250000000) pt117.2 hd21.2 (by norm_num)) (by norm_num))
  have hs21r : (-4908827381/5000000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-977649533/1000000000) := sin_encl2 _ (629/128) (iadd (-4908827381/5000000000) (-977649533/1000000000) (imul_py (-4898663643/5000000000) (-4898411403/5000000000) pt117.2 hd21.1 (by norm_num)) (imul_px (-5081869/2500000000) (5081869/2500000000) pt117.1 hd21.2 (by norm_num)) (by norm_num))
  have hc21 : (1903565229/10000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ≤ (2102515877/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc21r; exact hc21r
  have hs21 : (-4908827381/5000000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ≤ (-977649533/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs21r; exact hs21r
  have hr21 : (58844381/2000000000) ≤ rr 21 σ t ∧ rr 21 σ t ≤ (328860981/10000000000) := imul_nn (58844381/2000000000) (328860981/10000000000) hp21 hc21 (by norm_num)
  have hi21 : (-383902401/2500000000) ≤ ii 21 σ t ∧ ii 21 σ t ≤ (-151109037/1000000000) := imul_px (-383902401/2500000000) (-151109037/1000000000) hp21 hs21 (by norm_num)
  have hS21 : (-1367175759/10000000000) ≤ SR 21 σ t ∧ SR 21 σ t ≤ (-127993743/2000000000) := SR_step 20 hS20 hr21 (by norm_num)
  have hI21 : (-403480079/5000000000) ≤ SI 21 σ t ∧ SI 21 σ t ≤ (-8840621/2000000000) := SI_step 20 hI20 hi21 (by norm_num)
  have hL22 := logb22
  have hp22 : (1260105/8388608) ≤ (((22:ℕ)):ℝ)^(-σ) ∧ (((22:ℕ)):ℝ)^(-σ) ≤ (1275415/8388608) := rpow_mid 22 (by norm_num) rp119 rp120 h1 h2
  have hx22r : (177169280299084548241/4096000000000000000) ≤ t * Real.log (((22:ℕ)):ℝ) ∧ t * Real.log (((22:ℕ)):ℝ) ≤ (21637297173514491/500000000000000) := imul_nn (177169280299084548241/4096000000000000000) (21637297173514491/500000000000000) hT hL22 (by norm_num)
  have hx22 := ared 6 (5824947/1048576) (5846605/1048576) hx22r (by norm_num)
  have hd22 := dtrig _ (5699/1024) (10829/1048576) (by norm_num) hx22
  have hc22r : (298580531/400000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1900189977/2500000000) := cos_encl2 _ (5699/1024) (isub (298580531/400000000) (1900189977/2500000000) (imul_nn (7532435739/10000000000) (1883209361/2500000000) pt118.1 hd22.1 (by norm_num)) (imul_nx (-2122577/312500000) (2122577/312500000) pt118.2 hd22.2 (by norm_num)) (by norm_num))
  have hs22r : (-1330950183/2000000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-812351481/1250000000) := sin_encl2 _ (5699/1024) (iadd (-1330950183/2000000000) (-812351481/1250000000) (imul_py (-6576956747/10000000000) (-102759469/156250000) pt118.2 hd22.1 (by norm_num)) (imul_px (-9724271/1250000000) (9724271/1250000000) pt118.1 hd22.2 (by norm_num)) (by norm_num))
  have hc22 : (298580531/400000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ≤ (1900189977/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc22r; exact hc22r
  have hs22 : (-1330950183/2000000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ≤ (-812351481/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs22r; exact hs22r
  have hr22 : (1121290981/10000000000) ≤ rr 22 σ t ∧ rr 22 σ t ≤ (57781477/500000000) := imul_nn (1121290981/10000000000) (57781477/500000000) hp22 hc22 (by norm_num)
  have hi22 : (-1011797087/10000000000) ≤ ii 22 σ t ∧ ii 22 σ t ≤ (-488113481/5000000000) := imul_px (-1011797087/10000000000) (-488113481/5000000000) hp22 hs22 (by norm_num)
  have hS22 : (-122942389/5000000000) ≤ SR 22 σ t ∧ SR 22 σ t ≤ (20626433/400000000) := SR_step 21 hS21 hr22 (by norm_num)
  have hI22 : (-363751449/2000000000) ≤ SI 22 σ t ∧ SI 22 σ t ≤ (-1020430067/10000000000) := SI_step 21 hI21 hi22 (by norm_num)
  have e1 := imul_nx (-20143001/1000000000) (48024371/5000000000) hM hS22 (by norm_num)
  have e2 := imul_px (-2546260143/1000000000) (-1427929447/1000000000) hT hI22 (by norm_num)
  have e3 := icmul (12334200791/5000000000) (635596247/250000000) (((22:ℕ)):ℝ) (by positivity) hr22 (by norm_num)
  have hPR : (-497814929/5000000000) ≤ PRe 22 σ t ∧ PRe 22 σ t ≤ (1405075519/1250000000) := iadd (-497814929/5000000000) (1405075519/1250000000) (iadd (-320800393/125000000) (-443226429/312500000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-860596723/2500000000) (144385031/200000000) hT hS22 (by norm_num)
  have f2 := imul_nx (394619439/10000000000) (710452049/10000000000) hM hI22 (by norm_num)
  have f3 := icmul (-11129767957/5000000000) (-5369248291/2500000000) (((22:ℕ)):ℝ) (by positivity) hi22 (by norm_num)
  have hPI : (17324154223/10000000000) ≤ PIm 22 σ t ∧ PIm 22 σ t ≤ (1163366721/400000000) := isub (17324154223/10000000000) (1163366721/400000000) (isub (-4152838941/10000000000) (6824632111/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (39/64) ≤ σ ∧ σ ≤ (157/256) := ⟨h1, h2⟩
  have h2s : (7/32) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (29/128) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-45141779/1000000000) (-216812123/5000000000) hM hr22 (by norm_num)
  have u2 := imul_px (-7082579609/5000000000) (-6830371189/5000000000) hT hi22 (by norm_num)
  have hY := iadd (-913536063/625000000) (-440448957/312500000) u1 u2 (by norm_num)
  have v1 := imul_nn (15690682411/10000000000) (404470339/250000000) hT hr22 (by norm_num)
  have v2 := imul_nx (37752527/1000000000) (197616619/5000000000) hM hi22 (by norm_num)
  have hYI := isub (15295449173/10000000000) (1580128829/1000000000) v1 v2 (by norm_num)
  have hm := imul_py (-2395629883/10000000000) (-1178283691/5000000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-1962395629883/10000000000) (-980255649387/5000000000) hm hsq (by norm_num)
  have hwi := imul_nn (7652645111/2500000000) (203/64) hT h2s (by norm_num)
  have g1 := imul_py (-113390117953/5000000000) (-109915181873/5000000000) hw hr22 (by norm_num)
  have g2 := imul_px (-1604646943/5000000000) (-597657479/2000000000) hwi hi22 (by norm_num)
  have hZ := iadd (-3593586403/156250000) (-222818651141/10000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (3432336777/10000000000) (3579602/9765625) hwi hr22 (by norm_num)
  have g4 := imul_nx (47847599729/2500000000) (99277309093/5000000000) hw hi22 (by norm_num)
  have hZI := isub (-195122281409/10000000000) (-46931221617/2500000000) g3 g4 (by norm_num)
  have hPR2 : (80943453/156250000) ≤ PRe2 22 σ t ∧ PRe2 22 σ t ≤ (8852441307/5000000000) := PRe2_encl 22 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (8684410527/10000000000) ≤ PIm2 22 σ t ∧ PIm2 22 σ t ≤ (5181341081/2500000000) := PIm2_encl 22 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (80943453/156250000)^2 ≤ PRe2 22 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (8684410527/10000000000)^2 ≤ PIm2 22 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 22 σ t (39/64) (157/256) (14) (1275415/8388608) (80943453/156250000) (8684410527/10000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp22.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile3 (σ t : ℝ) (h1 : (157/256) ≤ σ) (h2 : σ ≤ (79/128)) (h3 : (57317/4096) ≤ t) (h4 : t ≤ (14)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (57317/4096) ≤ t ∧ t ≤ (14) := ⟨h3, h4⟩
  have hM : (-99/256) ≤ σ - 1 ∧ σ - 1 ≤ (-49/128) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (5468873/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (10967407/16777216) := rpow_mid 2 (by norm_num) rp60 rp61 h1 h2
  have hx2r : (19864558474050502719/2048000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (2426015131962919/250000000000000) := imul_nn (19864558474050502719/2048000000000000000) (2426015131962919/250000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (1790987/524288) (1793525/524288) hx2r (by norm_num)
  have hd2 := dtrig _ (7001/2048) (1269/524288) (by norm_num) hx2
  have hc2r : (-9625788603/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1922505681/2000000000) := cos_encl2 _ (7001/2048) (isub (-9625788603/10000000000) (-1922505681/2000000000) (imul_py (-9619172593/10000000000) (-1923828883/2000000000) pt98.1 hd2.1 (by norm_num)) (imul_nx (-661601/1000000000) (661601/1000000000) pt98.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-2756690371/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2710117383/10000000000) := sin_encl2 _ (7001/2048) (iadd (-2756690371/10000000000) (-2710117383/10000000000) (imul_py (-2733407881/10000000000) (-2733399873/10000000000) pt98.2 hd2.1 (by norm_num)) (imul_nx (-2328249/1000000000) (2328249/1000000000) pt98.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-9625788603/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-1922505681/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-2756690371/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-2710117383/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-6292458851/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-6266796237/10000000000) := imul_px (-6292458851/10000000000) (-6266796237/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (-56314739/312500000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-883417593/5000000000) := imul_px (-56314739/312500000) (-883417593/5000000000) hp2 hs2 (by norm_num)
  have hS2 : (3707541149/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (3733203763/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-56314739/312500000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-883417593/5000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (8516213/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (8552843/16777216) := rpow_mid 3 (by norm_num) rp62 rp63 h1 h2
  have hx3r : (31484580274768320713/2048000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (7690286020682993/500000000000000) := imul_nn (31484580274768320713/2048000000000000000) (7690286020682993/500000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (2943237/1048576) (2950907/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (1439/512) (3835/1048576) (by norm_num) hx3
  have hc3r : (-9468917027/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-590317419/625000000) := cos_encl2 _ (1439/512) (isub (-9468917027/10000000000) (-590317419/625000000) (imul_py (-9457029491/10000000000) (-59106039/62500000) pt99.1 hd3.1 (by norm_num)) (imul_px (-742971/625000000) (742971/625000000) pt99.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (3215712697/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (3284909601/10000000000) := sin_encl2 _ (1439/512) (iadd (3215712697/10000000000) (3284909601/10000000000) (imul_nn (3250300279/10000000000) (3250322019/10000000000) pt99.2 hd3.1 (by norm_num)) (imul_nx (-17293791/5000000000) (17293791/5000000000) pt99.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-9468917027/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-590317419/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (3215712697/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (3284909601/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-4827151341/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-479437721/1000000000) := imul_px (-4827151341/10000000000) (-479437721/1000000000) hp3 hc3 (by norm_num)
  have hi3 : (1632314579/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (209326417/1250000000) := imul_nn (1632314579/10000000000) (209326417/1250000000) hp3 hs3 (by norm_num)
  have hS3 : (-69975637/625000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-1061173447/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (-169757069/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (-1844477/200000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (891345/2097152) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (7169485/16777216) := rpow_mid 4 (by norm_num) rp64 rp65 h1 h2
  have hx4r : (39729116948127657843/2048000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (485203026392273/25000000000000) := imul_nn (39729116948127657843/2048000000000000000) (485203026392273/25000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (576113/1048576) (586127/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (1135/2048) (5007/1048576) (by norm_num) hx4
  have hc4r : (1059749389/1250000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (8528350627/10000000000) := cos_encl2 _ (1135/2048) (isub (1059749389/1250000000) (8528350627/10000000000) (imul_nn (4251562199/5000000000) (8503221341/10000000000) pt100.1 hd4.1 (by norm_num)) (imul_px (-12564643/5000000000) (12564643/5000000000) pt100.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (5221962187/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (1060645751/2000000000) := sin_encl2 _ (1135/2048) (iadd (5221962187/10000000000) (1060645751/2000000000) (imul_nn (164455171/312500000) (526262547/1000000000) pt100.2 hd4.1 (by norm_num)) (imul_px (-8120657/2000000000) (8120657/2000000000) pt100.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (1059749389/1250000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (8528350627/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (5221962187/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (1060645751/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (3603371883/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (3644459361/10000000000) := imul_nn (3603371883/10000000000) (3644459361/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (554867969/2500000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (1133126587/5000000000) := imul_nn (554867969/2500000000) (1133126587/5000000000) hp4 hs4 (by norm_num)
  have hS4 : (2483761691/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (1291642957/5000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (2049714807/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (543507331/2500000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (3106663/8388608) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (6252517/16777216) := rpow_mid 5 (by norm_num) rp66 rp67 h1 h2
  have hx5r : (92248152826931832939/4096000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1126606538704493/50000000000000) := imul_nn (92248152826931832939/4096000000000000000) (1126606538704493/50000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (481285/131072) (482683/131072) hx5r (by norm_num)
  have hd5 := dtrig _ (7531/2048) (699/131072) (by norm_num) hx5
  have hc5r : (-345062899/400000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8572011141/10000000000) := cos_encl2 _ (7531/2048) (isub (-345062899/400000000) (-8572011141/10000000000) (imul_py (-8599352951/10000000000) (-1719846133/2000000000) pt101.1 hd5.1 (by norm_num)) (imul_nx (-6804881/2500000000) (6804881/2500000000) pt101.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-5149890539/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-5058098173/10000000000) := sin_encl2 _ (7531/2048) (iadd (-5149890539/10000000000) (-5058098173/10000000000) (imul_py (-5104030647/10000000000) (-1020791613/2000000000) pt101.2 hd5.1 (by norm_num)) (imul_nx (-11464973/2500000000) (11464973/2500000000) pt101.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-345062899/400000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-8572011141/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-5149890539/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-5058098173/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-803735719/2500000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-634917017/2000000000) := imul_px (-803735719/2500000000) (-634917017/2000000000) hp5 hc5 (by norm_num)
  have hi5 : (-1919256339/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-936615851/5000000000) := imul_px (-1919256339/10000000000) (-936615851/5000000000) hp5 hs5 (by norm_num)
  have hS5 : (-146236237/2000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-591299171/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (32614617/2500000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (150398811/5000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (86751/262144) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (5591065/16777216) := rpow_mid 6 (by norm_num) rp68 rp69 h1 h2
  have hx6r : (102698277497690894357/4096000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (2508463256920523/100000000000000) := imul_nn (102698277497690894357/4096000000000000000) (2508463256920523/100000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (1631303/262144) (1634489/262144) hx6r (by norm_num)
  have hd6 := dtrig _ (12757/2048) (1593/262144) (by norm_num) hx6
  have hc6r : (9981850209/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4994308181/5000000000) := cos_encl2 _ (12757/2048) (isub (9981850209/10000000000) (4994308181/5000000000) (imul_nn (9985141101/10000000000) (998532547/1000000000) pt102.1 hd6.1 (by norm_num)) (imul_nx (-822723/2500000000) (822723/2500000000) pt102.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-602227909/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-24043/500000) := sin_encl2 _ (12757/2048) (iadd (-602227909/10000000000) (-24043/500000) (imul_py (-108309791/2000000000) (-270769477/5000000000) pt102.2 hd6.1 (by norm_num)) (imul_px (-30339477/5000000000) (30339477/5000000000) pt102.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (9981850209/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (4994308181/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-602227909/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-24043/500000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (412910217/1250000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (832185199/2500000000) := imul_nn (412910217/1250000000) (832185199/2500000000) hp6 hc6 (by norm_num)
  have hi6 : (-8027781/400000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-159130423/10000000000) := imul_px (-8027781/400000000) (-159130423/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (2572100551/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (21899533/80000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (-70236057/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (141667199/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (2524095/8388608) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (2543357/8388608) := rpow_mid 7 (by norm_num) rp70 rp71 h1 h2
  have hx7r : (111533732013349841143/4096000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (3405342760848357/125000000000000) := imul_nn (111533732013349841143/4096000000000000000) (3405342760848357/125000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (1099445/524288) (1106251/524288) hx7r (by norm_num)
  have hd7 := dtrig _ (1077/512) (3403/524288) (by norm_num) hx7
  have hc7r : (-2567344919/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2511378579/5000000000) := cos_encl2 _ (1077/512) (isub (-2567344919/5000000000) (-2511378579/5000000000) (imul_py (-507877699/1000000000) (-2539335003/5000000000) pt103.1 hd7.1 (by norm_num)) (imul_px (-3494553/625000000) (3494553/625000000) pt103.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (8581145549/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (8647256719/10000000000) := sin_encl2 _ (1077/512) (iadd (8581145549/10000000000) (8647256719/10000000000) (imul_nn (1722822081/2000000000) (8614291863/10000000000) pt103.2 hd7.1 (by norm_num)) (imul_nx (-4120607/1250000000) (4120607/1250000000) pt103.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-2567344919/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-2511378579/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (8581145549/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (8647256719/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-778397879/5000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-755662693/5000000000) := imul_px (-778397879/5000000000) (-755662693/5000000000) hp7 hc7 (by norm_num)
  have hi7 : (516405739/2000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (1310888583/5000000000) := imul_nn (516405739/2000000000) (1310888583/5000000000) hp7 hs7 (by norm_num)
  have hS7 : (1015304793/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (1226116239/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (1255896319/5000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (552688873/2000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (36319/131072) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (146461/524288) := rpow_mid 8 (by norm_num) rp72 rp73 h1 h2
  have hx8r : (119187350844409568617/4096000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (14556090791765089/500000000000000) := imul_nn (119187350844409568617/4096000000000000000) (14556090791765089/500000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (4158369/1048576) (4172895/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (1017/256) (7263/1048576) (by norm_num) hx8
  have hc8r : (-135841359/200000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6689580693/10000000000) := cos_encl2 _ (1017/256) (isub (-135841359/200000000) (-6689580693/10000000000) (imul_py (-3370452587/5000000000) (-6740743469/10000000000) pt104.1 hd8.1 (by norm_num)) (imul_nx (-6395347/1250000000) (6395347/1250000000) pt104.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-3716589309/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1834904793/2500000000) := sin_encl2 _ (1017/256) (iadd (-3716589309/5000000000) (-1834904793/2500000000) (imul_py (-7386487491/10000000000) (-7386310299/10000000000) pt104.2 hd8.1 (by norm_num)) (imul_nx (-46691127/10000000000) (46691127/10000000000) pt104.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-135841359/200000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-6689580693/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-3716589309/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-1834904793/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-474344761/2500000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-1853629159/10000000000) := imul_px (-474344761/2500000000) (-1853629159/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (-259559339/1250000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-254218701/1250000000) := imul_px (-259559339/1250000000) (-254218701/1250000000) hp8 hs8 (by norm_num)
  have hS8 : (-882074251/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-15687823/250000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (217658963/5000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (729694757/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (4322879/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (4360147/16777216) := rpow_mid 9 (by norm_num) rp74 rp75 h1 h2
  have hx9r : (31484580274781618257/1024000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (15380572041359777/500000000000000) := imul_nn (31484580274781618257/1024000000000000000) (15380572041359777/500000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (2943237/524288) (2950907/524288) hx9r (by norm_num)
  have hd9 := dtrig _ (1439/256) (3835/524288) (by norm_num) hx9
  have hc9r : (1568380409/2000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (1983012417/2500000000) := cos_encl2 _ (1439/256) (isub (1568380409/2000000000) (1983012417/2500000000) (imul_nn (7886870357/10000000000) (1971770339/2500000000) pt105.1 hd9.1 (by norm_num)) (imul_nx (-5621039/1250000000) (5621039/1250000000) pt105.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-620536973/1000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3044911139/5000000000) := sin_encl2 _ (1439/256) (iadd (-620536973/1000000000) (-3044911139/5000000000) (imul_py (-6147678237/10000000000) (-6147513771/10000000000) pt105.2 hd9.1 (by norm_num)) (imul_px (-57691493/10000000000) (57691493/10000000000) pt105.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (1568380409/2000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (1983012417/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-620536973/1000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-3044911139/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (1010286619/5000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (64419401/312500000) := imul_nn (1010286619/5000000000) (64419401/312500000) hp9 hc9 (by norm_num)
  have hi9 : (-806341297/5000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-78456297/500000000) := imul_px (-806341297/5000000000) (-78456297/500000000) hp9 hs9 (by norm_num)
  have hS9 : (1138498987/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (179238489/1250000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-294341167/2500000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-839431183/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (4050719/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (4087323/16777216) := rpow_mid 10 (by norm_num) rp76 rp77 h1 h2
  have hx10r : (13197726977508608587/409600000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (8059047825482283/250000000000000) := imul_nn (13197726977508608587/409600000000000000) (8059047825482283/250000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (843819/1048576) (860117/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (13/16) (8149/1048576) (by norm_num) hx10
  have hc10r : (6820226249/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (433329833/625000000) := cos_encl2 _ (13/16) (isub (6820226249/10000000000) (433329833/625000000) (imul_nn (3438323977/5000000000) (6876855623/10000000000) pt106.1 hd10.1 (by norm_num)) (imul_px (-11284341/2000000000) (11284341/2000000000) pt106.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (3603211941/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (3656764991/5000000000) := sin_encl2 _ (13/16) (iadd (3603211941/5000000000) (3656764991/5000000000) (imul_nn (7259867311/10000000000) (7260086553/10000000000) pt106.2 hd10.1 (by norm_num)) (imul_px (-53443429/10000000000) (53443429/10000000000) pt106.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (6820226249/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (433329833/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (3603211941/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (3656764991/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (329337359/2000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (844554421/5000000000) := imul_nn (329337359/2000000000) (844554421/5000000000) hp10 hc10 (by norm_num)
  have hi10 : (347986199/2000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (17817473/100000000) := imul_nn (347986199/2000000000) (17817473/100000000) hp10 hs10 (by norm_num)
  have hS10 : (1392592891/5000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (1561508377/5000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (562566327/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (942316117/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (3819311/16777216) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (3855259/16777216) := rpow_mid 11 (by norm_num) rp78 rp79 h1 h2
  have hx11r : (68720081675465262289/2048000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (16785266909594841/500000000000000) := imul_nn (68720081675465262289/2048000000000000000) (16785266909594841/500000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (2242227/1048576) (2259277/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (1099/512) (8525/1048576) (by norm_num) hx11
  have hc11r : (-5512317181/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1343936057/2500000000) := cos_encl2 _ (1099/512) (isub (-5512317181/10000000000) (-1343936057/2500000000) (imul_py (-5444120667/10000000000) (-2721970371/5000000000) pt107.1 hd11.1 (by norm_num)) (imul_px (-34098257/5000000000) (34098257/5000000000) pt107.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (2085910217/2500000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1686488059/2000000000) := sin_encl2 _ (1099/512) (iadd (2085910217/2500000000) (1686488059/2000000000) (imul_nn (838790197/1000000000) (8388179193/10000000000) pt107.2 hd11.1 (by norm_num)) (imul_nx (-22130551/5000000000) (22130551/5000000000) pt107.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-5512317181/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-1343936057/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (2085910217/2500000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (1686488059/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-126668277/1000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-1223781053/10000000000) := imul_px (-126668277/1000000000) (-1223781053/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (1899418791/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (968850891/5000000000) := imul_nn (1899418791/10000000000) (968850891/5000000000) hp11 hs11 (by norm_num)
  have hS11 : (379625753/2500000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (1899235701/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (1230992559/5000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (2880017899/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (3619615/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (1827463/8388608) := rpow_mid 12 (by norm_num) rp80 rp81 h1 h2
  have hx12r : (142427394445845089971/4096000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (17394346548522251/500000000000000) := imul_nn (142427394445845089971/4096000000000000000) (17394346548522251/500000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (1759711/524288) (1768481/524288) hx12r (by norm_num)
  have hd12 := dtrig _ (6891/2048) (4385/524288) (by norm_num) hx12
  have hc12r : (-4885276831/5000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4866596867/5000000000) := cos_encl2 _ (6891/2048) (isub (-4885276831/5000000000) (-4866596867/5000000000) (imul_py (-4876022121/5000000000) (-4875851577/5000000000) pt108.1 hd12.1 (by norm_num)) (imul_nx (-925471/500000000) (925471/500000000) pt108.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-2294623077/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1065709431/5000000000) := sin_encl2 _ (6891/2048) (iadd (-2294623077/10000000000) (-1065709431/5000000000) (imul_py (-276632459/1250000000) (-2212982267/10000000000) pt108.2 hd12.1 (by norm_num)) (imul_nx (-16312681/2000000000) (16312681/2000000000) pt108.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-4885276831/5000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-4866596867/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-2294623077/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-1065709431/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-425704129/2000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-2099896313/10000000000) := imul_px (-425704129/2000000000) (-2099896313/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (-62485617/1250000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-57480601/1250000000) := imul_px (-62485617/1250000000) (-57480601/1250000000) hp12 hs12 (by norm_num)
  have hS12 : (-610017633/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-50165153/2500000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (981050091/5000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (2420173091/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (1722573/8388608) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (3479843/16777216) := rpow_mid 13 (by norm_num) rp82 rp83 h1 h2
  have hx13r : (147015202321569152883/4096000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (1795464550223701/50000000000000) := imul_nn (147015202321569152883/4096000000000000000) (1795464550223701/50000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (4693799/1048576) (4711641/1048576) hx13r (by norm_num)
  have hd13 := dtrig _ (9185/2048) (8921/1048576) (by norm_num) hx13
  have hc13r : (-1169280739/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1086355289/5000000000) := cos_encl2 _ (9185/2048) (isub (-1169280739/5000000000) (-1086355289/5000000000) (imul_py (-1127838423/5000000000) (-225559521/1000000000) pt109.1 hd13.1 (by norm_num)) (imul_nx (-10360579/1250000000) (10360579/1250000000) pt109.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-9761465677/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4861365861/5000000000) := sin_encl2 _ (9185/2048) (iadd (-9761465677/10000000000) (-4861365861/5000000000) (imul_py (-974227499/1000000000) (-9741922409/10000000000) pt109.2 hd13.1 (by norm_num)) (imul_nx (-19190687/10000000000) (19190687/10000000000) pt109.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-1169280739/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-1086355289/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-9761465677/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-4861365861/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-121263069/2500000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-223079477/5000000000) := imul_px (-121263069/2500000000) (-223079477/5000000000) hp13 hc13 (by norm_num)
  have hi13 : (-2024672509/10000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-499132727/2500000000) := imul_px (-2024672509/10000000000) (-499132727/2500000000) hp13 hs13 (by norm_num)
  have hS13 : (-1095069909/10000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-323409783/5000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (-62572327/10000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (423642183/10000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (205695/1048576) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (831307/4194304) := rpow_mid 14 (by norm_num) rp84 rp85 h1 h2
  have hx14r : (1890785612018799743/51200000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (2309175163414133/62500000000000) := imul_nn (1890785612018799743/51200000000000000) (2309175163414133/62500000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (5780865/1048576) (5799551/1048576) hx14r (by norm_num)
  have hd14 := dtrig _ (11309/2048) (9343/1048576) (by norm_num) hx14
  have hc14r : (3589125381/5000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (114085359/156250000) := cos_encl2 _ (11309/2048) (isub (3589125381/5000000000) (114085359/156250000) (imul_nn (723971317/1000000000) (905000071/1250000000) pt110.1 hd14.1 (by norm_num)) (imul_nx (-7682801/1250000000) (7682801/1250000000) pt110.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-3481254409/5000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-683321559/1000000000) := sin_encl2 _ (11309/2048) (iadd (-3481254409/5000000000) (-683321559/1000000000) (imul_py (-1379599823/2000000000) (-6897725293/10000000000) pt110.2 hd14.1 (by norm_num)) (imul_px (-64509703/10000000000) (64509703/10000000000) pt110.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (3589125381/5000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (114085359/156250000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-3481254409/5000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-683321559/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (281625803/2000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (1447142907/10000000000) := imul_nn (281625803/2000000000) (1447142907/10000000000) hp14 hc14 (by norm_num)
  have hi14 : (-1379962521/10000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-41888901/312500000) := imul_px (-1379962521/10000000000) (-41888901/312500000) hp14 hs14 (by norm_num)
  have hS14 : (156529553/5000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (800323341/10000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-22539607/156250000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (-916802649/10000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (385/2048) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (1593733/8388608) := rpow_mid 15 (by norm_num) rp86 rp87 h1 h2
  have hx15r : (155217313376521549907/4096000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (74048247686413/1953125000000) := imul_nn (155217313376521549907/4096000000000000000) (74048247686413/1953125000000) hT hL15 (by norm_num)
  have hx15 := ared 6 (205081/1048576) (223975/1048576) hx15r (by norm_num)
  have hd15 := dtrig _ (419/2048) (9447/1048576) (by norm_num) hx15
  have hc15r : (1954548533/2000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (9809747887/10000000000) := cos_encl2 _ (419/2048) (isub (1954548533/2000000000) (9809747887/10000000000) (imul_nn (4895523293/5000000000) (4895721983/5000000000) pt111.1 hd15.1 (by norm_num)) (imul_px (-18303921/10000000000) (18303921/10000000000) pt111.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (1943358637/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1059935203/5000000000) := sin_encl2 _ (419/2048) (iadd (1943358637/10000000000) (1059935203/5000000000) (imul_nn (1015786647/5000000000) (2031655749/10000000000) pt111.2 hd15.1 (by norm_num)) (imul_px (-88214657/10000000000) (88214657/10000000000) pt111.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (1954548533/2000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (9809747887/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (1943358637/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (1059935203/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (229645137/1250000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (1863732211/10000000000) := imul_nn (229645137/1250000000) (1863732211/10000000000) hp15 hc15 (by norm_num)
  have hi15 : (7306573/200000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (40274947/1000000000) := imul_nn (7306573/200000000) (40274947/1000000000) hp15 hs15 (by norm_num)
  have hS15 : (1075110101/5000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (10406467/39062500) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-538603099/5000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-514053179/10000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (3030761/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (3063769/16777216) := rpow_mid 16 (by norm_num) rp88 rp89 h1 h2
  have hx16r : (79458233896281853457/2048000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (4852030263921183/125000000000000) := imul_nn (79458233896281853457/2048000000000000000) (4852030263921183/125000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (1152051/1048576) (1171405/1048576) hx16r (by norm_num)
  have hd16 := dtrig _ (2269/2048) (9677/1048576) (by norm_num) hx16
  have hc16r : (438255853/1000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (4547899609/10000000000) := cos_encl2 _ (2269/2048) (isub (438255853/1000000000) (4547899609/10000000000) (imul_nn (558141749/1250000000) (4465324147/10000000000) pt112.1 hd16.1 (by norm_num)) (imul_px (-41287731/5000000000) (41287731/5000000000) pt112.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (4453042187/5000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (449444187/500000000) := sin_encl2 _ (2269/2048) (iadd (4453042187/5000000000) (449444187/500000000) (imul_nn (447364677/500000000) (4473837287/5000000000) pt112.2 hd16.1 (by norm_num)) (imul_px (-20604583/5000000000) (20604583/5000000000) pt112.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (438255853/1000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (4547899609/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (4453042187/5000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (449444187/500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (791697947/10000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (51907129/625000000) := imul_nn (791697947/10000000000) (51907129/625000000) hp16 hc16 (by norm_num)
  have hi16 : (804430639/5000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (410375943/2500000000) := imul_nn (804430639/5000000000) (410375943/2500000000) hp16 hs16 (by norm_num)
  have hS16 : (2941918149/10000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (218410601/625000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (13291377/250000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (1127450593/10000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (2919455/16777216) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (1475975/8388608) := rpow_mid 17 (by norm_num) rp90 rp91 h1 h2
  have hx17r : (40597822310304063623/1024000000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (19832493408399777/500000000000000) := imul_nn (40597822310304063623/1024000000000000000) (19832493408399777/500000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (2041781/1048576) (2061387/1048576) hx17r (by norm_num)
  have hd17 := dtrig _ (4007/2048) (9803/1048576) (by norm_num) hx17
  have hc17r : (-1924564561/5000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-459465853/1250000000) := cos_encl2 _ (4007/2048) (isub (-1924564561/5000000000) (-459465853/1250000000) (imul_py (-1881255093/5000000000) (-23514661/62500000) pt113.1 hd17.1 (by norm_num)) (imul_px (-10827367/1250000000) (10827367/1250000000) pt113.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (9229597549/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (9300352879/10000000000) := sin_encl2 _ (4007/2048) (iadd (9229597549/10000000000) (9300352879/10000000000) (imul_nn (4632386383/5000000000) (4632588831/5000000000) pt113.2 hd17.1 (by norm_num)) (imul_nx (-35175217/10000000000) (35175217/10000000000) pt113.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (-1924564561/5000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-459465853/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (9229597549/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (9300352879/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (-169313501/2500000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-639624539/10000000000) := imul_px (-169313501/2500000000) (-639624539/10000000000) hp17 hc17 (by norm_num)
  have hi17 : (40151767/250000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (1636396449/10000000000) := imul_nn (40151767/250000000) (1636396449/10000000000) hp17 hs17 (by norm_num)
  have hS17 : (452932829/2000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (2854945077/10000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (6680393/31250000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (1381923521/5000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (704565/4194304) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (2850265/16777216) := rpow_mid 18 (by norm_num) rp92 rp93 h1 h2
  have hx18r : (20708429755910069251/512000000000000000) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (1011630115263971/25000000000000) := imul_nn (20708429755910069251/512000000000000000) (1011630115263971/25000000000000) hT hL18 (by norm_num)
  have hx18 := ared 6 (2880013/1048576) (2900467/1048576) hx18r (by norm_num)
  have hd18 := dtrig _ (5645/2048) (10227/1048576) (by norm_num) hx18
  have hc18r : (-465185761/500000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-922997189/1000000000) := cos_encl2 _ (5645/2048) (isub (-465185761/500000000) (-922997189/1000000000) (imul_py (-9267063939/10000000000) (-9266623171/10000000000) pt114.1 hd18.1 (by norm_num)) (imul_px (-36651281/10000000000) (36651281/10000000000) pt114.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18r : (366729937/1000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (962061417/2500000000) := sin_encl2 _ (5645/2048) (iadd (366729937/1000000000) (962061417/2500000000) (imul_nn (3757683151/10000000000) (3757861887/10000000000) pt114.2 hd18.1 (by norm_num)) (imul_nx (-90383781/10000000000) (90383781/10000000000) pt114.1 hd18.2 (by norm_num)) (by norm_num))
  have hc18 : (-465185761/500000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-922997189/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc18r; exact hc18r
  have hs18 : (366729937/1000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (962061417/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs18r; exact hs18r
  have hr18 : (-1580599181/10000000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-96903967/625000000) := imul_px (-1580599181/10000000000) (-96903967/625000000) hp18 hc18 (by norm_num)
  have hi18 : (616038031/10000000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (130754947/2000000000) := imul_nn (616038031/10000000000) (130754947/2000000000) hp18 hs18 (by norm_num)
  have hS18 : (171016241/2500000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (260896321/2000000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (2753763791/10000000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (3417621777/10000000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (2725767/16777216) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (344663/2097152) := rpow_mid 19 (by norm_num) rp94 rp95 h1 h2
  have hx19r : (168766408968828906183/4096000000000000000) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (2576384106771419/62500000000000) := imul_nn (168766408968828906183/4096000000000000000) (2576384106771419/62500000000000) hT hL19 (by norm_num)
  have hx19 := ared 6 (3673503/1048576) (3694177/1048576) hx19r (by norm_num)
  have hd19 := dtrig _ (7195/2048) (10337/1048576) (by norm_num) hx19
  have hc19r : (-4676651639/5000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-29003941/31250000) := cos_encl2 _ (7195/2048) (isub (-4676651639/5000000000) (-29003941/31250000) (imul_py (-372700343/400000000) (-9317055823/10000000000) pt115.1 hd19.1 (by norm_num)) (imul_nx (-35794703/10000000000) (35794703/10000000000) pt115.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19r : (-930708933/2500000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-221184553/625000000) := sin_encl2 _ (7195/2048) (iadd (-930708933/2500000000) (-221184553/625000000) (imul_py (-907745627/2500000000) (-453850759/1250000000) pt115.2 hd19.1 (by norm_num)) (imul_nx (-11481653/1250000000) (11481653/1250000000) pt115.1 hd19.2 (by norm_num)) (by norm_num))
  have hc19 : (-4676651639/5000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-29003941/31250000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc19r; exact hc19r
  have hs19 : (-930708933/2500000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-221184553/625000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs19r; exact hs19r
  have hr19 : (-1537197861/10000000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-7539557/50000000) := imul_px (-1537197861/10000000000) (-7539557/50000000) hp19 hc19 (by norm_num)
  have hi19 : (-305920537/5000000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-287483957/5000000000) := imul_px (-305920537/5000000000) (-287483957/5000000000) hp19 hs19 (by norm_num)
  have hS19 : (-853132897/10000000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (-40685959/2000000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (2141922717/10000000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (2842653863/10000000000) := SI_step 18 hI18 hi19 (by norm_num)
  have hL20 := logb20
  have hp20 : (660207/4194304) ≤ (((20:ℕ)):ℝ)^(-σ) ∧ (((20:ℕ)):ℝ)^(-σ) ≤ (2671917/16777216) := rpow_mid 20 (by norm_num) rp96 rp97 h1 h2
  have hx20r : (171706386723240109533/4096000000000000000) ≤ t * Real.log (((20:ℕ)):ℝ) ∧ t * Real.log (((20:ℕ)):ℝ) ≤ (20970125914884209/500000000000000) := imul_nn (171706386723240109533/4096000000000000000) (20970125914884209/500000000000000) hT hL20 (by norm_num)
  have hx20 := ared 6 (2213223/524288) (2223769/524288) hx20r (by norm_num)
  have hd20 := dtrig _ (4333/1024) (5273/524288) (by norm_num) hx20
  have hc20r : (-18419239/39062500) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4536760811/10000000000) := cos_encl2 _ (4333/1024) (isub (-18419239/39062500) (-4536760811/10000000000) (imul_py (-925231997/2000000000) (-462592601/1000000000) pt116.1 hd20.1 (by norm_num)) (imul_nx (-89165199/10000000000) (89165199/10000000000) pt116.2 hd20.2 (by norm_num)) (by norm_num))
  have hs20r : (-2228028747/2500000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8818611859/10000000000) := sin_encl2 _ (4333/1024) (iadd (-2228028747/2500000000) (-8818611859/10000000000) (imul_py (-4432793809/5000000000) (-8865139229/10000000000) pt116.2 hd20.1 (by norm_num)) (imul_nx (-4652737/1000000000) (4652737/1000000000) pt116.1 hd20.2 (by norm_num)) (by norm_num))
  have hc20 : (-18419239/39062500) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ≤ (-4536760811/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc20r; exact hc20r
  have hs20 : (-2228028747/2500000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ≤ (-8818611859/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs20r; exact hs20r
  have hr20 : (-187739097/2500000000) ≤ rr 20 σ t ∧ rr 20 σ t ≤ (-89263953/1250000000) := imul_px (-187739097/2500000000) (-89263953/1250000000) hp20 hc20 (by norm_num)
  have hi20 : (-354832881/2500000000) ≤ ii 20 σ t ∧ ii 20 σ t ≤ (-1388099021/10000000000) := imul_px (-354832881/2500000000) (-1388099021/10000000000) hp20 hs20 (by norm_num)
  have hS20 : (-320817857/2000000000) ≤ SR 20 σ t ∧ SR 20 σ t ≤ (-917541419/10000000000) := SR_step 19 hS19 hr20 (by norm_num)
  have hI20 : (722591193/10000000000) ≤ SI 20 σ t ∧ SI 20 σ t ≤ (727277421/5000000000) := SI_step 19 hI19 hi20 (by norm_num)
  have hL21 := logb21
  have hp21 : (1281245/8388608) ≤ (((21:ℕ)):ℝ)^(-σ) ∧ (((21:ℕ)):ℝ)^(-σ) ≤ (20259/131072) := rpow_mid 21 (by norm_num) rp121 rp122 h1 h2
  have hx21r : (174502892562939443477/4096000000000000000) ≤ t * Real.log (((21:ℕ)):ℝ) ∧ t * Real.log (((21:ℕ)):ℝ) ≤ (133197856650439/3125000000000) := imul_nn (174502892562939443477/4096000000000000000) (133197856650439/3125000000000) hT hL21 (by norm_num)
  have hx21 := ared 6 (5142127/1048576) (5163409/1048576) hx21r (by norm_num)
  have hd21 := dtrig _ (629/128) (10641/1048576) (by norm_num) hx21
  have hc21r : (1903565229/10000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (2102515877/10000000000) := cos_encl2 _ (629/128) (isub (1903565229/10000000000) (2102515877/10000000000) (imul_nn (2002988981/10000000000) (16024737/80000000) pt117.1 hd21.1 (by norm_num)) (imul_nx (-12427969/1250000000) (12427969/1250000000) pt117.2 hd21.2 (by norm_num)) (by norm_num))
  have hs21r : (-4908827381/5000000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-977649533/1000000000) := sin_encl2 _ (629/128) (iadd (-4908827381/5000000000) (-977649533/1000000000) (imul_py (-4898663643/5000000000) (-4898411403/5000000000) pt117.2 hd21.1 (by norm_num)) (imul_px (-5081869/2500000000) (5081869/2500000000) pt117.1 hd21.2 (by norm_num)) (by norm_num))
  have hc21 : (1903565229/10000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ≤ (2102515877/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc21r; exact hc21r
  have hs21 : (-4908827381/5000000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ≤ (-977649533/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs21r; exact hs21r
  have hr21 : (290743521/10000000000) ≤ rr 21 σ t ∧ rr 21 σ t ≤ (162486531/5000000000) := imul_nn (290743521/10000000000) (162486531/5000000000) hp21 hc21 (by norm_num)
  have hi21 : (-1517455047/10000000000) ≤ ii 21 σ t ∧ ii 21 σ t ≤ (-186653223/1250000000) := imul_px (-1517455047/10000000000) (-186653223/1250000000) hp21 hs21 (by norm_num)
  have hS21 : (-328336441/2500000000) ≤ SR 21 σ t ∧ SR 21 σ t ≤ (-592568357/10000000000) := SR_step 20 hS20 hr21 (by norm_num)
  have hI21 : (-397431927/5000000000) ≤ SI 21 σ t ∧ SI 21 σ t ≤ (-19335471/5000000000) := SI_step 20 hI20 hi21 (by norm_num)
  have e1 := imul_nx (113421287/5000000000) (507895433/10000000000) hM hS21 (by norm_num)
  have e2 := imul_px (-2782023489/2500000000) (-541138277/10000000000) hT hI21 (by norm_num)
  have e3 := icmul (6105613941/10000000000) (3412217151/5000000000) (((21:ℕ)):ℝ) (by positivity) hr21 (by norm_num)
  have hPR : (-4795637441/10000000000) ≤ PRe 21 σ t ∧ PRe 21 σ t ≤ (3395595729/5000000000) := iadd (-4795637441/10000000000) (3395595729/5000000000) (iadd (-5450625691/5000000000) (-8310711/2500000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-2298355087/1250000000) (-8292050907/10000000000) hT hS21 (by norm_num)
  have f2 := imul_nx (14803719/10000000000) (307388757/10000000000) hM hI21 (by norm_num)
  have f3 := icmul (-31866555987/10000000000) (-3919717683/1250000000) (((21:ℕ)):ℝ) (by positivity) hi21 (by norm_num)
  have hPI : (12663512011/10000000000) ≤ PIm 21 σ t ∧ PIm 21 σ t ≤ (23559701361/10000000000) := isub (12663512011/10000000000) (23559701361/10000000000) (isub (-18694229453/10000000000) (-4153427313/5000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (157/256) ≤ σ ∧ σ ≤ (79/128) := ⟨h1, h2⟩
  have h2s : (29/128) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (15/64) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-125673177/10000000000) (-55650127/5000000000) hM hr21 (by norm_num)
  have u2 := imul_px (-10622185329/5000000000) (-10447658967/5000000000) hT hi21 (by norm_num)
  have hY := iadd (-4274008767/2000000000) (-5251654547/2500000000) u1 u2 (by norm_num)
  have v1 := imul_nn (4068492771/10000000000) (1137405717/2500000000) hT hr21 (by norm_num)
  have v2 := imul_nx (114325099/2000000000) (586828319/10000000000) hM hi21 (by norm_num)
  have hYI := isub (870416113/2500000000) (3977997373/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-1193389893/5000000000) (-469543457/2000000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-981193389893/5000000000) (-1960502448677/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (1585190773/500000000) (105/32) hT h2s (by norm_num)
  have g1 := imul_py (-31886142033/5000000000) (-11400067697/2000000000) hw hr21 (by norm_num)
  have g2 := imul_px (-4979149373/10000000000) (-4734095469/10000000000) hwi hi21 (by norm_num)
  have hZ := iadd (-68751433439/10000000000) (-30867216977/5000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (921767893/10000000000) (53315893/500000000) hwi hr21 (by norm_num)
  have g4 := imul_nx (58549456119/2000000000) (74445843079/2500000000) hw hi21 (by norm_num)
  have hZI := isub (-296861604423/10000000000) (-58336192547/2000000000) g3 g4 (by norm_num)
  have hPR2 : (679356063/1250000000) ≤ PRe2 21 σ t ∧ PRe2 21 σ t ≤ (2153904433/1250000000) := PRe2_encl 21 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (2374122771/2500000000) ≤ PIm2 21 σ t ∧ PIm2 21 σ t ≤ (10330702499/5000000000) := PIm2_encl 21 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (679356063/1250000000)^2 ≤ PRe2 21 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (2374122771/2500000000)^2 ≤ PIm2 21 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 21 σ t (157/256) (79/128) (14) (20259/131072) (679356063/1250000000) (2374122771/2500000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp21.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile4 (σ t : ℝ) (h1 : (79/128) ≤ σ) (h2 : σ ≤ (159/256)) (h3 : (28645/2048) ≤ t) (h4 : t ≤ (57317/4096)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (28645/2048) ≤ t ∧ t ≤ (57317/4096) := ⟨h3, h4⟩
  have hM : (-49/128) ≤ σ - 1 ∧ σ - 1 ≤ (-97/256) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (10908171/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (10937751/16777216) := rpow_mid 2 (by norm_num) rp123 rp124 h1 h2
  have hx2r : (1985520098711295603/204800000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (19864558474102661189/2048000000000000000) := imul_nn (1985520098711295603/204800000000000000) (19864558474102661189/2048000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (447183/131072) (447793/131072) hx2r (by norm_num)
  have hd2 := dtrig _ (437/128) (305/131072) (by norm_num) hx2
  have hc2r : (-4818676919/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9624803521/10000000000) := cos_encl2 _ (437/128) (isub (-4818676919/5000000000) (-9624803521/10000000000) (imul_py (-4815545859/5000000000) (-9631065641/10000000000) pt0.1 hd2.1 (by norm_num)) (imul_nx (-156553/250000000) (156553/250000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-1356760543/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-533738273/2000000000) := sin_encl2 _ (437/128) (iadd (-1356760543/5000000000) (-533738273/2000000000) (imul_py (-2691109869/10000000000) (-1345551291/5000000000) pt0.2 hd2.1 (by norm_num)) (imul_nx (-22411217/10000000000) (22411217/10000000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-4818676919/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-9624803521/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-1356760543/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-533738273/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-1256596763/2000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-391114513/625000000) := imul_px (-1256596763/2000000000) (-391114513/625000000) hp2 hc2 (by norm_num)
  have hi2 : (-55282969/312500000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-3470247/20000000) := imul_px (-55282969/312500000) (-3470247/20000000) hp2 hs2 (by norm_num)
  have hS2 : (743403237/2000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (233885487/625000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-55282969/312500000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-3470247/20000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (8281/16384) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4258109/8388608) := rpow_mid 3 (by norm_num) rp125 rp126 h1 h2
  have hx3r : (3146974900887131381/204800000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (62969160549641015683/4096000000000000000) := imul_nn (3146974900887131381/204800000000000000) (62969160549641015683/4096000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (1467735/524288) (1471657/524288) hx3r (by norm_num)
  have hd3 := dtrig _ (5741/2048) (1961/524288) (by norm_num) hx3
  have hc3r : (-4722692969/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9420488033/10000000000) := cos_encl2 _ (5741/2048) (isub (-4722692969/5000000000) (-9420488033/10000000000) (imul_py (-4716484989/5000000000) (-9432903993/10000000000) pt3.1 hd3.1 (by norm_num)) (imul_px (-310399/250000000) (310399/250000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (51315533/156250000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (3354781811/10000000000) := sin_encl2 _ (5741/2048) (iadd (51315533/156250000) (3354781811/10000000000) (imul_nn (3319476351/10000000000) (829874893/2500000000) pt3.2 hd3.1 (by norm_num)) (imul_nx (-35282239/10000000000) (35282239/10000000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-4722692969/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-9420488033/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (51315533/156250000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (3354781811/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-239726799/500000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-4761417321/10000000000) := imul_px (-239726799/500000000) (-4761417321/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (1659937221/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (13623263/80000000) := imul_nn (1659937221/10000000000) (13623263/80000000) hp3 hs3 (by norm_num)
  have hS3 : (-215503959/2000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-1019249529/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (-109117787/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (-10309/3200000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (3546125/8388608) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (7130765/16777216) := rpow_mid 4 (by norm_num) rp127 rp128 h1 h2
  have hx4r : (3971040197425255191/204800000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (3972911694817987363/204800000000000000) := imul_nn (3971040197425255191/204800000000000000) (3972911694817987363/204800000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (566531/1048576) (576253/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (279/512) (4861/1048576) (by norm_num) hx4
  have hc4r : (8527556219/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (8575707681/10000000000) := cos_encl2 _ (279/512) (isub (8527556219/10000000000) (8575707681/10000000000) (imul_nn (2137896501/2500000000) (1068959737/1250000000) pt6.1 hd4.1 (by norm_num)) (imul_px (-4805957/2000000000) (4805957/2000000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (128595329/250000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (326447299/625000000) := sin_encl2 _ (279/512) (iadd (128595329/250000000) (326447299/625000000) (imul_nn (2591728561/5000000000) (2591756411/5000000000) pt6.2 hd4.1 (by norm_num)) (imul_px (-19821981/5000000000) (19821981/5000000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (8527556219/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (8575707681/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (128595329/250000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (326447299/625000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (144194509/400000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (3644904863/10000000000) := imul_nn (144194509/400000000) (3644904863/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (271806187/1250000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (2219981169/10000000000) := imul_nn (271806187/1250000000) (2219981169/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (252734293/1000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (1312827667/5000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (2065331709/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (273470693/1250000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (6174387/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (6213331/16777216) := rpow_mid 5 (by norm_num) rp129 rp130 h1 h2
  have hx5r : (9220469800329613743/409600000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (9224815282703632183/409600000000000000) := imul_nn (9220469800329613743/409600000000000000) (9224815282703632183/409600000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (959719/262144) (962585/262144) hx5r (by norm_num)
  have hd5 := dtrig _ (7509/2048) (1433/262144) (by norm_num) hx5
  have hc5r : (-8681078613/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4313080241/5000000000) := cos_encl2 _ (7509/2048) (isub (-8681078613/10000000000) (-4313080241/5000000000) (imul_py (-2163421049/2500000000) (-8653554899/10000000000) pt9.1 hd5.1 (by norm_num)) (imul_nx (-27394417/10000000000) (27394417/10000000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-1011733421/2000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-496398217/1000000000) := sin_encl2 _ (7509/2048) (iadd (-1011733421/2000000000) (-496398217/1000000000) (imul_py (-1252840519/2500000000) (-5011287199/10000000000) pt9.2 hd5.1 (by norm_num)) (imul_nx (-47305029/10000000000) (47305029/10000000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-8681078613/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-4313080241/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-1011733421/2000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-496398217/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-1607490029/5000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-3174618073/10000000000) := imul_px (-1607490029/5000000000) (-3174618073/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (-1873443911/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-5708923/31250000) := imul_px (-1873443911/10000000000) (-5708923/31250000) hp5 hs5 (by norm_num)
  have hS5 : (-85954641/1250000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-548962739/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (95943899/5000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (45113773/1250000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (5513341/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (5552069/16777216) := rpow_mid 6 (by norm_num) rp131 rp132 h1 h2
  have hx6r : (10264989999202176209/409600000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (20539655499559088113/819200000000000000) := imul_nn (10264989999202176209/409600000000000000) (20539655499559088113/819200000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (1628255/262144) (1631393/262144) hx6r (by norm_num)
  have hd6 := dtrig _ (12733/2048) (1569/262144) (by norm_num) hx6
  have hc6r : (9974173537/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (199644703/200000000) := cos_encl2 _ (12733/2048) (isub (9974173537/10000000000) (199644703/200000000) (imul_nn (9978114979/10000000000) (2494573427/2500000000) pt12.1 hd6.1 (by norm_num)) (imul_nx (-1970721/5000000000) (1970721/5000000000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-179561827/2500000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-119758029/2000000000) := sin_encl2 _ (12733/2048) (iadd (-179561827/2500000000) (-119758029/2000000000) (imul_py (-5268197/80000000) (-164628207/2500000000) pt12.2 hd6.1 (by norm_num)) (imul_px (-59722683/10000000000) (59722683/10000000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (9974173537/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (199644703/200000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-179561827/2500000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-119758029/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (3277720207/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (33034121/100000000) := imul_nn (3277720207/10000000000) (33034121/100000000) hp6 hc6 (by norm_num)
  have hi6 : (-29711117/1250000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-39354971/2000000000) := imul_px (-29711117/1250000000) (-39354971/2000000000) hp6 hs6 (by norm_num)
  have hS6 : (2590083079/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (2754449361/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (-22900569/5000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (164135329/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (1252491/4194304) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (5048195/16777216) := rpow_mid 7 (by norm_num) rp133 rp134 h1 h2
  have hx7r : (11148119243932537291/409600000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (27883433003363611167/1024000000000000000) := imul_nn (11148119243932537291/409600000000000000) (27883433003363611167/1024000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (2185593/1048576) (2199175/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (2141/1024) (6791/1048576) (by norm_num) hx7
  have hc7r : (-251260611/500000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4912702629/10000000000) := cos_encl2 _ (2141/1024) (isub (-251260611/500000000) (-4912702629/10000000000) (imul_py (-496900953/1000000000) (-4968905319/10000000000) pt15.1 hd7.1 (by norm_num)) (imul_px (-5620269/1000000000) (5620269/1000000000) pt15.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (8645709313/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (54439087/62500000) := sin_encl2 _ (2141/1024) (iadd (8645709313/10000000000) (54439087/62500000) (imul_nn (4338945309/5000000000) (1735614523/2000000000) pt15.2 hd7.1 (by norm_num)) (imul_nx (-6436261/2000000000) (6436261/2000000000) pt15.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-251260611/500000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-4912702629/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (8645709313/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (54439087/62500000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-756032801/5000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-366754283/2500000000) := imul_px (-756032801/5000000000) (-366754283/2500000000) hp7 hc7 (by norm_num)
  have hi7 : (1290878427/5000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (2620879429/10000000000) := imul_nn (1290878427/5000000000) (2620879429/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (1078017477/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (1287432229/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (633988929/2500000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (1392507379/5000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (4611223/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (4648837/16777216) := rpow_mid 8 (by norm_num) rp135 rp136 h1 h2
  have hx8r : (11913120592278423829/409600000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (119187350844514229459/4096000000000000000) := imul_nn (11913120592278423829/409600000000000000) (119187350844514229459/4096000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (1035999/262144) (1039649/262144) hx8r (by norm_num)
  have hd8 := dtrig _ (2027/512) (1825/262144) (by norm_num) hx8
  have hc8r : (-1723009047/2500000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1358063271/2000000000) := cos_encl2 _ (2027/512) (isub (-1723009047/2500000000) (-1358063271/2000000000) (imul_py (-3420629583/5000000000) (-6841093377/10000000000) pt18.1 hd8.1 (by norm_num)) (imul_nx (-25388511/5000000000) (25388511/5000000000) pt18.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-7341266851/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7245834833/10000000000) := sin_encl2 _ (2027/512) (iadd (-7341266851/10000000000) (-7245834833/10000000000) (imul_py (-3646819609/5000000000) (-3646731233/5000000000) pt18.2 hd8.1 (by norm_num)) (imul_nx (-47627633/10000000000) (47627633/10000000000) pt18.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-1723009047/2500000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-1358063271/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-7341266851/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-7245834833/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-238716251/1250000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-1866320547/10000000000) := imul_px (-238716251/1250000000) (-1866320547/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (-508552089/2500000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-995759971/5000000000) := imul_px (-508552089/2500000000) (-995759971/5000000000) hp8 hs8 (by norm_num)
  have hS8 : (-831712531/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-289444159/5000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (3135921/62500000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (24796713/312500000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (4285935/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (1080721/4194304) := rpow_mid 9 (by norm_num) rp137 rp138 h1 h2
  have hx9r : (3146974900888460509/102400000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (125938321099231191187/4096000000000000000) := imul_nn (3146974900888460509/102400000000000000) (125938321099231191187/4096000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (5870941/1048576) (5886627/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (5741/1024) (7843/1048576) (by norm_num) hx9
  have hc9r : (7749124659/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (7843026297/10000000000) := cos_encl2 _ (5741/1024) (isub (7749124659/10000000000) (7843026297/10000000000) (imul_nn (7795966437/10000000000) (7796184519/10000000000) pt21.1 hd9.1 (by norm_num)) (imul_nx (-23420889/5000000000) (23420889/5000000000) pt21.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-6320860831/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6204059909/10000000000) := sin_encl2 _ (5741/1024) (iadd (-6320860831/10000000000) (-6204059909/10000000000) (imul_py (-6262547961/10000000000) (-6262372779/10000000000) pt21.2 hd9.1 (by norm_num)) (imul_px (-5831287/1000000000) (5831287/1000000000) pt21.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (7749124659/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (7843026297/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-6320860831/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-6204059909/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (1979604041/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (252608157/1250000000) := imul_nn (1979604041/10000000000) (252608157/1250000000) hp9 hc9 (by norm_num)
  have hi9 : (-814329033/5000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-396224819/2500000000) := imul_px (-814329033/5000000000) (-396224819/2500000000) hp9 hs9 (by norm_num)
  have hS9 : (114789151/1000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (720988469/5000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-563455353/5000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-39570223/500000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (250903/1048576) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (1012681/4194304) := rpow_mid 10 (by norm_num) rp139 rp140 h1 h2
  have hx10r : (1319150999775752719/40960000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (65988634887595430673/2048000000000000000) := imul_nn (1319150999775752719/40960000000000000) (65988634887595430673/2048000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (413995/524288) (422101/524288) hx10r (by norm_num)
  have hd10 := dtrig _ (1633/2048) (4053/524288) (by norm_num) hx10
  have hc10r : (3465217939/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (7041270411/10000000000) := cos_encl2 _ (1633/2048) (isub (3465217939/5000000000) (7041270411/10000000000) (imul_nn (6985748773/10000000000) (1746489379/2500000000) pt24.1 hd10.1 (by norm_num)) (imul_px (-11062579/2000000000) (11062579/2000000000) pt24.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (3550473583/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (7209170631/10000000000) := sin_encl2 _ (1633/2048) (iadd (3550473583/5000000000) (7209170631/10000000000) (imul_nn (7154951999/10000000000) (3577582899/5000000000) pt24.2 hd10.1 (by norm_num)) (imul_px (-54004833/10000000000) (54004833/10000000000) pt24.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (3465217939/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (7041270411/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (3550473583/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (7209170631/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (1658312943/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (340011633/2000000000) := imul_nn (1658312943/10000000000) (340011633/2000000000) hp10 hc10 (by norm_num)
  have hi10 : (1699112841/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (435149081/2500000000) := imul_nn (1699112841/10000000000) (435149081/2500000000) hp10 hs10 (by norm_num)
  have hS10 : (2806204453/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (3142035103/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (114440427/2000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (118648983/1250000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (472963/2097152) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (954829/4194304) := rpow_mid 11 (by norm_num) rp141 rp142 h1 h2
  have hx11r : (6868771008928249693/204800000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (137440163351035357371/4096000000000000000) := imul_nn (6868771008928249693/204800000000000000) (137440163351035357371/4096000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (2226033/1048576) (2242703/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (1091/512) (8335/1048576) (by norm_num) hx11
  have hc11r : (-268987037/500000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1311220931/2500000000) := cos_encl2 _ (1091/512) (isub (-268987037/500000000) (-1311220931/2500000000) (imul_py (-1328099037/2500000000) (-1328057079/2500000000) pt27.1 hd11.1 (by norm_num)) (imul_px (-4209037/625000000) (4209037/625000000) pt27.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (2107430239/2500000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (4257221883/5000000000) := sin_encl2 _ (1091/512) (iadd (2107430239/2500000000) (4257221883/5000000000) (imul_nn (2117987133/2500000000) (847221619/1000000000) pt27.2 hd11.1 (by norm_num)) (imul_nx (-5278447/1250000000) (5278447/1250000000) pt27.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-268987037/500000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-1311220931/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (2107430239/2500000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (4257221883/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-1224692457/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-9241089/78125000) := imul_px (-1224692457/10000000000) (-9241089/78125000) hp11 hc11 (by norm_num)
  have hi11 : (950562027/5000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (1938304383/10000000000) := imul_nn (950562027/5000000000) (1938304383/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (395377999/2500000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (1959175711/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (2473326189/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (2887496247/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (3584651/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (904905/4194304) := rpow_mid 12 (by norm_num) rp143 rp144 h1 h2
  have hx12r : (14236030196630083927/409600000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (142427394445949980081/4096000000000000000) := imul_nn (14236030196630083927/409600000000000000) (142427394445949980081/4096000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (1751067/524288) (1759717/524288) hx12r (by norm_num)
  have hd12 := dtrig _ (6857/2048) (4325/524288) (by norm_num) hx12
  have hc12r : (-9804357093/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9770187773/10000000000) := cos_encl2 _ (6857/2048) (isub (-9804357093/10000000000) (-9770187773/10000000000) (imul_py (-305857467/312500000) (-4893552961/5000000000) pt30.1 hd12.1 (by norm_num)) (imul_nx (-16918149/10000000000) (16918149/10000000000) pt30.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-532900581/2500000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-394010767/2000000000) := sin_encl2 _ (6857/2048) (iadd (-532900581/2500000000) (-394010767/2000000000) (imul_py (-2050862971/10000000000) (-512698297/2500000000) pt30.2 hd12.1 (by norm_num)) (imul_nx (-80739353/10000000000) (80739353/10000000000) pt30.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-9804357093/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-9770187773/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-532900581/2500000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-394010767/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-2115252437/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-2087516389/10000000000) := imul_px (-2115252437/10000000000) (-2087516389/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (-229942513/5000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-84185069/2000000000) := imul_px (-229942513/5000000000) (-84185069/2000000000) hp12 hs12 (by norm_num)
  have hS12 : (-533740441/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-64170339/5000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (2013441163/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (1233285451/5000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (3410801/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (3445151/16777216) := rpow_mid 13 (by norm_num) rp145 rp146 h1 h2
  have hx13r : (14694594868891771671/409600000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (14701520232167410031/409600000000000000) := imul_nn (14694594868891771671/409600000000000000) (14701520232167410031/409600000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (4675687/1048576) (4693913/1048576) hx13r (by norm_num)
  have hd13 := dtrig _ (4575/1024) (9113/1048576) (by norm_num) hx13
  have hc13r : (-2506154431/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-29217759/125000000) := cos_encl2 _ (4575/1024) (isub (-2506154431/10000000000) (-29217759/125000000) (imul_py (-2421833307/10000000000) (-605435461/2500000000) pt33.1 hd13.1 (by norm_num)) (imul_nx (-21080281/2500000000) (21080281/2500000000) pt33.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-972335281/1000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4840445447/5000000000) := sin_encl2 _ (4575/1024) (iadd (-972335281/1000000000) (-4840445447/5000000000) (imul_py (-4851152529/5000000000) (-4850969323/5000000000) pt33.2 hd13.1 (by norm_num)) (imul_nx (-2630969/1250000000) (2630969/1250000000) pt33.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-2506154431/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-29217759/125000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-972335281/1000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-4840445447/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-257315649/5000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-95039331/2000000000) := imul_px (-257315649/5000000000) (-95039331/2000000000) hp13 hc13 (by norm_num)
  have hi13 : (-399332269/2000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-123007567/625000000) := imul_px (-399332269/2000000000) (-123007567/625000000) hp13 hs13 (by norm_num)
  have hS13 : (-1048371739/10000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-603537333/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (8389909/5000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (49844983/1000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (1628683/8388608) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (3291125/16777216) := rpow_mid 14 (by norm_num) rp147 rp148 h1 h2
  have hx14r : (188989493017005491/5120000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (18907856120201123023/512000000000000000) := imul_nn (188989493017005491/5120000000000000) (18907856120201123023/512000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (5763057/1048576) (5781519/1048576) hx14r (by norm_num)
  have hd14 := dtrig _ (5637/1024) (9231/1048576) (by norm_num) hx14
  have hc14r : (7058981451/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1436573857/2000000000) := cos_encl2 _ (5637/1024) (isub (7058981451/10000000000) (1436573857/2000000000) (imul_nn (3560393699/5000000000) (3560531669/5000000000) pt36.1 hd14.1 (by norm_num)) (imul_nx (-61805947/10000000000) (61805947/10000000000) pt36.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-708340561/1000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2717873/3906250) := sin_encl2 _ (5637/1024) (iadd (-708340561/1000000000) (-2717873/3906250) (imul_py (-7020716271/10000000000) (-7020444219/10000000000) pt36.2 hd14.1 (by norm_num)) (imul_px (-62689339/10000000000) (62689339/10000000000) pt36.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (7058981451/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (1436573857/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-708340561/1000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-2717873/3906250) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (21414539/156250000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (704518577/5000000000) := imul_nn (21414539/156250000) (704518577/5000000000) hp14 hc14 (by norm_num)
  have hi14 : (-1389525729/10000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-675438469/5000000000) := imul_px (-1389525729/10000000000) (-675438469/5000000000) hp14 hs14 (by norm_num)
  have hS14 : (322158757/10000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (805499821/10000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-1372745911/10000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (-213106777/2500000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (3120733/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (3153925/16777216) := rpow_mid 15 (by norm_num) rp149 rp150 h1 h2
  have hx15r : (15514419602109181559/409600000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (606317630377447703/16000000000000000) := imul_nn (15514419602109181559/409600000000000000) (606317630377447703/16000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 6 (186525/1048576) (205667/1048576) hx15r (by norm_num)
  have hd15 := dtrig _ (383/2048) (9571/1048576) (by norm_num) hx15
  have hc15r : (4904131219/5000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (9842612523/10000000000) := cos_encl2 _ (383/2048) (isub (4904131219/5000000000) (9842612523/10000000000) (imul_nn (2456308207/2500000000) (9825642133/10000000000) pt39.1 hd15.1 (by norm_num)) (imul_px (-1697039/1000000000) (1697039/1000000000) pt39.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (442368341/2500000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1948920211/10000000000) := sin_encl2 _ (383/2048) (iadd (442368341/2500000000) (1948920211/10000000000) (imul_nn (929579031/5000000000) (1859235513/10000000000) pt39.2 hd15.1 (by norm_num)) (imul_px (-44842349/5000000000) (44842349/5000000000) pt39.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (4904131219/5000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (9842612523/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (442368341/2500000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (1948920211/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (45610917/250000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (370059749/2000000000) := imul_nn (45610917/250000000) (370059749/2000000000) hp15 hc15 (by norm_num)
  have hi15 : (164570031/5000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (183187371/5000000000) := imul_nn (164570031/5000000000) (183187371/5000000000) hp15 hs15 (by norm_num)
  have hS15 : (2146595437/10000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (1327899283/5000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-1043605849/10000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-243026183/5000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (1499057/8388608) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (1515383/8388608) := rpow_mid 16 (by norm_num) rp151 rp152 h1 h2
  have hx16r : (7942080394853162909/204800000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (39729116948167206573/1024000000000000000) := imul_nn (7942080394853162909/204800000000000000) (39729116948167206573/1024000000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (1133063/1048576) (1152505/1048576) hx16r (by norm_num)
  have hd16 := dtrig _ (279/256) (9721/1048576) (by norm_num) hx16
  have hc16r : (2271925313/5000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (941685701/2000000000) := cos_encl2 _ (279/256) (isub (2271925313/5000000000) (941685701/2000000000) (imul_nn (1156510041/2500000000) (4626238967/10000000000) pt42.1 hd16.1 (by norm_num)) (imul_px (-41094769/5000000000) (41094769/5000000000) pt42.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (88222771/100000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (8908434729/10000000000) := sin_encl2 _ (279/256) (iadd (88222771/100000000) (8908434729/10000000000) (imul_nn (4432582713/5000000000) (8865546403/10000000000) pt42.2 hd16.1 (by norm_num)) (imul_px (-21444163/5000000000) (21444163/5000000000) pt42.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (2271925313/5000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (941685701/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (88222771/100000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (8908434729/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (811993013/10000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (425283463/5000000000) := imul_nn (811993013/10000000000) (425283463/5000000000) hp16 hc16 (by norm_num)
  have hi16 : (1576554327/10000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (40232213/250000000) := imul_nn (1576554327/10000000000) (40232213/250000000) hp16 hs16 (by norm_num)
  have hS16 : (59171769/200000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (876591373/2500000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (266474239/5000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (561618077/5000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (2887323/16777216) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (729865/4194304) := rpow_mid 17 (by norm_num) rp153 rp154 h1 h2
  have hx17r : (4057869812023169051/102400000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (162391289241321431187/4096000000000000000) := imul_nn (4057869812023169051/102400000000000000) (162391289241321431187/4096000000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (1011099/524288) (1021029/524288) hx17r (by norm_num)
  have hd17 := dtrig _ (3969/2048) (4965/524288) (by norm_num) hx17
  have hc17r : (-3678347003/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3501411863/10000000000) := cos_encl2 _ (3969/2048) (isub (-3678347003/10000000000) (-3501411863/10000000000) (imul_py (-3589959921/10000000000) (-717959789/2000000000) pt45.1 hd17.1 (by norm_num)) (imul_px (-44193541/5000000000) (44193541/5000000000) pt45.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (9298975627/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (9367387883/10000000000) := sin_encl2 _ (3969/2048) (iadd (9298975627/10000000000) (9367387883/10000000000) (imul_nn (4666486249/5000000000) (2333347753/2500000000) pt45.2 hd17.1 (by norm_num)) (imul_nx (-33996871/10000000000) (33996871/10000000000) pt45.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (-3678347003/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-3501411863/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (9298975627/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (9367387883/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (-640081581/10000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-301292747/5000000000) := imul_px (-640081581/10000000000) (-301292747/5000000000) hp17 hc17 (by norm_num)
  have hi17 : (800166911/5000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (1630050793/10000000000) := imul_nn (800166911/5000000000) (1630050793/10000000000) hp17 hs17 (by norm_num)
  have hS17 : (2318506869/10000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (1451889999/5000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (21332823/100000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (2753286947/10000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (2786619/16777216) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (2818265/16777216) := rpow_mid 18 (by norm_num) rp155 rp156 h1 h2
  have hx18r : (2069867475122717287/51200000000000000) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (8283371902369289401/204800000000000000) := imul_nn (2069867475122717287/51200000000000000) (8283371902369289401/204800000000000000) hT hL18 (by norm_num)
  have hx18 := ared 6 (2860055/1048576) (2880489/1048576) hx18r (by norm_num)
  have hd18 := dtrig _ (2803/1024) (10217/1048576) (by norm_num) hx18
  have hc18r : (-4616077691/5000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4577531283/5000000000) := cos_encl2 _ (2803/1024) (isub (-4616077691/5000000000) (-4577531283/5000000000) (imul_py (-9193827189/10000000000) (-9193390759/10000000000) pt48.1 hd18.1 (by norm_num)) (imul_px (-38328193/10000000000) (38328193/10000000000) pt48.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18r : (3843873747/10000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1005806023/2500000000) := sin_encl2 _ (2803/1024) (iadd (3843873747/10000000000) (1005806023/2500000000) (imul_nn (1966727777/5000000000) (786728457/2000000000) pt48.2 hd18.1 (by norm_num)) (imul_nx (-89581807/10000000000) (89581807/10000000000) pt48.1 hd18.2 (by norm_num)) (by norm_num))
  have hc18 : (-4616077691/5000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-4577531283/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc18r; exact hc18r
  have hs18 : (3843873747/10000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (1005806023/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs18r; exact hs18r
  have hr18 : (-155083301/1000000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-304122821/2000000000) := imul_px (-155083301/1000000000) (-304122821/2000000000) hp18 hc18 (by norm_num)
  have hi18 : (159612471/2500000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (675827959/10000000000) := imul_nn (159612471/2500000000) (675827959/10000000000) hp18 hs18 (by norm_num)
  have hS18 : (767673859/10000000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (1383165893/10000000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (346466523/1250000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (1714557453/5000000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (673649/4194304) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (681443/4194304) := rpow_mid 19 (by norm_num) rp157 rp158 h1 h2
  have hx19r : (16868690911639143771/409600000000000000) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (21095801121116774689/512000000000000000) := imul_nn (16868690911639143771/409600000000000000) (21095801121116774689/512000000000000000) hT hL19 (by norm_num)
  have hx19 := ared 6 (913365/262144) (918571/262144) hx19r (by norm_num)
  have hd19 := dtrig _ (1789/512) (2603/262144) (by norm_num) hx19
  have hc19r : (-117740573/125000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1870042181/2000000000) := cos_encl2 _ (1789/512) (isub (-117740573/125000000) (-1870042181/2000000000) (imul_py (-2346239927/2500000000) (-9384497037/10000000000) pt51.1 hd19.1 (by norm_num)) (imul_nx (-8571533/2500000000) (8571533/2500000000) pt51.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19r : (-1773045649/5000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-335954221/1000000000) := sin_encl2 _ (1789/512) (iadd (-1773045649/5000000000) (-335954221/1000000000) (imul_py (-3452901867/10000000000) (-3452731641/10000000000) pt51.2 hd19.1 (by norm_num)) (imul_nx (-93189431/10000000000) (93189431/10000000000) pt51.1 hd19.2 (by norm_num)) (by norm_num))
  have hc19 : (-117740573/125000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-1870042181/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc19r; exact hc19r
  have hs19 : (-1773045649/5000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-335954221/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs19r; exact hs19r
  have hr19 : (-1530332361/10000000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-1501741463/10000000000) := imul_px (-1530332361/10000000000) (-1501741463/10000000000) hp19 hc19 (by norm_num)
  have hi19 : (-72016093/1250000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-539577543/10000000000) := imul_px (-72016093/1250000000) (-539577543/10000000000) hp19 hs19 (by norm_num)
  have hS19 : (-381329251/5000000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (-11857557/1000000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (27445043/125000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (2889537363/10000000000) := SI_step 18 hI18 hi19 (by norm_num)
  have e1 := imul_nx (43876/9765625) (36494401/1250000000) hM hS19 (by norm_num)
  have e2 := imul_nn (3838687777/1250000000) (40434475839/10000000000) hT hI19 (by norm_num)
  have e3 := icmul (-29076314859/10000000000) (-28533087797/10000000000) (((19:ℕ)):ℝ) (by positivity) hr19 (by norm_num)
  have hPR : (1678116381/10000000000) ≤ PRe 19 σ t ∧ PRe 19 σ t ≤ (48773373/40000000) := iadd (1678116381/10000000000) (48773373/40000000) (iadd (768860781/250000000) (40726431047/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-10672191739/10000000000) (-1658494727/10000000000) hT hS19 (by norm_num)
  have f2 := imul_py (-553075511/5000000000) (-166385573/2000000000) hM hI19 (by norm_num)
  have f3 := icmul (-1368305767/1250000000) (-10251973317/10000000000) (((19:ℕ)):ℝ) (by positivity) hi19 (by norm_num)
  have hPI : (411709443/10000000000) ≤ PIm 19 σ t ∧ PIm 19 σ t ≤ (10394102431/10000000000) := isub (411709443/10000000000) (10394102431/10000000000) (isub (-4920131937/5000000000) (-110468741/2000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (79/128) ≤ σ ∧ σ ≤ (159/256) := ⟨h1, h2⟩
  have h2s : (15/64) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (31/128) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (284509613/5000000000) (585830357/10000000000) hM hr19 (by norm_num)
  have u2 := imul_px (-8062004693/10000000000) (-754697203/1000000000) hT hi19 (by norm_num)
  have hY := iadd (-7492985467/10000000000) (-6961141673/10000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-10707282707/5000000000) (-5251145533/2500000000) hT hr19 (by norm_num)
  have v2 := imul_nx (204449303/10000000000) (44109857/2000000000) hM hi19 (by norm_num)
  have hYI := isub (-21635114699/10000000000) (-4241806287/2000000000) v1 v2 (by norm_num)
  have hm := imul_py (-37150383/156250000) (-2338562011/10000000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-392106471181/2000000000) (-244831111729/1250000000) hm hsq (by norm_num)
  have hwi := imul_nn (4097700119/1250000000) (8472571373/2500000000) hT h2s (by norm_num)
  have g1 := imul_nx (73534606383/2500000000) (300026610903/10000000000) hw hr19 (by norm_num)
  have g2 := imul_px (-976258381/5000000000) (-1768821569/10000000000) hwi hi19 (by norm_num)
  have hZ := iadd (29218590877/1000000000) (149128894667/5000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-2593170031/5000000000) (-4922948937/10000000000) hwi hr19 (by norm_num)
  have g4 := imul_nx (105684295773/10000000000) (56475952189/5000000000) hw hi19 (by norm_num)
  have hZI := isub (-2953456111/250000000) (-11060724471/1000000000) g3 g4 (by norm_num)
  have hPR2 : (161005109/250000000) ≤ PRe2 19 σ t ∧ PRe2 19 σ t ≤ (17247984183/10000000000) := PRe2_encl 19 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (2099614993/2000000000) ≤ PIm2 19 σ t ∧ PIm2 19 σ t ≤ (20726540287/10000000000) := PIm2_encl 19 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (161005109/250000000)^2 ≤ PRe2 19 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (2099614993/2000000000)^2 ≤ PIm2 19 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 19 σ t (79/128) (159/256) (57317/4096) (681443/4194304) (161005109/250000000) (2099614993/2000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp19.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile5 (σ t : ℝ) (h1 : (159/256) ≤ σ) (h2 : σ ≤ (5/8)) (h3 : (28645/2048) ≤ t) (h4 : t ≤ (57317/4096)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (28645/2048) ≤ t ∧ t ≤ (57317/4096) := ⟨h3, h4⟩
  have hM : (-97/256) ≤ σ - 1 ∧ σ - 1 ≤ (-3/8) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2719669/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (681761/1048576) := rpow_mid 2 (by norm_num) rp159 rp160 h1 h2
  have hx2r : (1985520098711295603/204800000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (19864558474102661189/2048000000000000000) := imul_nn (1985520098711295603/204800000000000000) (19864558474102661189/2048000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (447183/131072) (447793/131072) hx2r (by norm_num)
  have hd2 := dtrig _ (437/128) (305/131072) (by norm_num) hx2
  have hc2r : (-4818676919/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9624803521/10000000000) := cos_encl2 _ (437/128) (isub (-4818676919/5000000000) (-9624803521/10000000000) (imul_py (-4815545859/5000000000) (-9631065641/10000000000) pt0.1 hd2.1 (by norm_num)) (imul_nx (-156553/250000000) (156553/250000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-1356760543/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-533738273/2000000000) := sin_encl2 _ (437/128) (iadd (-1356760543/5000000000) (-533738273/2000000000) (imul_py (-2691109869/10000000000) (-1345551291/5000000000) pt0.2 hd2.1 (by norm_num)) (imul_nx (-22411217/10000000000) (22411217/10000000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-4818676919/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-9624803521/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-1356760543/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-533738273/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-6265995017/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-1560227857/2500000000) := imul_px (-6265995017/10000000000) (-1560227857/2500000000) hp2 hc2 (by norm_num)
  have hi2 : (-1764271593/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-1730431837/10000000000) := imul_px (-1764271593/10000000000) (-1730431837/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (3734004983/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (939772143/2500000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-1764271593/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-1730431837/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (8443431/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (8479749/16777216) := rpow_mid 3 (by norm_num) rp161 rp162 h1 h2
  have hx3r : (3146974900887131381/204800000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (62969160549641015683/4096000000000000000) := imul_nn (3146974900887131381/204800000000000000) (62969160549641015683/4096000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (1467735/524288) (1471657/524288) hx3r (by norm_num)
  have hd3 := dtrig _ (5741/2048) (1961/524288) (by norm_num) hx3
  have hc3r : (-4722692969/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9420488033/10000000000) := cos_encl2 _ (5741/2048) (isub (-4722692969/5000000000) (-9420488033/10000000000) (imul_py (-4716484989/5000000000) (-9432903993/10000000000) pt3.1 hd3.1 (by norm_num)) (imul_px (-310399/250000000) (310399/250000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (51315533/156250000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (3354781811/10000000000) := sin_encl2 _ (5741/2048) (iadd (51315533/156250000) (3354781811/10000000000) (imul_nn (3319476351/10000000000) (829874893/2500000000) pt3.2 hd3.1 (by norm_num)) (imul_nx (-35282239/10000000000) (35282239/10000000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-4722692969/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-9420488033/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (51315533/156250000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (3354781811/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-2387002169/5000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-1185256849/2500000000) := imul_px (-2387002169/5000000000) (-1185256849/2500000000) hp3 hc3 (by norm_num)
  have hi3 : (826414417/5000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (1695615513/10000000000) := imul_nn (826414417/5000000000) (1695615513/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (-207999871/2000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-122742353/1250000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (-111442759/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (-8704081/2500000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (1763487/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (7092255/16777216) := rpow_mid 4 (by norm_num) rp163 rp164 h1 h2
  have hx4r : (3971040197425255191/204800000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (3972911694817987363/204800000000000000) := imul_nn (3971040197425255191/204800000000000000) (3972911694817987363/204800000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (566531/1048576) (576253/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (279/512) (4861/1048576) (by norm_num) hx4
  have hc4r : (8527556219/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (8575707681/10000000000) := cos_encl2 _ (279/512) (isub (8527556219/10000000000) (8575707681/10000000000) (imul_nn (2137896501/2500000000) (1068959737/1250000000) pt6.1 hd4.1 (by norm_num)) (imul_px (-4805957/2000000000) (4805957/2000000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (128595329/250000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (326447299/625000000) := sin_encl2 _ (279/512) (iadd (128595329/250000000) (326447299/625000000) (imul_nn (2591728561/5000000000) (2591756411/5000000000) pt6.2 hd4.1 (by norm_num)) (imul_px (-19821981/5000000000) (19821981/5000000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (8527556219/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (8575707681/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (128595329/250000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (326447299/625000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (3585394509/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (3625220399/10000000000) := imul_nn (3585394509/10000000000) (3625220399/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (135169143/625000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (1103996033/5000000000) := imul_nn (135169143/625000000) (1103996033/5000000000) hp4 hs4 (by norm_num)
  have hS4 : (1272697577/5000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (105731263/400000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (2051263529/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (1086587871/5000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (6135691/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (771799/2097152) := rpow_mid 5 (by norm_num) rp165 rp166 h1 h2
  have hx5r : (9220469800329613743/409600000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (9224815282703632183/409600000000000000) := imul_nn (9220469800329613743/409600000000000000) (9224815282703632183/409600000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (959719/262144) (962585/262144) hx5r (by norm_num)
  have hd5 := dtrig _ (7509/2048) (1433/262144) (by norm_num) hx5
  have hc5r : (-8681078613/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4313080241/5000000000) := cos_encl2 _ (7509/2048) (isub (-8681078613/10000000000) (-4313080241/5000000000) (imul_py (-2163421049/2500000000) (-8653554899/10000000000) pt9.1 hd5.1 (by norm_num)) (imul_nx (-27394417/10000000000) (27394417/10000000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-1011733421/2000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-496398217/1000000000) := sin_encl2 _ (7509/2048) (iadd (-1011733421/2000000000) (-496398217/1000000000) (imul_py (-1252840519/2500000000) (-5011287199/10000000000) pt9.2 hd5.1 (by norm_num)) (imul_nx (-47305029/10000000000) (47305029/10000000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-8681078613/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-4313080241/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-1011733421/2000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-496398217/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-12779327/40000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-394340271/1250000000) := imul_px (-12779327/40000000) (-394340271/1250000000) hp5 hc5 (by norm_num)
  have hi5 : (-1861703021/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-1815406127/10000000000) := imul_px (-1861703021/10000000000) (-1815406127/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (-162359149/2500000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-511440593/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (47390127/2500000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (71553923/2000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (5474887/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (2756673/8388608) := rpow_mid 6 (by norm_num) rp167 rp168 h1 h2
  have hx6r : (10264989999202176209/409600000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (20539655499559088113/819200000000000000) := imul_nn (10264989999202176209/409600000000000000) (20539655499559088113/819200000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (1628255/262144) (1631393/262144) hx6r (by norm_num)
  have hd6 := dtrig _ (12733/2048) (1569/262144) (by norm_num) hx6
  have hc6r : (9974173537/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (199644703/200000000) := cos_encl2 _ (12733/2048) (isub (9974173537/10000000000) (199644703/200000000) (imul_nn (9978114979/10000000000) (2494573427/2500000000) pt12.1 hd6.1 (by norm_num)) (imul_nx (-1970721/5000000000) (1970721/5000000000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-179561827/2500000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-119758029/2000000000) := sin_encl2 _ (12733/2048) (iadd (-179561827/2500000000) (-119758029/2000000000) (imul_py (-5268197/80000000) (-164628207/2500000000) pt12.2 hd6.1 (by norm_num)) (imul_px (-59722683/10000000000) (59722683/10000000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (9974173537/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (199644703/200000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-179561827/2500000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-119758029/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (406857379/1250000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (820093099/2500000000) := imul_nn (406857379/1250000000) (820093099/2500000000) hp6 hc6 (by norm_num)
  have hi6 : (-236031171/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-97701203/5000000000) := imul_px (-236031171/10000000000) (-97701203/5000000000) hp6 hs6 (by norm_num)
  have hS6 : (651355609/2500000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (2768931803/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (-46470663/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (162367209/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (2486013/8388608) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (5009969/16777216) := rpow_mid 7 (by norm_num) rp169 rp170 h1 h2
  have hx7r : (11148119243932537291/409600000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (27883433003363611167/1024000000000000000) := imul_nn (11148119243932537291/409600000000000000) (27883433003363611167/1024000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (2185593/1048576) (2199175/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (2141/1024) (6791/1048576) (by norm_num) hx7
  have hc7r : (-251260611/500000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4912702629/10000000000) := cos_encl2 _ (2141/1024) (isub (-251260611/500000000) (-4912702629/10000000000) (imul_py (-496900953/1000000000) (-4968905319/10000000000) pt15.1 hd7.1 (by norm_num)) (imul_px (-5620269/1000000000) (5620269/1000000000) pt15.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (8645709313/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (54439087/62500000) := sin_encl2 _ (2141/1024) (iadd (8645709313/10000000000) (54439087/62500000) (imul_nn (4338945309/5000000000) (1735614523/2000000000) pt15.2 hd7.1 (by norm_num)) (imul_nx (-6436261/2000000000) (6436261/2000000000) pt15.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-251260611/500000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-4912702629/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (8645709313/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (54439087/62500000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-750307961/5000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-1455908131/10000000000) := imul_px (-750307961/5000000000) (-1455908131/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (640551619/2500000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (325129197/1250000000) := imul_nn (640551619/2500000000) (325129197/1250000000) hp7 hs7 (by norm_num)
  have hS7 : (552403257/5000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (164127959/1250000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (2515735813/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (552680157/2000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (2286959/8388608) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (1152807/4194304) := rpow_mid 8 (by norm_num) rp171 rp172 h1 h2
  have hx8r : (11913120592278423829/409600000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (119187350844514229459/4096000000000000000) := imul_nn (11913120592278423829/409600000000000000) (119187350844514229459/4096000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (1035999/262144) (1039649/262144) hx8r (by norm_num)
  have hd8 := dtrig _ (2027/512) (1825/262144) (by norm_num) hx8
  have hc8r : (-1723009047/2500000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1358063271/2000000000) := cos_encl2 _ (2027/512) (isub (-1723009047/2500000000) (-1358063271/2000000000) (imul_py (-3420629583/5000000000) (-6841093377/10000000000) pt18.1 hd8.1 (by norm_num)) (imul_nx (-25388511/5000000000) (25388511/5000000000) pt18.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-7341266851/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7245834833/10000000000) := sin_encl2 _ (2027/512) (iadd (-7341266851/10000000000) (-7245834833/10000000000) (imul_py (-3646819609/5000000000) (-3646731233/5000000000) pt18.2 hd8.1 (by norm_num)) (imul_nx (-47627633/10000000000) (47627633/10000000000) pt18.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-1723009047/2500000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-1358063271/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-7341266851/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-7245834833/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-189428033/1000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-1851221931/10000000000) := imul_px (-189428033/1000000000) (-1851221931/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (-40355033/200000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-246926057/1250000000) := imul_px (-40355033/200000000) (-246926057/1250000000) hp8 hs8 (by norm_num)
  have hS8 : (-98684227/1250000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-538198259/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (497984163/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (787992329/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (4249307/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (1071485/4194304) := rpow_mid 9 (by norm_num) rp173 rp174 h1 h2
  have hx9r : (3146974900888460509/102400000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (125938321099231191187/4096000000000000000) := imul_nn (3146974900888460509/102400000000000000) (125938321099231191187/4096000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (5870941/1048576) (5886627/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (5741/1024) (7843/1048576) (by norm_num) hx9
  have hc9r : (7749124659/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (7843026297/10000000000) := cos_encl2 _ (5741/1024) (isub (7749124659/10000000000) (7843026297/10000000000) (imul_nn (7795966437/10000000000) (7796184519/10000000000) pt21.1 hd9.1 (by norm_num)) (imul_nx (-23420889/5000000000) (23420889/5000000000) pt21.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-6320860831/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6204059909/10000000000) := sin_encl2 _ (5741/1024) (iadd (-6320860831/10000000000) (-6204059909/10000000000) (imul_py (-6262547961/10000000000) (-6262372779/10000000000) pt21.2 hd9.1 (by norm_num)) (imul_px (-5831287/1000000000) (5831287/1000000000) pt21.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (7749124659/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (7843026297/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-6320860831/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-6204059909/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (24533577/125000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (400718929/2000000000) := imul_nn (24533577/125000000) (400718929/2000000000) hp9 hc9 (by norm_num)
  have hi9 : (-322947863/2000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-1571354579/10000000000) := imul_px (-322947863/2000000000) (-1571354579/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (146651543/1250000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (732698193/5000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-69797197/625000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-3133449/40000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (1989251/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (4014453/16777216) := rpow_mid 10 (by norm_num) rp175 rp176 h1 h2
  have hx10r : (1319150999775752719/40960000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (65988634887595430673/2048000000000000000) := imul_nn (1319150999775752719/40960000000000000) (65988634887595430673/2048000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (413995/524288) (422101/524288) hx10r (by norm_num)
  have hd10 := dtrig _ (1633/2048) (4053/524288) (by norm_num) hx10
  have hc10r : (3465217939/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (7041270411/10000000000) := cos_encl2 _ (1633/2048) (isub (3465217939/5000000000) (7041270411/10000000000) (imul_nn (6985748773/10000000000) (1746489379/2500000000) pt24.1 hd10.1 (by norm_num)) (imul_px (-11062579/2000000000) (11062579/2000000000) pt24.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (3550473583/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (7209170631/10000000000) := sin_encl2 _ (1633/2048) (iadd (3550473583/5000000000) (7209170631/10000000000) (imul_nn (7154951999/10000000000) (3577582899/5000000000) pt24.2 hd10.1 (by norm_num)) (imul_px (-54004833/10000000000) (54004833/10000000000) pt24.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (3465217939/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (7041270411/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (3550473583/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (7209170631/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (410866037/2500000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (842417751/5000000000) := imul_nn (410866037/2500000000) (842417751/5000000000) hp10 hc10 (by norm_num)
  have hi10 : (1683898717/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (862505337/5000000000) := imul_nn (1683898717/10000000000) (862505337/5000000000) hp10 hs10 (by norm_num)
  have hS10 : (704169123/2500000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (196889493/625000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (113428713/2000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (117706053/1250000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (937107/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (3783709/16777216) := rpow_mid 11 (by norm_num) rp177 rp178 h1 h2
  have hx11r : (6868771008928249693/204800000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (137440163351035357371/4096000000000000000) := imul_nn (6868771008928249693/204800000000000000) (137440163351035357371/4096000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (2226033/1048576) (2242703/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (1091/512) (8335/1048576) (by norm_num) hx11
  have hc11r : (-268987037/500000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1311220931/2500000000) := cos_encl2 _ (1091/512) (isub (-268987037/500000000) (-1311220931/2500000000) (imul_py (-1328099037/2500000000) (-1328057079/2500000000) pt27.1 hd11.1 (by norm_num)) (imul_px (-4209037/625000000) (4209037/625000000) pt27.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (2107430239/2500000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (4257221883/5000000000) := sin_encl2 _ (1091/512) (iadd (2107430239/2500000000) (4257221883/5000000000) (imul_nn (2117987133/2500000000) (847221619/1000000000) pt27.2 hd11.1 (by norm_num)) (imul_nx (-5278447/1250000000) (5278447/1250000000) pt27.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-268987037/500000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-1311220931/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (2107430239/2500000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (4257221883/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-242654961/2000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-1171831429/10000000000) := imul_px (-242654961/2000000000) (-1171831429/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (1883399609/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (1920233817/10000000000) := imul_nn (1883399609/10000000000) (1920233817/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (1603401687/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (1978400459/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (1225271587/5000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (2861882241/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (443753/2097152) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (224041/1048576) := rpow_mid 12 (by norm_num) rp179 rp180 h1 h2
  have hx12r : (14236030196630083927/409600000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (142427394445949980081/4096000000000000000) := imul_nn (14236030196630083927/409600000000000000) (142427394445949980081/4096000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (1751067/524288) (1759717/524288) hx12r (by norm_num)
  have hd12 := dtrig _ (6857/2048) (4325/524288) (by norm_num) hx12
  have hc12r : (-9804357093/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9770187773/10000000000) := cos_encl2 _ (6857/2048) (isub (-9804357093/10000000000) (-9770187773/10000000000) (imul_py (-305857467/312500000) (-4893552961/5000000000) pt30.1 hd12.1 (by norm_num)) (imul_nx (-16918149/10000000000) (16918149/10000000000) pt30.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-532900581/2500000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-394010767/2000000000) := sin_encl2 _ (6857/2048) (iadd (-532900581/2500000000) (-394010767/2000000000) (imul_py (-2050862971/10000000000) (-512698297/2500000000) pt30.2 hd12.1 (by norm_num)) (imul_nx (-80739353/10000000000) (80739353/10000000000) pt30.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-9804357093/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-9770187773/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-532900581/2500000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-394010767/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-261852499/1250000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-413470281/2000000000) := imul_px (-261852499/1250000000) (-413470281/2000000000) hp12 hc12 (by norm_num)
  have hi12 : (-455442731/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-104214823/2500000000) := imul_px (-455442731/10000000000) (-104214823/2500000000) hp12 hs12 (by norm_num)
  have hS12 : (-98283661/2000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-44475473/5000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (1995100443/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (2445022949/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (3376797/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (1705403/8388608) := rpow_mid 13 (by norm_num) rp181 rp182 h1 h2
  have hx13r : (14694594868891771671/409600000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (14701520232167410031/409600000000000000) := imul_nn (14694594868891771671/409600000000000000) (14701520232167410031/409600000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (4675687/1048576) (4693913/1048576) hx13r (by norm_num)
  have hd13 := dtrig _ (4575/1024) (9113/1048576) (by norm_num) hx13
  have hc13r : (-2506154431/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-29217759/125000000) := cos_encl2 _ (4575/1024) (isub (-2506154431/10000000000) (-29217759/125000000) (imul_py (-2421833307/10000000000) (-605435461/2500000000) pt33.1 hd13.1 (by norm_num)) (imul_nx (-21080281/2500000000) (21080281/2500000000) pt33.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-972335281/1000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4840445447/5000000000) := sin_encl2 _ (4575/1024) (iadd (-972335281/1000000000) (-4840445447/5000000000) (imul_py (-4851152529/5000000000) (-4850969323/5000000000) pt33.2 hd13.1 (by norm_num)) (imul_nx (-2630969/1250000000) (2630969/1250000000) pt33.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-2506154431/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-29217759/125000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-972335281/1000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-4840445447/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-15921903/312500000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-470459179/10000000000) := imul_px (-15921903/312500000) (-470459179/10000000000) hp13 hc13 (by norm_num)
  have hi13 : (-98837823/500000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-1948499877/10000000000) := imul_px (-98837823/500000000) (-1948499877/10000000000) hp13 hs13 (by norm_num)
  have hS13 : (-1000919201/10000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-4475281/80000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (18343983/10000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (7758173/156250000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (3223959/16777216) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (3257371/16777216) := rpow_mid 14 (by norm_num) rp183 rp184 h1 h2
  have hx14r : (188989493017005491/5120000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (18907856120201123023/512000000000000000) := imul_nn (188989493017005491/5120000000000000) (18907856120201123023/512000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (5763057/1048576) (5781519/1048576) hx14r (by norm_num)
  have hd14 := dtrig _ (5637/1024) (9231/1048576) (by norm_num) hx14
  have hc14r : (7058981451/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1436573857/2000000000) := cos_encl2 _ (5637/1024) (isub (7058981451/10000000000) (1436573857/2000000000) (imul_nn (3560393699/5000000000) (3560531669/5000000000) pt36.1 hd14.1 (by norm_num)) (imul_nx (-61805947/10000000000) (61805947/10000000000) pt36.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-708340561/1000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2717873/3906250) := sin_encl2 _ (5637/1024) (iadd (-708340561/1000000000) (-2717873/3906250) (imul_py (-7020716271/10000000000) (-7020444219/10000000000) pt36.2 hd14.1 (by norm_num)) (imul_px (-62689339/10000000000) (62689339/10000000000) pt36.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (7058981451/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (1436573857/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-708340561/1000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-2717873/3906250) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (271294913/2000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (697292987/5000000000) := imul_nn (271294913/2000000000) (697292987/5000000000) hp14 hc14 (by norm_num)
  have hi14 : (-68763733/500000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-133702257/1000000000) := imul_px (-68763733/500000000) (-133702257/1000000000) hp14 hs14 (by norm_num)
  have hS14 : (88888841/2500000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (835175849/10000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-1356930677/10000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (-420249749/5000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (3087895/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (1560369/8388608) := rpow_mid 15 (by norm_num) rp185 rp186 h1 h2
  have hx15r : (15514419602109181559/409600000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (606317630377447703/16000000000000000) := imul_nn (15514419602109181559/409600000000000000) (606317630377447703/16000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 6 (186525/1048576) (205667/1048576) hx15r (by norm_num)
  have hd15 := dtrig _ (383/2048) (9571/1048576) (by norm_num) hx15
  have hc15r : (4904131219/5000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (9842612523/10000000000) := cos_encl2 _ (383/2048) (isub (4904131219/5000000000) (9842612523/10000000000) (imul_nn (2456308207/2500000000) (9825642133/10000000000) pt39.1 hd15.1 (by norm_num)) (imul_px (-1697039/1000000000) (1697039/1000000000) pt39.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (442368341/2500000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1948920211/10000000000) := sin_encl2 _ (383/2048) (iadd (442368341/2500000000) (1948920211/10000000000) (imul_nn (929579031/5000000000) (1859235513/10000000000) pt39.2 hd15.1 (by norm_num)) (imul_px (-44842349/5000000000) (44842349/5000000000) pt39.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (4904131219/5000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (9842612523/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (442368341/2500000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (1948920211/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (902619497/5000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (45770727/250000000) := imul_nn (902619497/5000000000) (45770727/250000000) hp15 hc15 (by norm_num)
  have hi15 : (81419169/2500000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (11328737/312500000) := imul_nn (81419169/2500000000) (11328737/312500000) hp15 hs15 (by norm_num)
  have hS15 : (1080397179/5000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (2666004929/10000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-1031254001/10000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-238989957/5000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (1482909/8388608) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (2998119/16777216) := rpow_mid 16 (by norm_num) rp187 rp188 h1 h2
  have hx16r : (7942080394853162909/204800000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (39729116948167206573/1024000000000000000) := imul_nn (7942080394853162909/204800000000000000) (39729116948167206573/1024000000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (1133063/1048576) (1152505/1048576) hx16r (by norm_num)
  have hd16 := dtrig _ (279/256) (9721/1048576) (by norm_num) hx16
  have hc16r : (2271925313/5000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (941685701/2000000000) := cos_encl2 _ (279/256) (isub (2271925313/5000000000) (941685701/2000000000) (imul_nn (1156510041/2500000000) (4626238967/10000000000) pt42.1 hd16.1 (by norm_num)) (imul_px (-41094769/5000000000) (41094769/5000000000) pt42.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (88222771/100000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (8908434729/10000000000) := sin_encl2 _ (279/256) (iadd (88222771/100000000) (8908434729/10000000000) (imul_nn (4432582713/5000000000) (8865546403/10000000000) pt42.2 hd16.1 (by norm_num)) (imul_px (-21444163/5000000000) (21444163/5000000000) pt42.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (2271925313/5000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (941685701/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (88222771/100000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (8908434729/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (803246139/10000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (420702367/5000000000) := imul_nn (803246139/10000000000) (420702367/5000000000) hp16 hc16 (by norm_num)
  have hi16 : (1559571517/10000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (795976741/5000000000) := imul_nn (1559571517/10000000000) (795976741/5000000000) hp16 hs16 (by norm_num)
  have hS16 : (2964040497/10000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (3507409663/10000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (132079379/2500000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (17405837/156250000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (2855545/16777216) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (90229/524288) := rpow_mid 17 (by norm_num) rp189 rp190 h1 h2
  have hx17r : (4057869812023169051/102400000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (162391289241321431187/4096000000000000000) := imul_nn (4057869812023169051/102400000000000000) (162391289241321431187/4096000000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (1011099/524288) (1021029/524288) hx17r (by norm_num)
  have hd17 := dtrig _ (3969/2048) (4965/524288) (by norm_num) hx17
  have hc17r : (-3678347003/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3501411863/10000000000) := cos_encl2 _ (3969/2048) (isub (-3678347003/10000000000) (-3501411863/10000000000) (imul_py (-3589959921/10000000000) (-717959789/2000000000) pt45.1 hd17.1 (by norm_num)) (imul_px (-44193541/5000000000) (44193541/5000000000) pt45.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (9298975627/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (9367387883/10000000000) := sin_encl2 _ (3969/2048) (iadd (9298975627/10000000000) (9367387883/10000000000) (imul_nn (4666486249/5000000000) (2333347753/2500000000) pt45.2 hd17.1 (by norm_num)) (imul_nx (-33996871/10000000000) (33996871/10000000000) pt45.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (-3678347003/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-3501411863/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (9298975627/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (9367387883/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (-633036751/10000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-595953413/10000000000) := imul_px (-633036751/10000000000) (-595953413/10000000000) hp17 hc17 (by norm_num)
  have hi17 : (1582720479/10000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (1612110217/10000000000) := imul_nn (1582720479/10000000000) (1612110217/10000000000) hp17 hs17 (by norm_num)
  have hS17 : (1165501873/5000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (465833/1600000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (422207599/2000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (545216757/2000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (1377667/8388608) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (43541/262144) := rpow_mid 18 (by norm_num) rp191 rp192 h1 h2
  have hx18r : (2069867475122717287/51200000000000000) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (8283371902369289401/204800000000000000) := imul_nn (2069867475122717287/51200000000000000) (8283371902369289401/204800000000000000) hT hL18 (by norm_num)
  have hx18 := ared 6 (2860055/1048576) (2880489/1048576) hx18r (by norm_num)
  have hd18 := dtrig _ (2803/1024) (10217/1048576) (by norm_num) hx18
  have hc18r : (-4616077691/5000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4577531283/5000000000) := cos_encl2 _ (2803/1024) (isub (-4616077691/5000000000) (-4577531283/5000000000) (imul_py (-9193827189/10000000000) (-9193390759/10000000000) pt48.1 hd18.1 (by norm_num)) (imul_px (-38328193/10000000000) (38328193/10000000000) pt48.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18r : (3843873747/10000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1005806023/2500000000) := sin_encl2 _ (2803/1024) (iadd (3843873747/10000000000) (1005806023/2500000000) (imul_nn (1966727777/5000000000) (786728457/2000000000) pt48.2 hd18.1 (by norm_num)) (imul_nx (-89581807/10000000000) (89581807/10000000000) pt48.1 hd18.2 (by norm_num)) (by norm_num))
  have hc18 : (-4616077691/5000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-4577531283/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc18r; exact hc18r
  have hs18 : (3843873747/10000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (1005806023/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs18r; exact hs18r
  have hr18 : (-766710811/5000000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-1503542373/10000000000) := imul_px (-766710811/5000000000) (-1503542373/10000000000) hp18 hc18 (by norm_num)
  have hi18 : (157820523/2500000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (334120179/5000000000) := imul_nn (157820523/2500000000) (334120179/5000000000) hp18 hs18 (by norm_num)
  have hS18 : (199395531/2500000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (1407913877/10000000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (2742320087/10000000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (3394324143/10000000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (2663781/16777216) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (2694601/16777216) := rpow_mid 19 (by norm_num) rp193 rp194 h1 h2
  have hx19r : (16868690911639143771/409600000000000000) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (21095801121116774689/512000000000000000) := imul_nn (16868690911639143771/409600000000000000) (21095801121116774689/512000000000000000) hT hL19 (by norm_num)
  have hx19 := ared 6 (913365/262144) (918571/262144) hx19r (by norm_num)
  have hd19 := dtrig _ (1789/512) (2603/262144) (by norm_num) hx19
  have hc19r : (-117740573/125000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1870042181/2000000000) := cos_encl2 _ (1789/512) (isub (-117740573/125000000) (-1870042181/2000000000) (imul_py (-2346239927/2500000000) (-9384497037/10000000000) pt51.1 hd19.1 (by norm_num)) (imul_nx (-8571533/2500000000) (8571533/2500000000) pt51.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19r : (-1773045649/5000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-335954221/1000000000) := sin_encl2 _ (1789/512) (iadd (-1773045649/5000000000) (-335954221/1000000000) (imul_py (-3452901867/10000000000) (-3452731641/10000000000) pt51.2 hd19.1 (by norm_num)) (imul_nx (-93189431/10000000000) (93189431/10000000000) pt51.1 hd19.2 (by norm_num)) (by norm_num))
  have hc19 : (-117740573/125000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-1870042181/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc19r; exact hc19r
  have hs19 : (-1773045649/5000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-335954221/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs19r; exact hs19r
  have hr19 : (-756416001/5000000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-148456777/1000000000) := imul_px (-756416001/5000000000) (-148456777/1000000000) hp19 hc19 (by norm_num)
  have hi19 : (-142385083/2500000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-106681403/2000000000) := imul_px (-142385083/2500000000) (-106681403/2000000000) hp19 hs19 (by norm_num)
  have hS19 : (-357624939/5000000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (-76653893/10000000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (434555951/2000000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (357614641/1250000000) := SI_step 18 hI18 hi19 (by norm_num)
  have e1 := imul_nx (28745209/10000000000) (5420253/200000000) hM hS19 (by norm_num)
  have e2 := imul_nn (7597567881/2500000000) (5004247651/1250000000) hT hI19 (by norm_num)
  have e3 := icmul (-14371904019/5000000000) (-2820678763/1000000000) (((19:ℕ)):ℝ) (by positivity) hr19 (by norm_num)
  have hPR : (335041739/2000000000) ≤ PRe 19 σ t ∧ PRe 19 σ t ≤ (3024551557/2500000000) := iadd (335041739/2000000000) (3024551557/2500000000) (iadd (30419016733/10000000000) (20152496929/5000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-10008783511/10000000000) (-134017991/1250000000) hT hS19 (by norm_num)
  have f2 := imul_py (-1084019381/10000000000) (-101849051/1250000000) hM hI19 (by norm_num)
  have f3 := icmul (-2705316577/2500000000) (-2026946657/2000000000) (((19:ℕ)):ℝ) (by positivity) hi19 (by norm_num)
  have hPI : (470371091/5000000000) ≤ PIm 19 σ t ∧ PIm 19 σ t ≤ (10833141761/10000000000) := isub (470371091/5000000000) (10833141761/10000000000) (isub (-9193991103/10000000000) (11875453/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (159/256) ≤ σ ∧ σ ≤ (5/8) := ⟨h1, h2⟩
  have h2s : (31/128) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/4) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (556712913/10000000000) (573221501/10000000000) hM hr19 (by norm_num)
  have u2 := imul_px (-3984905177/5000000000) (-1865166497/2500000000) hT hi19 (by norm_num)
  have hY := iadd (-7413097441/10000000000) (-6887444487/10000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-21169675747/10000000000) (-20764376841/10000000000) hT hr19 (by norm_num)
  have v2 := imul_nx (20002763/1000000000) (26975299/1250000000) hM hi19 (by norm_num)
  have hYI := isub (-21385478139/10000000000) (-20964404471/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-2368164063/10000000000) (-1164550781/5000000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-61266340483/312500000) (-1958639433383/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (33874320983/10000000000) (8745880127/2500000000) hT h2s (by norm_num)
  have g1 := imul_nx (58154659517/2000000000) (29659417769/1000000000) hw hr19 (by norm_num)
  have g2 := imul_px (-1992452589/10000000000) (-451720011/2500000000) hwi hi19 (by norm_num)
  have hZ := iadd (72195211249/2500000000) (147393648823/5000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-5292418937/10000000000) (-1257218129/2500000000) hwi hr19 (by norm_num)
  have g4 := imul_nx (52237600681/5000000000) (55829843039/5000000000) hw hi19 (by norm_num)
  have hZI := isub (-23390421003/2000000000) (-54752036939/5000000000) g3 g4 (by norm_num)
  have hPR2 : (6385513591/10000000000) ≤ PRe2 19 σ t ∧ PRe2 19 σ t ≤ (8548840847/5000000000) := PRe2_encl 19 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (10909996587/10000000000) ≤ PIm2 19 σ t ∧ PIm2 19 σ t ≤ (10522799903/5000000000) := PIm2_encl 19 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (6385513591/10000000000)^2 ≤ PRe2 19 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (10909996587/10000000000)^2 ≤ PIm2 19 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 19 σ t (159/256) (5/8) (57317/4096) (2694601/16777216) (6385513591/10000000000) (10909996587/10000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp19.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile6 (σ t : ℝ) (h1 : (79/128) ≤ σ) (h2 : σ ≤ (159/256)) (h3 : (57317/4096) ≤ t) (h4 : t ≤ (14)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (57317/4096) ≤ t ∧ t ≤ (14) := ⟨h3, h4⟩
  have hM : (-49/128) ≤ σ - 1 ∧ σ - 1 ≤ (-97/256) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (10908171/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (10937751/16777216) := rpow_mid 2 (by norm_num) rp123 rp124 h1 h2
  have hx2r : (19864558474050502719/2048000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (2426015131962919/250000000000000) := imul_nn (19864558474050502719/2048000000000000000) (2426015131962919/250000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (1790987/524288) (1793525/524288) hx2r (by norm_num)
  have hd2 := dtrig _ (7001/2048) (1269/524288) (by norm_num) hx2
  have hc2r : (-9625788603/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1922505681/2000000000) := cos_encl2 _ (7001/2048) (isub (-9625788603/10000000000) (-1922505681/2000000000) (imul_py (-9619172593/10000000000) (-1923828883/2000000000) pt98.1 hd2.1 (by norm_num)) (imul_nx (-661601/1000000000) (661601/1000000000) pt98.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-2756690371/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2710117383/10000000000) := sin_encl2 _ (7001/2048) (iadd (-2756690371/10000000000) (-2710117383/10000000000) (imul_py (-2733407881/10000000000) (-2733399873/10000000000) pt98.2 hd2.1 (by norm_num)) (imul_nx (-2328249/1000000000) (2328249/1000000000) pt98.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-9625788603/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-1922505681/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-2756690371/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-2710117383/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-6275443967/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-3124925601/5000000000) := imul_px (-6275443967/10000000000) (-3124925601/5000000000) hp2 hc2 (by norm_num)
  have hi2 : (-224649853/1250000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-1762057771/10000000000) := imul_px (-224649853/1250000000) (-1762057771/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (3724556033/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (1875074399/5000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-224649853/1250000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-1762057771/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (8281/16384) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4258109/8388608) := rpow_mid 3 (by norm_num) rp125 rp126 h1 h2
  have hx3r : (31484580274768320713/2048000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (7690286020682993/500000000000000) := imul_nn (31484580274768320713/2048000000000000000) (7690286020682993/500000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (2943237/1048576) (2950907/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (1439/512) (3835/1048576) (by norm_num) hx3
  have hc3r : (-9468917027/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-590317419/625000000) := cos_encl2 _ (1439/512) (isub (-9468917027/10000000000) (-590317419/625000000) (imul_py (-9457029491/10000000000) (-59106039/62500000) pt99.1 hd3.1 (by norm_num)) (imul_px (-742971/625000000) (742971/625000000) pt99.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (3215712697/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (3284909601/10000000000) := sin_encl2 _ (1439/512) (iadd (3215712697/10000000000) (3284909601/10000000000) (imul_nn (3250300279/10000000000) (3250322019/10000000000) pt99.2 hd3.1 (by norm_num)) (imul_nx (-17293791/5000000000) (17293791/5000000000) pt99.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-9468917027/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-590317419/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (3215712697/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (3284909601/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-961296101/2000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-4773846237/10000000000) := imul_px (-961296101/2000000000) (-4773846237/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (812662257/5000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (208430039/1250000000) := imul_nn (812662257/5000000000) (208430039/1250000000) hp3 hs3 (by norm_num)
  have hS3 : (-135240559/1250000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-1023697439/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (-17187431/1000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (-94617459/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (3546125/8388608) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (7130765/16777216) := rpow_mid 4 (by norm_num) rp127 rp128 h1 h2
  have hx4r : (39729116948127657843/2048000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (485203026392273/25000000000000) := imul_nn (39729116948127657843/2048000000000000000) (485203026392273/25000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (576113/1048576) (586127/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (1135/2048) (5007/1048576) (by norm_num) hx4
  have hc4r : (1059749389/1250000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (8528350627/10000000000) := cos_encl2 _ (1135/2048) (isub (1059749389/1250000000) (8528350627/10000000000) (imul_nn (4251562199/5000000000) (8503221341/10000000000) pt100.1 hd4.1 (by norm_num)) (imul_px (-12564643/5000000000) (12564643/5000000000) pt100.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (5221962187/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (1060645751/2000000000) := sin_encl2 _ (1135/2048) (iadd (5221962187/10000000000) (1060645751/2000000000) (imul_nn (164455171/312500000) (526262547/1000000000) pt100.2 hd4.1 (by norm_num)) (imul_px (-8120657/2000000000) (8120657/2000000000) pt100.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (1059749389/1250000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (8528350627/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (5221962187/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (1060645751/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (1791955853/5000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (72495537/200000000) := imul_nn (1791955853/5000000000) (72495537/200000000) hp4 hc4 (by norm_num)
  have hi4 : (551871379/2500000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (281751737/1250000000) := imul_nn (551871379/2500000000) (281751737/1250000000) hp4 hs4 (by norm_num)
  have hS4 : (1250993617/5000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (2601079411/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (1017805603/5000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (2159396437/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (6174387/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (6213331/16777216) := rpow_mid 5 (by norm_num) rp129 rp130 h1 h2
  have hx5r : (92248152826931832939/4096000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1126606538704493/50000000000000) := imul_nn (92248152826931832939/4096000000000000000) (1126606538704493/50000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (481285/131072) (482683/131072) hx5r (by norm_num)
  have hd5 := dtrig _ (7531/2048) (699/131072) (by norm_num) hx5
  have hc5r : (-345062899/400000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8572011141/10000000000) := cos_encl2 _ (7531/2048) (isub (-345062899/400000000) (-8572011141/10000000000) (imul_py (-8599352951/10000000000) (-1719846133/2000000000) pt101.1 hd5.1 (by norm_num)) (imul_nx (-6804881/2500000000) (6804881/2500000000) pt101.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-5149890539/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-5058098173/10000000000) := sin_encl2 _ (7531/2048) (iadd (-5149890539/10000000000) (-5058098173/10000000000) (imul_py (-5104030647/10000000000) (-1020791613/2000000000) pt101.2 hd5.1 (by norm_num)) (imul_nx (-11464973/2500000000) (11464973/2500000000) pt101.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-345062899/400000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-8572011141/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-5149890539/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-5058098173/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-319479407/1000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-3154689917/10000000000) := imul_px (-319479407/1000000000) (-3154689917/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (-953613953/5000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-1861492133/10000000000) := imul_px (-953613953/5000000000) (-1861492133/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (-173201709/2500000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-276805253/5000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (1283833/100000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (18619019/625000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (5513341/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (5552069/16777216) := rpow_mid 6 (by norm_num) rp131 rp132 h1 h2
  have hx6r : (102698277497690894357/4096000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (2508463256920523/100000000000000) := imul_nn (102698277497690894357/4096000000000000000) (2508463256920523/100000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (1631303/262144) (1634489/262144) hx6r (by norm_num)
  have hd6 := dtrig _ (12757/2048) (1593/262144) (by norm_num) hx6
  have hc6r : (9981850209/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4994308181/5000000000) := cos_encl2 _ (12757/2048) (isub (9981850209/10000000000) (4994308181/5000000000) (imul_nn (9985141101/10000000000) (998532547/1000000000) pt102.1 hd6.1 (by norm_num)) (imul_nx (-822723/2500000000) (822723/2500000000) pt102.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-602227909/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-24043/500000) := sin_encl2 _ (12757/2048) (iadd (-602227909/10000000000) (-24043/500000) (imul_py (-108309791/2000000000) (-270769477/5000000000) pt102.2 hd6.1 (by norm_num)) (imul_px (-30339477/5000000000) (30339477/5000000000) pt102.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (9981850209/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (4994308181/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-602227909/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-24043/500000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (82006073/250000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (3305523829/10000000000) := imul_nn (82006073/250000000) (3305523829/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (-199294741/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-31604113/2000000000) := imul_px (-199294741/10000000000) (-31604113/2000000000) hp6 hs6 (by norm_num)
  have hS6 : (646859021/2500000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (2751913323/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (-70911441/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (139883739/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (1252491/4194304) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (5048195/16777216) := rpow_mid 7 (by norm_num) rp133 rp134 h1 h2
  have hx7r : (111533732013349841143/4096000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (3405342760848357/125000000000000) := imul_nn (111533732013349841143/4096000000000000000) (3405342760848357/125000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (1099445/524288) (1106251/524288) hx7r (by norm_num)
  have hd7 := dtrig _ (1077/512) (3403/524288) (by norm_num) hx7
  have hc7r : (-2567344919/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2511378579/5000000000) := cos_encl2 _ (1077/512) (isub (-2567344919/5000000000) (-2511378579/5000000000) (imul_py (-507877699/1000000000) (-2539335003/5000000000) pt103.1 hd7.1 (by norm_num)) (imul_px (-3494553/625000000) (3494553/625000000) pt103.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (8581145549/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (8647256719/10000000000) := sin_encl2 _ (1077/512) (iadd (8581145549/10000000000) (8647256719/10000000000) (imul_nn (1722822081/2000000000) (8614291863/10000000000) pt103.2 hd7.1 (by norm_num)) (imul_nx (-4120607/1250000000) (4120607/1250000000) pt103.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-2567344919/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-2511378579/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (8581145549/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (8647256719/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-309001393/2000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-1499881299/10000000000) := imul_px (-309001393/2000000000) (-1499881299/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (2562477009/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (325240479/1250000000) := imul_nn (2562477009/10000000000) (325240479/1250000000) hp7 hs7 (by norm_num)
  have hS7 : (1042429119/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (156504003/1250000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (4866339/19531250) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (2741807571/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (4611223/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (4648837/16777216) := rpow_mid 8 (by norm_num) rp135 rp136 h1 h2
  have hx8r : (119187350844409568617/4096000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (14556090791765089/500000000000000) := imul_nn (119187350844409568617/4096000000000000000) (14556090791765089/500000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (4158369/1048576) (4172895/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (1017/256) (7263/1048576) (by norm_num) hx8
  have hc8r : (-135841359/200000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6689580693/10000000000) := cos_encl2 _ (1017/256) (isub (-135841359/200000000) (-6689580693/10000000000) (imul_py (-3370452587/5000000000) (-6740743469/10000000000) pt104.1 hd8.1 (by norm_num)) (imul_nx (-6395347/1250000000) (6395347/1250000000) pt104.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-3716589309/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1834904793/2500000000) := sin_encl2 _ (1017/256) (iadd (-3716589309/5000000000) (-1834904793/2500000000) (imul_py (-7386487491/10000000000) (-7386310299/10000000000) pt104.2 hd8.1 (by norm_num)) (imul_nx (-46691127/10000000000) (46691127/10000000000) pt104.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-135841359/200000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-6689580693/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-3716589309/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-1834904793/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-1882029581/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-1838633319/10000000000) := imul_px (-1882029581/10000000000) (-1838633319/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (-2059676397/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-504324149/2500000000) := imul_px (-2059676397/10000000000) (-504324149/2500000000) hp8 hs8 (by norm_num)
  have hS8 : (-419800231/5000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-117320259/2000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (431889171/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (28980439/400000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (4285935/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (1080721/4194304) := rpow_mid 9 (by norm_num) rp137 rp138 h1 h2
  have hx9r : (31484580274781618257/1024000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (15380572041359777/500000000000000) := imul_nn (31484580274781618257/1024000000000000000) (15380572041359777/500000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (2943237/524288) (2950907/524288) hx9r (by norm_num)
  have hd9 := dtrig _ (1439/256) (3835/524288) (by norm_num) hx9
  have hc9r : (1568380409/2000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (1983012417/2500000000) := cos_encl2 _ (1439/256) (isub (1568380409/2000000000) (1983012417/2500000000) (imul_nn (7886870357/10000000000) (1971770339/2500000000) pt105.1 hd9.1 (by norm_num)) (imul_nx (-5621039/1250000000) (5621039/1250000000) pt105.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-620536973/1000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3044911139/5000000000) := sin_encl2 _ (1439/256) (iadd (-620536973/1000000000) (-3044911139/5000000000) (imul_py (-6147678237/10000000000) (-6147513771/10000000000) pt105.2 hd9.1 (by norm_num)) (imul_px (-57691493/10000000000) (57691493/10000000000) pt105.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (1568380409/2000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (1983012417/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-620536973/1000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-3044911139/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (2003305103/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (204380337/1000000000) := imul_nn (2003305103/10000000000) (204380337/1000000000) hp9 hc9 (by norm_num)
  have hi9 : (-1598900171/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-311143189/2000000000) := imul_px (-1598900171/10000000000) (-311143189/2000000000) hp9 hs9 (by norm_num)
  have hS9 : (1163704641/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (58288083/400000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-1167011/10000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-83120497/1000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (250903/1048576) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (1012681/4194304) := rpow_mid 10 (by norm_num) rp139 rp140 h1 h2
  have hx10r : (13197726977508608587/409600000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (8059047825482283/250000000000000) := imul_nn (13197726977508608587/409600000000000000) (8059047825482283/250000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (843819/1048576) (860117/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (13/16) (8149/1048576) (by norm_num) hx10
  have hc10r : (6820226249/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (433329833/625000000) := cos_encl2 _ (13/16) (isub (6820226249/10000000000) (433329833/625000000) (imul_nn (3438323977/5000000000) (6876855623/10000000000) pt106.1 hd10.1 (by norm_num)) (imul_px (-11284341/2000000000) (11284341/2000000000) pt106.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (3603211941/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (3656764991/5000000000) := sin_encl2 _ (13/16) (iadd (3603211941/5000000000) (3656764991/5000000000) (imul_nn (7259867311/10000000000) (7260086553/10000000000) pt106.2 hd10.1 (by norm_num)) (imul_px (-53443429/10000000000) (53443429/10000000000) pt106.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (6820226249/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (433329833/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (3603211941/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (3656764991/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (1631942011/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (1673984103/10000000000) := imul_nn (1631942011/10000000000) (1673984103/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (1724351283/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (1765793051/10000000000) := imul_nn (1724351283/10000000000) (1765793051/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (698911663/2500000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (1565593089/5000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (557340283/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (934588081/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (472963/2097152) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (954829/4194304) := rpow_mid 11 (by norm_num) rp141 rp142 h1 h2
  have hx11r : (68720081675465262289/2048000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (16785266909594841/500000000000000) := imul_nn (68720081675465262289/2048000000000000000) (16785266909594841/500000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (2242227/1048576) (2259277/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (1099/512) (8525/1048576) (by norm_num) hx11
  have hc11r : (-5512317181/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1343936057/2500000000) := cos_encl2 _ (1099/512) (isub (-5512317181/10000000000) (-1343936057/2500000000) (imul_py (-5444120667/10000000000) (-2721970371/5000000000) pt107.1 hd11.1 (by norm_num)) (imul_px (-34098257/5000000000) (34098257/5000000000) pt107.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (2085910217/2500000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1686488059/2000000000) := sin_encl2 _ (1099/512) (iadd (2085910217/2500000000) (1686488059/2000000000) (imul_nn (838790197/1000000000) (8388179193/10000000000) pt107.2 hd11.1 (by norm_num)) (imul_nx (-22130551/5000000000) (22130551/5000000000) pt107.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-5512317181/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-1343936057/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (2085910217/2500000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (1686488059/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-313718337/2500000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-606185941/5000000000) := imul_px (-313718337/2500000000) (-606185941/5000000000) hp11 hc11 (by norm_num)
  have hi11 : (1881710727/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (1919636377/10000000000) := imul_nn (1881710727/10000000000) (1919636377/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (192596663/1250000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (239851787/1250000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (243905101/1000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (1427112229/5000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (3584651/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (904905/4194304) := rpow_mid 12 (by norm_num) rp143 rp144 h1 h2
  have hx12r : (142427394445845089971/4096000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (17394346548522251/500000000000000) := imul_nn (142427394445845089971/4096000000000000000) (17394346548522251/500000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (1759711/524288) (1768481/524288) hx12r (by norm_num)
  have hd12 := dtrig _ (6891/2048) (4385/524288) (by norm_num) hx12
  have hc12r : (-4885276831/5000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4866596867/5000000000) := cos_encl2 _ (6891/2048) (isub (-4885276831/5000000000) (-4866596867/5000000000) (imul_py (-4876022121/5000000000) (-4875851577/5000000000) pt108.1 hd12.1 (by norm_num)) (imul_nx (-925471/500000000) (925471/500000000) pt108.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-2294623077/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1065709431/5000000000) := sin_encl2 _ (6891/2048) (iadd (-2294623077/10000000000) (-1065709431/5000000000) (imul_py (-276632459/1250000000) (-2212982267/10000000000) pt108.2 hd12.1 (by norm_num)) (imul_nx (-16312681/2000000000) (16312681/2000000000) pt108.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-4885276831/5000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-4866596867/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-2294623077/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-1065709431/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-526989869/2500000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-1039806087/5000000000) := imul_px (-526989869/2500000000) (-1039806087/5000000000) hp12 hc12 (by norm_num)
  have hi12 : (-1933813/39062500) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-28462681/625000000) := imul_px (-1933813/39062500) (-28462681/625000000) hp12 hs12 (by norm_num)
  have hS12 : (-141796543/2500000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-80398939/5000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (971997441/5000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (1199410781/5000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (3410801/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (3445151/16777216) := rpow_mid 13 (by norm_num) rp145 rp146 h1 h2
  have hx13r : (147015202321569152883/4096000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (1795464550223701/50000000000000) := imul_nn (147015202321569152883/4096000000000000000) (1795464550223701/50000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (4693799/1048576) (4711641/1048576) hx13r (by norm_num)
  have hd13 := dtrig _ (9185/2048) (8921/1048576) (by norm_num) hx13
  have hc13r : (-1169280739/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1086355289/5000000000) := cos_encl2 _ (9185/2048) (isub (-1169280739/5000000000) (-1086355289/5000000000) (imul_py (-1127838423/5000000000) (-225559521/1000000000) pt109.1 hd13.1 (by norm_num)) (imul_nx (-10360579/1250000000) (10360579/1250000000) pt109.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-9761465677/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4861365861/5000000000) := sin_encl2 _ (9185/2048) (iadd (-9761465677/10000000000) (-4861365861/5000000000) (imul_py (-974227499/1000000000) (-9741922409/10000000000) pt109.2 hd13.1 (by norm_num)) (imul_nx (-19190687/10000000000) (19190687/10000000000) pt109.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-1169280739/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-1086355289/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-9761465677/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-4861365861/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-120054147/2500000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-27606947/625000000) := imul_px (-120054147/2500000000) (-27606947/625000000) hp13 hc13 (by norm_num)
  have hi13 : (-501121927/2500000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-395325459/2000000000) := imul_px (-501121927/2500000000) (-395325459/2000000000) hp13 hs13 (by norm_num)
  have hS13 : (-26185069/250000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-60250903/1000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (-30246413/5000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (422194267/10000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (1628683/8388608) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (3291125/16777216) := rpow_mid 14 (by norm_num) rp147 rp148 h1 h2
  have hx14r : (1890785612018799743/51200000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (2309175163414133/62500000000000) := imul_nn (1890785612018799743/51200000000000000) (2309175163414133/62500000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (5780865/1048576) (5799551/1048576) hx14r (by norm_num)
  have hd14 := dtrig _ (11309/2048) (9343/1048576) (by norm_num) hx14
  have hc14r : (3589125381/5000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (114085359/156250000) := cos_encl2 _ (11309/2048) (isub (3589125381/5000000000) (114085359/156250000) (imul_nn (723971317/1000000000) (905000071/1250000000) pt110.1 hd14.1 (by norm_num)) (imul_nx (-7682801/1250000000) (7682801/1250000000) pt110.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-3481254409/5000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-683321559/1000000000) := sin_encl2 _ (11309/2048) (iadd (-3481254409/5000000000) (-683321559/1000000000) (imul_py (-1379599823/2000000000) (-6897725293/10000000000) pt110.2 hd14.1 (by norm_num)) (imul_px (-64509703/10000000000) (64509703/10000000000) pt110.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (3589125381/5000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (114085359/156250000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-3481254409/5000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-683321559/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (1393687127/10000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (358075311/2500000000) := imul_nn (1393687127/10000000000) (358075311/2500000000) hp14 hc14 (by norm_num)
  have hi14 : (-170726231/1250000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-1326697119/10000000000) := imul_px (-170726231/1250000000) (-1326697119/10000000000) hp14 hs14 (by norm_num)
  have hS14 : (346284367/10000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (414896107/5000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-713151337/5000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (-226125713/2500000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (3120733/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (3153925/16777216) := rpow_mid 15 (by norm_num) rp149 rp150 h1 h2
  have hx15r : (155217313376521549907/4096000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (74048247686413/1953125000000) := imul_nn (155217313376521549907/4096000000000000000) (74048247686413/1953125000000) hT hL15 (by norm_num)
  have hx15 := ared 6 (205081/1048576) (223975/1048576) hx15r (by norm_num)
  have hd15 := dtrig _ (419/2048) (9447/1048576) (by norm_num) hx15
  have hc15r : (1954548533/2000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (9809747887/10000000000) := cos_encl2 _ (419/2048) (isub (1954548533/2000000000) (9809747887/10000000000) (imul_nn (4895523293/5000000000) (4895721983/5000000000) pt111.1 hd15.1 (by norm_num)) (imul_px (-18303921/10000000000) (18303921/10000000000) pt111.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (1943358637/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1059935203/5000000000) := sin_encl2 _ (419/2048) (iadd (1943358637/10000000000) (1059935203/5000000000) (imul_nn (1015786647/5000000000) (2031655749/10000000000) pt111.2 hd15.1 (by norm_num)) (imul_px (-88214657/10000000000) (88214657/10000000000) pt111.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (1954548533/2000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (9809747887/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (1943358637/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (1059935203/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (45445741/250000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (1844120569/10000000000) := imul_nn (45445741/250000000) (1844120569/10000000000) hp15 hc15 (by norm_num)
  have hi15 : (361484493/10000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (199255713/5000000000) := imul_nn (361484493/10000000000) (199255713/5000000000) hp15 hs15 (by norm_num)
  have hS15 : (2164114007/10000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (2673912783/10000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-1064818181/10000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-252995713/5000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (1499057/8388608) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (1515383/8388608) := rpow_mid 16 (by norm_num) rp151 rp152 h1 h2
  have hx16r : (79458233896281853457/2048000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (4852030263921183/125000000000000) := imul_nn (79458233896281853457/2048000000000000000) (4852030263921183/125000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (1152051/1048576) (1171405/1048576) hx16r (by norm_num)
  have hd16 := dtrig _ (2269/2048) (9677/1048576) (by norm_num) hx16
  have hc16r : (438255853/1000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (4547899609/10000000000) := cos_encl2 _ (2269/2048) (isub (438255853/1000000000) (4547899609/10000000000) (imul_nn (558141749/1250000000) (4465324147/10000000000) pt112.1 hd16.1 (by norm_num)) (imul_px (-41287731/5000000000) (41287731/5000000000) pt112.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (4453042187/5000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (449444187/500000000) := sin_encl2 _ (2269/2048) (iadd (4453042187/5000000000) (449444187/500000000) (imul_nn (447364677/500000000) (4473837287/5000000000) pt112.2 hd16.1 (by norm_num)) (imul_px (-20604583/5000000000) (20604583/5000000000) pt112.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (438255853/1000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (4547899609/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (4453042187/5000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (449444187/500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (78316987/1000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (164313549/2000000000) := imul_nn (78316987/1000000000) (164313549/2000000000) hp16 hc16 (by norm_num)
  have hi16 : (795765407/5000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (1623821451/10000000000) := imul_nn (795765407/5000000000) (1623821451/10000000000) hp16 hs16 (by norm_num)
  have hS16 : (2947283877/10000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (218467533/625000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (526712633/10000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (44713201/400000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (2887323/16777216) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (729865/4194304) := rpow_mid 17 (by norm_num) rp153 rp154 h1 h2
  have hx17r : (40597822310304063623/1024000000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (19832493408399777/500000000000000) := imul_nn (40597822310304063623/1024000000000000000) (19832493408399777/500000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (2041781/1048576) (2061387/1048576) hx17r (by norm_num)
  have hd17 := dtrig _ (4007/2048) (9803/1048576) (by norm_num) hx17
  have hc17r : (-1924564561/5000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-459465853/1250000000) := cos_encl2 _ (4007/2048) (isub (-1924564561/5000000000) (-459465853/1250000000) (imul_py (-1881255093/5000000000) (-23514661/62500000) pt113.1 hd17.1 (by norm_num)) (imul_px (-10827367/1250000000) (10827367/1250000000) pt113.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (9229597549/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (9300352879/10000000000) := sin_encl2 _ (4007/2048) (iadd (9229597549/10000000000) (9300352879/10000000000) (imul_nn (4632386383/5000000000) (4632588831/5000000000) pt113.2 hd17.1 (by norm_num)) (imul_nx (-35175217/10000000000) (35175217/10000000000) pt113.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (-1924564561/5000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-459465853/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (9229597549/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (9300352879/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (-133959991/2000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-316292363/5000000000) := imul_px (-133959991/2000000000) (-316292363/5000000000) hp17 hc17 (by norm_num)
  have hi17 : (1588394003/10000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (323677161/2000000000) := imul_nn (1588394003/10000000000) (323677161/2000000000) hp17 hs17 (by norm_num)
  have hS17 : (1138741961/5000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (1431447901/5000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (528776659/2500000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (273621583/1000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (2786619/16777216) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (2818265/16777216) := rpow_mid 18 (by norm_num) rp155 rp156 h1 h2
  have hx18r : (20708429755910069251/512000000000000000) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (1011630115263971/25000000000000) := imul_nn (20708429755910069251/512000000000000000) (1011630115263971/25000000000000) hT hL18 (by norm_num)
  have hx18 := ared 6 (2880013/1048576) (2900467/1048576) hx18r (by norm_num)
  have hd18 := dtrig _ (5645/2048) (10227/1048576) (by norm_num) hx18
  have hc18r : (-465185761/500000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-922997189/1000000000) := cos_encl2 _ (5645/2048) (isub (-465185761/500000000) (-922997189/1000000000) (imul_py (-9267063939/10000000000) (-9266623171/10000000000) pt114.1 hd18.1 (by norm_num)) (imul_px (-36651281/10000000000) (36651281/10000000000) pt114.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18r : (366729937/1000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (962061417/2500000000) := sin_encl2 _ (5645/2048) (iadd (366729937/1000000000) (962061417/2500000000) (imul_nn (3757683151/10000000000) (3757861887/10000000000) pt114.2 hd18.1 (by norm_num)) (imul_nx (-90383781/10000000000) (90383781/10000000000) pt114.1 hd18.2 (by norm_num)) (by norm_num))
  have hc18 : (-465185761/500000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-922997189/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc18r; exact hc18r
  have hs18 : (366729937/1000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (962061417/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs18r; exact hs18r
  have hr18 : (-1562853753/10000000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-1533056201/10000000000) := imul_px (-1562853753/10000000000) (-1533056201/10000000000) hp18 hc18 (by norm_num)
  have hi18 : (304560843/5000000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (646434789/10000000000) := imul_nn (304560843/5000000000) (646434789/10000000000) hp18 hs18 (by norm_num)
  have hS18 : (714630169/10000000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (1329839601/10000000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (1362114161/5000000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (3382650619/10000000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (673649/4194304) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (681443/4194304) := rpow_mid 19 (by norm_num) rp157 rp158 h1 h2
  have hx19r : (168766408968828906183/4096000000000000000) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (2576384106771419/62500000000000) := imul_nn (168766408968828906183/4096000000000000000) (2576384106771419/62500000000000) hT hL19 (by norm_num)
  have hx19 := ared 6 (3673503/1048576) (3694177/1048576) hx19r (by norm_num)
  have hd19 := dtrig _ (7195/2048) (10337/1048576) (by norm_num) hx19
  have hc19r : (-4676651639/5000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-29003941/31250000) := cos_encl2 _ (7195/2048) (isub (-4676651639/5000000000) (-29003941/31250000) (imul_py (-372700343/400000000) (-9317055823/10000000000) pt115.1 hd19.1 (by norm_num)) (imul_nx (-35794703/10000000000) (35794703/10000000000) pt115.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19r : (-930708933/2500000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-221184553/625000000) := sin_encl2 _ (7195/2048) (iadd (-930708933/2500000000) (-221184553/625000000) (imul_py (-907745627/2500000000) (-453850759/1250000000) pt115.2 hd19.1 (by norm_num)) (imul_nx (-11481653/1250000000) (11481653/1250000000) pt115.1 hd19.2 (by norm_num)) (by norm_num))
  have hc19 : (-4676651639/5000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-29003941/31250000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc19r; exact hc19r
  have hs19 : (-930708933/2500000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-221184553/625000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs19r; exact hs19r
  have hr19 : (-1519618761/10000000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-93166713/625000000) := imul_px (-1519618761/10000000000) (-93166713/625000000) hp19 hc19 (by norm_num)
  have hi19 : (-604844177/10000000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-142098191/2500000000) := imul_px (-604844177/10000000000) (-142098191/2500000000) hp19 hs19 (by norm_num)
  have hS19 : (-50311787/625000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (-160827807/10000000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (423876829/2000000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (562851571/2000000000) := SI_step 18 hI18 hi19 (by norm_num)
  have hL20 := logb20
  have hp20 : (326263/2097152) ≤ (((20:ℕ)):ℝ)^(-σ) ∧ (((20:ℕ)):ℝ)^(-σ) ≤ (2640833/16777216) := rpow_mid 20 (by norm_num) rp195 rp196 h1 h2
  have hx20r : (171706386723240109533/4096000000000000000) ≤ t * Real.log (((20:ℕ)):ℝ) ∧ t * Real.log (((20:ℕ)):ℝ) ≤ (20970125914884209/500000000000000) := imul_nn (171706386723240109533/4096000000000000000) (20970125914884209/500000000000000) hT hL20 (by norm_num)
  have hx20 := ared 6 (2213223/524288) (2223769/524288) hx20r (by norm_num)
  have hd20 := dtrig _ (4333/1024) (5273/524288) (by norm_num) hx20
  have hc20r : (-18419239/39062500) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4536760811/10000000000) := cos_encl2 _ (4333/1024) (isub (-18419239/39062500) (-4536760811/10000000000) (imul_py (-925231997/2000000000) (-462592601/1000000000) pt116.1 hd20.1 (by norm_num)) (imul_nx (-89165199/10000000000) (89165199/10000000000) pt116.2 hd20.2 (by norm_num)) (by norm_num))
  have hs20r : (-2228028747/2500000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8818611859/10000000000) := sin_encl2 _ (4333/1024) (iadd (-2228028747/2500000000) (-8818611859/10000000000) (imul_py (-4432793809/5000000000) (-8865139229/10000000000) pt116.2 hd20.1 (by norm_num)) (imul_nx (-4652737/1000000000) (4652737/1000000000) pt116.1 hd20.2 (by norm_num)) (by norm_num))
  have hc20 : (-18419239/39062500) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ≤ (-4536760811/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc20r; exact hc20r
  have hs20 : (-2228028747/2500000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ≤ (-8818611859/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs20r; exact hs20r
  have hr20 : (-371110033/5000000000) ≤ rr 20 σ t ∧ rr 20 σ t ≤ (-352901743/5000000000) := imul_px (-371110033/5000000000) (-352901743/5000000000) hp20 hc20 (by norm_num)
  have hi20 : (-350704899/2500000000) ≤ ii 20 σ t ∧ ii 20 σ t ≤ (-685974779/5000000000) := imul_px (-350704899/2500000000) (-685974779/5000000000) hp20 hs20 (by norm_num)
  have hS20 : (-773604329/5000000000) ≤ SR 20 σ t ∧ SR 20 σ t ≤ (-866631293/10000000000) := SR_step 19 hS19 hr20 (by norm_num)
  have hI20 : (716564549/10000000000) ≤ SI 20 σ t ∧ SI 20 σ t ≤ (1442308297/10000000000) := SI_step 19 hI19 hi20 (by norm_num)
  have e1 := imul_nx (328372013/10000000000) (118458163/2000000000) hM hS20 (by norm_num)
  have e2 := imul_nn (5013590119/5000000000) (10096158079/5000000000) hT hI20 (by norm_num)
  have e3 := icmul (-371110033/250000000) (-352901743/250000000) (((20:ℕ)):ℝ) (by positivity) hr20 (by norm_num)
  have hPR : (-4488849069/10000000000) ≤ PRe 20 σ t ∧ PRe 20 σ t ≤ (6668537253/10000000000) := iadd (-4488849069/10000000000) (6668537253/10000000000) (iadd (10355552251/10000000000) (20784606973/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-5415230303/2500000000) (-3031781361/2500000000) hT hS20 (by norm_num)
  have f2 := imul_py (-110426729/2000000000) (-135755393/5000000000) hM hI20 (by norm_num)
  have f3 := icmul (-350704899/125000000) (-685974779/250000000) (((20:ℕ)):ℝ) (by positivity) hi20 (by norm_num)
  have hPI : (3024790367/5000000000) ≤ PIm 20 σ t ∧ PIm 20 σ t ≤ (16481400121/10000000000) := isub (3024790367/5000000000) (16481400121/10000000000) (isub (-10694705213/5000000000) (-11574991799/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (79/128) ≤ σ ∧ σ ≤ (159/256) := ⟨h1, h2⟩
  have h2s : (15/64) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (31/128) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (33429169/1250000000) (3551639/125000000) hM hr20 (by norm_num)
  have u2 := imul_px (-2454934293/1250000000) (-19198250199/10000000000) hT hi20 (by norm_num)
  have hY := iadd (-605376281/312500000) (-18914119079/10000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-2597770231/2500000000) (-987659629/1000000000) hT hr20 (by norm_num)
  have v2 := imul_nx (259920131/5000000000) (537016877/10000000000) hM hi20 (by norm_num)
  have hYI := isub (-10928097801/10000000000) (-1299554569/1250000000) v1 v2 (by norm_num)
  have hm := imul_py (-37150383/156250000) (-2338562011/10000000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-30662150383/156250000) (-1960493293403/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (8199262619/2500000000) (217/64) hT h2s (by norm_num)
  have g1 := imul_nx (34593075019/2500000000) (145651604999/10000000000) hw hr20 (by norm_num)
  have g2 := imul_px (-4756435193/10000000000) (-449958989/1000000000) hwi hi20 (by norm_num)
  have hZ := iadd (133615864883/10000000000) (141152015109/10000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-314573739/1250000000) (-462965451/2000000000) hwi hr20 (by norm_num)
  have g4 := imul_nx (134484895367/5000000000) (137643089321/5000000000) hw hi20 (by norm_num)
  have hZI := isub (-138901384277/5000000000) (-271284617989/10000000000) g3 g4 (by norm_num)
  have hPR2 : (138123581/250000000) ≤ PRe2 20 σ t ∧ PRe2 20 σ t ≤ (8471345573/5000000000) := PRe2_encl 20 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (5045143737/5000000000) ≤ PIm2 20 σ t ∧ PIm2 20 σ t ≤ (162617941/78125000) := PIm2_encl 20 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (138123581/250000000)^2 ≤ PRe2 20 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (5045143737/5000000000)^2 ≤ PIm2 20 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 20 σ t (79/128) (159/256) (14) (2640833/16777216) (138123581/250000000) (5045143737/5000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp20.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile7 (σ t : ℝ) (h1 : (159/256) ≤ σ) (h2 : σ ≤ (5/8)) (h3 : (57317/4096) ≤ t) (h4 : t ≤ (14)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (57317/4096) ≤ t ∧ t ≤ (14) := ⟨h3, h4⟩
  have hM : (-97/256) ≤ σ - 1 ∧ σ - 1 ≤ (-3/8) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2719669/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (681761/1048576) := rpow_mid 2 (by norm_num) rp159 rp160 h1 h2
  have hx2r : (19864558474050502719/2048000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (2426015131962919/250000000000000) := imul_nn (19864558474050502719/2048000000000000000) (2426015131962919/250000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (1790987/524288) (1793525/524288) hx2r (by norm_num)
  have hd2 := dtrig _ (7001/2048) (1269/524288) (by norm_num) hx2
  have hc2r : (-9625788603/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1922505681/2000000000) := cos_encl2 _ (7001/2048) (isub (-9625788603/10000000000) (-1922505681/2000000000) (imul_py (-9619172593/10000000000) (-1923828883/2000000000) pt98.1 hd2.1 (by norm_num)) (imul_nx (-661601/1000000000) (661601/1000000000) pt98.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-2756690371/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2710117383/10000000000) := sin_encl2 _ (7001/2048) (iadd (-2756690371/10000000000) (-2710117383/10000000000) (imul_py (-2733407881/10000000000) (-2733399873/10000000000) pt98.2 hd2.1 (by norm_num)) (imul_nx (-2328249/1000000000) (2328249/1000000000) pt98.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-9625788603/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-1922505681/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-2756690371/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-2710117383/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-1564618889/2500000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-3116476001/5000000000) := imul_px (-1564618889/2500000000) (-3116476001/5000000000) hp2 hc2 (by norm_num)
  have hi2 : (-179233931/1000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-1757293279/10000000000) := imul_px (-179233931/1000000000) (-1757293279/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (935381111/2500000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (1883523999/5000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-179233931/1000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-1757293279/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (8443431/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (8479749/16777216) := rpow_mid 3 (by norm_num) rp161 rp162 h1 h2
  have hx3r : (31484580274768320713/2048000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (7690286020682993/500000000000000) := imul_nn (31484580274768320713/2048000000000000000) (7690286020682993/500000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (2943237/1048576) (2950907/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (1439/512) (3835/1048576) (by norm_num) hx3
  have hc3r : (-9468917027/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-590317419/625000000) := cos_encl2 _ (1439/512) (isub (-9468917027/10000000000) (-590317419/625000000) (imul_py (-9457029491/10000000000) (-59106039/62500000) pt99.1 hd3.1 (by norm_num)) (imul_px (-742971/625000000) (742971/625000000) pt99.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (3215712697/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (3284909601/10000000000) := sin_encl2 _ (1439/512) (iadd (3215712697/10000000000) (3284909601/10000000000) (imul_nn (3250300279/10000000000) (3250322019/10000000000) pt99.2 hd3.1 (by norm_num)) (imul_nx (-17293791/5000000000) (17293791/5000000000) pt99.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-9468917027/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-590317419/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (3215712697/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (3284909601/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-2392948857/5000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-4753403087/10000000000) := imul_px (-2392948857/5000000000) (-4753403087/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (32367287/200000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (207537479/1250000000) := imul_nn (32367287/200000000) (207537479/1250000000) hp3 hs3 (by norm_num)
  have hS3 : (-104437327/1000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-986355089/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (-2174687/125000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (-96993447/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (1763487/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (7092255/16777216) := rpow_mid 4 (by norm_num) rp163 rp164 h1 h2
  have hx4r : (39729116948127657843/2048000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (485203026392273/25000000000000) := imul_nn (39729116948127657843/2048000000000000000) (485203026392273/25000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (576113/1048576) (586127/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (1135/2048) (5007/1048576) (by norm_num) hx4
  have hc4r : (1059749389/1250000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (8528350627/10000000000) := cos_encl2 _ (1135/2048) (isub (1059749389/1250000000) (8528350627/10000000000) (imul_nn (4251562199/5000000000) (8503221341/10000000000) pt100.1 hd4.1 (by norm_num)) (imul_px (-12564643/5000000000) (12564643/5000000000) pt100.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (5221962187/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (1060645751/2000000000) := sin_encl2 _ (1135/2048) (iadd (5221962187/10000000000) (1060645751/2000000000) (imul_nn (164455171/312500000) (526262547/1000000000) pt100.2 hd4.1 (by norm_num)) (imul_px (-8120657/2000000000) (8120657/2000000000) pt100.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (1059749389/1250000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (8528350627/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (5221962187/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (1060645751/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (1782278319/5000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (56331267/156250000) := imul_nn (1782278319/5000000000) (56331267/156250000) hp4 hc4 (by norm_num)
  have hi4 : (274445487/1250000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (1120920499/5000000000) := imul_nn (274445487/1250000000) (1120920499/5000000000) hp4 hs4 (by norm_num)
  have hS4 : (315022921/1250000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (2618845999/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (252698617/1250000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (2144847551/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (6135691/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (771799/2097152) := rpow_mid 5 (by norm_num) rp165 rp166 h1 h2
  have hx5r : (92248152826931832939/4096000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1126606538704493/50000000000000) := imul_nn (92248152826931832939/4096000000000000000) (1126606538704493/50000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (481285/131072) (482683/131072) hx5r (by norm_num)
  have hd5 := dtrig _ (7531/2048) (699/131072) (by norm_num) hx5
  have hc5r : (-345062899/400000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8572011141/10000000000) := cos_encl2 _ (7531/2048) (isub (-345062899/400000000) (-8572011141/10000000000) (imul_py (-8599352951/10000000000) (-1719846133/2000000000) pt101.1 hd5.1 (by norm_num)) (imul_nx (-6804881/2500000000) (6804881/2500000000) pt101.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-5149890539/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-5058098173/10000000000) := sin_encl2 _ (7531/2048) (iadd (-5149890539/10000000000) (-5058098173/10000000000) (imul_py (-5104030647/10000000000) (-1020791613/2000000000) pt101.2 hd5.1 (by norm_num)) (imul_nx (-11464973/2500000000) (11464973/2500000000) pt101.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-345062899/400000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-8572011141/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-5149890539/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-5058098173/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-793693067/2500000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-391864863/1250000000) := imul_px (-793693067/2500000000) (-391864863/1250000000) hp5 hc5 (by norm_num)
  have hi5 : (-473818823/2500000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-73993033/400000000) := imul_px (-473818823/2500000000) (-73993033/400000000) hp5 hs5 (by norm_num)
  have hS5 : (-6545889/100000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-103214581/2000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (31578411/2500000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (147510863/5000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (5474887/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (2756673/8388608) := rpow_mid 6 (by norm_num) rp167 rp168 h1 h2
  have hx6r : (102698277497690894357/4096000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (2508463256920523/100000000000000) := imul_nn (102698277497690894357/4096000000000000000) (2508463256920523/100000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (1631303/262144) (1634489/262144) hx6r (by norm_num)
  have hd6 := dtrig _ (12757/2048) (1593/262144) (by norm_num) hx6
  have hc6r : (9981850209/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4994308181/5000000000) := cos_encl2 _ (12757/2048) (isub (9981850209/10000000000) (4994308181/5000000000) (imul_nn (9985141101/10000000000) (998532547/1000000000) pt102.1 hd6.1 (by norm_num)) (imul_nx (-822723/2500000000) (822723/2500000000) pt102.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-602227909/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-24043/500000) := sin_encl2 _ (12757/2048) (iadd (-602227909/10000000000) (-24043/500000) (imul_py (-108309791/2000000000) (-270769477/5000000000) pt102.2 hd6.1 (by norm_num)) (imul_px (-30339477/5000000000) (30339477/5000000000) pt102.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (9981850209/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (4994308181/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-602227909/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-24043/500000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (65147283/200000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (820617349/2500000000) := imul_nn (65147283/200000000) (820617349/2500000000) hp6 hc6 (by norm_num)
  have hi6 : (-49476189/2500000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-9807401/625000000) := imul_px (-49476189/2500000000) (-9807401/625000000) hp6 hs6 (by norm_num)
  have hS6 : (10411101/40000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (2766396491/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (-8948889/1250000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (13810331/1000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (2486013/8388608) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (5009969/16777216) := rpow_mid 7 (by norm_num) rp169 rp170 h1 h2
  have hx7r : (111533732013349841143/4096000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (3405342760848357/125000000000000) := imul_nn (111533732013349841143/4096000000000000000) (3405342760848357/125000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (1099445/524288) (1106251/524288) hx7r (by norm_num)
  have hd7 := dtrig _ (1077/512) (3403/524288) (by norm_num) hx7
  have hc7r : (-2567344919/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2511378579/5000000000) := cos_encl2 _ (1077/512) (isub (-2567344919/5000000000) (-2511378579/5000000000) (imul_py (-507877699/1000000000) (-2539335003/5000000000) pt103.1 hd7.1 (by norm_num)) (imul_px (-3494553/625000000) (3494553/625000000) pt103.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (8581145549/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (8647256719/10000000000) := sin_encl2 _ (1077/512) (iadd (8581145549/10000000000) (8647256719/10000000000) (imul_nn (1722822081/2000000000) (8614291863/10000000000) pt103.2 hd7.1 (by norm_num)) (imul_nx (-4120607/1250000000) (4120607/1250000000) pt103.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-2567344919/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-2511378579/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (8581145549/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (8647256719/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-766653923/5000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-744261717/5000000000) := imul_px (-766653923/5000000000) (-744261717/5000000000) hp7 hc7 (by norm_num)
  have hi7 : (2543072627/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (1291110757/5000000000) := imul_nn (2543072627/10000000000) (1291110757/5000000000) hp7 hs7 (by norm_num)
  have hS7 : (267366851/2500000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (1277873057/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (494296303/2000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (340040603/1250000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (2286959/8388608) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (1152807/4194304) := rpow_mid 8 (by norm_num) rp171 rp172 h1 h2
  have hx8r : (119187350844409568617/4096000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (14556090791765089/500000000000000) := imul_nn (119187350844409568617/4096000000000000000) (14556090791765089/500000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (4158369/1048576) (4172895/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (1017/256) (7263/1048576) (by norm_num) hx8
  have hc8r : (-135841359/200000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6689580693/10000000000) := cos_encl2 _ (1017/256) (isub (-135841359/200000000) (-6689580693/10000000000) (imul_py (-3370452587/5000000000) (-6740743469/10000000000) pt104.1 hd8.1 (by norm_num)) (imul_nx (-6395347/1250000000) (6395347/1250000000) pt104.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-3716589309/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1834904793/2500000000) := sin_encl2 _ (1017/256) (iadd (-3716589309/5000000000) (-1834904793/2500000000) (imul_py (-7386487491/10000000000) (-7386310299/10000000000) pt104.2 hd8.1 (by norm_num)) (imul_nx (-46691127/10000000000) (46691127/10000000000) pt104.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-135841359/200000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-6689580693/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-3716589309/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-1834904793/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-1866803999/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-911879347/5000000000) := imul_px (-1866803999/10000000000) (-911879347/5000000000) hp8 hc8 (by norm_num)
  have hi8 : (-408602731/2000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-2000976577/10000000000) := imul_px (-408602731/2000000000) (-2000976577/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (-159467319/2000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-545885637/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (21423393/500000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (719348247/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (4249307/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (1071485/4194304) := rpow_mid 9 (by norm_num) rp173 rp174 h1 h2
  have hx9r : (31484580274781618257/1024000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (15380572041359777/500000000000000) := imul_nn (31484580274781618257/1024000000000000000) (15380572041359777/500000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (2943237/524288) (2950907/524288) hx9r (by norm_num)
  have hd9 := dtrig _ (1439/256) (3835/524288) (by norm_num) hx9
  have hc9r : (1568380409/2000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (1983012417/2500000000) := cos_encl2 _ (1439/256) (isub (1568380409/2000000000) (1983012417/2500000000) (imul_nn (7886870357/10000000000) (1971770339/2500000000) pt105.1 hd9.1 (by norm_num)) (imul_nx (-5621039/1250000000) (5621039/1250000000) pt105.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-620536973/1000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3044911139/5000000000) := sin_encl2 _ (1439/256) (iadd (-620536973/1000000000) (-3044911139/5000000000) (imul_py (-6147678237/10000000000) (-6147513771/10000000000) pt105.2 hd9.1 (by norm_num)) (imul_px (-57691493/10000000000) (57691493/10000000000) pt105.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (1568380409/2000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (1983012417/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-620536973/1000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-3044911139/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (1986184671/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (2026336727/10000000000) := imul_nn (1986184671/10000000000) (2026336727/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (-198154467/1250000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-1542420651/10000000000) := imul_px (-198154467/1250000000) (-1542420651/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (297212019/2500000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (148045109/1000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-289191969/2500000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-205768101/2500000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (1989251/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (4014453/16777216) := rpow_mid 10 (by norm_num) rp175 rp176 h1 h2
  have hx10r : (13197726977508608587/409600000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (8059047825482283/250000000000000) := imul_nn (13197726977508608587/409600000000000000) (8059047825482283/250000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (843819/1048576) (860117/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (13/16) (8149/1048576) (by norm_num) hx10
  have hc10r : (6820226249/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (433329833/625000000) := cos_encl2 _ (13/16) (isub (6820226249/10000000000) (433329833/625000000) (imul_nn (3438323977/5000000000) (6876855623/10000000000) pt106.1 hd10.1 (by norm_num)) (imul_px (-11284341/2000000000) (11284341/2000000000) pt106.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (3603211941/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (3656764991/5000000000) := sin_encl2 _ (13/16) (iadd (3603211941/5000000000) (3656764991/5000000000) (imul_nn (7259867311/10000000000) (7260086553/10000000000) pt106.2 hd10.1 (by norm_num)) (imul_px (-53443429/10000000000) (53443429/10000000000) pt106.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (6820226249/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (433329833/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (3603211941/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (3656764991/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (323465869/2000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (51843591/312500000) := imul_nn (323465869/2000000000) (51843591/312500000) hp10 hc10 (by norm_num)
  have hi10 : (170891117/1000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (218747723/1250000000) := imul_nn (170891117/1000000000) (218747723/1250000000) hp10 hs10 (by norm_num)
  have hS10 : (2806177421/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (1569723001/5000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (276071647/5000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (46345469/500000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (937107/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (3783709/16777216) := rpow_mid 11 (by norm_num) rp177 rp178 h1 h2
  have hx11r : (68720081675465262289/2048000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (16785266909594841/500000000000000) := imul_nn (68720081675465262289/2048000000000000000) (16785266909594841/500000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (2242227/1048576) (2259277/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (1099/512) (8525/1048576) (by norm_num) hx11
  have hc11r : (-5512317181/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1343936057/2500000000) := cos_encl2 _ (1099/512) (isub (-5512317181/10000000000) (-1343936057/2500000000) (imul_py (-5444120667/10000000000) (-2721970371/5000000000) pt107.1 hd11.1 (by norm_num)) (imul_px (-34098257/5000000000) (34098257/5000000000) pt107.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (2085910217/2500000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1686488059/2000000000) := sin_encl2 _ (1099/512) (iadd (2085910217/2500000000) (1686488059/2000000000) (imul_nn (838790197/1000000000) (8388179193/10000000000) pt107.2 hd11.1 (by norm_num)) (imul_nx (-22130551/5000000000) (22130551/5000000000) pt107.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-5512317181/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-1343936057/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (2085910217/2500000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (1686488059/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-1243174323/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-1201068769/10000000000) := imul_px (-1243174323/10000000000) (-1201068769/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (466041819/2500000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (38034797/200000000) := imul_nn (466041819/2500000000) (38034797/200000000) hp11 hs11 (by norm_num)
  have hS11 : (781501549/5000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (1938377233/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (241631057/1000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (282864923/1000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (443753/2097152) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (224041/1048576) := rpow_mid 12 (by norm_num) rp179 rp180 h1 h2
  have hx12r : (142427394445845089971/4096000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (17394346548522251/500000000000000) := imul_nn (142427394445845089971/4096000000000000000) (17394346548522251/500000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (1759711/524288) (1768481/524288) hx12r (by norm_num)
  have hd12 := dtrig _ (6891/2048) (4385/524288) (by norm_num) hx12
  have hc12r : (-4885276831/5000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4866596867/5000000000) := cos_encl2 _ (6891/2048) (isub (-4885276831/5000000000) (-4866596867/5000000000) (imul_py (-4876022121/5000000000) (-4875851577/5000000000) pt108.1 hd12.1 (by norm_num)) (imul_nx (-925471/500000000) (925471/500000000) pt108.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-2294623077/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1065709431/5000000000) := sin_encl2 _ (6891/2048) (iadd (-2294623077/10000000000) (-1065709431/5000000000) (imul_py (-276632459/1250000000) (-2212982267/10000000000) pt108.2 hd12.1 (by norm_num)) (imul_nx (-16312681/2000000000) (16312681/2000000000) pt108.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-4885276831/5000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-4866596867/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-2294623077/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-1065709431/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-1043798739/5000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-2059523543/10000000000) := imul_px (-1043798739/5000000000) (-2059523543/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (-98054819/2000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-112750949/2500000000) := imul_px (-98054819/2000000000) (-112750949/2500000000) hp12 hs12 (by norm_num)
  have hS12 : (-26229719/500000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-12114631/1000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (77041459/400000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (1188822717/5000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (3376797/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (1705403/8388608) := rpow_mid 13 (by norm_num) rp181 rp182 h1 h2
  have hx13r : (147015202321569152883/4096000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (1795464550223701/50000000000000) := imul_nn (147015202321569152883/4096000000000000000) (1795464550223701/50000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (4693799/1048576) (4711641/1048576) hx13r (by norm_num)
  have hd13 := dtrig _ (9185/2048) (8921/1048576) (by norm_num) hx13
  have hc13r : (-1169280739/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1086355289/5000000000) := cos_encl2 _ (9185/2048) (isub (-1169280739/5000000000) (-1086355289/5000000000) (imul_py (-1127838423/5000000000) (-225559521/1000000000) pt109.1 hd13.1 (by norm_num)) (imul_nx (-10360579/1250000000) (10360579/1250000000) pt109.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-9761465677/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4861365861/5000000000) := sin_encl2 _ (9185/2048) (iadd (-9761465677/10000000000) (-4861365861/5000000000) (imul_py (-974227499/1000000000) (-9741922409/10000000000) pt109.2 hd13.1 (by norm_num)) (imul_nx (-19190687/10000000000) (19190687/10000000000) pt109.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-1169280739/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-1086355289/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-9761465677/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-4861365861/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-118857317/2500000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-43730751/1000000000) := imul_px (-118857317/2500000000) (-43730751/1000000000) hp13 hc13 (by norm_num)
  have hi13 : (-992252401/5000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-1956921297/10000000000) := imul_px (-992252401/5000000000) (-1956921297/10000000000) hp13 hs13 (by norm_num)
  have hS13 : (-31250739/312500000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-27922691/500000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (-58468327/10000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (420724137/10000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (3223959/16777216) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (3257371/16777216) := rpow_mid 14 (by norm_num) rp183 rp184 h1 h2
  have hx14r : (1890785612018799743/51200000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (2309175163414133/62500000000000) := imul_nn (1890785612018799743/51200000000000000) (2309175163414133/62500000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (5780865/1048576) (5799551/1048576) hx14r (by norm_num)
  have hd14 := dtrig _ (11309/2048) (9343/1048576) (by norm_num) hx14
  have hc14r : (3589125381/5000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (114085359/156250000) := cos_encl2 _ (11309/2048) (isub (3589125381/5000000000) (114085359/156250000) (imul_nn (723971317/1000000000) (905000071/1250000000) pt110.1 hd14.1 (by norm_num)) (imul_nx (-7682801/1250000000) (7682801/1250000000) pt110.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-3481254409/5000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-683321559/1000000000) := sin_encl2 _ (11309/2048) (iadd (-3481254409/5000000000) (-683321559/1000000000) (imul_py (-1379599823/2000000000) (-6897725293/10000000000) pt110.2 hd14.1 (by norm_num)) (imul_px (-64509703/10000000000) (64509703/10000000000) pt110.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (3589125381/5000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (114085359/156250000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-3481254409/5000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-683321559/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (275878741/2000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (708805733/5000000000) := imul_nn (275878741/2000000000) (708805733/5000000000) hp14 hc14 (by norm_num)
  have hi14 : (-135180201/1000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-262618147/2000000000) := imul_px (-135180201/1000000000) (-262618147/2000000000) hp14 hs14 (by norm_num)
  have hS14 : (379370057/10000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (429578823/5000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-1410270337/10000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (-446183299/5000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (3087895/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (1560369/8388608) := rpow_mid 15 (by norm_num) rp185 rp186 h1 h2
  have hx15r : (155217313376521549907/4096000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (74048247686413/1953125000000) := imul_nn (155217313376521549907/4096000000000000000) (74048247686413/1953125000000) hT hL15 (by norm_num)
  have hx15 := ared 6 (205081/1048576) (223975/1048576) hx15r (by norm_num)
  have hd15 := dtrig _ (419/2048) (9447/1048576) (by norm_num) hx15
  have hc15r : (1954548533/2000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (9809747887/10000000000) := cos_encl2 _ (419/2048) (isub (1954548533/2000000000) (9809747887/10000000000) (imul_nn (4895523293/5000000000) (4895721983/5000000000) pt111.1 hd15.1 (by norm_num)) (imul_px (-18303921/10000000000) (18303921/10000000000) pt111.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (1943358637/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1059935203/5000000000) := sin_encl2 _ (419/2048) (iadd (1943358637/10000000000) (1059935203/5000000000) (imul_nn (1015786647/5000000000) (2031655749/10000000000) pt111.2 hd15.1 (by norm_num)) (imul_px (-88214657/10000000000) (88214657/10000000000) pt111.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (1954548533/2000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (9809747887/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (1943358637/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (1059935203/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (1798701477/10000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (1824715913/10000000000) := imul_nn (1798701477/10000000000) (1824715913/10000000000) hp15 hc15 (by norm_num)
  have hi15 : (178840381/5000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (12322441/312500000) := imul_nn (178840381/5000000000) (12322441/312500000) hp15 hs15 (by norm_num)
  have hS15 : (1089035767/5000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (2683873559/10000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-42103583/400000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-249024243/5000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (1482909/8388608) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (2998119/16777216) := rpow_mid 16 (by norm_num) rp187 rp188 h1 h2
  have hx16r : (79458233896281853457/2048000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (4852030263921183/125000000000000) := imul_nn (79458233896281853457/2048000000000000000) (4852030263921183/125000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (1152051/1048576) (1171405/1048576) hx16r (by norm_num)
  have hd16 := dtrig _ (2269/2048) (9677/1048576) (by norm_num) hx16
  have hc16r : (438255853/1000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (4547899609/10000000000) := cos_encl2 _ (2269/2048) (isub (438255853/1000000000) (4547899609/10000000000) (imul_nn (558141749/1250000000) (4465324147/10000000000) pt112.1 hd16.1 (by norm_num)) (imul_px (-41287731/5000000000) (41287731/5000000000) pt112.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (4453042187/5000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (449444187/500000000) := sin_encl2 _ (2269/2048) (iadd (4453042187/5000000000) (449444187/500000000) (imul_nn (447364677/500000000) (4473837287/5000000000) pt112.2 hd16.1 (by norm_num)) (imul_px (-20604583/5000000000) (20604583/5000000000) pt112.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (438255853/1000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (4547899609/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (4453042187/5000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (449444187/500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (387366741/5000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (812717929/10000000000) := imul_nn (387366741/5000000000) (812717929/10000000000) hp16 hc16 (by norm_num)
  have hi16 : (393596669/2500000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (1606329867/10000000000) := imul_nn (393596669/2500000000) (1606329867/10000000000) hp16 hs16 (by norm_num)
  have hS16 : (369100627/1250000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (27317121/78125000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (521797101/10000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (1108281381/10000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (2855545/16777216) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (90229/524288) := rpow_mid 17 (by norm_num) rp189 rp190 h1 h2
  have hx17r : (40597822310304063623/1024000000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (19832493408399777/500000000000000) := imul_nn (40597822310304063623/1024000000000000000) (19832493408399777/500000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (2041781/1048576) (2061387/1048576) hx17r (by norm_num)
  have hd17 := dtrig _ (4007/2048) (9803/1048576) (by norm_num) hx17
  have hc17r : (-1924564561/5000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-459465853/1250000000) := cos_encl2 _ (4007/2048) (isub (-1924564561/5000000000) (-459465853/1250000000) (imul_py (-1881255093/5000000000) (-23514661/62500000) pt113.1 hd17.1 (by norm_num)) (imul_px (-10827367/1250000000) (10827367/1250000000) pt113.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (9229597549/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (9300352879/10000000000) := sin_encl2 _ (4007/2048) (iadd (9229597549/10000000000) (9300352879/10000000000) (imul_nn (4632386383/5000000000) (4632588831/5000000000) pt113.2 hd17.1 (by norm_num)) (imul_nx (-35175217/10000000000) (35175217/10000000000) pt113.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (-1924564561/5000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-459465853/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (9229597549/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (9300352879/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (-662428039/10000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-78202809/1250000000) := imul_px (-662428039/10000000000) (-78202809/1250000000) hp17 hc17 (by norm_num)
  have hi17 : (1570912071/10000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (100035851/625000000) := imul_nn (1570912071/10000000000) (100035851/625000000) hp17 hs17 (by norm_num)
  have hS17 : (2290376977/10000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (358871127/1250000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (523177293/2500000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (2708854997/10000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (1377667/8388608) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (43541/262144) := rpow_mid 18 (by norm_num) rp191 rp192 h1 h2
  have hx18r : (20708429755910069251/512000000000000000) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (1011630115263971/25000000000000) := imul_nn (20708429755910069251/512000000000000000) (1011630115263971/25000000000000) hT hL18 (by norm_num)
  have hx18 := ared 6 (2880013/1048576) (2900467/1048576) hx18r (by norm_num)
  have hd18 := dtrig _ (5645/2048) (10227/1048576) (by norm_num) hx18
  have hc18r : (-465185761/500000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-922997189/1000000000) := cos_encl2 _ (5645/2048) (isub (-465185761/500000000) (-922997189/1000000000) (imul_py (-9267063939/10000000000) (-9266623171/10000000000) pt114.1 hd18.1 (by norm_num)) (imul_px (-36651281/10000000000) (36651281/10000000000) pt114.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18r : (366729937/1000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (962061417/2500000000) := sin_encl2 _ (5645/2048) (iadd (366729937/1000000000) (962061417/2500000000) (imul_nn (3757683151/10000000000) (3757861887/10000000000) pt114.2 hd18.1 (by norm_num)) (imul_nx (-90383781/10000000000) (90383781/10000000000) pt114.1 hd18.2 (by norm_num)) (by norm_num))
  have hc18 : (-465185761/500000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-922997189/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc18r; exact hc18r
  have hs18 : (366729937/1000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (962061417/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs18r; exact hs18r
  have hr18 : (-772653703/5000000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-94740299/625000000) := imul_px (-772653703/5000000000) (-94740299/625000000) hp18 hc18 (by norm_num)
  have hi18 : (301141579/5000000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (159794297/2500000000) := imul_nn (301141579/5000000000) (159794297/2500000000) hp18 hs18 (by norm_num)
  have hS18 : (745069571/10000000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (169390529/1250000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (269499233/1000000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (669606437/2000000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (2663781/16777216) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (2694601/16777216) := rpow_mid 19 (by norm_num) rp193 rp194 h1 h2
  have hx19r : (168766408968828906183/4096000000000000000) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (2576384106771419/62500000000000) := imul_nn (168766408968828906183/4096000000000000000) (2576384106771419/62500000000000) hT hL19 (by norm_num)
  have hx19 := ared 6 (3673503/1048576) (3694177/1048576) hx19r (by norm_num)
  have hd19 := dtrig _ (7195/2048) (10337/1048576) (by norm_num) hx19
  have hc19r : (-4676651639/5000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-29003941/31250000) := cos_encl2 _ (7195/2048) (isub (-4676651639/5000000000) (-29003941/31250000) (imul_py (-372700343/400000000) (-9317055823/10000000000) pt115.1 hd19.1 (by norm_num)) (imul_nx (-35794703/10000000000) (35794703/10000000000) pt115.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19r : (-930708933/2500000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-221184553/625000000) := sin_encl2 _ (7195/2048) (iadd (-930708933/2500000000) (-221184553/625000000) (imul_py (-907745627/2500000000) (-453850759/1250000000) pt115.2 hd19.1 (by norm_num)) (imul_nx (-11481653/1250000000) (11481653/1250000000) pt115.1 hd19.2 (by norm_num)) (by norm_num))
  have hc19 : (-4676651639/5000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-29003941/31250000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc19r; exact hc19r
  have hs19 : (-930708933/2500000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-221184553/625000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs19r; exact hs19r
  have hr19 : (-1502240919/10000000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-368405089/2500000000) := imul_px (-1502240919/10000000000) (-368405089/2500000000) hp19 hc19 (by norm_num)
  have hi19 : (-119585477/2000000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-561892709/10000000000) := imul_px (-119585477/2000000000) (-561892709/10000000000) hp19 hs19 (by norm_num)
  have hS19 : (-189292837/2500000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (-29624031/2500000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (419412989/2000000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (696534869/2500000000) := SI_step 18 hI18 hi19 (by norm_num)
  have e1 := imul_nx (22218023/5000000000) (286896957/10000000000) hM hS19 (by norm_num)
  have e2 := imul_nn (29345085803/10000000000) (4875744083/1250000000) hT hI19 (by norm_num)
  have e3 := icmul (-28542577461/10000000000) (-6999696691/2500000000) (((19:ℕ)):ℝ) (by positivity) hr19 (by norm_num)
  have hPR : (211736097/2500000000) ≤ PRe 19 σ t ∧ PRe 19 σ t ≤ (11294062857/10000000000) := iadd (211736097/2500000000) (11294062857/10000000000) (iadd (29389521849/10000000000) (39292849621/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-1325049859/1250000000) (-1658164633/10000000000) hT hS19 (by norm_num)
  have f2 := imul_py (-1055685661/10000000000) (-393199677/5000000000) hM hI19 (by norm_num)
  have f3 := icmul (-2272124063/2000000000) (-10675961471/10000000000) (((19:ℕ)):ℝ) (by positivity) hi19 (by norm_num)
  have hPI : (861961953/10000000000) ≤ PIm 19 σ t ∧ PIm 19 σ t ≤ (10758141343/10000000000) := isub (861961953/10000000000) (10758141343/10000000000) (isub (-4906999759/5000000000) (-150619743/2500000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (159/256) ≤ σ ∧ σ ≤ (5/8) := ⟨h1, h2⟩
  have h2s : (31/128) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/4) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (552607633/10000000000) (284604237/5000000000) hM hr19 (by norm_num)
  have u2 := imul_px (-837098339/1000000000) (-7862794043/10000000000) hT hi19 (by norm_num)
  have hY := iadd (-7818375757/10000000000) (-7293585569/10000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-10515686433/5000000000) (-20620971177/10000000000) hT hr19 (by norm_num)
  have v2 := imul_nx (42141953/2000000000) (28319803/1250000000) hM hi19 (by norm_num)
  have hYI := isub (-2125793129/1000000000) (-10415840471/5000000000) v1 v2 (by norm_num)
  have hm := imul_py (-2368164063/10000000000) (-1164550781/5000000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-1962368164063/10000000000) (-980241916477/5000000000) hm hsq (by norm_num)
  have hwi := imul_nn (33890285491/10000000000) (7/2) hT h2s (by norm_num)
  have g1 := imul_nx (4514076381/156250000) (14739748771/500000000) hw hr19 (by norm_num)
  have g2 := imul_px (-261593231/1250000000) (-59508451/312500000) hwi hi19 (by norm_num)
  have hZ := iadd (35851017817/1250000000) (73222676247/2500000000) g1 g2 (by norm_num)
  have g3 := imul_px (-5257843217/10000000000) (-4994141457/10000000000) hwi hr19 (by norm_num)
  have g4 := imul_nx (860610603/78125000) (4693414659/400000000) hw hi19 (by norm_num)
  have hZI := isub (-30648302423/2500000000) (-115152298641/10000000000) g3 g4 (by norm_num)
  have hPR2 : (5751667621/10000000000) ≤ PRe2 19 σ t ∧ PRe2 19 σ t ≤ (4121964773/2500000000) := PRe2_encl 19 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (10740112907/10000000000) ≤ PIm2 19 σ t ∧ PIm2 19 σ t ≤ (20882053047/10000000000) := PIm2_encl 19 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (5751667621/10000000000)^2 ≤ PRe2 19 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (10740112907/10000000000)^2 ≤ PIm2 19 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 19 σ t (159/256) (5/8) (14) (2694601/16777216) (5751667621/10000000000) (10740112907/10000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp19.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile8 (σ t : ℝ) (h1 : (5/8) ≤ σ) (h2 : σ ≤ (41/64)) (h3 : (1765/128) ≤ t) (h4 : t ≤ (28267/2048)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (1765/128) ≤ t ∧ t ≤ (28267/2048) := ⟨h3, h4⟩
  have hM : (-3/8) ≤ σ - 1 ∧ σ - 1 ≤ (-23/64) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (10761491/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (10878681/16777216) := rpow_mid 2 (by norm_num) rp198 rp199 h1 h2
  have hx2r : (122340477368665971/12800000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (9796595676456547339/1024000000000000000) := imul_nn (122340477368665971/12800000000000000) (9796595676456547339/1024000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (3433733/1048576) (3443451/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (1679/512) (4859/1048576) (by norm_num) hx2
  have hc2r : (-12389623/12500000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4949435091/5000000000) := cos_encl2 _ (1679/512) (isub (-12389623/12500000) (-4949435091/5000000000) (imul_py (-4952668733/5000000000) (-2476307779/2500000000) pt197.1 hd2.1 (by norm_num)) (imul_nx (-3180467/5000000000) (3180467/5000000000) pt197.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-1418594701/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-663389603/5000000000) := sin_encl2 _ (1679/512) (iadd (-1418594701/10000000000) (-663389603/5000000000) (imul_py (-1372694323/10000000000) (-42896237/312500000) pt197.2 hd2.1 (by norm_num)) (imul_nx (-22950189/5000000000) (22950189/5000000000) pt197.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-12389623/12500000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-4949435091/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-1418594701/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-663389603/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-6426942651/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-6349480293/10000000000) := imul_px (-6426942651/10000000000) (-6349480293/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (-459922529/5000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-425521209/5000000000) := imul_px (-459922529/5000000000) (-425521209/5000000000) hp2 hs2 (by norm_num)
  have hS2 : (3573057349/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (3650519707/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-459922529/5000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-425521209/5000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (4149865/8388608) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (2110859/4194304) := rpow_mid 3 (by norm_num) rp201 rp202 h1 h2
  have hx3r : (193905068949756917/12800000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (31054473563806594733/2048000000000000000) := imul_nn (193905068949756917/12800000000000000) (31054473563806594733/2048000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (2707907/1048576) (2723389/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (663/256) (7741/1048576) (by norm_num) hx3
  have hc3r : (-534674233/625000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1059645249/1250000000) := cos_encl2 _ (663/256) (isub (-534674233/625000000) (-1059645249/1250000000) (imul_py (-2129022723/2500000000) (-2128964707/2500000000) pt200.1 hd3.1 (by norm_num)) (imul_px (-9674209/2500000000) (9674209/2500000000) pt200.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (5178762153/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (21218573/40000000) := sin_encl2 _ (663/256) (iadd (5178762153/10000000000) (21218573/40000000) (imul_nn (2620815641/5000000000) (5241774121/10000000000) pt200.2 hd3.1 (by norm_num)) (imul_nx (-62869129/10000000000) (62869129/10000000000) pt200.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-534674233/625000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-1059645249/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (5178762153/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (21218573/40000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-215267547/500000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-4193672877/10000000000) := imul_px (-215267547/500000000) (-4193672877/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (10007603/39062500) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (1334828609/5000000000) := imul_nn (10007603/39062500) (1334828609/5000000000) hp3 hs3 (by norm_num)
  have hS3 : (-732293591/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-54315317/1000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (164210131/1000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (4546537/25000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (1725699/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (7053953/16777216) := rpow_mid 4 (by norm_num) rp204 rp205 h1 h2
  have hx4r : (244680954737496087/12800000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1959319135290054413/102400000000000000) := imul_nn (244680954737496087/12800000000000000) (1959319135290054413/102400000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (279069/1048576) (298467/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (141/512) (9699/1048576) (by norm_num) hx4
  have hc4r : (9597626831/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9648342527/10000000000) := cos_encl2 _ (141/512) (isub (9597626831/10000000000) (9648342527/10000000000) (imul_nn (4811389423/5000000000) (601449407/625000000) pt203.1 hd4.1 (by norm_num)) (imul_px (-5030403/2000000000) (5030403/2000000000) pt203.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (2630100807/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (2808240139/10000000000) := sin_encl2 _ (141/512) (iadd (2630100807/10000000000) (2808240139/10000000000) (imul_nn (271911231/1000000000) (679807159/2500000000) pt203.2 hd4.1 (by norm_num)) (imul_px (-89011503/10000000000) (89011503/10000000000) pt203.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (9597626831/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (9648342527/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (2630100807/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (2808240139/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (197441757/500000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (202831491/500000000) := imul_nn (197441757/500000000) (202831491/500000000) hp4 hc4 (by norm_num)
  have hi4 : (541062633/5000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (1180719969/10000000000) := imul_nn (541062633/5000000000) (1180719969/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (3216541549/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (70269533/200000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (170264161/625000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (2999334769/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (2991659/8388608) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (383481/1048576) := rpow_mid 5 (by norm_num) rp207 rp208 h1 h2
  have hx5r : (568131583088907951/25600000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (4549398147079986233/204800000000000000) := imul_nn (568131583088907951/25600000000000000) (4549398147079986233/204800000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3505101/1048576) (3527731/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (1717/512) (11315/1048576) (by norm_num) hx5
  have hc5r : (-979897989/1000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-975301581/1000000000) := cos_encl2 _ (1717/512) (isub (-979897989/1000000000) (-975301581/1000000000) (imul_py (-9776282443/10000000000) (-9775713257/10000000000) pt206.1 hd5.1 (by norm_num)) (imul_nx (-22697447/10000000000) (22697447/10000000000) pt206.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-110444827/500000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-499446443/2500000000) := sin_encl2 _ (1717/512) (iadd (-110444827/500000000) (-499446443/2500000000) (imul_py (-525850597/2500000000) (-525819981/2500000000) pt206.2 hd5.1 (by norm_num)) (imul_nx (-13186769/1250000000) (13186769/1250000000) pt206.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-979897989/1000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-975301581/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-110444827/500000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-499446443/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-3583643539/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-217390787/625000000) := imul_px (-3583643539/10000000000) (-217390787/625000000) hp5 hc5 (by norm_num)
  have hi5 : (-161565753/2000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-712477419/10000000000) := imul_px (-161565753/2000000000) (-712477419/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (-36710199/1000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (17612029/5000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (1916397811/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (45737147/200000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (665467/2097152) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (1368723/4194304) := rpow_mid 6 (by norm_num) rp210 rp211 h1 h2
  have hx6r : (632491092637173713/25600000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (10129532983338917663/409600000000000000) := imul_nn (632491092637173713/25600000000000000) (10129532983338917663/409600000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (6141641/1048576) (6166839/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (3005/512) (12599/1048576) (by norm_num) hx6
  have hc6r : (284562823/312500000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9203350363/10000000000) := cos_encl2 _ (3005/512) (isub (284562823/312500000) (9203350363/10000000000) (imul_nn (366173997/400000000) (4577505387/5000000000) pt209.1 hd6.1 (by norm_num)) (imul_nx (-48339589/10000000000) (48339589/10000000000) pt209.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-4133155789/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-782572839/2000000000) := sin_encl2 _ (3005/512) (iadd (-4133155789/10000000000) (-782572839/2000000000) (imul_py (-4023155197/10000000000) (-4022864787/10000000000) pt209.2 hd6.1 (by norm_num)) (imul_px (-6875037/625000000) (6875037/625000000) pt209.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (284562823/312500000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (9203350363/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-4133155789/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-782572839/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (2889513673/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (600664011/2000000000) := imul_nn (2889513673/10000000000) (600664011/2000000000) hp6 hc6 (by norm_num)
  have hi6 : (-674384283/5000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-1241627691/10000000000) := imul_px (-674384283/5000000000) (-1241627691/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (2522411683/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (3038544113/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (113525849/2000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (1045229659/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (4823127/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (4972031/16777216) := rpow_mid 7 (by norm_num) rp213 rp214 h1 h2
  have hx7r : (686906282616195787/25600000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (13751260545842929617/512000000000000000) := imul_nn (686906282616195787/25600000000000000) (13751260545842929617/512000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (1782089/1048576) (1809079/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (3507/2048) (13495/1048576) (by norm_num) hx7
  have hc7r : (-307748507/2000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-160475667/1250000000) := cos_encl2 _ (3507/2048) (isub (-307748507/2000000000) (-160475667/1250000000) (imul_py (-1411332377/10000000000) (-705607747/5000000000) pt212.1 hd7.1 (by norm_num)) (imul_px (-63705079/5000000000) (63705079/5000000000) pt212.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (9880922617/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (4959034861/5000000000) := sin_encl2 _ (3507/2048) (iadd (9880922617/10000000000) (4959034861/5000000000) (imul_nn (1237385779/1250000000) (9899906107/10000000000) pt212.2 hd7.1 (by norm_num)) (imul_nx (-3632723/2000000000) (3632723/2000000000) pt212.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-307748507/2000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-160475667/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (9880922617/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (4959034861/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-456015801/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-92267337/2500000000) := imul_px (-456015801/10000000000) (-92267337/2500000000) hp7 hc7 (by norm_num)
  have hi7 : (2840575257/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (23514247/80000000) := imul_nn (2840575257/10000000000) (23514247/80000000) hp7 hs7 (by norm_num)
  have hS7 : (1033197941/5000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (533894953/2000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (1704102251/5000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (1992255267/5000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (2213847/8388608) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (4573923/16777216) := rpow_mid 8 (by norm_num) rp216 rp217 h1 h2
  have hx8r : (734042864212652053/25600000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (58779574058689110109/2048000000000000000) := imul_nn (734042864212652053/25600000000000000) (58779574058689110109/2048000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (3712803/1048576) (3741917/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (455/128) (14557/1048576) (by norm_num) hx8
  have hc8r : (-230363981/250000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9102214141/10000000000) := cos_encl2 _ (455/128) (isub (-230363981/250000000) (-9102214141/10000000000) (imul_py (-9158827981/10000000000) (-45789727/50000000) pt215.1 hd8.1 (by norm_num)) (imul_nx (-55731259/10000000000) (55731259/10000000000) pt215.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-4141606311/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3886922091/10000000000) := sin_encl2 _ (455/128) (iadd (-4141606311/10000000000) (-3886922091/10000000000) (imul_py (-2007228813/5000000000) (-501758847/1250000000) pt215.2 hd8.1 (by norm_num)) (imul_nx (-25429737/2000000000) (25429737/2000000000) pt215.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-230363981/250000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-9102214141/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-4141606311/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-3886922091/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-502427631/2000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-2402175601/10000000000) := imul_px (-502427631/2000000000) (-2402175601/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (-225822787/2000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-1025801993/10000000000) := imul_px (-225822787/2000000000) (-1025801993/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (-445742273/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (66824791/2500000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (2279090567/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (2958708541/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (4105897/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (132791/524288) := rpow_mid 9 (by norm_num) rp219 rp220 h1 h2
  have hx9r : (193905068949838813/6400000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (62108947127588116637/2048000000000000000) := imul_nn (193905068949838813/6400000000000000) (62108947127588116637/2048000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (2707685/524288) (2723099/524288) hx9r (by norm_num)
  have hd9 := dtrig _ (10607/2048) (7707/524288) (by norm_num) hx9
  have hc9r : (4368643061/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (578959077/1250000000) := cos_encl2 _ (10607/2048) (isub (4368643061/10000000000) (578959077/1250000000) (imul_nn (4499914717/10000000000) (14063753/31250000) pt218.1 hd9.1 (by norm_num)) (imul_nx (-16408957/1250000000) (16408957/1250000000) pt218.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-89962391/100000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2215740761/2500000000) := sin_encl2 _ (10607/2048) (iadd (-89962391/100000000) (-2215740761/2500000000) (imul_py (-4465041747/5000000000) (-178582373/200000000) pt218.2 hd9.1 (by norm_num)) (imul_px (-33077803/5000000000) (33077803/5000000000) pt218.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (4368643061/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (578959077/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-89962391/100000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-2215740761/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (1069140341/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (1173104169/10000000000) := imul_nn (1069140341/10000000000) (1173104169/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (-455711207/2000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-1084518831/5000000000) := imul_px (-455711207/2000000000) (-1084518831/5000000000) hp9 hs9 (by norm_num)
  have hS9 : (155849517/2500000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (1440403333/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (133633/2500000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (789670879/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (959477/4194304) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (3978507/16777216) := rpow_mid 10 (by norm_num) rp222 rp223 h1 h2
  have hx10r : (81281253782656783/2560000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (32543586411843956223/1024000000000000000) := imul_nn (81281253782656783/2560000000000000) (32543586411843956223/1024000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (350531/1048576) (382653/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (179/512) (16061/1048576) (by norm_num) hx10
  have hc10r : (9341498447/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (472376559/500000000) := cos_encl2 _ (179/512) (isub (9341498447/10000000000) (472376559/500000000) (imul_nn (939396377/1000000000) (9395065857/10000000000) pt221.1 hd10.1 (by norm_num)) (imul_px (-52465323/10000000000) (52465323/10000000000) pt221.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (656200541/2000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (3569212267/10000000000) := sin_encl2 _ (179/512) (iadd (656200541/2000000000) (3569212267/10000000000) (imul_nn (3424906583/10000000000) (3425308389/10000000000) pt221.2 hd10.1 (by norm_num)) (imul_px (-71951939/5000000000) (71951939/5000000000) pt221.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (9341498447/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (472376559/500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (656200541/2000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (3569212267/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (66779203/312500000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (560090973/2500000000) := imul_nn (66779203/312500000) (560090973/2500000000) hp10 hc10 (by norm_num)
  have hi10 : (150110561/2000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (423197031/5000000000) := imul_nn (150110561/2000000000) (423197031/5000000000) hp10 hs10 (by norm_num)
  have hS10 : (690083141/2500000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (147230689/400000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (751087337/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (1636064941/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (451323/2097152) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (3748433/16777216) := rpow_mid 11 (by norm_num) rp225 rp226 h1 h2
  have hx11r : (423228515648747101/12800000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (67781305676216767221/2048000000000000000) := imul_nn (423228515648747101/12800000000000000) (67781305676216767221/2048000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (1728767/1048576) (1762049/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (3409/2048) (16641/1048576) (by norm_num) hx11
  have hc11r : (-547087817/5000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-194512449/2500000000) := cos_encl2 _ (3409/2048) (isub (-547087817/5000000000) (-194512449/2500000000) (imul_py (-468085831/5000000000) (-117006721/1250000000) pt224.1 hd11.1 (by norm_num)) (imul_px (-39500993/2500000000) (39500993/2500000000) pt224.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (621248237/625000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (2492734957/2500000000) := sin_encl2 _ (3409/2048) (iadd (621248237/625000000) (2492734957/2500000000) (imul_nn (398193157/400000000) (1991216539/2000000000) pt224.2 hd11.1 (by norm_num)) (imul_nx (-14857133/10000000000) (14857133/10000000000) pt224.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-547087817/5000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-194512449/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (621248237/625000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (2492734957/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-61116279/2500000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-167442211/10000000000) := imul_px (-61116279/2500000000) (-167442211/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (1069578621/5000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (1113873717/5000000000) := imul_nn (1069578621/5000000000) (1113873717/5000000000) hp11 hs11 (by norm_num)
  have hS11 : (314483431/1250000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (1756662507/5000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (2890244579/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (30910499/80000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (1707415/8388608) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (3550029/16777216) := rpow_mid 12 (by norm_num) rp228 rp229 h1 h2
  have hx12r : (877172047374833239/25600000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (70240856269582638431/2048000000000000000) := imul_nn (877172047374833239/25600000000000000) (70240856269582638431/2048000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (2986469/1048576) (3021339/1048576) hx12r (by norm_num)
  have hd12 := dtrig _ (5867/2048) (17435/1048576) (by norm_num) hx12
  have hc12r : (-9664667671/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-299138913/312500000) := cos_encl2 _ (5867/2048) (isub (-9664667671/10000000000) (-299138913/312500000) (imul_py (-1923844259/2000000000) (-1202236449/1250000000) pt227.1 hd12.1 (by norm_num)) (imul_px (-5680797/1250000000) (5680797/1250000000) pt227.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (257291687/1000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (2893178279/10000000000) := sin_encl2 _ (5867/2048) (iadd (257291687/1000000000) (2893178279/10000000000) (imul_nn (2732858661/10000000000) (341654561/1250000000) pt227.2 hd12.1 (by norm_num)) (imul_nx (-159941791/10000000000) (159941791/10000000000) pt227.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-9664667671/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-299138913/312500000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (257291687/1000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (2893178279/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-511256613/2500000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-974186453/5000000000) := imul_px (-511256613/2500000000) (-974186453/5000000000) hp12 hc12 (by norm_num)
  have hi12 : (261845401/5000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (612191367/10000000000) := imul_nn (261845401/5000000000) (612191367/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (117710249/2500000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (391238027/2500000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (3413935381/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (2238001871/5000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have e1 := imul_py (-586857041/10000000000) (-84604241/5000000000) hM hS12 (by norm_num)
  have e2 := imul_nn (47074968339/10000000000) (15444726291/2500000000) hT hI12 (by norm_num)
  have e3 := icmul (-1533769839/625000000) (-2922559359/1250000000) (((12:ℕ)):ℝ) (by positivity) hr12 (by norm_num)
  have hPR : (10973896937/5000000000) ≤ PRe 12 σ t ∧ PRe 12 σ t ≤ (3822922181/1000000000) := iadd (10973896937/5000000000) (3822922181/1000000000) (iadd (23244055649/5000000000) (30804848341/5000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (6492455921/10000000000) (539996353/250000000) hT hS12 (by norm_num)
  have f2 := imul_py (-419625351/2500000000) (-1226883027/10000000000) hM hI12 (by norm_num)
  have f3 := icmul (785536203/1250000000) (1836574101/2500000000) (((12:ℕ)):ℝ) (by positivity) hi12 (by norm_num)
  have hPI : (23315159/625000000) ≤ PIm 12 σ t ∧ PIm 12 σ t ≤ (169940659/100000000) := isub (23315159/625000000) (169940659/100000000) (isub (1929834737/2500000000) (5819588881/2500000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (5/8) ≤ σ ∧ σ ≤ (41/64) := ⟨h1, h2⟩
  have h2s : (1/4) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (9/32) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (700196513/10000000000) (19172123/250000000) hM hr12 (by norm_num)
  have u2 := imul_nn (7221205199/10000000000) (264050497/312500000) hT hi12 (by norm_num)
  have hY := iadd (495087607/625000000) (1152062603/1250000000) u1 u2 (by norm_num)
  have v1 := imul_px (-28225958359/10000000000) (-13433117887/5000000000) hT hr12 (by norm_num)
  have v2 := imul_py (-229571763/10000000000) (-188201381/10000000000) hM hi12 (by norm_num)
  have hYI := isub (-14018878489/5000000000) (-26636664011/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-123/512) (-115/512) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-76296892643/400000000) (-1903628540039/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (1765/512) (38818817139/10000000000) hT h2s (by norm_num)
  have g1 := imul_nx (7417956541/200000000) (390072909151/10000000000) hw hr12 (by norm_num)
  have g2 := imul_nn (1805301299/10000000000) (2376454473/10000000000) hwi hi12 (by norm_num)
  have hZ := iadd (372703128349/10000000000) (49056170453/1250000000) g1 g2 (by norm_num)
  have g3 := imul_px (-7938550789/10000000000) (-6716558943/10000000000) hwi hr12 (by norm_num)
  have g4 := imul_py (-116770747513/10000000000) (-24922818921/2500000000) hw hi12 (by norm_num)
  have hZI := isub (18350544979/2000000000) (11005418857/1000000000) g3 g4 (by norm_num)
  have hPR2 : (19927759631/10000000000) ≤ PRe2 12 σ t ∧ PRe2 12 σ t ≤ (36993863757/10000000000) := PRe2_encl 12 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (14328546249/10000000000) ≤ PIm2 12 σ t ∧ PIm2 12 σ t ≤ (7944302397/2500000000) := PIm2_encl 12 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (19927759631/10000000000)^2 ≤ PRe2 12 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (14328546249/10000000000)^2 ≤ PIm2 12 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 12 σ t (5/8) (41/64) (28267/2048) (3550029/16777216) (19927759631/10000000000) (14328546249/10000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp12.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile9 (σ t : ℝ) (h1 : (5/8) ≤ σ) (h2 : σ ≤ (41/64)) (h3 : (28267/2048) ≤ t) (h4 : t ≤ (14147/1024)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (28267/2048) ≤ t ∧ t ≤ (14147/1024) := ⟨h3, h4⟩
  have hM : (-3/8) ≤ σ - 1 ∧ σ - 1 ≤ (-23/64) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (10761491/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (10878681/16777216) := rpow_mid 2 (by norm_num) rp198 rp199 h1 h2
  have hx2r : (9796595676430824369/1024000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (4902976581697059299/512000000000000000) := imul_nn (9796595676430824369/1024000000000000000) (4902976581697059299/512000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (3443315/1048576) (3453325/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (6735/2048) (5005/1048576) (by norm_num) hx2
  have hc2r : (-395966673/400000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9885073331/10000000000) := cos_encl2 _ (6735/2048) (isub (-395966673/400000000) (-9885073331/10000000000) (imul_py (-4946088211/5000000000) (-4946031867/5000000000) pt230.1 hd2.1 (by norm_num)) (imul_nx (-6990403/10000000000) (6990403/10000000000) pt230.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-302349179/2000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-354323931/2500000000) := sin_encl2 _ (6735/2048) (iadd (-302349179/2000000000) (-354323931/2500000000) (imul_py (-5720817/39062500) (-1464512467/10000000000) pt230.2 hd2.1 (by norm_num)) (imul_nx (-47216743/10000000000) (47216743/10000000000) pt230.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-395966673/400000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-9885073331/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-302349179/2000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-354323931/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-200588029/312500000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-396289407/625000000) := imul_px (-200588029/312500000) (-396289407/625000000) hp2 hc2 (by norm_num)
  have hi2 : (-245061537/2500000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-909102867/10000000000) := imul_px (-245061537/2500000000) (-909102867/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (111911971/312500000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (228710593/625000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-245061537/2500000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-909102867/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (4149865/8388608) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (2110859/4194304) := rpow_mid 3 (by norm_num) rp201 rp202 h1 h2
  have hx3r : (15527236781877560263/1024000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (15542068047800328853/1024000000000000000) := imul_nn (15527236781877560263/1024000000000000000) (15542068047800328853/1024000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (1361353/524288) (1369143/524288) hx3r (by norm_num)
  have hd3 := dtrig _ (5333/2048) (3895/524288) (by norm_num) hx3
  have hc3r : (-345100041/400000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8551179911/10000000000) := cos_encl2 _ (5333/2048) (isub (-345100041/400000000) (-8551179911/10000000000) (imul_py (-4294729493/5000000000) (-171784439/200000000) pt231.1 hd3.1 (by norm_num)) (imul_px (-38042039/10000000000) (38042039/10000000000) pt231.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (5056710009/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (2592237807/5000000000) := sin_encl2 _ (5333/2048) (iadd (5056710009/10000000000) (2592237807/5000000000) (imul_nn (1280130539/2500000000) (5120663467/10000000000) pt231.2 hd3.1 (by norm_num)) (imul_nx (-63812147/10000000000) (63812147/10000000000) pt231.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-345100041/400000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-8551179911/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (5056710009/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (2592237807/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-33921447/78125000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-1057572431/2500000000) := imul_px (-33921447/78125000) (-1057572431/2500000000) hp3 hc3 (by norm_num)
  have hi3 : (312695859/1250000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (652295173/2500000000) := imul_nn (312695859/1250000000) (652295173/2500000000) hp3 hs3 (by norm_num)
  have hS3 : (-23773817/312500000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-142730059/2500000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (380330181/2500000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (68003113/400000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (1725699/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (7053953/16777216) := rpow_mid 4 (by norm_num) rp204 rp205 h1 h2
  have hx4r : (19593191352874792893/1024000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (980595316338783733/51200000000000000) := imul_nn (19593191352874792893/1024000000000000000) (980595316338783733/51200000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (298019/1048576) (317405/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (601/2048) (9693/1048576) (by norm_num) hx4
  have hc4r : (9545347677/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4799617723/5000000000) := cos_encl2 _ (601/2048) (isub (9545347677/10000000000) (4799617723/5000000000) (imul_nn (4786043533/5000000000) (9572496057/10000000000) pt232.1 hd4.1 (by norm_num)) (imul_px (-26739389/10000000000) (26739389/10000000000) pt232.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (2804020479/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (2981119709/10000000000) := sin_encl2 _ (601/2048) (iadd (2804020479/10000000000) (2981119709/10000000000) (imul_nn (2892508299/10000000000) (2892631889/10000000000) pt232.2 hd4.1 (by norm_num)) (imul_px (-4424391/500000000) (4424391/500000000) pt232.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (9545347677/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (4799617723/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (2804020479/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (2981119709/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (3927325473/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (1008995707/2500000000) := imul_nn (3927325473/10000000000) (1008995707/2500000000) hp4 hc4 (by norm_num)
  have hi4 : (23073651/200000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (626703451/5000000000) := imul_nn (23073651/200000000) (626703451/5000000000) hp4 hs4 (by norm_num)
  have hS4 : (3166563329/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (54141603/156250000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (1337501637/5000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (2953484727/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (2991659/8388608) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (383481/1048576) := rpow_mid 5 (by norm_num) rp207 rp208 h1 h2
  have hx5r : (45493981470748331589/2048000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (2276871814721780353/102400000000000000) := imul_nn (45493981470748331589/2048000000000000000) (2276871814721780353/102400000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (881931/262144) (887541/262144) hx5r (by norm_num)
  have hd5 := dtrig _ (27/8) (2805/262144) (by norm_num) hx5
  have hc5r : (-9753588421/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9703533547/10000000000) := cos_encl2 _ (27/8) (isub (-9753588421/10000000000) (-9703533547/10000000000) (imul_py (-486441973/500000000) (-2432070627/2500000000) pt233.1 hd5.1 (by norm_num)) (imul_nx (-24748961/10000000000) (24748961/10000000000) pt233.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-483407781/2000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1104352467/5000000000) := sin_encl2 _ (27/8) (iadd (-483407781/2000000000) (-1104352467/5000000000) (imul_py (-3700701/16000000) (-1156402857/5000000000) pt233.2 hd5.1 (by norm_num)) (imul_nx (-5205039/500000000) (5205039/500000000) pt233.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-9753588421/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-9703533547/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-483407781/2000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-1104352467/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-1783521577/5000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-3460605557/10000000000) := imul_px (-1783521577/5000000000) (-3460605557/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (-441974877/5000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-196924567/2500000000) := imul_px (-441974877/5000000000) (-196924567/2500000000) hp5 hs5 (by norm_num)
  have hS5 : (-16019193/400000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (891407/2000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (22388169/125000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (2165786459/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (665467/2097152) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (1368723/4194304) := rpow_mid 6 (by norm_num) rp210 rp211 h1 h2
  have hx6r : (50647664916643029307/2048000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (5069604242236376983/204800000000000000) := imul_nn (50647664916643029307/2048000000000000000) (5069604242236376983/204800000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (3083205/524288) (3095611/524288) hx6r (by norm_num)
  have hd6 := dtrig _ (3017/512) (6203/524288) (by norm_num) hx6
  have hc6r : (9201085673/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9291828063/10000000000) := cos_encl2 _ (3017/512) (isub (9201085673/10000000000) (9291828063/10000000000) (imul_nn (4623066639/5000000000) (4623390229/5000000000) pt234.1 hd6.1 (by norm_num)) (imul_nx (-9009521/2000000000) (9009521/2000000000) pt234.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-489612577/1250000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-739566313/2000000000) := sin_encl2 _ (3017/512) (iadd (-489612577/1250000000) (-739566313/2000000000) (imul_py (-1903749667/5000000000) (-3807232847/10000000000) pt234.2 hd6.1 (by norm_num)) (imul_px (-54700641/5000000000) (54700641/5000000000) pt234.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (9201085673/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (9291828063/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-489612577/1250000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-739566313/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (1459841461/5000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (1516096447/5000000000) := imul_nn (1459841461/5000000000) (1516096447/5000000000) hp6 hc6 (by norm_num)
  have hi6 : (-639099117/5000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-293348417/2500000000) := imul_px (-639099117/5000000000) (-293348417/2500000000) hp6 hs6 (by norm_num)
  have hS6 : (2519203097/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (3036649929/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (256427643/5000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (992392791/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (4823127/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (4972031/16777216) := rpow_mid 7 (by norm_num) rp213 rp214 h1 h2
  have hx7r : (55005042183320131193/2048000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (6882197719674529497/256000000000000000) := imul_nn (55005042183320131193/2048000000000000000) (6882197719674529497/256000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (1808517/1048576) (1835899/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (3559/2048) (13691/1048576) (by norm_num) hx7
  have hc7r : (-895483209/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-766661213/5000000000) := cos_encl2 _ (3559/2048) (isub (-895483209/5000000000) (-766661213/5000000000) (imul_py (-831107633/5000000000) (-831036789/5000000000) pt235.1 hd7.1 (by norm_num)) (imul_px (-8046947/625000000) (8046947/625000000) pt235.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (9838340687/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (9882587501/10000000000) := sin_encl2 _ (3559/2048) (iadd (9838340687/10000000000) (9882587501/10000000000) (imul_nn (394401753/400000000) (9860884363/10000000000) pt235.2 hd7.1 (by norm_num)) (imul_nx (-10851569/5000000000) (10851569/5000000000) pt235.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-895483209/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-766661213/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (9838340687/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (9882587501/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-265381949/5000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-220400357/5000000000) := imul_px (-265381949/5000000000) (-220400357/5000000000) hp7 hc7 (by norm_num)
  have hi7 : (2828333771/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (2928765501/10000000000) := imul_nn (2828333771/10000000000) (2928765501/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (1988439199/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (519169843/2000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (3341189057/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (980289573/2500000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (2213847/8388608) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (4573923/16777216) := rpow_mid 8 (by norm_num) rp216 rp217 h1 h2
  have hx8r : (58779574058637494567/2048000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (29417859490157244869/1024000000000000000) := imul_nn (58779574058637494567/2048000000000000000) (29417859490157244869/1024000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (3741549/1048576) (3770515/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (917/256) (14483/1048576) (by norm_num) hx8
  have hc8r : (-9104533447/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2246474733/2500000000) := cos_encl2 _ (917/256) (isub (-9104533447/10000000000) (-2246474733/2500000000) (imul_py (-9045647607/10000000000) (-2261196193/2500000000) pt236.1 hd8.1 (by norm_num)) (imul_nx (-736073/125000000) (736073/125000000) pt236.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-1097075381/2500000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4138016707/10000000000) := sin_encl2 _ (917/256) (iadd (-1097075381/2500000000) (-4138016707/10000000000) (imul_py (-85267249/200000000) (-4262955781/10000000000) pt236.2 hd8.1 (by norm_num)) (imul_nx (-62469537/5000000000) (62469537/5000000000) pt236.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-9104533447/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-2246474733/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-1097075381/2500000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-4138016707/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-2482142147/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-2371478723/10000000000) := imul_px (-2482142147/10000000000) (-2371478723/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (-299092431/2500000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-1092068657/10000000000) := imul_px (-299092431/2500000000) (-1092068657/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (-123425737/2500000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (56092623/2500000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (2144819333/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (565817927/2000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (4105897/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (132791/524288) := rpow_mid 9 (by norm_num) rp219 rp220 h1 h2
  have hx9r : (15527236781884118207/512000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (31084136095588109317/1024000000000000000) := imul_nn (15527236781884118207/512000000000000000) (31084136095588109317/1024000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (1361547/262144) (1369205/262144) hx9r (by norm_num)
  have hd9 := dtrig _ (10667/2048) (3829/262144) (by norm_num) hx9
  have hc9r : (578886569/1250000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (1222127843/2500000000) := cos_encl2 _ (10667/2048) (isub (578886569/1250000000) (1222127843/2500000000) (imul_nn (4759548073/10000000000) (4760055851/10000000000) pt237.1 hd9.1 (by norm_num)) (imul_nx (-128455521/10000000000) (128455521/10000000000) pt237.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-8863950209/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-545247299/625000000) := sin_encl2 _ (10667/2048) (iadd (-8863950209/10000000000) (-545247299/625000000) (imul_py (-1099302821/1250000000) (-351739377/400000000) pt237.2 hd9.1 (by norm_num)) (imul_px (-69527641/10000000000) (69527641/10000000000) pt237.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (578886569/1250000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (1222127843/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-8863950209/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-545247299/625000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (70835609/625000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (309538991/2500000000) := imul_nn (70835609/625000000) (309538991/2500000000) hp9 hc9 (by norm_num)
  have hi9 : (-2245050073/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-1067509293/5000000000) := imul_px (-2245050073/10000000000) (-1067509293/5000000000) hp9 hs9 (by norm_num)
  have hS9 : (159916699/2500000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (182815807/1250000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-5011537/500000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (694071049/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (959477/4194304) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (3978507/16777216) := rpow_mid 10 (by norm_num) rp222 rp223 h1 h2
  have hx10r : (6508717282363624037/204800000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (16287335655299693943/512000000000000000) := imul_nn (6508717282363624037/204800000000000000) (16287335655299693943/512000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (95547/262144) (103621/262144) hx10r (by norm_num)
  have hd10 := dtrig _ (389/1024) (4037/262144) (by norm_num) hx10
  have hc10r : (9228874967/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (9344185709/10000000000) := cos_encl2 _ (389/1024) (isub (9228874967/10000000000) (9344185709/10000000000) (imul_nn (9285979711/10000000000) (1857416193/2000000000) pt238.1 hd10.1 (by norm_num)) (imul_px (-7138093/1250000000) (7138093/1250000000) pt238.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (178232813/500000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1925568407/5000000000) := sin_encl2 _ (389/1024) (iadd (178232813/500000000) (1925568407/5000000000) (imul_nn (926919171/2500000000) (370811639/1000000000) pt238.2 hd10.1 (by norm_num)) (imul_px (-17877553/1250000000) (17877553/1250000000) pt238.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (9228874967/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (9344185709/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (178232813/500000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (1925568407/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (211117107/1000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (1107928403/5000000000) := imul_nn (211117107/1000000000) (1107928403/5000000000) hp10 hc10 (by norm_num)
  have hi10 : (815440581/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (913248943/10000000000) := imul_nn (815440581/10000000000) (913248943/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (1375418933/5000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (1839191631/5000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (715209841/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (200914999/1250000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (451323/2097152) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (3748433/16777216) := rpow_mid 11 (by norm_num) rp225 rp226 h1 h2
  have hx11r : (33890652838082533439/1024000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (33923024424291173661/1024000000000000000) := imul_nn (33890652838082533439/1024000000000000000) (33923024424291173661/1024000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (881019/524288) (897669/524288) hx11r (by norm_num)
  have hd11 := dtrig _ (1737/1024) (8325/524288) (by norm_num) hx11
  have hc11r : (-352293547/2500000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1093940211/10000000000) := cos_encl2 _ (1737/1024) (isub (-352293547/2500000000) (-1093940211/10000000000) (imul_py (-250327219/2000000000) (-39108697/312500000) pt239.1 hd11.1 (by norm_num)) (imul_px (-157538093/10000000000) (157538093/10000000000) pt239.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (396009443/400000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (9941235477/10000000000) := sin_encl2 _ (1737/1024) (iadd (396009443/400000000) (9941235477/10000000000) (imul_nn (9920110401/10000000000) (9921361151/10000000000) pt239.2 hd11.1 (by norm_num)) (imul_nx (-9937163/5000000000) (9937163/5000000000) pt239.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-352293547/2500000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-1093940211/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (396009443/400000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (9941235477/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-314843359/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-235424221/10000000000) := imul_px (-314843359/10000000000) (-235424221/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (1065302907/5000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (2221110769/10000000000) := imul_nn (1065302907/5000000000) (2221110769/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (2435994507/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (3442959041/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (569163131/2000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (3828430761/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (1707415/8388608) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (3550029/16777216) := rpow_mid 12 (by norm_num) rp228 rp229 h1 h2
  have hx12r : (70240856269530909821/2048000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (35153974374563469271/1024000000000000000) := imul_nn (70240856269530909821/2048000000000000000) (35153974374563469271/1024000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (188833/65536) (191007/65536) hx12r (by norm_num)
  have hd12 := dtrig _ (5935/2048) (1087/65536) (by norm_num) hx12
  have hc12r : (-2436166891/2500000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9663307047/10000000000) := cos_encl2 _ (5935/2048) (isub (-2436166891/2500000000) (-9663307047/10000000000) (imul_py (-9704654757/10000000000) (-4851659927/5000000000) pt240.1 hd12.1 (by norm_num)) (imul_px (-40012807/10000000000) (40012807/10000000000) pt240.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (225110429/1000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (643341207/2500000000) := sin_encl2 _ (5935/2048) (iadd (225110429/1000000000) (643341207/2500000000) (imul_nn (1206034321/5000000000) (603100119/2500000000) pt240.2 hd12.1 (by norm_num)) (imul_nx (-628767/39062500) (628767/39062500) pt240.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-2436166891/2500000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-9663307047/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (225110429/1000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (643341207/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-2061954287/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-983433449/5000000000) := imul_px (-2061954287/10000000000) (-983433449/5000000000) hp12 hc12 (by norm_num)
  have hi12 : (458189157/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (544519411/10000000000) := imul_nn (458189157/10000000000) (544519411/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (18702011/500000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (1476092143/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (826001203/2500000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (1093237543/2500000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (811035/4194304) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (1688401/8388608) := rpow_mid 13 (by norm_num) rp242 rp243 h1 h2
  have hx13r : (72503423487338751933/2048000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (3628633856002099721/102400000000000000) := imul_nn (72503423487338751933/2048000000000000000) (3628633856002099721/102400000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (4179521/1048576) (4215231/1048576) hx13r (by norm_num)
  have hd13 := dtrig _ (4099/1024) (17855/1048576) (by norm_num) hx13
  have hc13r : (-3321714499/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-399006193/625000000) := cos_encl2 _ (4099/1024) (isub (-3321714499/5000000000) (-399006193/625000000) (imul_py (-6514236241/10000000000) (-1302658369/2000000000) pt241.1 hd13.1 (by norm_num)) (imul_nx (-129192757/10000000000) (129192757/10000000000) pt241.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-7698065633/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3737559377/5000000000) := sin_encl2 _ (4099/1024) (iadd (-7698065633/10000000000) (-3737559377/5000000000) (imul_py (-7587142163/10000000000) (-474127639/625000000) pt241.2 hd13.1 (by norm_num)) (imul_nx (-11092347/1000000000) (11092347/1000000000) pt241.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-3321714499/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-399006193/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-7698065633/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-3737559377/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-1337143441/10000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-246893301/2000000000) := imul_px (-1337143441/10000000000) (-246893301/2000000000) hp13 hc13 (by norm_num)
  have hi13 : (-1549413409/10000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-1445432409/10000000000) := imul_px (-1549413409/10000000000) (-1445432409/10000000000) hp13 hs13 (by norm_num)
  have hS13 : (-963103221/10000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (120812819/5000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (1754591403/10000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (2927517763/10000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have e1 := imul_nx (-18121923/2000000000) (90290927/2500000000) hM hS13 (by norm_num)
  have e2 := imul_nn (12108651169/5000000000) (20222457907/5000000000) hT hI13 (by norm_num)
  have e3 := icmul (-17382864733/10000000000) (-3209612913/2000000000) (((13:ℕ)):ℝ) (by positivity) hr13 (by norm_num)
  have hPR : (674382799/1000000000) ≤ PRe 13 σ t ∧ PRe 13 σ t ≤ (24758014957/10000000000) := iadd (674382799/1000000000) (24758014957/10000000000) (iadd (24126692723/10000000000) (20403039761/5000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-415802651/312500000) (3338162013/10000000000) hT hS13 (by norm_num)
  have f2 := imul_py (-548909581/5000000000) (-126111257/2000000000) hM hI13 (by norm_num)
  have f3 := icmul (-20142374317/10000000000) (-18790621317/10000000000) (((13:ℕ)):ℝ) (by positivity) hi13 (by norm_num)
  have hPI : (611549277/1000000000) ≤ PIm 13 σ t ∧ PIm 13 σ t ≤ (6144588873/2500000000) := isub (611549277/1000000000) (6144588873/2500000000) (isub (-12675128547/10000000000) (177439247/400000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (5/8) ≤ σ ∧ σ ≤ (41/64) := ⟨h1, h2⟩
  have h2s : (1/4) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (9/32) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (1109091/25000000) (501428791/10000000000) hM hr13 (by norm_num)
  have u2 := imul_px (-21405812009/10000000000) (-997510691/500000000) hT hi13 (by norm_num)
  have hY := iadd (-20962175609/10000000000) (-19448785029/10000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-2309151399/1250000000) (-66556291/39062500) hT hr13 (by norm_num)
  have v2 := imul_nx (519452271/10000000000) (581030029/10000000000) hM hi13 (by norm_num)
  have hYI := isub (-19054241221/10000000000) (-17557862767/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-123/512) (-115/512) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-1911063318253/10000000000) (-953633033037/5000000000) hm hsq (by norm_num)
  have hwi := imul_nn (17252807617/5000000000) (38855895997/10000000000) hT h2s (by norm_num)
  have g1 := imul_nx (235445607469/10000000000) (127768289067/5000000000) hw hr13 (by norm_num)
  have g2 := imul_px (-1505096157/2500000000) (-997510691/2000000000) hwi hi13 (by norm_num)
  have hZ := iadd (229425222841/10000000000) (250549024679/10000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-649448831/1250000000) (-66556291/156250000) hwi hr13 (by norm_num)
  have g4 := imul_nx (17230151153/625000000) (11844108523/400000000) hw hi13 (by norm_num)
  have hZI := isub (-301298303723/10000000000) (-17496376317/625000000) g3 g4 (by norm_num)
  have hPR2 : (17938895009/10000000000) ≤ PRe2 13 σ t ∧ PRe2 13 σ t ≤ (18422593127/5000000000) := PRe2_encl 13 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (1296302477/1000000000) ≤ PIm2 13 σ t ∧ PIm2 13 σ t ≤ (1009717999/312500000) := PIm2_encl 13 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (17938895009/10000000000)^2 ≤ PRe2 13 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (1296302477/1000000000)^2 ≤ PIm2 13 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 13 σ t (5/8) (41/64) (14147/1024) (1688401/8388608) (17938895009/10000000000) (1296302477/1000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp13.2 hdR hdI (by norm_num)

end RB2_H_c91
end EM

#print axioms EM.RB2_H_c91.tile0
#print axioms EM.RB2_H_c91.tile1
#print axioms EM.RB2_H_c91.tile2
#print axioms EM.RB2_H_c91.tile3
#print axioms EM.RB2_H_c91.tile4
#print axioms EM.RB2_H_c91.tile5
#print axioms EM.RB2_H_c91.tile6
#print axioms EM.RB2_H_c91.tile7
#print axioms EM.RB2_H_c91.tile8
#print axioms EM.RB2_H_c91.tile9
