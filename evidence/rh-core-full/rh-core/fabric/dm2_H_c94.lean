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
namespace RB2_H_c94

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

theorem pt0 : ((-9797336209/10000000000) ≤ Real.cos (6847/2048) ∧ Real.cos (6847/2048) ≤ (-612333513/625000000)) ∧ ((-2003048483/10000000000) ≤ Real.sin (6847/2048) ∧ Real.sin (6847/2048) ≤ (-1001524241/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp1 : (10645569/16777216) ≤ (((2:ℕ)):ℝ)^(-((21/32):ℝ)) :=
  rpow_lo 2 (by norm_num) (21/32) 42 64 (10645569/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp2 : (((2:ℕ)):ℝ)^(-((41/64):ℝ)) ≤ (1345187/2097152) :=
  rpow_hi 2 (by norm_num) (41/64) 41 64 (1345187/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt3 : ((-1125191791/1250000000) ≤ Real.cos (5511/2048) ∧ Real.cos (5511/2048) ≤ (-9001534327/10000000000)) ∧ ((435572953/1000000000) ≤ Real.sin (5511/2048) ∧ Real.sin (5511/2048) ≤ (4355729531/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp4 : (4079237/8388608) ≤ (((3:ℕ)):ℝ)^(-((21/32):ℝ)) :=
  rpow_lo 3 (by norm_num) (21/32) 42 64 (4079237/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp5 : (((3:ℕ)):ℝ)^(-((41/64):ℝ)) ≤ (8299735/16777216) :=
  rpow_hi 3 (by norm_num) (41/64) 41 64 (8299735/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt6 : ((4598814643/5000000000) ≤ Real.cos (413/1024) ∧ Real.cos (413/1024) ≤ (9197629287/10000000000)) ∧ ((981186001/2500000000) ≤ Real.sin (413/1024) ∧ Real.sin (413/1024) ≤ (784948801/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp7 : (1688721/4194304) ≤ (((4:ℕ)):ℝ)^(-((21/32):ℝ)) :=
  rpow_lo 4 (by norm_num) (21/32) 42 64 (1688721/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp8 : (((4:ℕ)):ℝ)^(-((41/64):ℝ)) ≤ (6902801/16777216) :=
  rpow_hi 4 (by norm_num) (41/64) 41 64 (6902801/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt9 : ((-935597493/1000000000) ≤ Real.cos (7173/2048) ∧ Real.cos (7173/2048) ≤ (-9355974929/10000000000)) ∧ ((-3530684513/10000000000) ≤ Real.sin (7173/2048) ∧ Real.sin (7173/2048) ≤ (-110333891/312500000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp10 : (729341/2097152) ≤ (((5:ℕ)):ℝ)^(-((21/32):ℝ)) :=
  rpow_lo 5 (by norm_num) (21/32) 42 64 (729341/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp11 : (((5:ℕ)):ℝ)^(-((41/64):ℝ)) ≤ (5983323/16777216) :=
  rpow_hi 5 (by norm_num) (41/64) 41 64 (5983323/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt12 : ((4845789781/5000000000) ≤ Real.cos (6179/1024) ∧ Real.cos (6179/1024) ≤ (9691579563/10000000000)) ∧ ((-2464403697/10000000000) ≤ Real.sin (6179/1024) ∧ Real.sin (6179/1024) ≤ (-154025231/625000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp13 : (5176759/16777216) ≤ (((6:ℕ)):ℝ)^(-((21/32):ℝ)) :=
  rpow_lo 6 (by norm_num) (21/32) 42 64 (5176759/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp14 : (((6:ℕ)):ℝ)^(-((41/64):ℝ)) ≤ (5323741/16777216) :=
  rpow_hi 6 (by norm_num) (41/64) 41 64 (5323741/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt15 : ((-3157941493/10000000000) ≤ Real.cos (3875/2048) ∧ Real.cos (3875/2048) ≤ (-789485373/2500000000)) ∧ ((2372069317/2500000000) ≤ Real.sin (3875/2048) ∧ Real.sin (3875/2048) ≤ (9488277269/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp16 : (146209/524288) ≤ (((7:ℕ)):ℝ)^(-((21/32):ℝ)) :=
  rpow_lo 7 (by norm_num) (21/32) 42 64 (146209/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp17 : (((7:ℕ)):ℝ)^(-((41/64):ℝ)) ≤ (1205783/4194304) :=
  rpow_hi 7 (by norm_num) (41/64) 41 64 (1205783/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt18 : ((-514067587/625000000) ≤ Real.cos (7673/2048) ∧ Real.cos (7673/2048) ≤ (-8225081391/10000000000)) ∧ ((-2843766697/5000000000) ≤ Real.sin (7673/2048) ∧ Real.sin (7673/2048) ≤ (-5687533393/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp19 : (4286145/16777216) ≤ (((8:ℕ)):ℝ)^(-((21/32):ℝ)) :=
  rpow_lo 8 (by norm_num) (21/32) 42 64 (4286145/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp20 : (((8:ℕ)):ℝ)^(-((41/64):ℝ)) ≤ (4427699/16777216) :=
  rpow_hi 8 (by norm_num) (41/64) 41 64 (4427699/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt21 : ((6209352241/10000000000) ≤ Real.cos (11023/2048) ∧ Real.cos (11023/2048) ≤ (3104676121/5000000000)) ∧ ((-1959654701/2500000000) ≤ Real.sin (11023/2048) ∧ Real.sin (11023/2048) ≤ (-7838618803/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp22 : (3967327/16777216) ≤ (((9:ℕ)):ℝ)^(-((21/32):ℝ)) :=
  rpow_lo 9 (by norm_num) (21/32) 42 64 (3967327/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp23 : (((9:ℕ)):ℝ)^(-((41/64):ℝ)) ≤ (2052951/8388608) :=
  rpow_hi 9 (by norm_num) (41/64) 41 64 (2052951/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt24 : ((1057731/1250000) ≤ Real.cos (1151/2048) ∧ Real.cos (1151/2048) ≤ (8461848001/10000000000)) ∧ ((5328895609/10000000000) ≤ Real.sin (1151/2048) ∧ Real.sin (1151/2048) ≤ (532889561/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp25 : (3702283/16777216) ≤ (((10:ℕ)):ℝ)^(-((21/32):ℝ)) :=
  rpow_lo 10 (by norm_num) (21/32) 42 64 (3702283/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp26 : (((10:ℕ)):ℝ)^(-((41/64):ℝ)) ≤ (3837913/16777216) :=
  rpow_hi 10 (by norm_num) (41/64) 41 64 (3837913/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt27 : ((-1548824977/5000000000) ≤ Real.cos (1931/1024) ∧ Real.cos (1931/1024) ≤ (-3097649953/10000000000)) ∧ ((9508131507/10000000000) ≤ Real.sin (1931/1024) ∧ Real.sin (1931/1024) ≤ (2377032877/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp28 : (217363/1048576) ≤ (((11:ℕ)):ℝ)^(-((21/32):ℝ)) :=
  rpow_lo 11 (by norm_num) (21/32) 42 64 (217363/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp29 : (((11:ℕ)):ℝ)^(-((41/64):ℝ)) ≤ (3610589/16777216) :=
  rpow_hi 11 (by norm_num) (41/64) 41 64 (3610589/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt30 : ((-9988789913/10000000000) ≤ Real.cos (6337/2048) ∧ Real.cos (6337/2048) ≤ (-1248598739/1250000000)) ∧ ((473366761/10000000000) ≤ Real.sin (6337/2048) ∧ Real.sin (6337/2048) ≤ (236683381/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp31 : (205299/1048576) ≤ (((12:ℕ)):ℝ)^(-((21/32):ℝ)) :=
  rpow_lo 12 (by norm_num) (21/32) 42 64 (205299/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp32 : (((12:ℕ)):ℝ)^(-((41/64):ℝ)) ≤ (3414835/16777216) :=
  rpow_hi 12 (by norm_num) (41/64) 41 64 (3414835/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt33 : ((-1212436871/2500000000) ≤ Real.cos (4307/1024) ∧ Real.cos (4307/1024) ≤ (-4849747483/10000000000)) ∧ ((-2186320387/2500000000) ≤ Real.sin (4307/1024) ∧ Real.sin (4307/1024) ≤ (-8745281547/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp34 : (1558347/8388608) ≤ (((13:ℕ)):ℝ)^(-((21/32):ℝ)) :=
  rpow_lo 13 (by norm_num) (21/32) 42 64 (1558347/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp35 : (((13:ℕ)):ℝ)^(-((41/64):ℝ)) ≤ (3244145/16777216) :=
  rpow_hi 13 (by norm_num) (41/64) 41 64 (3244145/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt36 : ((4994489391/10000000000) ≤ Real.cos (5361/1024) ∧ Real.cos (5361/1024) ≤ (312155587/625000000)) ∧ ((-8663433253/10000000000) ≤ Real.sin (5361/1024) ∧ Real.sin (5361/1024) ≤ (-2165858313/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp37 : (1484373/8388608) ≤ (((14:ℕ)):ℝ)^(-((21/32):ℝ)) :=
  rpow_lo 14 (by norm_num) (21/32) 42 64 (1484373/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp38 : (((14:ℕ)):ℝ)^(-((41/64):ℝ)) ≤ (3093727/16777216) :=
  rpow_hi 14 (by norm_num) (41/64) 41 64 (3093727/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt39 : ((2489920907/2500000000) ≤ Real.cos (3171/512) ∧ Real.cos (3171/512) ≤ (9959683629/10000000000)) ∧ ((-448525923/5000000000) ≤ Real.sin (3171/512) ∧ Real.sin (3171/512) ≤ (-179410369/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp40 : (2837329/16777216) ≤ (((15:ℕ)):ℝ)^(-((21/32):ℝ)) :=
  rpow_lo 15 (by norm_num) (21/32) 42 64 (2837329/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp41 : (((15:ℕ)):ℝ)^(-((41/64):ℝ)) ≤ (2959967/16777216) :=
  rpow_hi 15 (by norm_num) (41/64) 41 64 (2959967/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt42 : ((6919276899/10000000000) ≤ Real.cos (413/512) ∧ Real.cos (413/512) ≤ (69192769/100000000)) ∧ ((7219668079/10000000000) ≤ Real.sin (413/512) ∧ Real.sin (413/512) ≤ (90245851/125000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp43 : (2719667/16777216) ≤ (((16:ℕ)):ℝ)^(-((21/32):ℝ)) :=
  rpow_lo 16 (by norm_num) (21/32) 42 64 (2719667/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp44 : (((16:ℕ)):ℝ)^(-((41/64):ℝ)) ≤ (1420041/8388608) :=
  rpow_hi 16 (by norm_num) (41/64) 41 64 (1420041/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt45 : ((-775631913/10000000000) ≤ Real.cos (211/128) ∧ Real.cos (211/128) ≤ (-96953989/1250000000)) ∧ ((9969874379/10000000000) ≤ Real.sin (211/128) ∧ Real.sin (211/128) ≤ (498493719/500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp46 : (2613589/16777216) ≤ (((17:ℕ)):ℝ)^(-((21/32):ℝ)) :=
  rpow_lo 17 (by norm_num) (21/32) 42 64 (2613589/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp47 : (((17:ℕ)):ℝ)^(-((41/64):ℝ)) ≤ (2731895/16777216) :=
  rpow_hi 17 (by norm_num) (41/64) 41 64 (2731895/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt48 : ((-7653509829/10000000000) ≤ Real.cos (2501/1024) ∧ Real.cos (2501/1024) ≤ (-1913377457/2500000000)) ∧ ((6436131393/10000000000) ≤ Real.sin (2501/1024) ∧ Real.sin (2501/1024) ≤ (3218065697/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp49 : (2517369/16777216) ≤ (((18:ℕ)):ℝ)^(-((21/32):ℝ)) :=
  rpow_lo 18 (by norm_num) (21/32) 42 64 (2517369/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp50 : (((18:ℕ)):ℝ)^(-((41/64):ℝ)) ≤ (1316835/8388608) :=
  rpow_hi 18 (by norm_num) (41/64) 41 64 (1316835/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt51 : ((-9986855489/10000000000) ≤ Real.cos (6539/2048) ∧ Real.cos (6539/2048) ≤ (-156044617/156250000)) ∧ ((-256279853/5000000000) ≤ Real.sin (6539/2048) ∧ Real.sin (6539/2048) ≤ (-102511941/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp52 : (2429615/16777216) ≤ (((19:ℕ)):ℝ)^(-((21/32):ℝ)) :=
  rpow_lo 19 (by norm_num) (21/32) 42 64 (2429615/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp53 : (((19:ℕ)):ℝ)^(-((41/64):ℝ)) ≤ (1272005/8388608) :=
  rpow_hi 19 (by norm_num) (41/64) 41 64 (1272005/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt54 : ((-9848437829/10000000000) ≤ Real.cos (6791/2048) ∧ Real.cos (6791/2048) ≤ (-2462109457/2500000000)) ∧ ((-86721859/500000000) ≤ Real.sin (6791/2048) ∧ Real.sin (6791/2048) ≤ (-1734437179/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp55 : (10530895/16777216) ≤ (((2:ℕ)):ℝ)^(-((43/64):ℝ)) :=
  rpow_lo 2 (by norm_num) (43/64) 43 64 (10530895/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp56 : (((2:ℕ)):ℝ)^(-((21/32):ℝ)) ≤ (5322787/8388608) :=
  rpow_hi 2 (by norm_num) (21/32) 42 64 (5322787/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt57 : ((-1760761681/2000000000) ≤ Real.cos (2711/1024) ∧ Real.cos (2711/1024) ≤ (-2200952101/2500000000)) ∧ ((296417131/625000000) ≤ Real.sin (2711/1024) ∧ Real.sin (2711/1024) ≤ (4742674097/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp58 : (4009811/8388608) ≤ (((3:ℕ)):ℝ)^(-((43/64):ℝ)) :=
  rpow_lo 3 (by norm_num) (43/64) 43 64 (4009811/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp59 : (((3:ℕ)):ℝ)^(-((21/32):ℝ)) ≤ (8158479/16777216) :=
  rpow_hi 3 (by norm_num) (21/32) 42 64 (8158479/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt60 : ((2350018329/2500000000) ≤ Real.cos (713/2048) ∧ Real.cos (713/2048) ≤ (9400073317/10000000000)) ∧ ((1705771207/5000000000) ≤ Real.sin (713/2048) ∧ Real.sin (713/2048) ≤ (682308483/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp61 : (1652535/4194304) ≤ (((4:ℕ)):ℝ)^(-((43/64):ℝ)) :=
  rpow_lo 4 (by norm_num) (43/64) 43 64 (1652535/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp62 : (((4:ℕ)):ℝ)^(-((21/32):ℝ)) ≤ (6754889/16777216) :=
  rpow_hi 4 (by norm_num) (21/32) 42 64 (6754889/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt63 : ((-4781263587/5000000000) ≤ Real.cos (3521/1024) ∧ Real.cos (3521/1024) ≤ (-9562527173/10000000000)) ∧ ((-2925418613/10000000000) ≤ Real.sin (3521/1024) ∧ Real.sin (3521/1024) ≤ (-731354653/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp64 : (5689829/16777216) ≤ (((5:ℕ)):ℝ)^(-((43/64):ℝ)) :=
  rpow_lo 5 (by norm_num) (43/64) 43 64 (5689829/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp65 : (((5:ℕ)):ℝ)^(-((21/32):ℝ)) ≤ (5834733/16777216) :=
  rpow_hi 5 (by norm_num) (21/32) 42 64 (5834733/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt66 : ((9492963/10000000) ≤ Real.cos (12213/2048) ∧ Real.cos (12213/2048) ≤ (9492963001/10000000000)) ∧ ((-3143827837/10000000000) ≤ Real.sin (12213/2048) ∧ Real.sin (12213/2048) ≤ (-785956959/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp67 : (5033839/16777216) ≤ (((6:ℕ)):ℝ)^(-((43/64):ℝ)) :=
  rpow_lo 6 (by norm_num) (43/64) 43 64 (5033839/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp68 : (((6:ℕ)):ℝ)^(-((21/32):ℝ)) ≤ (1294191/4194304) :=
  rpow_hi 6 (by norm_num) (21/32) 42 64 (1294191/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt69 : ((-120863423/500000000) ≤ Real.cos (3717/2048) ∧ Real.cos (3717/2048) ≤ (-2417268459/10000000000)) ∧ ((1212930421/1250000000) ≤ Real.sin (3717/2048) ∧ Real.sin (3717/2048) ≤ (9703443369/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp70 : (2269287/8388608) ≤ (((7:ℕ)):ℝ)^(-((43/64):ℝ)) :=
  rpow_lo 7 (by norm_num) (43/64) 43 64 (2269287/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp71 : (((7:ℕ)):ℝ)^(-((21/32):ℝ)) ≤ (4678693/16777216) :=
  rpow_hi 7 (by norm_num) (21/32) 42 64 (4678693/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt72 : ((-2166473291/2500000000) ≤ Real.cos (469/128) ∧ Real.cos (469/128) ≤ (-8665893163/10000000000)) ∧ ((-4990220003/10000000000) ≤ Real.sin (469/128) ∧ Real.sin (469/128) ≤ (-2495110001/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp73 : (4149121/16777216) ≤ (((8:ℕ)):ℝ)^(-((43/64):ℝ)) :=
  rpow_lo 8 (by norm_num) (43/64) 43 64 (4149121/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp74 : (((8:ℕ)):ℝ)^(-((21/32):ℝ)) ≤ (2143075/8388608) :=
  rpow_hi 8 (by norm_num) (21/32) 42 64 (2143075/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt75 : ((2752742663/5000000000) ≤ Real.cos (10845/2048) ∧ Real.cos (10845/2048) ≤ (5505485327/10000000000)) ∧ ((-260875987/312500000) ≤ Real.sin (10845/2048) ∧ Real.sin (10845/2048) ≤ (-8348031583/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp76 : (3833433/16777216) ≤ (((9:ℕ)):ℝ)^(-((43/64):ℝ)) :=
  rpow_lo 9 (by norm_num) (43/64) 43 64 (3833433/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp77 : (((9:ℕ)):ℝ)^(-((21/32):ℝ)) ≤ (991833/4194304) :=
  rpow_hi 9 (by norm_num) (21/32) 42 64 (991833/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt78 : ((222757021/250000000) ≤ Real.cos (965/2048) ∧ Real.cos (965/2048) ≤ (8910280841/10000000000)) ∧ ((4539481837/10000000000) ≤ Real.sin (965/2048) ∧ Real.sin (965/2048) ≤ (2269740919/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp79 : (1785725/8388608) ≤ (((10:ℕ)):ℝ)^(-((43/64):ℝ)) :=
  rpow_lo 10 (by norm_num) (43/64) 43 64 (1785725/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp80 : (((10:ℕ)):ℝ)^(-((21/32):ℝ)) ≤ (231393/1048576) :=
  rpow_hi 10 (by norm_num) (21/32) 42 64 (231393/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt81 : ((-136527269/625000000) ≤ Real.cos (917/512) ∧ Real.cos (917/512) ≤ (-2184436303/10000000000)) ∧ ((1951699137/2000000000) ≤ Real.sin (917/512) ∧ Real.sin (917/512) ≤ (4879247843/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp82 : (837479/4194304) ≤ (((11:ℕ)):ℝ)^(-((43/64):ℝ)) :=
  rpow_lo 11 (by norm_num) (43/64) 43 64 (837479/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp83 : (((11:ℕ)):ℝ)^(-((21/32):ℝ)) ≤ (3477813/16777216) :=
  rpow_hi 11 (by norm_num) (21/32) 42 64 (3477813/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt84 : ((-197886739/200000000) ≤ Real.cos (767/256) ∧ Real.cos (767/256) ≤ (-9894336949/10000000000)) ∧ ((1449860797/10000000000) ≤ Real.sin (767/256) ∧ Real.sin (767/256) ≤ (724930399/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp85 : (3159691/16777216) ≤ (((12:ℕ)):ℝ)^(-((43/64):ℝ)) :=
  rpow_lo 12 (by norm_num) (43/64) 43 64 (3159691/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp86 : (((12:ℕ)):ℝ)^(-((21/32):ℝ)) ≤ (3284789/16777216) :=
  rpow_hi 12 (by norm_num) (21/32) 42 64 (3284789/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt87 : ((-713927881/1250000000) ≤ Real.cos (4203/1024) ∧ Real.cos (4203/1024) ≤ (-5711423047/10000000000)) ∧ ((-8208510631/10000000000) ≤ Real.sin (4203/1024) ∧ Real.sin (4203/1024) ≤ (-820851063/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp88 : (2994255/16777216) ≤ (((13:ℕ)):ℝ)^(-((43/64):ℝ)) :=
  rpow_lo 13 (by norm_num) (43/64) 43 64 (2994255/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp89 : (((13:ℕ)):ℝ)^(-((21/32):ℝ)) ≤ (3116699/16777216) :=
  rpow_hi 13 (by norm_num) (21/32) 42 64 (3116699/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt90 : ((-9832813567/10000000000) ≤ Real.cos (6809/2048) ∧ Real.cos (6809/2048) ≤ (-4916406783/5000000000)) ∧ ((-1820927611/10000000000) ≤ Real.sin (6809/2048) ∧ Real.sin (6809/2048) ≤ (-182092761/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt91 : ((-2218083539/2500000000) ≤ Real.cos (1363/512) ∧ Real.cos (1363/512) ≤ (-1774466831/2000000000)) ∧ ((2306603923/5000000000) ≤ Real.sin (1363/512) ∧ Real.sin (1363/512) ≤ (4613207847/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt92 : ((9335158779/10000000000) ≤ Real.cos (751/2048) ∧ Real.cos (751/2048) ≤ (466757939/500000000)) ∧ ((358536059/1000000000) ≤ Real.sin (751/2048) ∧ Real.sin (751/2048) ≤ (3585360591/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt93 : ((-1187184297/1250000000) ≤ Real.cos (3543/1024) ∧ Real.cos (3543/1024) ≤ (-15195959/16000000)) ∧ ((-3130172599/10000000000) ≤ Real.sin (3543/1024) ∧ Real.sin (3543/1024) ≤ (-1565086299/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt94 : ((9564032519/10000000000) ≤ Real.cos (12261/2048) ∧ Real.cos (12261/2048) ≤ (239100813/250000000)) ∧ ((-2920493447/10000000000) ≤ Real.sin (12261/2048) ∧ Real.sin (12261/2048) ≤ (-1460246723/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt95 : ((-1333772767/5000000000) ≤ Real.cos (1885/1024) ∧ Real.cos (1885/1024) ≤ (-2667545533/10000000000)) ∧ ((9637644983/10000000000) ≤ Real.sin (1885/1024) ∧ Real.sin (1885/1024) ≤ (1204705623/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt96 : ((-8526219381/10000000000) ≤ Real.cos (945/256) ∧ Real.cos (945/256) ≤ (-426310969/500000000)) ∧ ((-5225283063/10000000000) ≤ Real.sin (945/256) ∧ Real.sin (945/256) ≤ (-2612641531/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt97 : ((5743662673/10000000000) ≤ Real.cos (1363/256) ∧ Real.cos (1363/256) ≤ (2871831337/5000000000)) ∧ ((-8185984309/10000000000) ≤ Real.sin (1363/256) ∧ Real.sin (1363/256) ≤ (-2046496077/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt98 : ((876879337/1000000000) ≤ Real.cos (1027/2048) ∧ Real.cos (1027/2048) ≤ (8768793371/10000000000)) ∧ ((4807105451/10000000000) ≤ Real.sin (1027/2048) ∧ Real.sin (1027/2048) ≤ (1201776363/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt99 : ((-2493002071/10000000000) ≤ Real.cos (3733/2048) ∧ Real.cos (3733/2048) ≤ (-249300207/1000000000)) ∧ ((4842131263/5000000000) ≤ Real.sin (3733/2048) ∧ Real.sin (3733/2048) ≤ (9684262527/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt100 : ((-993646617/1000000000) ≤ Real.cos (6203/2048) ∧ Real.cos (6203/2048) ≤ (-9936466169/10000000000)) ∧ ((22509021/200000000) ≤ Real.sin (6203/2048) ∧ Real.sin (6203/2048) ≤ (1125451051/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt101 : ((-5431677857/10000000000) ≤ Real.cos (8475/2048) ∧ Real.cos (8475/2048) ≤ (-169739933/312500000)) ∧ ((-8396241759/10000000000) ≤ Real.sin (8475/2048) ∧ Real.sin (8475/2048) ≤ (-4198120879/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt102 : ((547236647/1250000000) ≤ Real.cos (10579/2048) ∧ Real.cos (10579/2048) ≤ (4377893177/10000000000)) ∧ ((-280961747/312500000) ≤ Real.sin (10579/2048) ∧ Real.sin (10579/2048) ≤ (-8990775903/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp103 : (1424409/8388608) ≤ (((14:ℕ)):ℝ)^(-((43/64):ℝ)) :=
  rpow_lo 14 (by norm_num) (43/64) 43 64 (1424409/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp104 : (((14:ℕ)):ℝ)^(-((21/32):ℝ)) ≤ (2968751/16777216) :=
  rpow_hi 14 (by norm_num) (21/32) 42 64 (2968751/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp105 : (651091/1048576) ≤ (((2:ℕ)):ℝ)^(-((11/16):ℝ)) :=
  rpow_lo 2 (by norm_num) (11/16) 44 64 (651091/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp106 : (((2:ℕ)):ℝ)^(-((43/64):ℝ)) ≤ (2632725/4194304) :=
  rpow_hi 2 (by norm_num) (43/64) 43 64 (2632725/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp107 : (3941567/8388608) ≤ (((3:ℕ)):ℝ)^(-((11/16):ℝ)) :=
  rpow_lo 3 (by norm_num) (11/16) 44 64 (3941567/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp108 : (((3:ℕ)):ℝ)^(-((43/64):ℝ)) ≤ (8019627/16777216) :=
  rpow_hi 3 (by norm_num) (43/64) 43 64 (8019627/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp109 : (6468499/16777216) ≤ (((4:ℕ)):ℝ)^(-((11/16):ℝ)) :=
  rpow_lo 4 (by norm_num) (11/16) 44 64 (6468499/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp110 : (((4:ℕ)):ℝ)^(-((43/64):ℝ)) ≤ (6610145/16777216) :=
  rpow_hi 4 (by norm_num) (43/64) 43 64 (6610145/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp111 : (5548529/16777216) ≤ (((5:ℕ)):ℝ)^(-((11/16):ℝ)) :=
  rpow_lo 5 (by norm_num) (11/16) 44 64 (5548529/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp112 : (((5:ℕ)):ℝ)^(-((43/64):ℝ)) ≤ (2844917/8388608) :=
  rpow_hi 5 (by norm_num) (43/64) 43 64 (2844917/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp113 : (4894865/16777216) ≤ (((6:ℕ)):ℝ)^(-((11/16):ℝ)) :=
  rpow_lo 6 (by norm_num) (11/16) 44 64 (4894865/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp114 : (((6:ℕ)):ℝ)^(-((43/64):ℝ)) ≤ (1258461/4194304) :=
  rpow_hi 6 (by norm_num) (43/64) 43 64 (1258461/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp115 : (137583/524288) ≤ (((7:ℕ)):ℝ)^(-((11/16):ℝ)) :=
  rpow_lo 7 (by norm_num) (11/16) 44 64 (137583/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp116 : (((7:ℕ)):ℝ)^(-((43/64):ℝ)) ≤ (4538579/16777216) :=
  rpow_hi 7 (by norm_num) (43/64) 43 64 (4538579/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp117 : (4016477/16777216) ≤ (((8:ℕ)):ℝ)^(-((11/16):ℝ)) :=
  rpow_lo 8 (by norm_num) (11/16) 44 64 (4016477/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp118 : (((8:ℕ)):ℝ)^(-((43/64):ℝ)) ≤ (2074563/8388608) :=
  rpow_hi 8 (by norm_num) (43/64) 43 64 (2074563/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp119 : (3704059/16777216) ≤ (((9:ℕ)):ℝ)^(-((11/16):ℝ)) :=
  rpow_lo 9 (by norm_num) (11/16) 44 64 (3704059/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp120 : (((9:ℕ)):ℝ)^(-((43/64):ℝ)) ≤ (1916719/8388608) :=
  rpow_hi 9 (by norm_num) (43/64) 43 64 (1916719/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp121 : (3445241/16777216) ≤ (((10:ℕ)):ℝ)^(-((11/16):ℝ)) :=
  rpow_lo 10 (by norm_num) (11/16) 44 64 (3445241/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp122 : (((10:ℕ)):ℝ)^(-((43/64):ℝ)) ≤ (3571455/16777216) :=
  rpow_hi 10 (by norm_num) (43/64) 43 64 (3571455/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp123 : (1613363/8388608) ≤ (((11:ℕ)):ℝ)^(-((11/16):ℝ)) :=
  rpow_lo 11 (by norm_num) (11/16) 44 64 (1613363/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp124 : (((11:ℕ)):ℝ)^(-((43/64):ℝ)) ≤ (3349921/16777216) :=
  rpow_hi 11 (by norm_num) (43/64) 43 64 (3349921/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp125 : (1519681/8388608) ≤ (((12:ℕ)):ℝ)^(-((11/16):ℝ)) :=
  rpow_lo 12 (by norm_num) (11/16) 44 64 (1519681/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp126 : (((12:ℕ)):ℝ)^(-((43/64):ℝ)) ≤ (197481/1048576) :=
  rpow_hi 12 (by norm_num) (43/64) 43 64 (197481/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt127 : ((-981549729/1000000000) ≤ Real.cos (1707/512) ∧ Real.cos (1707/512) ≤ (-9815497289/10000000000)) ∧ ((-478017583/2500000000) ≤ Real.sin (1707/512) ∧ Real.sin (1707/512) ≤ (-1912070331/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt128 : ((-1787791229/2000000000) ≤ Real.cos (2741/1024) ∧ Real.cos (2741/1024) ≤ (-558684759/625000000)) ∧ ((4482751727/10000000000) ≤ Real.sin (2741/1024) ∧ Real.sin (2741/1024) ≤ (280171983/625000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt129 : ((289652009/312500000) ≤ Real.cos (197/512) ∧ Real.cos (197/512) ≤ (9268864289/10000000000)) ∧ ((93835477/250000000) ≤ Real.sin (197/512) ∧ Real.sin (197/512) ≤ (3753419081/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt130 : ((-942966447/1000000000) ≤ Real.cos (7129/2048) ∧ Real.cos (7129/2048) ≤ (-9429664469/10000000000)) ∧ ((-3328877889/10000000000) ≤ Real.sin (7129/2048) ∧ Real.sin (7129/2048) ≤ (-52013717/156250000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt131 : ((4815581819/5000000000) ≤ Real.cos (6155/1024) ∧ Real.cos (6155/1024) ≤ (9631163639/10000000000)) ∧ ((-134542623/500000000) ≤ Real.sin (6155/1024) ∧ Real.sin (6155/1024) ≤ (-2690852459/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt132 : ((-363920657/1250000000) ≤ Real.cos (1911/1024) ∧ Real.cos (1911/1024) ≤ (-582273051/2000000000)) ∧ ((4783407581/5000000000) ≤ Real.sin (1911/1024) ∧ Real.sin (1911/1024) ≤ (9566815163/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt133 : ((-8377505829/10000000000) ≤ Real.cos (7617/2048) ∧ Real.cos (7617/2048) ≤ (-2094376457/2500000000)) ∧ ((-5460530753/10000000000) ≤ Real.sin (7617/2048) ∧ Real.sin (7617/2048) ≤ (-85320793/156250000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt134 : ((5977073481/10000000000) ≤ Real.cos (10963/2048) ∧ Real.cos (10963/2048) ≤ (2988536741/5000000000)) ∧ ((-2004285917/2500000000) ≤ Real.sin (10963/2048) ∧ Real.sin (10963/2048) ≤ (-8017143667/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt135 : ((4309635041/5000000000) ≤ Real.cos (1089/2048) ∧ Real.cos (1089/2048) ≤ (8619270083/10000000000)) ∧ ((253516189/500000000) ≤ Real.sin (1089/2048) ∧ Real.sin (1089/2048) ≤ (5070323781/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt136 : ((-2799056801/10000000000) ≤ Real.cos (1899/1024) ∧ Real.cos (1899/1024) ≤ (-3498821/12500000)) ∧ ((9600275049/10000000000) ≤ Real.sin (1899/1024) ∧ Real.sin (1899/1024) ≤ (192005501/200000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt137 : ((-4983980863/5000000000) ≤ Real.cos (3135/1024) ∧ Real.cos (3135/1024) ≤ (-398718469/400000000)) ∧ ((199959221/2500000000) ≤ Real.sin (3135/1024) ∧ Real.sin (3135/1024) ≤ (159967377/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt138 : ((-5141580339/10000000000) ≤ Real.cos (8545/2048) ∧ Real.cos (8545/2048) ≤ (-2570790169/5000000000)) ∧ ((-8576954683/10000000000) ≤ Real.sin (8545/2048) ∧ Real.sin (8545/2048) ≤ (-4288477341/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt139 : ((4686892121/10000000000) ≤ Real.cos (5325/1024) ∧ Real.cos (5325/1024) ≤ (2343446061/5000000000)) ∧ ((-4416815659/5000000000) ≤ Real.sin (5325/1024) ∧ Real.sin (5325/1024) ≤ (-8833631317/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp140 : (84993/524288) ≤ (((15:ℕ)):ℝ)^(-((43/64):ℝ)) :=
  rpow_lo 15 (by norm_num) (43/64) 43 64 (84993/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp141 : (((15:ℕ)):ℝ)^(-((21/32):ℝ)) ≤ (1418667/8388608) :=
  rpow_hi 15 (by norm_num) (21/32) 42 64 (1418667/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp142 : (1438313/8388608) ≤ (((13:ℕ)):ℝ)^(-((11/16):ℝ)) :=
  rpow_lo 13 (by norm_num) (11/16) 44 64 (1438313/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp143 : (((13:ℕ)):ℝ)^(-((43/64):ℝ)) ≤ (748565/4194304) :=
  rpow_hi 13 (by norm_num) (43/64) 43 64 (748565/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp144 : (2733735/16777216) ≤ (((14:ℕ)):ℝ)^(-((11/16):ℝ)) :=
  rpow_lo 14 (by norm_num) (11/16) 44 64 (2733735/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp145 : (((14:ℕ)):ℝ)^(-((43/64):ℝ)) ≤ (2848823/16777216) :=
  rpow_hi 14 (by norm_num) (43/64) 43 64 (2848823/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt146 : ((-2474802373/2500000000) ≤ Real.cos (6725/2048) ∧ Real.cos (6725/2048) ≤ (-9899209491/10000000000)) ∧ ((-1416210243/10000000000) ≤ Real.sin (6725/2048) ∧ Real.sin (6725/2048) ≤ (-708105121/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp147 : (10305239/16777216) ≤ (((2:ℕ)):ℝ)^(-((45/64):ℝ)) :=
  rpow_lo 2 (by norm_num) (45/64) 45 64 (10305239/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp148 : (((2:ℕ)):ℝ)^(-((11/16):ℝ)) ≤ (10417461/16777216) :=
  rpow_hi 2 (by norm_num) (11/16) 44 64 (10417461/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt149 : ((-8554254031/10000000000) ≤ Real.cos (5319/2048) ∧ Real.cos (5319/2048) ≤ (-855425403/1000000000)) ∧ ((517926037/1000000000) ≤ Real.sin (5319/2048) ∧ Real.sin (5319/2048) ≤ (5179260371/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp150 : (968621/2097152) ≤ (((3:ℕ)):ℝ)^(-((45/64):ℝ)) :=
  rpow_lo 3 (by norm_num) (45/64) 45 64 (968621/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp151 : (((3:ℕ)):ℝ)^(-((11/16):ℝ)) ≤ (7883139/16777216) :=
  rpow_hi 3 (by norm_num) (11/16) 44 64 (7883139/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt152 : ((9598919667/10000000000) ≤ Real.cos (291/1024) ∧ Real.cos (291/1024) ≤ (2399729917/2500000000)) ∧ ((2803701343/10000000000) ≤ Real.sin (291/1024) ∧ Real.sin (291/1024) ≤ (87615667/312500000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp153 : (1582473/4194304) ≤ (((4:ℕ)):ℝ)^(-((45/64):ℝ)) :=
  rpow_lo 4 (by norm_num) (45/64) 45 64 (1582473/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp154 : (((4:ℕ)):ℝ)^(-((11/16):ℝ)) ≤ (808563/2097152) :=
  rpow_hi 4 (by norm_num) (11/16) 44 64 (808563/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt155 : ((-390124947/400000000) ≤ Real.cos (3445/1024) ∧ Real.cos (3445/1024) ≤ (-4876561837/5000000000)) ∧ ((-552074417/2500000000) ≤ Real.sin (3445/1024) ∧ Real.sin (3445/1024) ≤ (-2208297667/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp156 : (5410737/16777216) ≤ (((5:ℕ)):ℝ)^(-((45/64):ℝ)) :=
  rpow_lo 5 (by norm_num) (45/64) 45 64 (5410737/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp157 : (((5:ℕ)):ℝ)^(-((11/16):ℝ)) ≤ (2774267/8388608) :=
  rpow_hi 5 (by norm_num) (11/16) 44 64 (2774267/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt158 : ((9201527427/10000000000) ≤ Real.cos (3011/512) ∧ Real.cos (3011/512) ≤ (2300381857/2500000000)) ∧ ((-31324769/80000000) ≤ Real.sin (3011/512) ∧ Real.sin (3011/512) ≤ (-978899031/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp159 : (4759727/16777216) ≤ (((6:ℕ)):ℝ)^(-((45/64):ℝ)) :=
  rpow_lo 6 (by norm_num) (45/64) 45 64 (4759727/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp160 : (((6:ℕ)):ℝ)^(-((11/16):ℝ)) ≤ (2447435/8388608) :=
  rpow_hi 6 (by norm_num) (11/16) 44 64 (2447435/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt161 : ((-192112209/1250000000) ≤ Real.cos (3533/2048) ∧ Real.cos (3533/2048) ≤ (-1536897671/10000000000)) ∧ ((617574469/625000000) ≤ Real.sin (3533/2048) ∧ Real.sin (3533/2048) ≤ (1976238301/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp162 : (533851/2097152) ≤ (((7:ℕ)):ℝ)^(-((45/64):ℝ)) :=
  rpow_lo 7 (by norm_num) (45/64) 45 64 (533851/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp163 : (((7:ℕ)):ℝ)^(-((11/16):ℝ)) ≤ (4402661/16777216) :=
  rpow_hi 7 (by norm_num) (11/16) 44 64 (4402661/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt164 : ((-2275772139/2500000000) ≤ Real.cos (1827/512) ∧ Real.cos (1827/512) ≤ (-1820617711/2000000000)) ∧ ((-4139296891/10000000000) ≤ Real.sin (1827/512) ∧ Real.sin (1827/512) ≤ (-413929689/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp165 : (1944037/8388608) ≤ (((8:ℕ)):ℝ)^(-((45/64):ℝ)) :=
  rpow_lo 8 (by norm_num) (45/64) 45 64 (1944037/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp166 : (((8:ℕ)):ℝ)^(-((11/16):ℝ)) ≤ (2008241/8388608) :=
  rpow_hi 8 (by norm_num) (11/16) 44 64 (2008241/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt167 : ((2315362609/5000000000) ≤ Real.cos (10637/2048) ∧ Real.cos (10637/2048) ≤ (4630725219/10000000000)) ∧ ((-8863203933/10000000000) ≤ Real.sin (10637/2048) ∧ Real.sin (10637/2048) ≤ (-2215800983/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp168 : (3579051/16777216) ≤ (((9:ℕ)):ℝ)^(-((45/64):ℝ)) :=
  rpow_lo 9 (by norm_num) (45/64) 45 64 (3579051/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp169 : (((9:ℕ)):ℝ)^(-((11/16):ℝ)) ≤ (14469/65536) :=
  rpow_hi 9 (by norm_num) (11/16) 44 64 (14469/65536) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt170 : ((9342143627/10000000000) ≤ Real.cos (747/2048) ∧ Real.cos (747/2048) ≤ (2335535907/2500000000)) ∧ ((3567121031/10000000000) ≤ Real.sin (747/2048) ∧ Real.sin (747/2048) ≤ (445890129/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp171 : (3323491/16777216) ≤ (((10:ℕ)):ℝ)^(-((45/64):ℝ)) :=
  rpow_lo 10 (by norm_num) (45/64) 45 64 (3323491/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp172 : (((10:ℕ)):ℝ)^(-((11/16):ℝ)) ≤ (1722623/8388608) :=
  rpow_hi 10 (by norm_num) (11/16) 44 64 (1722623/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt173 : ((-8528241/78125000) ≤ Real.cos (3441/2048) ∧ Real.cos (3441/2048) ≤ (-1091614847/10000000000)) ∧ ((994024029/1000000000) ≤ Real.sin (3441/2048) ∧ Real.sin (3441/2048) ≤ (9940240291/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp174 : (3108067/16777216) ≤ (((11:ℕ)):ℝ)^(-((45/64):ℝ)) :=
  rpow_lo 11 (by norm_num) (45/64) 45 64 (3108067/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp175 : (((11:ℕ)):ℝ)^(-((11/16):ℝ)) ≤ (3226731/16777216) :=
  rpow_hi 11 (by norm_num) (11/16) 44 64 (3226731/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile0 (σ t : ℝ) (h1 : (41/64) ≤ σ) (h2 : σ ≤ (21/32)) (h3 : (28429/2048) ≤ t) (h4 : t ≤ (3557/256)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (28429/2048) ≤ t ∧ t ≤ (3557/256) := ⟨h3, h4⟩
  have hM : (-23/64) ≤ σ - 1 ∧ σ - 1 ≤ (-11/32) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (10645569/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (1345187/2097152) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2r : (9852740598056104503/1024000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (1232762260627443269/128000000000000000) := imul_nn (9852740598056104503/1024000000000000000) (1232762260627443269/128000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (437601/131072) (438815/131072) hx2r (by norm_num)
  have hd2 := dtrig _ (6847/2048) (607/131072) (by norm_num) hx2
  have hc2r : (-2451653103/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1957590989/2000000000) := cos_encl2 _ (6847/2048) (isub (-2451653103/2500000000) (-1957590989/2000000000) (imul_py (-9797336209/10000000000) (-2449307787/2500000000) pt0.1 hd2.1 (by norm_num)) (imul_nx (-9276203/10000000000) (9276203/10000000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-512105091/2500000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1957655121/10000000000) := sin_encl2 _ (6847/2048) (iadd (-512105091/2500000000) (-1957655121/10000000000) (imul_py (-2003048483/10000000000) (-1001513501/5000000000) pt0.2 hd2.1 (by norm_num)) (imul_nx (-45371881/10000000000) (45371881/10000000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-2451653103/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-1957590989/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-512105091/2500000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-1957655121/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-1572576467/2500000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-3105352811/5000000000) := imul_px (-1572576467/2500000000) (-3105352811/5000000000) hp2 hc2 (by norm_num)
  have hi2 : (-82120551/625000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-1242181817/10000000000) := imul_px (-82120551/625000000) (-1242181817/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (927423533/2500000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (1894647189/5000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-82120551/625000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-1242181817/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (4079237/8388608) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (8299735/16777216) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3r : (15616224377259601681/1024000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (3907763910795629443/256000000000000000) := imul_nn (15616224377259601681/1024000000000000000) (3907763910795629443/256000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (1406927/524288) (1414705/524288) hx3r (by norm_num)
  have hd3 := dtrig _ (5511/2048) (3889/524288) (by norm_num) hx3
  have hc3r : (-9033843731/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4484488641/5000000000) := cos_encl2 _ (5511/2048) (isub (-9033843731/10000000000) (-4484488641/5000000000) (imul_py (-1125191791/1250000000) (-1800257337/2000000000) pt3.1 hd3.1 (by norm_num)) (imul_px (-32309403/10000000000) (32309403/10000000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (536104901/1250000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (2211250011/5000000000) := sin_encl2 _ (5511/2048) (iadd (536104901/1250000000) (2211250011/5000000000) (imul_nn (4355609699/10000000000) (4355729531/10000000000) pt3.2 hd3.1 (by norm_num)) (imul_nx (-66770491/10000000000) (66770491/10000000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-9033843731/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-4484488641/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (536104901/1250000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (2211250011/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-893813479/2000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-4361460683/10000000000) := imul_px (-893813479/2000000000) (-4361460683/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (2085589359/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (273477869/1250000000) := imul_nn (2085589359/10000000000) (273477869/1250000000) hp3 hs3 (by norm_num)
  have hS3 : (-759373263/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-114433261/2000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (771660543/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (189128227/2000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (1688721/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (6902801/16777216) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4r : (19705481196125428491/1024000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (246552452125330723/12800000000000000) := imul_nn (19705481196125428491/1024000000000000000) (246552452125330723/12800000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (206609/524288) (216303/524288) hx4r (by norm_num)
  have hd4 := dtrig _ (413/1024) (4847/524288) (by norm_num) hx4
  have hc4r : (2290238073/2500000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9233913227/10000000000) := cos_encl2 _ (413/1024) (isub (2290238073/2500000000) (9233913227/10000000000) (imul_nn (1149654529/1250000000) (9197629287/10000000000) pt6.1 hd4.1 (by norm_num)) (imul_px (-1814197/500000000) (1814197/500000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (767908989/2000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (2004887671/5000000000) := sin_encl2 _ (413/1024) (iadd (767908989/2000000000) (2004887671/5000000000) (imul_nn (1962288141/5000000000) (784948801/2000000000) pt6.2 hd4.1 (by norm_num)) (imul_px (-85031337/10000000000) (85031337/10000000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (2290238073/2500000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (9233913227/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (767908989/2000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (2004887671/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (3688405159/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (3799192039/10000000000) := imul_nn (3688405159/10000000000) (3799192039/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (386471759/2500000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (412444491/2500000000) := imul_nn (386471759/2500000000) (412444491/2500000000) hp4 hs4 (by norm_num)
  have hS4 : (366128987/1250000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (1613512867/5000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (2317547579/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (2595419099/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (729341/2097152) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (5983323/16777216) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5r : (45754710412562504643/2048000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (572477065453125943/25600000000000000) := imul_nn (45754710412562504643/2048000000000000000) (572477065453125943/25600000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3661217/1048576) (3683935/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (7173/2048) (11359/1048576) (by norm_num) hx5
  have hc5r : (-4697111041/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4658589409/5000000000) := cos_encl2 _ (7173/2048) (isub (-4697111041/5000000000) (-4658589409/5000000000) (imul_py (-935597493/1000000000) (-935542597/1000000000) pt9.1 hd5.1 (by norm_num)) (imul_nx (-2390447/625000000) (2390447/625000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-3632035793/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-342912607/1000000000) := sin_encl2 _ (7173/2048) (iadd (-3632035793/10000000000) (-342912607/1000000000) (imul_py (-3530684513/10000000000) (-70609547/200000000) pt9.2 hd5.1 (by norm_num)) (imul_nx (-1266891/125000000) (1266891/125000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-4697111041/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-4658589409/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-3632035793/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-342912607/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-1675148757/5000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-3240299471/10000000000) := imul_px (-1675148757/5000000000) (-3240299471/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (-2023917/15625000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-1192570799/10000000000) := imul_px (-2023917/15625000) (-1192570799/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (-210632809/5000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-13273737/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (1022240699/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (14028483/100000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (5176759/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (5323741/16777216) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6r : (50937929950657822909/2048000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (1274657686409471473/51200000000000000) := imul_nn (50937929950657822909/2048000000000000000) (1274657686409471473/51200000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (3157395/524288) (3169901/524288) hx6r (by norm_num)
  have hd6 := dtrig _ (6179/1024) (6253/524288) (by norm_num) hx6
  have hc6r : (9661498189/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4860485823/5000000000) := cos_encl2 _ (6179/1024) (isub (9661498189/10000000000) (4860485823/5000000000) (imul_nn (302840321/312500000) (9691579563/10000000000) pt12.1 hd6.1 (by norm_num)) (imul_nx (-29392083/10000000000) (29392083/10000000000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-515998357/2000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2348640333/10000000000) := sin_encl2 _ (6179/1024) (iadd (-515998357/2000000000) (-2348640333/10000000000) (imul_py (-2464403697/10000000000) (-2464228421/10000000000) pt12.2 hd6.1 (by norm_num)) (imul_px (-14448511/1250000000) (14448511/1250000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (9661498189/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (4860485823/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-515998357/2000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-2348640333/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (186321317/625000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (3084655721/10000000000) := imul_nn (186321317/625000000) (3084655721/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (-818682197/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-724693833/10000000000) := imul_px (-818682197/10000000000) (-724693833/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (1279937727/5000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (95980687/312500000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (101779251/5000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (678154467/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (146209/524288) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (1205783/4194304) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7r : (55320279627466940591/2048000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (1730400600048229407/64000000000000000) := imul_nn (55320279627466940591/2048000000000000000) (1730400600048229407/64000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (985195/524288) (998805/524288) hx7r (by norm_num)
  have hd7 := dtrig _ (3875/2048) (6805/524288) (by norm_num) hx7
  have hc7r : (-3281094659/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-37931529/125000000) := cos_encl2 _ (3875/2048) (isub (-3281094659/10000000000) (-37931529/125000000) (imul_py (-3157941493/10000000000) (-1578837743/5000000000) pt15.1 hd7.1 (by norm_num)) (imul_px (-61576583/5000000000) (61576583/5000000000) pt15.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (2361622377/2500000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (1905853159/2000000000) := sin_encl2 _ (3875/2048) (iadd (2361622377/2500000000) (1905853159/2000000000) (imul_nn (4743739017/5000000000) (9488277269/10000000000) pt15.2 hd7.1 (by norm_num)) (imul_nx (-20494263/5000000000) (20494263/5000000000) pt15.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-3281094659/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-37931529/125000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (2361622377/2500000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (1905853159/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-471626301/5000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-846241901/10000000000) := imul_px (-471626301/5000000000) (-846241901/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (2634357041/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (2739483523/10000000000) := imul_nn (2634357041/10000000000) (2739483523/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (404155713/2500000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (2225140083/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (2837915543/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (341763799/1000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (4286145/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (4427699/16777216) := rpow_mid 8 (by norm_num) rp19 rp20 h1 h2
  have hx8r : (59116443588389476529/2048000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (7396573563758345939/256000000000000000) := imul_nn (59116443588389476529/2048000000000000000) (7396573563758345939/256000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (1957013/524288) (1971563/524288) hx8r (by norm_num)
  have hd8 := dtrig _ (7673/2048) (7275/524288) (by norm_num) hx8
  have hc8r : (-4152000693/5000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4072684779/5000000000) := cos_encl2 _ (7673/2048) (isub (-4152000693/5000000000) (-4072684779/5000000000) (imul_py (-514067587/625000000) (-514018097/625000000) pt18.1 hd8.1 (by norm_num)) (imul_nx (-39459997/5000000000) (39459997/5000000000) pt18.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-2900832153/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1114570987/2000000000) := sin_encl2 _ (7673/2048) (iadd (-2900832153/5000000000) (-1114570987/2000000000) (imul_py (-2843766697/5000000000) (-5686985847/10000000000) pt18.2 hd8.1 (by norm_num)) (imul_nx (-3566591/312500000) (3566591/312500000) pt18.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-4152000693/5000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-4072684779/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-2900832153/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-1114570987/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-136970053/625000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-416186273/2000000000) := imul_px (-136970053/625000000) (-416186273/2000000000) hp8 hc8 (by norm_num)
  have hi8 : (-1531125501/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-711860189/5000000000) := imul_px (-1531125501/10000000000) (-711860189/5000000000) hp8 hs8 (by norm_num)
  have hS8 : (-143724499/2500000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (72104359/5000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (653395021/5000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (498479403/2500000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (3967327/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (2052951/8388608) := rpow_mid 9 (by norm_num) rp22 rp23 h1 h2
  have hx9r : (15616224377266197209/512000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (7815527821588103827/256000000000000000) := imul_nn (15616224377266197209/512000000000000000) (7815527821588103827/256000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (5628435/1048576) (5659117/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (11023/2048) (15341/1048576) (by norm_num) hx9
  have hc9r : (1523501553/2500000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (3162016863/5000000000) := cos_encl2 _ (11023/2048) (isub (1523501553/2500000000) (3162016863/5000000000) (imul_nn (388042981/625000000) (3104676121/5000000000) pt21.1 hd9.1 (by norm_num)) (imul_nx (-28670371/2500000000) (28670371/2500000000) pt21.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-19823659/25000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7746935093/10000000000) := sin_encl2 _ (11023/2048) (iadd (-19823659/25000000) (-7746935093/10000000000) (imul_py (-1959654701/2500000000) (-7837779889/10000000000) pt21.2 hd9.1 (by norm_num)) (imul_px (-22711199/2500000000) (22711199/2500000000) pt21.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (1523501553/2500000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (3162016863/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-19823659/25000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-7746935093/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (1441056453/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (193460753/1250000000) := imul_nn (1441056453/10000000000) (193460753/1250000000) hp9 hc9 (by norm_num)
  have hi9 : (-194058421/1000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-1831926391/10000000000) := imul_px (-194058421/1000000000) (-1831926391/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (866158457/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (845947371/5000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-79224271/1250000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (161991221/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (3702283/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (3837913/16777216) := rpow_mid 10 (by norm_num) rp25 rp26 h1 h2
  have hx10r : (6546019160870112419/204800000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (4095147587891497233/128000000000000000) := imul_nn (6546019160870112419/204800000000000000) (4095147587891497233/128000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (286577/524288) (302735/524288) hx10r (by norm_num)
  have hd10 := dtrig _ (1151/2048) (8079/524288) (by norm_num) hx10
  have hc10r : (261835247/312500000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (133499429/156250000) := cos_encl2 _ (1151/2048) (isub (261835247/312500000) (133499429/156250000) (imul_nn (8460843359/10000000000) (8461848001/10000000000) pt24.1 hd10.1 (by norm_num)) (imul_px (-16423091/2000000000) (16423091/2000000000) pt24.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (5197870341/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (27296441/50000000) := sin_encl2 _ (1151/2048) (iadd (5197870341/10000000000) (27296441/50000000) (imul_nn (5328262931/10000000000) (532889561/1000000000) pt24.2 hd10.1 (by norm_num)) (imul_px (-13039259/1000000000) (13039259/1000000000) pt24.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (261835247/312500000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (133499429/156250000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (5197870341/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (27296441/50000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (924480613/5000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (1954495217/10000000000) := imul_nn (924480613/5000000000) (1954495217/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (1147031009/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (1248852799/10000000000) := imul_nn (1147031009/10000000000) (1248852799/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (2715119683/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (3646389959/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (513236841/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (70542201/500000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (217363/1048576) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (3610589/16777216) := rpow_mid 11 (by norm_num) rp28 rp29 h1 h2
  have hx11r : (34084882355179125593/1024000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (8529313485346978491/256000000000000000) := imul_nn (34084882355179125593/1024000000000000000) (8529313485346978491/256000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (1960599/1048576) (1994089/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (1931/1024) (16745/1048576) (by norm_num) hx11
  have hc11r : (-649897587/2000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1472708497/5000000000) := cos_encl2 _ (1931/1024) (isub (-649897587/2000000000) (-1472708497/5000000000) (imul_py (-1548824977/5000000000) (-123890199/400000000) pt27.1 hd11.1 (by norm_num)) (imul_px (-151837981/10000000000) (151837981/10000000000) pt27.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (4728725953/5000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (9557598737/10000000000) := sin_encl2 _ (1931/1024) (iadd (4728725953/5000000000) (9557598737/10000000000) (imul_nn (1901383827/2000000000) (2377032877/2500000000) pt27.2 hd11.1 (by norm_num)) (imul_nx (-49467229/10000000000) (49467229/10000000000) pt27.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-649897587/2000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-1472708497/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (4728725953/5000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (9557598737/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-699315393/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-152641457/2500000000) := imul_px (-699315393/10000000000) (-152641457/2500000000) hp11 hc11 (by norm_num)
  have hi11 : (392093681/2000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (2056870513/10000000000) := imul_nn (392093681/2000000000) (2056870513/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (201580429/1000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (3035824131/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (1236852623/5000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (3467714533/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (205299/1048576) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (3414835/16777216) := rpow_mid 12 (by norm_num) rp31 rp32 h1 h2
  have hx12r : (70643411146796414027/2048000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (8838812953299092401/256000000000000000) := imul_nn (70643411146796414027/2048000000000000000) (8838812953299092401/256000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (3227289/1048576) (3261799/1048576) hx12r (by norm_num)
  have hd12 := dtrig _ (6337/2048) (17255/1048576) (by norm_num) hx12
  have hc12r : (-9996579471/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9979647929/10000000000) := cos_encl2 _ (6337/2048) (isub (-9996579471/10000000000) (-9979647929/10000000000) (imul_py (-9988789913/10000000000) (-9987437487/10000000000) pt30.1 hd12.1 (by norm_num)) (imul_px (-3894779/5000000000) (3894779/5000000000) pt30.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (154465317/5000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (637738797/10000000000) := sin_encl2 _ (6337/2048) (iadd (154465317/5000000000) (637738797/10000000000) (imul_nn (473302669/10000000000) (236683381/5000000000) pt30.2 hd12.1 (by norm_num)) (imul_nx (-32874407/2000000000) (32874407/2000000000) pt30.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-9996579471/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-9979647929/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (154465317/5000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (637738797/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-2034704057/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-390779827/2000000000) := imul_px (-2034704057/10000000000) (-390779827/2000000000) hp12 hc12 (by norm_num)
  have hi12 : (60485029/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (129805373/10000000000) := imul_nn (60485029/10000000000) (129805373/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (-18899767/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (270481249/2500000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (101367611/400000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (1798759953/5000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (1558347/8388608) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (3244145/16777216) := rpow_mid 13 (by norm_num) rp34 rp35 h1 h2
  have hx13r : (72918945283247368971/2048000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (912352486449386351/25600000000000000) := imul_nn (72918945283247368971/2048000000000000000) (912352486449386351/25600000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (4392509/1048576) (4428227/1048576) hx13r (by norm_num)
  have hd13 := dtrig _ (4307/1024) (17859/1048576) (by norm_num) hx13
  have hc13r : (-4998694231/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2350048667/5000000000) := cos_encl2 _ (4307/1024) (isub (-4998694231/10000000000) (-2350048667/5000000000) (imul_py (-1212436871/2500000000) (-4849044081/10000000000) pt33.1 hd13.1 (by norm_num)) (imul_nx (-148946747/10000000000) (148946747/10000000000) pt33.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-1765576169/2000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2165353461/2500000000) := sin_encl2 _ (4307/1024) (iadd (-1765576169/2000000000) (-2165353461/2500000000) (imul_py (-2186320387/2500000000) (-8744013141/10000000000) pt33.2 hd13.1 (by norm_num)) (imul_nx (-82599297/10000000000) (82599297/10000000000) pt33.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-4998694231/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-2350048667/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-1765576169/2000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-2165353461/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-966578061/10000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-873134443/10000000000) := imul_px (-966578061/10000000000) (-873134443/10000000000) hp13 hc13 (by norm_num)
  have hi13 : (-853506491/5000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-402256497/2500000000) := imul_px (-853506491/5000000000) (-402256497/2500000000) hp13 hs13 (by norm_num)
  have hS13 : (-246369457/2500000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (208790553/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (827177293/10000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (994246959/5000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (1484373/8388608) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (3093727/16777216) := rpow_mid 14 (by norm_num) rp37 rp38 h1 h2
  have hx14r : (937822010295068791/25600000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (1173390865180581583/32000000000000000) := imul_nn (937822010295068791/25600000000000000) (1173390865180581583/32000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (5471199/1048576) (5508129/1048576) hx14r (by norm_num)
  have hd14 := dtrig _ (5361/1024) (18465/1048576) (by norm_num) hx14
  have hc14r : (2420577719/5000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (2573524477/5000000000) := cos_encl2 _ (5361/1024) (isub (2420577719/5000000000) (2573524477/5000000000) (imul_nn (998743/2000000) (312155587/625000000) pt36.1 hd14.1 (by norm_num)) (imul_nx (-76279781/5000000000) (76279781/5000000000) pt36.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-1750276839/2000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8574139053/10000000000) := sin_encl2 _ (5361/1024) (iadd (-1750276839/2000000000) (-8574139053/10000000000) (imul_py (-8663433253/10000000000) (-1732417999/2000000000) pt36.2 hd14.1 (by norm_num)) (imul_px (-43975471/5000000000) (43975471/5000000000) pt36.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (2420577719/5000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (2573524477/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-1750276839/2000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-8574139053/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (856647541/10000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (189823679/2000000000) := imul_nn (856647541/10000000000) (189823679/2000000000) hp14 hc14 (by norm_num)
  have hi14 : (-403439903/2500000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-758601457/5000000000) := imul_px (-403439903/2500000000) (-758601457/5000000000) hp14 hs14 (by norm_num)
  have hS14 : (-128830287/10000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (289477237/2500000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-786582319/10000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (117822751/2500000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (2837329/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (2959967/16777216) := rpow_mid 15 (by norm_num) rp40 rp41 h1 h2
  have hx15r : (76987159167108033259/2048000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (37627088145795863/1000000000000000) := imul_nn (76987159167108033259/2048000000000000000) (37627088145795863/1000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 5 (6475435/1048576) (6512981/1048576) hx15r (by norm_num)
  have hd15 := dtrig _ (3171/512) (18773/1048576) (by norm_num) hx15
  have hc15r : (9942027229/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (9975743843/10000000000) := cos_encl2 _ (3171/512) (isub (9942027229/10000000000) (9975743843/10000000000) (imul_nn (9958087443/10000000000) (9959683629/10000000000) pt39.1 hd15.1 (by norm_num)) (imul_nx (-8030107/5000000000) (8030107/5000000000) pt39.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (-1075363329/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-179649149/2500000000) := sin_encl2 _ (3171/512) (iadd (-1075363329/10000000000) (-179649149/2500000000) (imul_py (-448525923/5000000000) (-896908079/10000000000) pt39.2 hd15.1 (by norm_num)) (imul_px (-178311483/10000000000) (178311483/10000000000) pt39.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (9942027229/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (9975743843/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (-1075363329/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (-179649149/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (1681375633/10000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (439999589/2500000000) := imul_nn (1681375633/10000000000) (439999589/2500000000) hp15 hc15 (by norm_num)
  have hi15 : (-189723967/10000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (-121527609/10000000000) := imul_px (-189723967/10000000000) (-121527609/10000000000) hp15 hs15 (by norm_num)
  have hS15 : (776272673/5000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (364738413/1250000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-488153143/5000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (69952679/2000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (2719667/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (1420041/8388608) := rpow_mid 16 (by norm_num) rp43 rp44 h1 h2
  have hx16r : (39410962392264019609/1024000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (2465524521252521133/64000000000000000) := imul_nn (39410962392264019609/1024000000000000000) (2465524521252521133/64000000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (826437/1048576) (865211/1048576) hx16r (by norm_num)
  have hd16 := dtrig _ (413/512) (19387/1048576) (by norm_num) hx16
  have hc16r : (3392305327/5000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (3526380253/5000000000) := cos_encl2 _ (413/512) (isub (3392305327/5000000000) (3526380253/5000000000) (imul_nn (345904713/500000000) (69192769/100000000) pt42.1 hd16.1 (by norm_num)) (imul_px (-66741803/5000000000) (66741803/5000000000) pt42.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (7090504389/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1836899447/2500000000) := sin_encl2 _ (413/512) (iadd (7090504389/10000000000) (1836899447/2500000000) (imul_nn (7218434097/10000000000) (90245851/125000000) pt42.2 hd16.1 (by norm_num)) (imul_px (-31982427/2500000000) (31982427/2500000000) pt42.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (3392305327/5000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (3526380253/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (7090504389/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (1836899447/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (549908927/5000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (29847649/250000000) := imul_nn (549908927/5000000000) (29847649/250000000) hp16 hc16 (by norm_num)
  have hi16 : (287351173/2500000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (310954157/2500000000) := imul_nn (287351173/2500000000) (310954157/2500000000) hp16 hs16 (by norm_num)
  have hS16 : (1657727/6250000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (256988329/625000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (86549203/5000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (1593580023/10000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (2613589/16777216) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (2731895/16777216) := rpow_mid 17 (by norm_num) rp46 rp47 h1 h2
  have hx17r : (20136355539536860351/512000000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (10077739864811143827/256000000000000000) := imul_nn (20136355539536860351/512000000000000000) (10077739864811143827/256000000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (1708867/1048576) (1748157/1048576) hx17r (by norm_num)
  have hd17 := dtrig _ (211/128) (19645/1048576) (by norm_num) hx17
  have hc17r : (-15037763/156250000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-58871087/1000000000) := cos_encl2 _ (211/128) (isub (-15037763/156250000) (-58871087/1000000000) (imul_py (-775631913/10000000000) (-775495789/10000000000) pt45.1 hd17.1 (by norm_num)) (imul_px (-186784919/10000000000) (186784919/10000000000) pt45.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (1990718653/2000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (312012681/312500000) := sin_encl2 _ (211/128) (iadd (1990718653/2000000000) (312012681/312500000) (imul_nn (9968124677/10000000000) (498493719/500000000) pt45.2 hd17.1 (by norm_num)) (imul_nx (-3632853/2500000000) (3632853/2500000000) pt45.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (-15037763/156250000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-58871087/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (1990718653/2000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (312012681/312500000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (-39178457/2500000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-45855291/5000000000) := imul_px (-39178457/2500000000) (-45855291/5000000000) hp17 hc17 (by norm_num)
  have hi17 : (1550591103/10000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (1625797049/10000000000) := imul_nn (1550591103/10000000000) (1625797049/10000000000) hp17 hs17 (by norm_num)
  have hS17 : (623912343/2500000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (2010051341/5000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (1723689509/10000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (201211067/625000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (2517369/16777216) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (1316835/8388608) := rpow_mid 18 (by norm_num) rp49 rp50 h1 h2
  have hx18r : (10271297338150415387/256000000000000000) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (514052617141992121/12800000000000000) := imul_nn (10271297338150415387/256000000000000000) (514052617141992121/12800000000000000) hT hL18 (by norm_num)
  have hx18 := ared 6 (2540845/1048576) (2581203/1048576) hx18r (by norm_num)
  have hd18 := dtrig _ (2501/1024) (20179/1048576) (by norm_num) hx18
  have hc18r : (-7777367991/10000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7528234469/10000000000) := cos_encl2 _ (2501/1024) (isub (-7777367991/10000000000) (-7528234469/10000000000) (imul_py (-7653509829/10000000000) (-7652092631/10000000000) pt48.1 hd18.1 (by norm_num)) (imul_px (-61929081/5000000000) (61929081/5000000000) pt48.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18r : (1571913497/2500000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (6583417023/10000000000) := sin_encl2 _ (2501/1024) (iadd (1571913497/2500000000) (6583417023/10000000000) (imul_nn (6434939617/10000000000) (3218065697/5000000000) pt48.2 hd18.1 (by norm_num)) (imul_nx (-147285629/10000000000) (147285629/10000000000) pt48.1 hd18.2 (by norm_num)) (by norm_num))
  have hc18 : (-7777367991/10000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-7528234469/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc18r; exact hc18r
  have hs18 : (1571913497/2500000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (6583417023/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs18r; exact hs18r
  have hr18 : (-1220883177/10000000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-1129588131/10000000000) := imul_px (-1220883177/10000000000) (-1129588131/10000000000) hp18 hc18 (by norm_num)
  have hi18 : (471721447/5000000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (103345799/1000000000) := imul_nn (471721447/5000000000) (103345799/1000000000) hp18 hs18 (by norm_num)
  have hS18 : (254953239/2000000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (2890514551/10000000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (2667132403/10000000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (2126417531/5000000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (2429615/16777216) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (1272005/8388608) := rpow_mid 19 (by norm_num) rp52 rp53 h1 h2
  have hx19r : (83707455738695971071/2048000000000000000) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (1309171181112276769/32000000000000000) := imul_nn (83707455738695971071/2048000000000000000) (1309171181112276769/32000000000000000) hT hL19 (by norm_num)
  have hx19 := ared 6 (1663695/524288) (1684273/524288) hx19r (by norm_num)
  have hd19 := dtrig _ (6539/2048) (10289/524288) (by norm_num) hx19
  have hc19r : (-399876573/400000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-155857399/156250000) := cos_encl2 _ (6539/2048) (isub (-399876573/400000000) (-155857399/156250000) (imul_py (-9986855489/10000000000) (-2496233093/2500000000) pt51.1 hd19.1 (by norm_num)) (imul_nx (-2514709/2500000000) (2514709/2500000000) pt51.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19r : (-14170977/200000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-15823593/500000000) := sin_encl2 _ (6539/2048) (iadd (-14170977/200000000) (-15823593/500000000) (imul_py (-256279853/5000000000) (-128115251/2500000000) pt51.2 hd19.1 (by norm_num)) (imul_nx (-24498643/1250000000) (24498643/1250000000) pt51.1 hd19.2 (by norm_num)) (by norm_num))
  have hc19 : (-399876573/400000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-155857399/156250000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc19r; exact hc19r
  have hs19 : (-14170977/200000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-15823593/500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs19r; exact hs19r
  have hr19 : (-378970057/2500000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-1444524667/10000000000) := imul_px (-378970057/2500000000) (-1444524667/10000000000) hp19 hc19 (by norm_num)
  have hi19 : (-3357521/312500000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-5728787/1250000000) := imul_px (-3357521/312500000) (-5728787/1250000000) hp19 hs19 (by norm_num)
  have hS19 : (-241114033/10000000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (361497471/2500000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (2559691731/10000000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (2103502383/5000000000) := SI_step 18 hI18 hi19 (by norm_num)
  have e1 := imul_nx (-103930523/2000000000) (21662589/2500000000) hM hS19 (by norm_num)
  have e2 := imul_nn (3553197081/1000000000) (58454359191/10000000000) hT hI19 (by norm_num)
  have e3 := icmul (-7200431083/2500000000) (-27445968673/10000000000) (((19:ℕ)):ℝ) (by positivity) hr19 (by norm_num)
  have hPR : (6210593863/10000000000) ≤ PRe 19 σ t ∧ PRe 19 σ t ≤ (15547520437/5000000000) := iadd (6210593863/10000000000) (15547520437/5000000000) (iadd (7002463639/2000000000) (58541009547/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-3350166467/10000000000) (20091351631/10000000000) hT hS19 (by norm_num)
  have f2 := imul_py (-755946169/5000000000) (-54993377/625000000) hM hI19 (by norm_num)
  have f3 := icmul (-63792899/312500000) (-108846953/1250000000) (((19:ℕ)):ℝ) (by positivity) hi19 (by norm_num)
  have hPI : (-1599496811/10000000000) ≤ PIm 19 σ t ∧ PIm 19 σ t ≤ (23644616737/10000000000) := isub (-1599496811/10000000000) (23644616737/10000000000) (isub (-494054487/2000000000) (21603243969/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (41/64) ≤ σ ∧ σ ≤ (21/32) := ⟨h1, h2⟩
  have h2s : (9/32) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (5/16) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (248277677/5000000000) (544769457/10000000000) hM hr19 (by norm_num)
  have u2 := imul_px (-59713511/400000000) (-636186271/10000000000) hT hi19 (by norm_num)
  have hY := iadd (-996282421/10000000000) (-45708407/5000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-52656113/25000000) (-200519491/100000000) hT hr19 (by norm_num)
  have v2 := imul_nx (3938541/2500000000) (9652873/2500000000) hM hi19 (by norm_num)
  have hYI := isub (-5275264173/2500000000) (-627115727/312500000) v1 v2 (by norm_num)
  have hm := imul_py (-1179199219/5000000000) (-2202148437/10000000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-1932938385011/10000000000) (-1929120275973/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (39041290283/10000000000) (43420410157/10000000000) hT h2s (by norm_num)
  have g1 := imul_nx (11146647297/400000000) (293010307979/10000000000) hw hr19 (by norm_num)
  have g2 := imul_px (-93302361/2000000000) (-44731847/2500000000) hwi hi19 (by norm_num)
  have hZ := iadd (13909983531/500000000) (292831380591/10000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-52656113/80000000) (-1409902671/2500000000) hwi hr19 (by norm_num)
  have g4 := imul_nx (4420607663/5000000000) (20767619903/10000000000) hw hi19 (by norm_num)
  have hZI := isub (-6837408507/2500000000) (-1448082601/1000000000) g3 g4 (by norm_num)
  have hPR2 : (7476476263/10000000000) ≤ PRe2 19 σ t ∧ PRe2 19 σ t ≤ (16438765123/5000000000) := PRe2_encl 19 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (1662880057/2000000000) ≤ PIm2 19 σ t ∧ PIm2 19 σ t ≤ (34131632689/10000000000) := PIm2_encl 19 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (7476476263/10000000000)^2 ≤ PRe2 19 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (1662880057/2000000000)^2 ≤ PIm2 19 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 19 σ t (41/64) (21/32) (3557/256) (1272005/8388608) (7476476263/10000000000) (1662880057/2000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp19.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile1 (σ t : ℝ) (h1 : (21/32) ≤ σ) (h2 : σ ≤ (43/64)) (h3 : (7087/512) ≤ t) (h4 : t ≤ (28375/2048)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (7087/512) ≤ t ∧ t ≤ (28375/2048) := ⟨h3, h4⟩
  have hM : (-11/32) ≤ σ - 1 ∧ σ - 1 ≤ (-21/64) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (10530895/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5322787/8388608) := rpow_mid 2 (by norm_num) rp55 rp56 h1 h2
  have hx2r : (2456167034310866109/256000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (78672204993654659/8192000000000000) := imul_nn (2456167034310866109/256000000000000000) (78672204993654659/8192000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (1736031/524288) (1740961/524288) hx2r (by norm_num)
  have hd2 := dtrig _ (6791/2048) (2465/524288) (by norm_num) hx2
  have hc2r : (-2464148121/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4920087161/5000000000) := cos_encl2 _ (6791/2048) (isub (-2464148121/2500000000) (-4920087161/5000000000) (imul_py (-9848437829/10000000000) (-9848328977/10000000000) pt54.1 hd2.1 (by norm_num)) (imul_nx (-1630931/2000000000) (1630931/2000000000) pt54.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-1780740737/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1688114451/10000000000) := sin_encl2 _ (6791/2048) (iadd (-1780740737/10000000000) (-1688114451/10000000000) (imul_py (-86721859/500000000) (-216802251/1250000000) pt54.2 hd2.1 (by norm_num)) (imul_nx (-46303557/10000000000) (46303557/10000000000) pt54.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-2464148121/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-4920087161/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-1780740737/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-1688114451/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-6254260819/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-1235316307/2000000000) := imul_px (-6254260819/10000000000) (-1235316307/2000000000) hp2 hc2 (by norm_num)
  have hi2 : (-564962843/5000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-1059612991/10000000000) := imul_px (-564962843/5000000000) (-1059612991/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (3745739181/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (764683693/2000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-564962843/5000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-1059612991/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (4009811/8388608) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (8158479/16777216) := rpow_mid 3 (by norm_num) rp58 rp59 h1 h2
  have hx3r : (3892932644892145243/256000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (249384989527862773/16384000000000000) := imul_nn (3892932644892145243/256000000000000000) (249384989527862773/16384000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (346035/131072) (347981/131072) hx3r (by norm_num)
  have hd3 := dtrig _ (2711/1024) (973/131072) (by norm_num) hx3
  have hc3r : (-8839015177/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-548022441/625000000) := cos_encl2 _ (2711/1024) (isub (-8839015177/10000000000) (-548022441/625000000) (imul_py (-1760761681/2000000000) (-2200891457/2500000000) pt57.1 hd3.1 (by norm_num)) (imul_px (-8801693/2500000000) (8801693/2500000000) pt57.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (4677189219/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (4808028297/10000000000) := sin_encl2 _ (2711/1024) (iadd (4677189219/10000000000) (4808028297/10000000000) (imul_nn (4742543419/10000000000) (4742674097/10000000000) pt57.2 hd3.1 (by norm_num)) (imul_nx (-326771/50000000) (326771/50000000) pt57.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-8839015177/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-548022441/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (4677189219/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (4808028297/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-4298264963/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-1047833639/2500000000) := imul_px (-4298264963/10000000000) (-1047833639/2500000000) hp3 hc3 (by norm_num)
  have hi3 : (2235727879/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (292257949/1250000000) := imul_nn (2235727879/10000000000) (292257949/1250000000) hp3 hs3 (by norm_num)
  have hS3 : (-276262891/5000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-367916091/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (1105802193/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (1278450601/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (1652535/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (6754889/16777216) := rpow_mid 4 (by norm_num) rp61 rp62 h1 h2
  have hx4r : (4912334068625027673/256000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (15734440998720853/819200000000000) := imul_nn (4912334068625027673/256000000000000000) (15734440998720853/819200000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (355215/1048576) (374897/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (713/2048) (9841/1048576) (by norm_num) hx4
  have hc4r : (9367641637/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (1886418203/2000000000) := cos_encl2 _ (713/2048) (isub (9367641637/10000000000) (1886418203/2000000000) (imul_nn (1879931867/2000000000) (9400073317/10000000000) pt60.1 hd4.1 (by norm_num)) (imul_px (-16008849/5000000000) (16008849/5000000000) pt60.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (25962277/78125000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (437470391/1250000000) := sin_encl2 _ (713/2048) (iadd (25962277/78125000) (437470391/1250000000) (imul_nn (3411392169/10000000000) (682308483/2000000000) pt60.2 hd4.1 (by norm_num)) (imul_px (-88220713/10000000000) (88220713/10000000000) pt60.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (9367641637/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (1886418203/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (25962277/78125000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (437470391/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (3690804403/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (3797574511/10000000000) := imul_nn (3690804403/10000000000) (3797574511/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (327328273/2500000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (11008471/78125000) := imul_nn (327328273/2500000000) (11008471/78125000) hp4 hs4 (by norm_num)
  have hS4 : (3138278621/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (171482921/500000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (483023057/2000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (2687534889/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (5689829/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (5834733/16777216) := rpow_mid 5 (by norm_num) rp64 rp65 h1 h2
  have hx5r : (11406086485413854529/512000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (36534240612274273/1638400000000000) := imul_nn (11406086485413854529/512000000000000000) (36534240612274273/1638400000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3594281/1048576) (3616727/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (3521/1024) (11223/1048576) (by norm_num) hx5
  have hc5r : (-1199229773/1250000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-238266711/250000000) := cos_encl2 _ (3521/1024) (isub (-1199229773/1250000000) (-238266711/250000000) (imul_py (-4781263587/5000000000) (-191239589/200000000) pt63.1 hd5.1 (by norm_num)) (imul_nx (-3131101/1000000000) (3131101/1000000000) pt63.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-756941793/2500000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-282290249/1000000000) := sin_encl2 _ (3521/1024) (iadd (-756941793/2500000000) (-282290249/1000000000) (imul_py (-2925418613/10000000000) (-2925251049/10000000000) pt63.2 hd5.1 (by norm_num)) (imul_nx (-102348559/10000000000) (102348559/10000000000) pt63.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-1199229773/1250000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-238266711/250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-756941793/2500000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-282290249/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-667303613/2000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-3232233147/10000000000) := imul_px (-667303613/2000000000) (-3232233147/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (-1052988353/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-957359817/10000000000) := imul_px (-1052988353/10000000000) (-957359817/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (-49559861/2500000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (197425273/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (340531733/2500000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (54067971/312500000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (5033839/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (1294191/4194304) := rpow_mid 6 (by norm_num) rp67 rp68 h1 h2
  have hx6r : (12698199358412606527/512000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (81345879902994103/3276800000000000) := imul_nn (12698199358412606527/512000000000000000) (81345879902994103/3276800000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (3120309/524288) (3132747/524288) hx6r (by norm_num)
  have hd6 := dtrig _ (12213/2048) (6219/524288) (by norm_num) hx6
  have hc6r : (4727501849/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4765127231/5000000000) := cos_encl2 _ (12213/2048) (isub (4727501849/5000000000) (4765127231/5000000000) (imul_nn (9492295159/10000000000) (9492963001/10000000000) pt66.1 hd6.1 (by norm_num)) (imul_nx (-37291461/10000000000) (37291461/10000000000) pt66.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-3256431477/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-189437689/625000000) := sin_encl2 _ (12213/2048) (iadd (-3256431477/10000000000) (-189437689/625000000) (imul_py (-3143827837/10000000000) (-392950833/1250000000) pt66.2 hd6.1 (by norm_num)) (imul_px (-2815091/250000000) (2815091/250000000) pt66.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (4727501849/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (4765127231/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-3256431477/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-189437689/625000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (1418440531/5000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (367580937/1250000000) := imul_nn (1418440531/5000000000) (367580937/1250000000) hp6 hc6 (by norm_num)
  have hi6 : (-40192073/400000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-909422709/10000000000) := imul_px (-40192073/400000000) (-909422709/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (1319320809/5000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (3138072769/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (357325107/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (820752363/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (2269287/8388608) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (4678693/16777216) := rpow_mid 7 (by norm_num) rp70 rp71 h1 h2
  have hx7r : (13790665226348383973/512000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (110430400958939577/4096000000000000) := imul_nn (13790665226348383973/512000000000000000) (110430400958939577/4096000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (1889609/1048576) (1916599/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (3717/2048) (13495/1048576) (by norm_num) hx7
  have hc7r : (-101686007/400000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1146093277/5000000000) := cos_encl2 _ (3717/2048) (isub (-101686007/400000000) (-1146093277/5000000000) (imul_py (-120863423/500000000) (-2417068269/10000000000) pt69.1 hd7.1 (by norm_num)) (imul_px (-24976343/2000000000) (24976343/2000000000) pt69.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (4835764959/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (1946910643/2000000000) := sin_encl2 _ (3717/2048) (iadd (4835764959/5000000000) (1946910643/2000000000) (imul_nn (2425659941/2500000000) (9703443369/10000000000) pt69.2 hd7.1 (by norm_num)) (imul_nx (-15554923/5000000000) (15554923/5000000000) pt69.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-101686007/400000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-1146093277/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (4835764959/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (1946910643/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-708934083/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-124016503/2000000000) := imul_px (-708934083/10000000000) (-124016503/2000000000) hp7 hc7 (by norm_num)
  have hi7 : (1308171577/5000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (2714692711/10000000000) := imul_nn (1308171577/5000000000) (2714692711/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (385941507/2000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (1258995127/5000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (2973668261/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (1767722537/5000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (4149121/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (2143075/8388608) := rpow_mid 8 (by norm_num) rp73 rp74 h1 h2
  have hx8r : (14737002205878371387/512000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (472033229961525029/16384000000000000) := imul_nn (14737002205878371387/512000000000000000) (472033229961525029/16384000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (3827553/1048576) (3856543/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (469/128) (14495/1048576) (by norm_num) hx8
  have hc8r : (-8734875517/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8596082829/10000000000) := cos_encl2 _ (469/128) (isub (-8734875517/10000000000) (-8596082829/10000000000) (imul_py (-2166473291/2500000000) (-4332532591/5000000000) pt72.1 hd8.1 (by norm_num)) (imul_nx (-68982353/10000000000) (68982353/10000000000) pt72.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-2555006529/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4869950157/10000000000) := sin_encl2 _ (469/128) (iadd (-2555006529/5000000000) (-4869950157/10000000000) (imul_py (-4990220003/10000000000) (-1247435803/2500000000) pt72.2 hd8.1 (by norm_num)) (imul_nx (-23958611/2000000000) (23958611/2000000000) pt72.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-8734875517/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-8596082829/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-2555006529/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-4869950157/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-2231537503/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-2125870453/10000000000) := imul_px (-2231537503/10000000000) (-2125870453/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (-1305477767/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-240874439/2000000000) := imul_px (-1305477767/10000000000) (-240874439/2000000000) hp8 hs8 (by norm_num)
  have hS8 : (-18864373/625000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (392119801/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (834095247/5000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (2331072879/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (3833433/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (991833/4194304) := rpow_mid 9 (by norm_num) rp76 rp77 h1 h2
  have hx9r : (3892932644893789427/128000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (498769979055524197/16384000000000000) := imul_nn (3892932644893789427/128000000000000000) (498769979055524197/16384000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (173041/32768) (173999/32768) hx9r (by norm_num)
  have hd9 := dtrig _ (10845/2048) (479/32768) (by norm_num) hx9
  have hc9r : (1345716563/2500000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (1125503237/2000000000) := cos_encl2 _ (10845/2048) (isub (1345716563/2500000000) (1125503237/2000000000) (imul_nn (550489711/1000000000) (5505485327/10000000000) pt75.1 hd9.1 (by norm_num)) (imul_nx (-61015429/5000000000) (61015429/5000000000) pt75.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-1053563791/1250000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-206666523/250000000) := sin_encl2 _ (10845/2048) (iadd (-1053563791/1250000000) (-206666523/250000000) (imul_py (-260875987/312500000) (-521696229/625000000) pt75.2 hd9.1 (by norm_num)) (imul_px (-10059843/1250000000) (10059843/1250000000) pt75.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (1345716563/2500000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (1125503237/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-1053563791/1250000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-206666523/250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (76870833/625000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (1330746713/10000000000) := imul_nn (76870833/625000000) (1330746713/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (-6228443/31250000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-1888852761/10000000000) := imul_px (-6228443/31250000) (-1888852761/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (2900323/31250000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (861433257/5000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-162455633/5000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (221110059/5000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (1785725/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (231393/1048576) := rpow_mid 10 (by norm_num) rp79 rp80 h1 h2
  have hx10r : (1631842055404217057/51200000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (261343408054925463/8192000000000000) := imul_nn (1631842055404217057/51200000000000000) (261343408054925463/8192000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (478135/1048576) (510025/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (965/2048) (15945/1048576) (by norm_num) hx10
  have hc10r : (4420110887/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (2244827433/2500000000) := cos_encl2 _ (965/2048) (isub (4420110887/5000000000) (2244827433/2500000000) (imul_nn (1781850133/2000000000) (8910280841/10000000000) pt78.1 hd10.1 (by norm_num)) (imul_px (-69028891/10000000000) (69028891/10000000000) pt78.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (550433033/1250000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1168743643/2500000000) := sin_encl2 _ (965/2048) (iadd (550433033/1250000000) (1168743643/2500000000) (imul_nn (2269478499/5000000000) (2269740919/5000000000) pt78.2 hd10.1 (by norm_num)) (imul_px (-67746367/5000000000) (67746367/5000000000) pt78.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (4420110887/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (2244827433/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (550433033/1250000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (1168743643/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (940931143/5000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (396299251/2000000000) := imul_nn (940931143/5000000000) (396299251/2000000000) hp10 hc10 (by norm_num)
  have hi10 : (234346873/2500000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (1031643287/10000000000) := imul_nn (234346873/2500000000) (1031643287/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (1404982823/5000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (3704362769/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (306238113/5000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (294772681/2000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (837479/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (3477813/16777216) := rpow_mid 11 (by norm_num) rp82 rp83 h1 h2
  have hx11r : (8496941899157707379/256000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (544322226925432701/16384000000000000) := imul_nn (8496941899157707379/256000000000000000) (544322226925432701/16384000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (1861389/1048576) (1894643/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (917/512) (16627/1048576) (by norm_num) hx11
  have hc11r : (-2339174261/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1014711861/5000000000) := cos_encl2 _ (917/512) (isub (-2339174261/10000000000) (-1014711861/5000000000) (imul_py (-136527269/625000000) (-2184161679/10000000000) pt81.1 hd11.1 (by norm_num)) (imul_px (-154737957/10000000000) (154737957/10000000000) pt81.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (486131541/500000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (9793133731/10000000000) := sin_encl2 _ (917/512) (iadd (486131541/500000000) (9793133731/10000000000) (imul_nn (1951453773/2000000000) (4879247843/5000000000) pt81.2 hd11.1 (by norm_num)) (imul_nx (-6927609/2000000000) (6927609/2000000000) pt81.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-2339174261/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-1014711861/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (486131541/500000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (9793133731/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-242448171/5000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-405216157/10000000000) := imul_px (-242448171/5000000000) (-405216157/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (970661537/5000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (507513997/2500000000) := imul_nn (970661537/5000000000) (507513997/2500000000) hp11 hs11 (by norm_num)
  have hS11 : (290633663/1250000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (824786653/2500000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (25537993/100000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (3503919393/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (3159691/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (3284789/16777216) := rpow_mid 12 (by norm_num) rp85 rp86 h1 h2
  have hx12r : (17610533427040915481/512000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (564073809502078711/16384000000000000) := imul_nn (17610533427040915481/512000000000000000) (564073809502078711/16384000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (1562191/524288) (1579441/524288) hx12r (by norm_num)
  have hd12 := dtrig _ (767/256) (8625/524288) (by norm_num) hx12
  have hc12r : (-9918188439/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-49345733/50000000) := cos_encl2 _ (767/256) (isub (-9918188439/10000000000) (-49345733/50000000) (imul_py (-197886739/200000000) (-9892998089/10000000000) pt84.1 hd12.1 (by norm_num)) (imul_px (-23851489/10000000000) (23851489/10000000000) pt84.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (1286894037/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (201578921/1250000000) := sin_encl2 _ (767/256) (iadd (1286894037/10000000000) (201578921/1250000000) (imul_nn (1449664607/10000000000) (724930399/5000000000) pt84.2 hd12.1 (by norm_num)) (imul_nx (-16277057/1000000000) (16277057/1000000000) pt84.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-9918188439/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-49345733/50000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (1286894037/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (201578921/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-970934519/5000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-46466967/250000000) := imul_px (-970934519/5000000000) (-46466967/250000000) hp12 hc12 (by norm_num)
  have hi12 : (242363661/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (31573497/1000000000) := imul_nn (242363661/10000000000) (31573497/1000000000) hp12 hs12 (by norm_num)
  have hS12 : (191600133/5000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (360116983/2500000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (2796162961/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (3819654363/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (2994255/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (3116699/16777216) := rpow_mid 13 (by norm_num) rp88 rp89 h1 h2
  have hx13r : (18177796096323265113/512000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (58224350414397161/1638400000000000) := imul_nn (18177796096323265113/512000000000000000) (58224350414397161/1638400000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (535767/131072) (540201/131072) hx13r (by norm_num)
  have hd13 := dtrig _ (4203/1024) (2217/131072) (by norm_num) hx13
  have hc13r : (-1170052963/2000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-348235267/625000000) := cos_encl2 _ (4203/1024) (isub (-1170052963/2000000000) (-348235267/625000000) (imul_py (-713927881/1250000000) (-5710606039/10000000000) pt87.1 hd13.1 (by norm_num)) (imul_nx (-138841767/10000000000) (138841767/10000000000) pt87.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-8305115741/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8110731309/10000000000) := sin_encl2 _ (4203/1024) (iadd (-8305115741/10000000000) (-8110731309/10000000000) (imul_py (-8208510631/10000000000) (-8207336419/10000000000) pt87.2 hd13.1 (by norm_num)) (imul_nx (-9660511/1000000000) (9660511/1000000000) pt87.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-1170052963/2000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-348235267/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-8305115741/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-8110731309/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-217360431/2000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-497200579/5000000000) := imul_px (-217360431/2000000000) (-497200579/5000000000) hp13 hc13 (by norm_num)
  have hi13 : (-771419583/5000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-361883607/2500000000) := imul_px (-771419583/5000000000) (-361883607/2500000000) hp13 hs13 (by norm_num)
  have hS13 : (-703601889/10000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (223033387/5000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (250664759/2000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (474423987/2000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have e1 := imul_nx (-76667727/5000000000) (4837263/200000000) hM hS13 (by norm_num)
  have e2 := imul_nn (4337063347/2500000000) (32865675369/10000000000) hT hI13 (by norm_num)
  have e3 := icmul (-2825685603/2000000000) (-6463607527/5000000000) (((13:ℕ)):ℝ) (by positivity) hr13 (by norm_num)
  have hPR : (3066489919/10000000000) ≤ PRe 13 σ t ∧ PRe 13 σ t ≤ (4036064693/2000000000) := iadd (3066489919/10000000000) (4036064693/2000000000) (iadd (8597458967/5000000000) (33107538519/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-974839043/1000000000) (3090123221/5000000000) hT hS13 (by norm_num)
  have f2 := imul_py (-203854057/2500000000) (-41124687/1000000000) hM hI13 (by norm_num)
  have f3 := icmul (-10028454579/5000000000) (-4704486891/2500000000) (((13:ℕ)):ℝ) (by positivity) hi13 (by norm_num)
  have hPI : (2370201001/2500000000) ≤ PIm 13 σ t ∧ PIm 13 σ t ≤ (6763142957/2500000000) := isub (2370201001/2500000000) (6763142957/2500000000) (isub (-233428589/250000000) (699566267/1000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (21/32) ≤ σ ∧ σ ≤ (43/64) := ⟨h1, h2⟩
  have h2s : (5/16) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (11/32) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (326287879/10000000000) (373588241/10000000000) hM hr13 (by norm_num)
  have u2 := imul_px (-1336000407/625000000) (-20036477521/10000000000) hT hi13 (by norm_num)
  have hY := iadd (-21049718633/10000000000) (-61446529/31250000) u1 u2 (by norm_num)
  have v1 := imul_px (-15057622631/10000000000) (-13764298841/10000000000) hT hr13 (by norm_num)
  have v2 := imul_nx (237486117/5000000000) (132587741/2500000000) hM hi13 (by norm_num)
  have hYI := isub (-3117594719/2000000000) (-569570843/400000000) v1 v2 (by norm_num)
  have hm := imul_py (-2309570313/10000000000) (-269165039/1250000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-120119650513/625000000) (-1918106727599/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (21627807617/5000000000) (23813247681/5000000000) hT h2s (by norm_num)
  have g1 := imul_nx (190736755109/10000000000) (208874072057/10000000000) hw hr13 (by norm_num)
  have g2 := imul_px (-7348002239/10000000000) (-250455969/400000000) hwi hi13 (by norm_num)
  have hZ := iadd (18338875287/1000000000) (3165823013/156250000) g1 g2 (by norm_num)
  have g3 := imul_px (-258802889/500000000) (-4301343387/10000000000) hwi hr13 (by norm_num)
  have g4 := imul_nx (277652552477/10000000000) (296520482269/10000000000) hw hi13 (by norm_num)
  have hZI := isub (-301696540049/10000000000) (-35244236983/1250000000) g3 g4 (by norm_num)
  have hPR2 : (14073503487/10000000000) ≤ PRe2 13 σ t ∧ PRe2 13 σ t ≤ (32003981967/10000000000) := PRe2_encl 13 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (14666487361/10000000000) ≤ PIm2 13 σ t ∧ PIm2 13 σ t ≤ (16519580929/5000000000) := PIm2_encl 13 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (14073503487/10000000000)^2 ≤ PRe2 13 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (14666487361/10000000000)^2 ≤ PIm2 13 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 13 σ t (21/32) (43/64) (28375/2048) (3116699/16777216) (14073503487/10000000000) (14666487361/10000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp13.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile2 (σ t : ℝ) (h1 : (21/32) ≤ σ) (h2 : σ ≤ (43/64)) (h3 : (28375/2048) ≤ t) (h4 : t ≤ (14201/1024)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (28375/2048) ≤ t ∧ t ≤ (14201/1024) := ⟨h3, h4⟩
  have hM : (-11/32) ≤ σ - 1 ∧ σ - 1 ≤ (-21/64) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (10530895/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5322787/8388608) := rpow_mid 2 (by norm_num) rp55 rp56 h1 h2
  have hx2r : (78672204993448089/8192000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (4921691555572201817/512000000000000000) := imul_nn (78672204993448089/8192000000000000) (4921691555572201817/512000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (3481187/1048576) (3491229/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (6809/2048) (5021/1048576) (by norm_num) hx2
  have hc2r : (-1968306579/2000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-982398151/1000000000) := cos_encl2 _ (6809/2048) (isub (-1968306579/2000000000) (-982398151/1000000000) (imul_py (-9832813567/10000000000) (-4916350419/5000000000) pt90.1 hd2.1 (by norm_num)) (imul_nx (-272479/312500000) (272479/312500000) pt90.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-467002761/2500000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1773823301/10000000000) := sin_encl2 _ (6809/2048) (iadd (-467002761/2500000000) (-1773823301/10000000000) (imul_py (-1820927611/10000000000) (-910453367/5000000000) pt90.2 hd2.1 (by norm_num)) (imul_nx (-47083433/10000000000) (47083433/10000000000) pt90.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-1968306579/2000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-982398151/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-467002761/2500000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-1773823301/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-1561176281/2500000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-1233283493/2000000000) := imul_px (-1561176281/2500000000) (-1233283493/2000000000) hp2 hc2 (by norm_num)
  have hi2 : (-237060187/2000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-1113411601/10000000000) := imul_px (-237060187/2000000000) (-1113411601/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (938823719/2500000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (766716507/2000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-237060187/2000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-1113411601/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (4009811/8388608) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (8158479/16777216) := rpow_mid 3 (by norm_num) rp58 rp59 h1 h2
  have hx3r : (124692494763724703/8192000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (15601393111388454799/1024000000000000000) := imul_nn (124692494763724703/8192000000000000) (15601393111388454799/1024000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (2783813/1048576) (2799035/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (1363/512) (7611/1048576) (by norm_num) hx3
  have hc3r : (-1781163747/2000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4419307929/5000000000) := cos_encl2 _ (1363/512) (isub (-1781163747/2000000000) (-4419307929/5000000000) (imul_py (-2218083539/2500000000) (-8872100437/10000000000) pt91.1 hd3.1 (by norm_num)) (imul_px (-33484579/10000000000) (33484579/10000000000) pt91.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (4548687237/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (4677606933/10000000000) := sin_encl2 _ (1363/512) (iadd (4548687237/10000000000) (4677606933/10000000000) (imul_nn (4613086323/10000000000) (4613207847/10000000000) pt91.2 hd3.1 (by norm_num)) (imul_nx (-32199543/5000000000) (32199543/5000000000) pt91.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-1781163747/2000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-4419307929/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (4548687237/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (4677606933/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-2165375207/5000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-211245889/500000000) := imul_px (-2165375207/5000000000) (-211245889/500000000) hp3 hc3 (by norm_num)
  have hi3 : (543575767/2500000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (568660467/2500000000) := imul_nn (543575767/2500000000) (568660467/2500000000) hp3 hs3 (by norm_num)
  have hS3 : (-287727769/5000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-78267049/2000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (989002133/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (1161230267/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (1652535/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (6754889/16777216) := rpow_mid 4 (by norm_num) rp61 rp62 h1 h2
  have hx4r : (157344409987001733/8192000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (984338311113809839/51200000000000000) := imul_nn (157344409987001733/8192000000000000) (984338311113809839/51200000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (187445/524288) (197067/524288) hx4r (by norm_num)
  have hd4 := dtrig _ (751/2048) (4811/524288) (by norm_num) hx4
  have hc4r : (930186557/1000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9368058961/10000000000) := cos_encl2 _ (751/2048) (isub (930186557/1000000000) (9368058961/10000000000) (imul_nn (9334765751/10000000000) (466757939/500000000) pt92.1 hd4.1 (by norm_num)) (imul_px (-32900181/10000000000) (32900181/10000000000) pt92.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (437443481/1250000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (1835511191/5000000000) := sin_encl2 _ (751/2048) (iadd (437443481/1250000000) (1835511191/5000000000) (imul_nn (3585209639/10000000000) (3585360591/10000000000) pt92.2 hd4.1 (by norm_num)) (imul_px (-85661791/10000000000) (85661791/10000000000) pt92.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (930186557/1000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (9368058961/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (437443481/1250000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (1835511191/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (1832444479/5000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (3771793749/10000000000) := imul_nn (1832444479/5000000000) (3771793749/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (1378804517/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (739018581/5000000000) := imul_nn (1378804517/10000000000) (739018581/5000000000) hp4 hs4 (by norm_num)
  have hS4 : (154471671/500000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (422557313/1250000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (47356133/200000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (2639267429/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (5689829/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (5834733/16777216) := rpow_mid 5 (by norm_num) rp64 rp65 h1 h2
  have hx5r : (365342406122328909/16384000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (2285562779448929299/102400000000000000) := imul_nn (365342406122328909/16384000000000000) (2285562779448929299/102400000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3616719/1048576) (3639345/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (3543/1024) (11313/1048576) (by norm_num) hx5
  have hc5r : (-9531245551/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9463150443/10000000000) := cos_encl2 _ (3543/1024) (isub (-9531245551/10000000000) (-9463150443/10000000000) (imul_py (-1187184297/1250000000) (-4748460809/5000000000) pt93.1 hd5.1 (by norm_num)) (imul_nx (-1350847/400000000) (1350847/400000000) pt93.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-3232640067/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-378440369/1250000000) := sin_encl2 _ (3543/1024) (iadd (-3232640067/10000000000) (-378440369/1250000000) (imul_py (-3130172599/10000000000) (-156499521/500000000) pt93.2 hd5.1 (by norm_num)) (imul_nx (-25616867/2500000000) (25616867/2500000000) pt93.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-9531245551/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-9463150443/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-3232640067/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-378440369/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-132589991/400000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-1604667539/5000000000) := imul_px (-132589991/400000000) (-1604667539/5000000000) hp5 hc5 (by norm_num)
  have hi5 : (-140529809/1250000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-1026754849/10000000000) := imul_px (-140529809/1250000000) (-1026754849/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (-45063271/2000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (85561713/5000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (621784089/5000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (80625629/500000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (5033839/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (1294191/4194304) := rpow_mid 6 (by norm_num) rp67 rp68 h1 h2
  have hx6r : (406729399514556467/16384000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (5088955244504049589/204800000000000000) := imul_nn (406729399514556467/16384000000000000) (5088955244504049589/204800000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (783125/131072) (786283/131072) hx6r (by norm_num)
  have hd6 := dtrig _ (12261/2048) (1579/131072) (by norm_num) hx6
  have hc6r : (9528155883/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4799607581/5000000000) := cos_encl2 _ (12261/2048) (isub (9528155883/10000000000) (4799607581/5000000000) (imul_nn (382533541/400000000) (239100813/250000000) pt94.1 hd6.1 (by norm_num)) (imul_nx (-17591321/5000000000) (17591321/5000000000) pt94.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-23716481/78125000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-561013081/2000000000) := sin_encl2 _ (12261/2048) (iadd (-23716481/78125000) (-561013081/2000000000) (imul_py (-2920493447/10000000000) (-1460140763/5000000000) pt94.2 hd6.1 (by norm_num)) (imul_px (-115216121/10000000000) (115216121/10000000000) pt94.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (9528155883/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (4799607581/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-23716481/78125000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-561013081/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (1429414829/5000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (2961925953/10000000000) := imul_nn (1429414829/5000000000) (2961925953/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (-936696053/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-105204043/1250000000) := imul_px (-936696053/10000000000) (-105204043/1250000000) hp6 hs6 (by norm_num)
  have hS6 : (2633513303/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (3133049379/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (2454977/80000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (192720059/2500000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (2269287/8388608) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (4678693/16777216) := rpow_mid 7 (by norm_num) rp70 rp71 h1 h2
  have hx7r : (441721603835344033/16384000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (6908467506686788251/256000000000000000) := imul_nn (441721603835344033/16384000000000000) (6908467506686788251/256000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (958295/524288) (971945/524288) hx7r (by norm_num)
  have hd7 := dtrig _ (1885/1024) (6825/524288) (by norm_num) hx7
  have hc7r : (-1396502533/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-127092999/500000000) := cos_encl2 _ (1885/1024) (isub (-1396502533/5000000000) (-127092999/500000000) (imul_py (-1333772767/5000000000) (-333414939/1250000000) pt95.1 hd7.1 (by norm_num)) (imul_px (-31364883/2500000000) (31364883/2500000000) pt95.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (4801051601/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (967237017/1000000000) := sin_encl2 _ (1885/1024) (iadd (4801051601/5000000000) (967237017/1000000000) (imul_nn (2409207097/2500000000) (1204705623/1250000000) pt95.2 hd7.1 (by norm_num)) (imul_nx (-17362593/5000000000) (17362593/5000000000) pt95.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-1396502533/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-127092999/500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (4801051601/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (967237017/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-389445223/5000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-687624193/10000000000) := imul_px (-389445223/5000000000) (-687624193/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (324695229/1250000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (674337903/2500000000) := imul_nn (324695229/1250000000) (674337903/2500000000) hp7 hs7 (by norm_num)
  have hS7 : (1854622857/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (1222712593/5000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (2904433957/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (433528981/1250000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (4149121/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (2143075/8388608) := rpow_mid 8 (by norm_num) rp73 rp74 h1 h2
  have hx8r : (472033229961110527/16384000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (29530149333408004127/1024000000000000000) := imul_nn (472033229961110527/16384000000000000) (29530149333408004127/1024000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (1928075/524288) (1942645/524288) hx8r (by norm_num)
  have hd8 := dtrig _ (945/256) (7285/524288) (by norm_num) hx8
  have hc8r : (-8598824871/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4226395401/5000000000) := cos_encl2 _ (945/256) (isub (-8598824871/10000000000) (-4226395401/5000000000) (imul_py (-8526219381/10000000000) (-2131349073/2500000000) pt96.1 hd8.1 (by norm_num)) (imul_nx (-7260549/1000000000) (7260549/1000000000) pt96.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-2671877589/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-5106306519/10000000000) := sin_encl2 _ (945/256) (iadd (-2671877589/5000000000) (-5106306519/10000000000) (imul_py (-5225283063/10000000000) (-2612389317/5000000000) pt96.2 hd8.1 (by norm_num)) (imul_nx (-23694423/2000000000) (23694423/2000000000) pt96.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-8598824871/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-4226395401/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-2671877589/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-5106306519/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-54919501/250000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-522608337/2500000000) := imul_px (-54919501/250000000) (-522608337/2500000000) hp8 hc8 (by norm_num)
  have hi8 : (-682596453/5000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-5051299/40000000) := imul_px (-682596453/5000000000) (-5051299/40000000) hp8 hs8 (by norm_num)
  have hS8 : (-342157183/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (177495919/5000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (1539241051/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (1102703549/5000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (3833433/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (991833/4194304) := rpow_mid 9 (by norm_num) rp76 rp77 h1 h2
  have hx9r : (124692494763777367/4096000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (31202786222764313311/1024000000000000000) := imul_nn (124692494763777367/4096000000000000) (31202786222764313311/1024000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (2783813/524288) (2799035/524288) hx9r (by norm_num)
  have hd9 := dtrig _ (1363/256) (7611/524288) (by norm_num) hx9
  have hc9r : (140605573/250000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (5862497221/10000000000) := cos_encl2 _ (1363/256) (isub (140605573/250000000) (5862497221/10000000000) (imul_nn (5743057467/10000000000) (2871831337/5000000000) pt97.1 hd9.1 (by norm_num)) (imul_nx (-118834547/10000000000) (118834547/10000000000) pt97.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-8269364087/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8101741979/10000000000) := sin_encl2 _ (1363/256) (iadd (-8269364087/10000000000) (-8101741979/10000000000) (imul_py (-8185984309/10000000000) (-8185121757/10000000000) pt97.2 hd9.1 (by norm_num)) (imul_px (-41689889/5000000000) (41689889/5000000000) pt97.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (140605573/250000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (5862497221/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-8269364087/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-8101741979/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (1285081013/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (1386313011/10000000000) := imul_nn (1285081013/10000000000) (1386313011/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (-30554191/156250000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-462792591/2500000000) := imul_px (-30554191/156250000) (-462792591/2500000000) hp9 hs9 (by norm_num)
  have hS9 : (94292383/1000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (1741304849/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-416227173/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (177118367/5000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (1785725/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (231393/1048576) := rpow_mid 10 (by norm_num) rp79 rp80 h1 h2
  have hx10r : (52268681610943597/1638400000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (16349505452810557269/512000000000000000) := imul_nn (52268681610943597/1638400000000000) (16349505452810557269/512000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (31865/65536) (33863/65536) hx10r (by norm_num)
  have hd10 := dtrig _ (1027/2048) (999/65536) (by norm_num) hx10
  have hc10r : (869449733/1000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (8842070629/10000000000) := cos_encl2 _ (1027/2048) (isub (869449733/1000000000) (8842070629/10000000000) (imul_nn (2191943647/2500000000) (8768793371/10000000000) pt98.1 hd10.1 (by norm_num)) (imul_px (-36638629/5000000000) (36638629/5000000000) pt98.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (233643979/500000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (247038641/500000000) := sin_encl2 _ (1027/2048) (iadd (233643979/500000000) (247038641/500000000) (imul_nn (1201636737/2500000000) (1201776363/2500000000) pt98.2 hd10.1 (by norm_num)) (imul_px (-16708421/1250000000) (16708421/1250000000) pt98.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (869449733/1000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (8842070629/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (233643979/500000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (247038641/500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (1850841193/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (975605607/5000000000) := imul_nn (1850841193/10000000000) (975605607/5000000000) hp10 hc10 (by norm_num)
  have hi10 : (12434241/125000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (1090297933/10000000000) := imul_nn (12434241/125000000) (1090297933/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (2793765023/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (3692516063/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (578512107/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (1444534667/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (837479/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (3477813/16777216) := rpow_mid 11 (by norm_num) rp82 rp83 h1 h2
  have hx11r : (272161113462508759/8192000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (34052510769022333863/1024000000000000000) := imul_nn (272161113462508759/8192000000000000) (34052510769022333863/1024000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (236829/131072) (240995/131072) hx11r (by norm_num)
  have hd11 := dtrig _ (3733/2048) (2083/131072) (by norm_num) hx11
  have hc11r : (-2646904651/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2338784677/10000000000) := cos_encl2 _ (3733/2048) (isub (-2646904651/10000000000) (-2338784677/10000000000) (imul_py (-2493002071/10000000000) (-2492687257/10000000000) pt99.1 hd11.1 (by norm_num)) (imul_px (-7695129/500000000) (7695129/500000000) pt99.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (602713797/625000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (2430970347/2500000000) := sin_encl2 _ (3733/2048) (iadd (602713797/625000000) (2430970347/2500000000) (imul_nn (9683039613/10000000000) (9684262527/10000000000) pt99.2 hd11.1 (by norm_num)) (imul_nx (-39618861/10000000000) (39618861/10000000000) pt99.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-2646904651/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-2338784677/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (602713797/625000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (2430970347/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-274343473/5000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-46698643/1000000000) := imul_px (-274343473/5000000000) (-46698643/1000000000) hp11 hc11 (by norm_num)
  have hi11 : (481376789/2500000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (1007850203/5000000000) := imul_nn (481376789/2500000000) (1007850203/5000000000) hp11 hs11 (by norm_num)
  have hS11 : (2245078077/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (3225529633/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (2504019263/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (3460235073/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (3159691/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (3284789/16777216) := rpow_mid 12 (by norm_num) rp85 rp86 h1 h2
  have hx12r : (564073809501663301/16384000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (35288159333652069493/1024000000000000000) := imul_nn (564073809501663301/16384000000000000) (35288159333652069493/1024000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (3158733/1048576) (3193139/1048576) hx12r (by norm_num)
  have hd12 := dtrig _ (6203/2048) (17203/1048576) (by norm_num) hx12
  have hc12r : (-9954930387/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2479166177/2500000000) := cos_encl2 _ (6203/2048) (isub (-9954930387/10000000000) (-2479166177/2500000000) (imul_py (-993646617/1000000000) (-397405157/400000000) pt100.1 hd12.1 (by norm_num)) (imul_px (-18464217/10000000000) (18464217/10000000000) pt100.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (481140667/5000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (161058663/1250000000) := sin_encl2 _ (6203/2048) (iadd (481140667/5000000000) (161058663/1250000000) (imul_nn (1125299587/10000000000) (1125451051/10000000000) pt100.2 hd12.1 (by norm_num)) (imul_nx (-163018253/10000000000) (163018253/10000000000) pt100.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-9954930387/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-2479166177/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (481140667/5000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (161058663/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-389812539/2000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-58363371/312500000) := imul_px (-389812539/2000000000) (-58363371/312500000) hp12 hc12 (by norm_num)
  have hi12 : (90614309/5000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (252267707/10000000000) := imul_nn (90614309/5000000000) (252267707/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (148007691/5000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (1357901761/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (2685247881/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (185625139/500000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (2994255/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (3116699/16777216) := rpow_mid 13 (by norm_num) rp88 rp89 h1 h2
  have hx13r : (582243504143555973/16384000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (3642484582532396843/102400000000000000) := imul_nn (582243504143555973/16384000000000000) (3642484582532396843/102400000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (4321337/1048576) (4357063/1048576) hx13r (by norm_num)
  have hd13 := dtrig _ (8475/2048) (17863/1048576) (by norm_num) hx13
  have hc13r : (-2787355951/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-5287855653/10000000000) := cos_encl2 _ (8475/2048) (isub (-2787355951/5000000000) (-5287855653/10000000000) (imul_py (-5431677857/10000000000) (-2715444849/5000000000) pt101.1 hd13.1 (by norm_num)) (imul_nx (-28606809/2000000000) (28606809/2000000000) pt101.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-4244386511/5000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8302492167/10000000000) := sin_encl2 _ (8475/2048) (iadd (-4244386511/5000000000) (-8302492167/10000000000) (imul_py (-8396241759/10000000000) (-839502343/1000000000) pt101.2 hd13.1 (by norm_num)) (imul_nx (-92531263/10000000000) (92531263/10000000000) pt101.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-2787355951/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-5287855653/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-4244386511/5000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-8302492167/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-1035612763/10000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-23593289/250000000) := imul_px (-1035612763/10000000000) (-23593289/250000000) hp13 hc13 (by norm_num)
  have hi13 : (-157695713/1000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-1481758277/10000000000) := imul_px (-157695713/1000000000) (-1481758277/10000000000) hp13 hs13 (by norm_num)
  have hS13 : (-739597381/10000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (414170201/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (1108290751/10000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (2230744503/10000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (1424409/8388608) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (2968751/16777216) := rpow_mid 14 (by norm_num) rp103 rp104 h1 h2
  have hx14r : (7488325172780633/204800000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (4684656642234871819/128000000000000000) := imul_nn (7488325172780633/204800000000000) (4684656642234871819/128000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (674771/131072) (679341/131072) hx14r (by norm_num)
  have hd14 := dtrig _ (10579/2048) (2285/131072) (by norm_num) hx14
  have hc14r : (4220490227/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (4534630871/10000000000) := cos_encl2 _ (10579/2048) (isub (4220490227/10000000000) (4534630871/10000000000) (imul_nn (4377227921/10000000000) (4377893177/10000000000) pt102.1 hd14.1 (by norm_num)) (imul_nx (-78368847/5000000000) (78368847/5000000000) pt102.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-1813419289/2000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1114136143/1250000000) := sin_encl2 _ (10579/2048) (iadd (-1813419289/2000000000) (-1114136143/1250000000) (imul_py (-280961747/312500000) (-1797881937/2000000000) pt102.2 hd14.1 (by norm_num)) (imul_px (-76320541/10000000000) (76320541/10000000000) pt102.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (4220490227/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (4534630871/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-1813419289/2000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-1114136143/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (358325497/5000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (802409049/10000000000) := imul_nn (358325497/5000000000) (802409049/10000000000) hp14 hc14 (by norm_num)
  have hi14 : (-802217473/5000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-756733679/5000000000) := imul_px (-802217473/5000000000) (-756733679/5000000000) hp14 hs14 (by norm_num)
  have hS14 : (-22946387/10000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (4866317/40000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-99228839/2000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (143455429/2000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have e1 := imul_nx (-209099559/5000000000) (7887821/10000000000) hM hS14 (by norm_num)
  have e2 := imul_px (-1376121819/2000000000) (4973658563/5000000000) hT hI14 (by norm_num)
  have e3 := icmul (2508278479/2500000000) (5616863343/5000000000) (((14:ℕ)):ℝ) (by positivity) hr14 (by norm_num)
  have hPR : (2734305703/10000000000) ≤ PRe 14 σ t ∧ PRe 14 σ t ≤ (21188931633/10000000000) := iadd (2734305703/10000000000) (21188931633/10000000000) (iadd (-7298808213/10000000000) (9955204947/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-15911213/500000000) (3374344127/2000000000) hT hS14 (by norm_num)
  have f2 := imul_nx (-246564019/10000000000) (2664837/156250000) hM hI14 (by norm_num)
  have f3 := icmul (-5615522311/2500000000) (-5297135753/2500000000) (((14:ℕ)):ℝ) (by positivity) hi14 (by norm_num)
  have hPI : (646867787/312500000) ≤ PIm 14 σ t ∧ PIm 14 σ t ≤ (19790186949/5000000000) := isub (646867787/312500000) (19790186949/5000000000) (isub (-122193457/2500000000) (8559142327/5000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (21/32) ≤ σ ∧ σ ≤ (43/64) := ⟨h1, h2⟩
  have h2s : (5/16) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (11/32) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-275828111/10000000000) (-235151107/10000000000) hM hr14 (by norm_num)
  have u2 := imul_px (-22250567059/10000000000) (-4193812137/2000000000) hT hi14 (by norm_num)
  have hY := iadd (-2252639517/1000000000) (-1325263237/625000000) u1 u2 (by norm_num)
  have v1 := imul_nn (2482296381/2500000000) (11127940337/10000000000) hT hr14 (by norm_num)
  have v2 := imul_nx (124151619/2500000000) (551524513/10000000000) hM hi14 (by norm_num)
  have hYI := isub (9377661011/10000000000) (10631333861/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-2309570313/10000000000) (-269165039/1250000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-962784657479/5000000000) (-960879079103/5000000000) hm hsq (by norm_num)
  have hwi := imul_nn (10824203491/2500000000) (9534362793/2000000000) hT h2s (by norm_num)
  have g1 := imul_py (-3862735607/250000000) (-13772298943/1000000000) hw hr14 (by norm_num)
  have g2 := imul_px (-7648632427/10000000000) (-6552831463/10000000000) hwi hi14 (by norm_num)
  have hZ := iadd (-162158056707/10000000000) (-144275820893/10000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (775717619/2500000000) (3825229491/10000000000) hwi hr14 (by norm_num)
  have g4 := imul_nx (290851824241/10000000000) (308945069987/10000000000) hw hi14 (by norm_num)
  have hZI := isub (-305842199511/10000000000) (-1148106379/40000000) g3 g4 (by norm_num)
  have hPR2 : (1237118507/1000000000) ≤ PRe2 14 σ t ∧ PRe2 14 σ t ≤ (3159334457/1000000000) := PRe2_encl 14 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (1356361297/1000000000) ≤ PIm2 14 σ t ∧ PIm2 14 σ t ≤ (16591525879/5000000000) := PIm2_encl 14 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (1237118507/1000000000)^2 ≤ PRe2 14 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (1356361297/1000000000)^2 ≤ PIm2 14 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 14 σ t (21/32) (43/64) (14201/1024) (2968751/16777216) (1237118507/1000000000) (1356361297/1000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp14.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile3 (σ t : ℝ) (h1 : (43/64) ≤ σ) (h2 : σ ≤ (11/16)) (h3 : (7087/512) ≤ t) (h4 : t ≤ (28375/2048)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (7087/512) ≤ t ∧ t ≤ (28375/2048) := ⟨h3, h4⟩
  have hM : (-21/64) ≤ σ - 1 ∧ σ - 1 ≤ (-5/16) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (651091/1048576) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (2632725/4194304) := rpow_mid 2 (by norm_num) rp105 rp106 h1 h2
  have hx2r : (2456167034310866109/256000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (78672204993654659/8192000000000000) := imul_nn (2456167034310866109/256000000000000000) (78672204993654659/8192000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (1736031/524288) (1740961/524288) hx2r (by norm_num)
  have hd2 := dtrig _ (6791/2048) (2465/524288) (by norm_num) hx2
  have hc2r : (-2464148121/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4920087161/5000000000) := cos_encl2 _ (6791/2048) (isub (-2464148121/2500000000) (-4920087161/5000000000) (imul_py (-9848437829/10000000000) (-9848328977/10000000000) pt54.1 hd2.1 (by norm_num)) (imul_nx (-1630931/2000000000) (1630931/2000000000) pt54.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-1780740737/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1688114451/10000000000) := sin_encl2 _ (6791/2048) (iadd (-1780740737/10000000000) (-1688114451/10000000000) (imul_py (-86721859/500000000) (-216802251/1250000000) pt54.2 hd2.1 (by norm_num)) (imul_nx (-46303557/10000000000) (46303557/10000000000) pt54.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-2464148121/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-4920087161/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-1780740737/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-1688114451/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-3093444997/5000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-3055023641/5000000000) := imul_px (-3093444997/5000000000) (-3055023641/5000000000) hp2 hc2 (by norm_num)
  have hi2 : (-55887707/500000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-52409941/500000000) := imul_px (-55887707/500000000) (-52409941/500000000) hp2 hs2 (by norm_num)
  have hS2 : (1906555003/5000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (1944976359/5000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-55887707/500000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-52409941/500000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (3941567/8388608) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (8019627/16777216) := rpow_mid 3 (by norm_num) rp107 rp108 h1 h2
  have hx3r : (3892932644892145243/256000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (249384989527862773/16384000000000000) := imul_nn (3892932644892145243/256000000000000000) (249384989527862773/16384000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (346035/131072) (347981/131072) hx3r (by norm_num)
  have hd3 := dtrig _ (2711/1024) (973/131072) (by norm_num) hx3
  have hc3r : (-8839015177/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-548022441/625000000) := cos_encl2 _ (2711/1024) (isub (-8839015177/10000000000) (-548022441/625000000) (imul_py (-1760761681/2000000000) (-2200891457/2500000000) pt57.1 hd3.1 (by norm_num)) (imul_px (-8801693/2500000000) (8801693/2500000000) pt57.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (4677189219/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (4808028297/10000000000) := sin_encl2 _ (2711/1024) (iadd (4677189219/10000000000) (4808028297/10000000000) (imul_nn (4742543419/10000000000) (4742674097/10000000000) pt57.2 hd3.1 (by norm_num)) (imul_nx (-326771/50000000) (326771/50000000) pt57.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-8839015177/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-548022441/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (4677189219/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (4808028297/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-1056277823/2500000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-4120001161/10000000000) := imul_px (-1056277823/2500000000) (-4120001161/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (1098838727/5000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (287283909/1250000000) := imul_nn (1098838727/5000000000) (287283909/1250000000) hp3 hs3 (by norm_num)
  have hS3 : (-206000643/5000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-230048443/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (539961657/5000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (312518113/2500000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (6468499/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (6610145/16777216) := rpow_mid 4 (by norm_num) rp109 rp110 h1 h2
  have hx4r : (4912334068625027673/256000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (15734440998720853/819200000000000) := imul_nn (4912334068625027673/256000000000000000) (15734440998720853/819200000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (355215/1048576) (374897/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (713/2048) (9841/1048576) (by norm_num) hx4
  have hc4r : (9367641637/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (1886418203/2000000000) := cos_encl2 _ (713/2048) (isub (9367641637/10000000000) (1886418203/2000000000) (imul_nn (1879931867/2000000000) (9400073317/10000000000) pt60.1 hd4.1 (by norm_num)) (imul_px (-16008849/5000000000) (16008849/5000000000) pt60.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (25962277/78125000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (437470391/1250000000) := sin_encl2 _ (713/2048) (iadd (25962277/78125000) (437470391/1250000000) (imul_nn (3411392169/10000000000) (682308483/2000000000) pt60.2 hd4.1 (by norm_num)) (imul_px (-88220713/10000000000) (88220713/10000000000) pt60.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (9367641637/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (1886418203/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (25962277/78125000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (437470391/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (3611718449/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (3716199951/10000000000) := imul_nn (3611718449/10000000000) (3716199951/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (256251469/2000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (68944519/500000000) := imul_nn (256251469/2000000000) (68944519/500000000) hp4 hs4 (by norm_num)
  have hS4 : (3199717163/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (871537877/2500000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (2361180659/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (164310177/625000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (5548529/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (2844917/8388608) := rpow_mid 5 (by norm_num) rp111 rp112 h1 h2
  have hx5r : (11406086485413854529/512000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (36534240612274273/1638400000000000) := imul_nn (11406086485413854529/512000000000000000) (36534240612274273/1638400000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3594281/1048576) (3616727/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (3521/1024) (11223/1048576) (by norm_num) hx5
  have hc5r : (-1199229773/1250000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-238266711/250000000) := cos_encl2 _ (3521/1024) (isub (-1199229773/1250000000) (-238266711/250000000) (imul_py (-4781263587/5000000000) (-191239589/200000000) pt63.1 hd5.1 (by norm_num)) (imul_nx (-3131101/1000000000) (3131101/1000000000) pt63.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-756941793/2500000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-282290249/1000000000) := sin_encl2 _ (3521/1024) (iadd (-756941793/2500000000) (-282290249/1000000000) (imul_py (-2925418613/10000000000) (-2925251049/10000000000) pt63.2 hd5.1 (by norm_num)) (imul_nx (-102348559/10000000000) (102348559/10000000000) pt63.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-1199229773/1250000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-238266711/250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-756941793/2500000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-282290249/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-3253659409/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-1575982279/5000000000) := imul_px (-3253659409/10000000000) (-1575982279/5000000000) hp5 hc5 (by norm_num)
  have hi5 : (-1026838577/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-233396237/2500000000) := imul_px (-1026838577/10000000000) (-233396237/2500000000) hp5 hs5 (by norm_num)
  have hS5 : (-26971123/5000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (6683739/200000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (667171041/5000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (423844471/2500000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (4894865/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (1258461/4194304) := rpow_mid 6 (by norm_num) rp113 rp114 h1 h2
  have hx6r : (12698199358412606527/512000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (81345879902994103/3276800000000000) := imul_nn (12698199358412606527/512000000000000000) (81345879902994103/3276800000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (3120309/524288) (3132747/524288) hx6r (by norm_num)
  have hd6 := dtrig _ (12213/2048) (6219/524288) (by norm_num) hx6
  have hc6r : (4727501849/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4765127231/5000000000) := cos_encl2 _ (12213/2048) (isub (4727501849/5000000000) (4765127231/5000000000) (imul_nn (9492295159/10000000000) (9492963001/10000000000) pt66.1 hd6.1 (by norm_num)) (imul_nx (-37291461/10000000000) (37291461/10000000000) pt66.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-3256431477/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-189437689/625000000) := sin_encl2 _ (12213/2048) (iadd (-3256431477/10000000000) (-189437689/625000000) (imul_py (-3143827837/10000000000) (-392950833/1250000000) pt66.2 hd6.1 (by norm_num)) (imul_px (-2815091/250000000) (2815091/250000000) pt66.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (4727501849/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (4765127231/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-3256431477/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-189437689/625000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (1379280289/5000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (2859462157/10000000000) := imul_nn (1379280289/5000000000) (2859462157/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (-39082451/400000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-55269713/625000000) := imul_px (-39082451/400000000) (-55269713/625000000) hp6 hs6 (by norm_num)
  have hS6 : (676154583/2500000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (3193649107/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (357280807/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (202765619/2500000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (137583/524288) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (4538579/16777216) := rpow_mid 7 (by norm_num) rp115 rp116 h1 h2
  have hx7r : (13790665226348383973/512000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (110430400958939577/4096000000000000) := imul_nn (13790665226348383973/512000000000000000) (110430400958939577/4096000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (1889609/1048576) (1916599/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (3717/2048) (13495/1048576) (by norm_num) hx7
  have hc7r : (-101686007/400000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1146093277/5000000000) := cos_encl2 _ (3717/2048) (isub (-101686007/400000000) (-1146093277/5000000000) (imul_py (-120863423/500000000) (-2417068269/10000000000) pt69.1 hd7.1 (by norm_num)) (imul_px (-24976343/2000000000) (24976343/2000000000) pt69.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (4835764959/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (1946910643/2000000000) := sin_encl2 _ (3717/2048) (iadd (4835764959/5000000000) (1946910643/2000000000) (imul_nn (2425659941/2500000000) (9703443369/10000000000) pt69.2 hd7.1 (by norm_num)) (imul_nx (-15554923/5000000000) (15554923/5000000000) pt69.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-101686007/400000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-1146093277/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (4835764959/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (1946910643/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-137540691/2000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-601512723/10000000000) := imul_px (-137540691/2000000000) (-601512723/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (1268995381/5000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (658348781/2500000000) := imul_nn (1268995381/5000000000) (658348781/2500000000) hp7 hs7 (by norm_num)
  have hS7 : (2016914877/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (40502131/156250000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (2895271569/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (1076393/3125000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (4016477/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (2074563/8388608) := rpow_mid 8 (by norm_num) rp117 rp118 h1 h2
  have hx8r : (14737002205878371387/512000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (472033229961525029/16384000000000000) := imul_nn (14737002205878371387/512000000000000000) (472033229961525029/16384000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (3827553/1048576) (3856543/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (469/128) (14495/1048576) (by norm_num) hx8
  have hc8r : (-8734875517/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8596082829/10000000000) := cos_encl2 _ (469/128) (isub (-8734875517/10000000000) (-8596082829/10000000000) (imul_py (-2166473291/2500000000) (-4332532591/5000000000) pt72.1 hd8.1 (by norm_num)) (imul_nx (-68982353/10000000000) (68982353/10000000000) pt72.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-2555006529/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4869950157/10000000000) := sin_encl2 _ (469/128) (iadd (-2555006529/5000000000) (-4869950157/10000000000) (imul_py (-4990220003/10000000000) (-1247435803/2500000000) pt72.2 hd8.1 (by norm_num)) (imul_nx (-23958611/2000000000) (23958611/2000000000) pt72.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-8734875517/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-8596082829/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-2555006529/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-4869950157/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-540049361/2500000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-514477029/2500000000) := imul_px (-540049361/2500000000) (-514477029/2500000000) hp8 hc8 (by norm_num)
  have hi8 : (-1263742927/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-582934701/5000000000) := imul_px (-1263742927/10000000000) (-582934701/5000000000) hp8 hs8 (by norm_num)
  have hS8 : (-143282567/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (133557067/2500000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (815764321/5000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (1139294099/5000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (3704059/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (1916719/8388608) := rpow_mid 9 (by norm_num) rp119 rp120 h1 h2
  have hx9r : (3892932644893789427/128000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (498769979055524197/16384000000000000) := imul_nn (3892932644893789427/128000000000000000) (498769979055524197/16384000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (173041/32768) (173999/32768) hx9r (by norm_num)
  have hd9 := dtrig _ (10845/2048) (479/32768) (by norm_num) hx9
  have hc9r : (1345716563/2500000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (1125503237/2000000000) := cos_encl2 _ (10845/2048) (isub (1345716563/2500000000) (1125503237/2000000000) (imul_nn (550489711/1000000000) (5505485327/10000000000) pt75.1 hd9.1 (by norm_num)) (imul_nx (-61015429/5000000000) (61015429/5000000000) pt75.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-1053563791/1250000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-206666523/250000000) := sin_encl2 _ (10845/2048) (iadd (-1053563791/1250000000) (-206666523/250000000) (imul_py (-260875987/312500000) (-521696229/625000000) pt75.2 hd9.1 (by norm_num)) (imul_px (-10059843/1250000000) (10059843/1250000000) pt75.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (1345716563/2500000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (1125503237/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-1053563791/1250000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-206666523/250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (1188424479/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (1285835171/10000000000) := imul_nn (1188424479/10000000000) (1285835171/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (-240729539/1250000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-182510613/1000000000) := imul_px (-240729539/1250000000) (-182510613/1000000000) hp9 hs9 (by norm_num)
  have hS9 : (130642739/1250000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (1820063439/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-29430767/1000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (113370517/2500000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (3445241/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (3571455/16777216) := rpow_mid 10 (by norm_num) rp121 rp122 h1 h2
  have hx10r : (1631842055404217057/51200000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (261343408054925463/8192000000000000) := imul_nn (1631842055404217057/51200000000000000) (261343408054925463/8192000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (478135/1048576) (510025/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (965/2048) (15945/1048576) (by norm_num) hx10
  have hc10r : (4420110887/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (2244827433/2500000000) := cos_encl2 _ (965/2048) (isub (4420110887/5000000000) (2244827433/2500000000) (imul_nn (1781850133/2000000000) (8910280841/10000000000) pt78.1 hd10.1 (by norm_num)) (imul_px (-69028891/10000000000) (69028891/10000000000) pt78.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (550433033/1250000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1168743643/2500000000) := sin_encl2 _ (965/2048) (iadd (550433033/1250000000) (1168743643/2500000000) (imul_nn (2269478499/5000000000) (2269740919/5000000000) pt78.2 hd10.1 (by norm_num)) (imul_px (-67746367/5000000000) (67746367/5000000000) pt78.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (4420110887/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (2244827433/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (550433033/1250000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (1168743643/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (226920057/1250000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (1911473313/10000000000) := imul_nn (226920057/1250000000) (1911473313/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (180852361/2000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (497593323/5000000000) := imul_nn (180852361/2000000000) (497593323/5000000000) hp10 hs10 (by norm_num)
  have hS10 : (89390699/312500000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (233221047/625000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (121990827/2000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (724334357/5000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1613363/8388608) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (3349921/16777216) := rpow_mid 11 (by norm_num) rp123 rp124 h1 h2
  have hx11r : (8496941899157707379/256000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (544322226925432701/16384000000000000) := imul_nn (8496941899157707379/256000000000000000) (544322226925432701/16384000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (1861389/1048576) (1894643/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (917/512) (16627/1048576) (by norm_num) hx11
  have hc11r : (-2339174261/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1014711861/5000000000) := cos_encl2 _ (917/512) (isub (-2339174261/10000000000) (-1014711861/5000000000) (imul_py (-136527269/625000000) (-2184161679/10000000000) pt81.1 hd11.1 (by norm_num)) (imul_px (-154737957/10000000000) (154737957/10000000000) pt81.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (486131541/500000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (9793133731/10000000000) := sin_encl2 _ (917/512) (iadd (486131541/500000000) (9793133731/10000000000) (imul_nn (1951453773/2000000000) (4879247843/5000000000) pt81.2 hd11.1 (by norm_num)) (imul_nx (-6927609/2000000000) (6927609/2000000000) pt81.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-2339174261/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-1014711861/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (486131541/500000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (9793133731/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-116766229/2500000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-78062943/2000000000) := imul_px (-116766229/2500000000) (-78062943/2000000000) hp11 hc11 (by norm_num)
  have hi11 : (7479731/40000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (1955403349/10000000000) := imul_nn (7479731/40000000) (1955403349/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (598359363/2500000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (3341222037/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (495977377/2000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (3404072063/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (1519681/8388608) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (197481/1048576) := rpow_mid 12 (by norm_num) rp125 rp126 h1 h2
  have hx12r : (17610533427040915481/512000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (564073809502078711/16384000000000000) := imul_nn (17610533427040915481/512000000000000000) (564073809502078711/16384000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (1562191/524288) (1579441/524288) hx12r (by norm_num)
  have hd12 := dtrig _ (767/256) (8625/524288) (by norm_num) hx12
  have hc12r : (-9918188439/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-49345733/50000000) := cos_encl2 _ (767/256) (isub (-9918188439/10000000000) (-49345733/50000000) (imul_py (-197886739/200000000) (-9892998089/10000000000) pt84.1 hd12.1 (by norm_num)) (imul_px (-23851489/10000000000) (23851489/10000000000) pt84.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (1286894037/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (201578921/1250000000) := sin_encl2 _ (767/256) (iadd (1286894037/10000000000) (201578921/1250000000) (imul_nn (1449664607/10000000000) (724930399/5000000000) pt84.2 hd12.1 (by norm_num)) (imul_nx (-16277057/1000000000) (16277057/1000000000) pt84.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-9918188439/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-49345733/50000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (1286894037/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (201578921/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-1867917797/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-1787895509/10000000000) := imul_px (-1867917797/10000000000) (-1787895509/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (116566921/5000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (303710991/10000000000) := imul_nn (116566921/5000000000) (303710991/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (105103931/2000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (24270727/156250000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (2713020727/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (1853891527/5000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have e1 := imul_py (-509685267/10000000000) (-41056223/2500000000) hM hS12 (by norm_num)
  have e2 := imul_nn (1877654091/500000000) (12842815449/2500000000) hT hI12 (by norm_num)
  have e3 := icmul (-5603753391/2500000000) (-5363686527/2500000000) (((12:ℕ)):ℝ) (by positivity) hr12 (by norm_num)
  have hPR : (14628382989/10000000000) ≤ PRe 12 σ t ∧ PRe 12 σ t ≤ (7438072699/2500000000) := iadd (14628382989/10000000000) (7438072699/2500000000) (iadd (37043396553/10000000000) (6400879613/1250000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (3637068159/5000000000) (5380327177/2500000000) hT hS12 (by norm_num)
  have f2 := imul_py (-243323263/2000000000) (-847818977/10000000000) hM hI12 (by norm_num)
  have f3 := icmul (349700763/1250000000) (911132973/2500000000) (((12:ℕ)):ℝ) (by positivity) hi12 (by norm_num)
  have hPI : (4477423403/10000000000) ≤ PIm 12 σ t ∧ PIm 12 σ t ≤ (19940318919/10000000000) := isub (4477423403/10000000000) (19940318919/10000000000) (isub (1624391059/2000000000) (22737925023/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (43/64) ≤ σ ∧ σ ≤ (11/16) := ⟨h1, h2⟩
  have h2s : (11/32) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (3/8) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (279358673/5000000000) (9576727/156250000) hM hr12 (by norm_num)
  have u2 := imul_nn (645398257/2000000000) (4207909849/10000000000) hT hi12 (by norm_num)
  have hY := iadd (3785708631/10000000000) (4820820377/10000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-5175992919/2000000000) (-24747686469/10000000000) hT hr12 (by norm_num)
  have v2 := imul_py (-99655169/10000000000) (-2914173/400000000) hM hi12 (by norm_num)
  have hYI := isub (-2580711027/1000000000) (-246480313/100000000) v1 v2 (by norm_num)
  have hm := imul_py (-231/1024) (-215/1024) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-192186069727/1000000000) (-959026508331/5000000000) hm hsq (by norm_num)
  have hwi := imul_nn (47581176757/10000000000) (25978088379/5000000000) hT h2s (by norm_num)
  have g1 := imul_nx (342927837451/10000000000) (358987779979/10000000000) hw hr12 (by norm_num)
  have g2 := imul_nn (554639127/5000000000) (788983097/5000000000) hwi hi12 (by norm_num)
  have hZ := iadd (68807423141/2000000000) (360565746173/10000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-2426246681/2500000000) (-8507017223/10000000000) hwi hr12 (by norm_num)
  have g4 := imul_py (-29184510847/5000000000) (-44716306893/10000000000) hw hi12 (by norm_num)
  have hZI := isub (35011320169/10000000000) (49862004471/10000000000) g3 g4 (by norm_num)
  have hPR2 : (3651779859/2500000000) ≤ PRe2 12 σ t ∧ PRe2 12 σ t ≤ (15181682637/5000000000) := PRe2_encl 12 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (852228661/500000000) ≤ PIm2 12 σ t ∧ PIm2 12 σ t ≤ (16595068987/5000000000) := PIm2_encl 12 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (3651779859/2500000000)^2 ≤ PRe2 12 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (852228661/500000000)^2 ≤ PIm2 12 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 12 σ t (43/64) (11/16) (28375/2048) (197481/1048576) (3651779859/2500000000) (852228661/500000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp12.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile4 (σ t : ℝ) (h1 : (43/64) ≤ σ) (h2 : σ ≤ (11/16)) (h3 : (28375/2048) ≤ t) (h4 : t ≤ (14201/1024)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (28375/2048) ≤ t ∧ t ≤ (14201/1024) := ⟨h3, h4⟩
  have hM : (-21/64) ≤ σ - 1 ∧ σ - 1 ≤ (-5/16) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (651091/1048576) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (2632725/4194304) := rpow_mid 2 (by norm_num) rp105 rp106 h1 h2
  have hx2r : (78672204993448089/8192000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (4921691555572201817/512000000000000000) := imul_nn (78672204993448089/8192000000000000) (4921691555572201817/512000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (3481187/1048576) (3491229/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (6809/2048) (5021/1048576) (by norm_num) hx2
  have hc2r : (-1968306579/2000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-982398151/1000000000) := cos_encl2 _ (6809/2048) (isub (-1968306579/2000000000) (-982398151/1000000000) (imul_py (-9832813567/10000000000) (-4916350419/5000000000) pt90.1 hd2.1 (by norm_num)) (imul_nx (-272479/312500000) (272479/312500000) pt90.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-467002761/2500000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1773823301/10000000000) := sin_encl2 _ (6809/2048) (iadd (-467002761/2500000000) (-1773823301/10000000000) (imul_py (-1820927611/10000000000) (-910453367/5000000000) pt90.2 hd2.1 (by norm_num)) (imul_nx (-47083433/10000000000) (47083433/10000000000) pt90.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-1968306579/2000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-982398151/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-467002761/2500000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-1773823301/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-386089827/625000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-6099992699/10000000000) := imul_px (-386089827/625000000) (-6099992699/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (-1172532887/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-110141791/1000000000) := imul_px (-1172532887/10000000000) (-110141791/1000000000) hp2 hs2 (by norm_num)
  have hS2 : (238910173/625000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (3900007301/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-1172532887/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-110141791/1000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (3941567/8388608) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (8019627/16777216) := rpow_mid 3 (by norm_num) rp107 rp108 h1 h2
  have hx3r : (124692494763724703/8192000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (15601393111388454799/1024000000000000000) := imul_nn (124692494763724703/8192000000000000) (15601393111388454799/1024000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (2783813/1048576) (2799035/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (1363/512) (7611/1048576) (by norm_num) hx3
  have hc3r : (-1781163747/2000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4419307929/5000000000) := cos_encl2 _ (1363/512) (isub (-1781163747/2000000000) (-4419307929/5000000000) (imul_py (-2218083539/2500000000) (-8872100437/10000000000) pt91.1 hd3.1 (by norm_num)) (imul_px (-33484579/10000000000) (33484579/10000000000) pt91.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (4548687237/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (4677606933/10000000000) := sin_encl2 _ (1363/512) (iadd (4548687237/10000000000) (4677606933/10000000000) (imul_nn (4613086323/10000000000) (4613207847/10000000000) pt91.2 hd3.1 (by norm_num)) (imul_nx (-32199543/5000000000) (32199543/5000000000) pt91.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-1781163747/2000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-4419307929/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (4548687237/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (4677606933/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-2128521931/5000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-4153012823/10000000000) := imul_px (-2128521931/5000000000) (-4153012823/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (16697641/78125000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (447185789/2000000000) := imul_nn (16697641/78125000) (447185789/2000000000) hp3 hs3 (by norm_num)
  have hS3 : (-217240547/5000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-126502761/5000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (964765161/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (226902207/2000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (6468499/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (6610145/16777216) := rpow_mid 4 (by norm_num) rp109 rp110 h1 h2
  have hx4r : (157344409987001733/8192000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (984338311113809839/51200000000000000) := imul_nn (157344409987001733/8192000000000000) (984338311113809839/51200000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (187445/524288) (197067/524288) hx4r (by norm_num)
  have hd4 := dtrig _ (751/2048) (4811/524288) (by norm_num) hx4
  have hc4r : (930186557/1000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9368058961/10000000000) := cos_encl2 _ (751/2048) (isub (930186557/1000000000) (9368058961/10000000000) (imul_nn (9334765751/10000000000) (466757939/500000000) pt92.1 hd4.1 (by norm_num)) (imul_px (-32900181/10000000000) (32900181/10000000000) pt92.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (437443481/1250000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (1835511191/5000000000) := sin_encl2 _ (751/2048) (iadd (437443481/1250000000) (1835511191/5000000000) (imul_nn (3585209639/10000000000) (3585360591/10000000000) pt92.2 hd4.1 (by norm_num)) (imul_px (-85661791/10000000000) (85661791/10000000000) pt92.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (930186557/1000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (9368058961/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (437443481/1250000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (1835511191/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (896589579/2500000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (3690971619/10000000000) := imul_nn (896589579/2500000000) (3690971619/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (1349259719/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (1446365729/10000000000) := imul_nn (1349259719/10000000000) (1446365729/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (1575938611/5000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (3437966097/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (28925311/125000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (645219191/2500000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (5548529/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (2844917/8388608) := rpow_mid 5 (by norm_num) rp111 rp112 h1 h2
  have hx5r : (365342406122328909/16384000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (2285562779448929299/102400000000000000) := imul_nn (365342406122328909/16384000000000000) (2285562779448929299/102400000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3616719/1048576) (3639345/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (3543/1024) (11313/1048576) (by norm_num) hx5
  have hc5r : (-9531245551/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9463150443/10000000000) := cos_encl2 _ (3543/1024) (isub (-9531245551/10000000000) (-9463150443/10000000000) (imul_py (-1187184297/1250000000) (-4748460809/5000000000) pt93.1 hd5.1 (by norm_num)) (imul_nx (-1350847/400000000) (1350847/400000000) pt93.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-3232640067/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-378440369/1250000000) := sin_encl2 _ (3543/1024) (iadd (-3232640067/10000000000) (-378440369/1250000000) (imul_py (-3130172599/10000000000) (-156499521/500000000) pt93.2 hd5.1 (by norm_num)) (imul_nx (-25616867/2500000000) (25616867/2500000000) pt93.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-9531245551/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-9463150443/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-3232640067/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-378440369/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-323243171/1000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-625927027/2000000000) := imul_px (-323243171/1000000000) (-625927027/2000000000) hp5 hc5 (by norm_num)
  have hi5 : (-13703991/125000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-500628319/5000000000) := imul_px (-13703991/125000000) (-500628319/5000000000) hp5 hs5 (by norm_num)
  have hS5 : (-10069311/1250000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (154165481/5000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (380533/3125000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (789810063/5000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (4894865/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (1258461/4194304) := rpow_mid 6 (by norm_num) rp113 rp114 h1 h2
  have hx6r : (406729399514556467/16384000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (5088955244504049589/204800000000000000) := imul_nn (406729399514556467/16384000000000000) (5088955244504049589/204800000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (783125/131072) (786283/131072) hx6r (by norm_num)
  have hd6 := dtrig _ (12261/2048) (1579/131072) (by norm_num) hx6
  have hc6r : (9528155883/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4799607581/5000000000) := cos_encl2 _ (12261/2048) (isub (9528155883/10000000000) (4799607581/5000000000) (imul_nn (382533541/400000000) (239100813/250000000) pt94.1 hd6.1 (by norm_num)) (imul_nx (-17591321/5000000000) (17591321/5000000000) pt94.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-23716481/78125000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-561013081/2000000000) := sin_encl2 _ (12261/2048) (iadd (-23716481/78125000) (-561013081/2000000000) (imul_py (-2920493447/10000000000) (-1460140763/5000000000) pt94.2 hd6.1 (by norm_num)) (imul_px (-115216121/10000000000) (115216121/10000000000) pt94.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (9528155883/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (4799607581/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-23716481/78125000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-561013081/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (2779903217/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (2880153159/10000000000) := imul_nn (2779903217/10000000000) (2880153159/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (-910835767/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-204599149/2500000000) := imul_px (-910835767/10000000000) (-204599149/2500000000) hp6 hs6 (by norm_num)
  have hS6 : (2699348729/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (3188484121/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (306869833/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (76122353/1000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (137583/524288) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (4538579/16777216) := rpow_mid 7 (by norm_num) rp115 rp116 h1 h2
  have hx7r : (441721603835344033/16384000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (6908467506686788251/256000000000000000) := imul_nn (441721603835344033/16384000000000000) (6908467506686788251/256000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (958295/524288) (971945/524288) hx7r (by norm_num)
  have hd7 := dtrig _ (1885/1024) (6825/524288) (by norm_num) hx7
  have hc7r : (-1396502533/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-127092999/500000000) := cos_encl2 _ (1885/1024) (isub (-1396502533/5000000000) (-127092999/500000000) (imul_py (-1333772767/5000000000) (-333414939/1250000000) pt95.1 hd7.1 (by norm_num)) (imul_px (-31364883/2500000000) (31364883/2500000000) pt95.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (4801051601/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (967237017/1000000000) := sin_encl2 _ (1885/1024) (iadd (4801051601/5000000000) (967237017/1000000000) (imul_nn (2409207097/2500000000) (1204705623/1250000000) pt95.2 hd7.1 (by norm_num)) (imul_nx (-17362593/5000000000) (17362593/5000000000) pt95.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-1396502533/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-127092999/500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (4801051601/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (967237017/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-377782409/5000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-66703171/1000000000) := imul_px (-377782409/5000000000) (-66703171/1000000000) hp7 hc7 (by norm_num)
  have hi7 : (251977189/1000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (1308286671/5000000000) := imul_nn (251977189/1000000000) (1308286671/5000000000) hp7 hs7 (by norm_num)
  have hS7 : (1943783911/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (2521452411/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (2826641723/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (422224609/1250000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (4016477/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (2074563/8388608) := rpow_mid 8 (by norm_num) rp117 rp118 h1 h2
  have hx8r : (472033229961110527/16384000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (29530149333408004127/1024000000000000000) := imul_nn (472033229961110527/16384000000000000) (29530149333408004127/1024000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (1928075/524288) (1942645/524288) hx8r (by norm_num)
  have hd8 := dtrig _ (945/256) (7285/524288) (by norm_num) hx8
  have hc8r : (-8598824871/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4226395401/5000000000) := cos_encl2 _ (945/256) (isub (-8598824871/10000000000) (-4226395401/5000000000) (imul_py (-8526219381/10000000000) (-2131349073/2500000000) pt96.1 hd8.1 (by norm_num)) (imul_nx (-7260549/1000000000) (7260549/1000000000) pt96.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-2671877589/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-5106306519/10000000000) := sin_encl2 _ (945/256) (iadd (-2671877589/5000000000) (-5106306519/10000000000) (imul_py (-5225283063/10000000000) (-2612389317/5000000000) pt96.2 hd8.1 (by norm_num)) (imul_nx (-23694423/2000000000) (23694423/2000000000) pt96.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-8598824871/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-4226395401/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-2671877589/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-5106306519/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-1063275571/5000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-1011801953/5000000000) := imul_px (-1063275571/5000000000) (-1011801953/5000000000) hp8 hc8 (by norm_num)
  have hi8 : (-1321549031/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-1222453277/10000000000) := imul_px (-1321549031/10000000000) (-1222453277/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (-182767231/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (99569701/2000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (376273173/2500000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (431068719/2000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (3704059/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (1916719/8388608) := rpow_mid 9 (by norm_num) rp119 rp120 h1 h2
  have hx9r : (124692494763777367/4096000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (31202786222764313311/1024000000000000000) := imul_nn (124692494763777367/4096000000000000) (31202786222764313311/1024000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (2783813/524288) (2799035/524288) hx9r (by norm_num)
  have hd9 := dtrig _ (1363/256) (7611/524288) (by norm_num) hx9
  have hc9r : (140605573/250000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (5862497221/10000000000) := cos_encl2 _ (1363/256) (isub (140605573/250000000) (5862497221/10000000000) (imul_nn (5743057467/10000000000) (2871831337/5000000000) pt97.1 hd9.1 (by norm_num)) (imul_nx (-118834547/10000000000) (118834547/10000000000) pt97.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-8269364087/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8101741979/10000000000) := sin_encl2 _ (1363/256) (iadd (-8269364087/10000000000) (-8101741979/10000000000) (imul_py (-8185984309/10000000000) (-8185121757/10000000000) pt97.2 hd9.1 (by norm_num)) (imul_px (-41689889/5000000000) (41689889/5000000000) pt97.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (140605573/250000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (5862497221/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-8269364087/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-8101741979/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (77606937/625000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (669763077/5000000000) := imul_nn (77606937/625000000) (669763077/5000000000) hp9 hc9 (by norm_num)
  have hi9 : (-944736437/5000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-111793467/625000000) := imul_px (-944736437/5000000000) (-111793467/625000000) hp9 hs9 (by norm_num)
  have hS9 : (1058943761/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (1837374659/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-192190091/5000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (366648123/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (3445241/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (3571455/16777216) := rpow_mid 10 (by norm_num) rp121 rp122 h1 h2
  have hx10r : (52268681610943597/1638400000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (16349505452810557269/512000000000000000) := imul_nn (52268681610943597/1638400000000000) (16349505452810557269/512000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (31865/65536) (33863/65536) hx10r (by norm_num)
  have hd10 := dtrig _ (1027/2048) (999/65536) (by norm_num) hx10
  have hc10r : (869449733/1000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (8842070629/10000000000) := cos_encl2 _ (1027/2048) (isub (869449733/1000000000) (8842070629/10000000000) (imul_nn (2191943647/2500000000) (8768793371/10000000000) pt98.1 hd10.1 (by norm_num)) (imul_px (-36638629/5000000000) (36638629/5000000000) pt98.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (233643979/500000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (247038641/500000000) := sin_encl2 _ (1027/2048) (iadd (233643979/500000000) (247038641/500000000) (imul_nn (1201636737/2500000000) (1201776363/2500000000) pt98.2 hd10.1 (by norm_num)) (imul_px (-16708421/1250000000) (16708421/1250000000) pt98.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (869449733/1000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (8842070629/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (233643979/500000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (247038641/500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (1785435597/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (1882258497/10000000000) := imul_nn (1785435597/10000000000) (1882258497/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (959586877/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (1051768529/10000000000) := imul_nn (959586877/10000000000) (1051768529/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (1422189679/5000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (929908289/2500000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (115041339/2000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (354604163/2500000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1613363/8388608) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (3349921/16777216) := rpow_mid 11 (by norm_num) rp123 rp124 h1 h2
  have hx11r : (272161113462508759/8192000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (34052510769022333863/1024000000000000000) := imul_nn (272161113462508759/8192000000000000) (34052510769022333863/1024000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (236829/131072) (240995/131072) hx11r (by norm_num)
  have hd11 := dtrig _ (3733/2048) (2083/131072) (by norm_num) hx11
  have hc11r : (-2646904651/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2338784677/10000000000) := cos_encl2 _ (3733/2048) (isub (-2646904651/10000000000) (-2338784677/10000000000) (imul_py (-2493002071/10000000000) (-2492687257/10000000000) pt99.1 hd11.1 (by norm_num)) (imul_px (-7695129/500000000) (7695129/500000000) pt99.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (602713797/625000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (2430970347/2500000000) := sin_encl2 _ (3733/2048) (iadd (602713797/625000000) (2430970347/2500000000) (imul_nn (9683039613/10000000000) (9684262527/10000000000) pt99.2 hd11.1 (by norm_num)) (imul_nx (-39618861/10000000000) (39618861/10000000000) pt99.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-2646904651/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-2338784677/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (602713797/625000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (2430970347/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-105701941/2000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-112453361/2500000000) := imul_px (-105701941/2000000000) (-112453361/2500000000) hp11 hc11 (by norm_num)
  have hi11 : (1854698447/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (77663027/400000000) := imul_nn (1854698447/10000000000) (77663027/400000000) hp11 hs11 (by norm_num)
  have hS11 : (2315869653/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (51090933/156250000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (1214952571/5000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (3359992327/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (1519681/8388608) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (197481/1048576) := rpow_mid 12 (by norm_num) rp125 rp126 h1 h2
  have hx12r : (564073809501663301/16384000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (35288159333652069493/1024000000000000000) := imul_nn (564073809501663301/16384000000000000) (35288159333652069493/1024000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (3158733/1048576) (3193139/1048576) hx12r (by norm_num)
  have hd12 := dtrig _ (6203/2048) (17203/1048576) (by norm_num) hx12
  have hc12r : (-9954930387/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2479166177/2500000000) := cos_encl2 _ (6203/2048) (isub (-9954930387/10000000000) (-2479166177/2500000000) (imul_py (-993646617/1000000000) (-397405157/400000000) pt100.1 hd12.1 (by norm_num)) (imul_px (-18464217/10000000000) (18464217/10000000000) pt100.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (481140667/5000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (161058663/1250000000) := sin_encl2 _ (6203/2048) (iadd (481140667/5000000000) (161058663/1250000000) (imul_nn (1125299587/10000000000) (1125451051/10000000000) pt100.2 hd12.1 (by norm_num)) (imul_nx (-163018253/10000000000) (163018253/10000000000) pt100.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-9954930387/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-2479166177/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (481140667/5000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (161058663/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-937418751/5000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-898251947/5000000000) := imul_px (-937418751/5000000000) (-898251947/5000000000) hp12 hc12 (by norm_num)
  have hi12 : (6973079/400000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (3033259/125000000) := imul_nn (6973079/400000000) (3033259/125000000) hp12 hs12 (by norm_num)
  have hS12 : (441032151/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (736657909/5000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (2604232117/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (3602653047/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have e1 := imul_py (-483431753/10000000000) (-137822547/10000000000) hM hS12 (by norm_num)
  have e2 := imul_nn (36081585117/10000000000) (49962183517/10000000000) hT hI12 (by norm_num)
  have e3 := icmul (-2812256253/1250000000) (-2694755841/1250000000) (((12:ℕ)):ℝ) (by positivity) hr12 (by norm_num)
  have hPR : (655005167/500000000) ≤ PRe 12 σ t ∧ PRe 12 σ t ≤ (14133157121/5000000000) := iadd (655005167/500000000) (14133157121/5000000000) (iadd (8899538341/2500000000) (4982436097/1000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (3055245919/5000000000) (510804637/250000000) hT hS12 (by norm_num)
  have f2 := imul_py (-295530133/2500000000) (-101727817/1250000000) hM hI12 (by norm_num)
  have f3 := icmul (20919237/100000000) (9099777/31250000) (((12:ℕ)):ℝ) (by positivity) hi12 (by norm_num)
  have hPI : (2006192867/5000000000) ≤ PIm 12 σ t ∧ PIm 12 σ t ≤ (2440297789/1250000000) := isub (2006192867/5000000000) (2440297789/1250000000) (isub (3462157187/5000000000) (5403576503/2500000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (43/64) ≤ σ ∧ σ ≤ (11/16) := ⟨h1, h2⟩
  have h2s : (11/32) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (3/8) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (280703733/5000000000) (2403051/39062500) hM hr12 (by norm_num)
  have u2 := imul_nn (2415296833/10000000000) (3365258677/10000000000) hT hi12 (by norm_num)
  have hY := iadd (2976704299/10000000000) (3980439733/10000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-26000554069/10000000000) (-24890526363/10000000000) hT hr12 (by norm_num)
  have v2 := imul_py (-79623049/10000000000) (-54477179/10000000000) hM hi12 (by norm_num)
  have hYI := isub (-2594607689/1000000000) (-12405451657/5000000000) v1 v2 (by norm_num)
  have hm := imul_py (-231/1024) (-215/1024) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-96275780201/500000000) (-1921704447269/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (47626495361/10000000000) (10401123047/2000000000) hT h2s (by norm_num)
  have g1 := imul_nx (345234952263/10000000000) (361002886511/10000000000) hw hr12 (by norm_num)
  have g2 := imul_nn (415129143/5000000000) (315493001/2500000000) hwi hi12 (by norm_num)
  have hZ := iadd (346065210549/10000000000) (72452971703/2000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-304693993/312500000) (-8556118437/10000000000) hwi hr12 (by norm_num)
  have g4 := imul_py (-9344940057/2000000000) (-33500492313/10000000000) hw hi12 (by norm_num)
  have hZI := isub (23750284537/10000000000) (4771072731/1250000000) g3 g4 (by norm_num)
  have hPR2 : (13513114101/10000000000) ≤ PRe2 12 σ t ∧ PRe2 12 σ t ≤ (14646845139/5000000000) := PRe2_encl 12 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (8291384961/5000000000) ≤ PIm2 12 σ t ∧ PIm2 12 σ t ≤ (16380240177/5000000000) := PIm2_encl 12 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (13513114101/10000000000)^2 ≤ PRe2 12 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (8291384961/5000000000)^2 ≤ PIm2 12 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 12 σ t (43/64) (11/16) (14201/1024) (197481/1048576) (13513114101/10000000000) (8291384961/5000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp12.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile5 (σ t : ℝ) (h1 : (21/32) ≤ σ) (h2 : σ ≤ (43/64)) (h3 : (14201/1024) ≤ t) (h4 : t ≤ (28429/2048)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (14201/1024) ≤ t ∧ t ≤ (28429/2048) := ⟨h3, h4⟩
  have hM : (-11/32) ≤ σ - 1 ∧ σ - 1 ≤ (-21/64) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (10530895/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5322787/8388608) := rpow_mid 2 (by norm_num) rp55 rp56 h1 h2
  have hx2r : (4921691555559278907/512000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (9852740598081974893/1024000000000000000) := imul_nn (4921691555559278907/512000000000000000) (9852740598081974893/1024000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (3491061/1048576) (3500811/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (1707/512) (4875/1048576) (by norm_num) hx2
  have hc2r : (-38376511/39062500) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9806501683/10000000000) := cos_encl2 _ (1707/512) (isub (-38376511/39062500) (-9806501683/10000000000) (imul_py (-981549729/1000000000) (-9815391209/10000000000) pt127.1 hd2.1 (by norm_num)) (imul_nx (-4444763/5000000000) (4444763/5000000000) pt127.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-489426043/2500000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-933207913/5000000000) := sin_encl2 _ (1707/512) (iadd (-489426043/2500000000) (-933207913/5000000000) (imul_py (-478017583/2500000000) (-956024833/5000000000) pt127.2 hd2.1 (by norm_num)) (imul_nx (-570423/125000000) (570423/125000000) pt127.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-38376511/39062500) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-9806501683/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-489426043/2500000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-933207913/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-6233825497/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-1538861387/2500000000) := imul_px (-6233825497/10000000000) (-1538861387/2500000000) hp2 hc2 (by norm_num)
  have hi2 : (-621106763/5000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-585765513/5000000000) := imul_px (-621106763/5000000000) (-585765513/5000000000) hp2 hs2 (by norm_num)
  have hS2 : (3766174503/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (961138613/2500000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-621106763/5000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-585765513/5000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (4009811/8388608) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (8158479/16777216) := rpow_mid 3 (by norm_num) rp58 rp59 h1 h2
  have hx3r : (7800696555681297389/512000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (31232448754570972571/2048000000000000000) := imul_nn (7800696555681297389/512000000000000000) (31232448754570972571/2048000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (1399515/524288) (1407269/524288) hx3r (by norm_num)
  have hd3 := dtrig _ (2741/1024) (3877/524288) (by norm_num) hx3
  have hc3r : (-2243026289/2500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1113195341/1250000000) := cos_encl2 _ (2741/1024) (isub (-2243026289/2500000000) (-1113195341/1250000000) (imul_py (-1787791229/2000000000) (-8938711739/10000000000) pt128.1 hd3.1 (by norm_num)) (imul_px (-33149011/10000000000) (33149011/10000000000) pt128.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (1104131863/2500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (2274426719/5000000000) := sin_encl2 _ (2741/1024) (iadd (1104131863/2500000000) (2274426719/5000000000) (imul_nn (2241314581/5000000000) (280171983/625000000) pt128.2 hd3.1 (by norm_num)) (imul_nx (-6610171/1000000000) (6610171/1000000000) pt128.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-2243026289/2500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-1113195341/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (1104131863/2500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (2274426719/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-436298439/1000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-2128459417/5000000000) := imul_px (-436298439/1000000000) (-2128459417/5000000000) hp3 hc3 (by norm_num)
  have hi3 : (2111129803/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (2212031201/10000000000) := imul_nn (2111129803/10000000000) (2212031201/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (-596809887/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-206182191/5000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (868916277/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (41620007/400000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (1652535/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (6754889/16777216) := rpow_mid 4 (by norm_num) rp61 rp62 h1 h2
  have hx4r : (9843383111125161279/512000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1970548119615132731/102400000000000000) := imul_nn (9843383111125161279/512000000000000000) (1970548119615132731/102400000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (393687/1048576) (413225/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (197/512) (9769/1048576) (by norm_num) hx4
  have hc4r : (2308373379/2500000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (930383281/1000000000) := cos_encl2 _ (197/512) (isub (2308373379/2500000000) (930383281/1000000000) (imul_nn (9268462037/10000000000) (9268864289/10000000000) pt129.1 hd4.1 (by norm_num)) (imul_px (-34968521/10000000000) (34968521/10000000000) pt129.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (3666903329/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (191988597/500000000) := sin_encl2 _ (197/512) (iadd (3666903329/10000000000) (191988597/500000000) (imul_nn (938314047/2500000000) (3753419081/10000000000) pt129.2 hd4.1 (by norm_num)) (imul_px (-86352859/10000000000) (86352859/10000000000) pt129.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (2308373379/2500000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (930383281/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (3666903329/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (191988597/500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (909487677/2500000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (3745934839/10000000000) := imul_nn (909487677/2500000000) (3745934839/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (361185437/2500000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (772989787/5000000000) := imul_nn (361185437/2500000000) (772989787/5000000000) hp4 hs4 (by norm_num)
  have hS4 : (3041140821/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (3333570457/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (92546321/400000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (2586479749/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (5689829/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (5834733/16777216) := rpow_mid 5 (by norm_num) rp64 rp65 h1 h2
  have hx5r : (22855627794463404567/1024000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (4575471041261433071/204800000000000000) := imul_nn (22855627794463404567/1024000000000000000) (4575471041261433071/204800000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (454859/131072) (457653/131072) hx5r (by norm_num)
  have hd5 := dtrig _ (7129/2048) (1397/131072) (by norm_num) hx5
  have hc5r : (-946514453/1000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-939364881/1000000000) := cos_encl2 _ (7129/2048) (isub (-946514453/1000000000) (-939364881/1000000000) (imul_py (-942966447/1000000000) (-942912887/1000000000) pt130.1 hd5.1 (by norm_num)) (imul_nx (-1774003/500000000) (1774003/500000000) pt130.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-214336359/625000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-645636991/2000000000) := sin_encl2 _ (7129/2048) (iadd (-214336359/625000000) (-645636991/2000000000) (imul_py (-3328877889/10000000000) (-332868881/1000000000) pt130.2 hd5.1 (by norm_num)) (imul_nx (-20100771/2000000000) (20100771/2000000000) pt130.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-946514453/1000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-939364881/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-214336359/625000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-645636991/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-3291761347/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-3185764277/10000000000) := imul_px (-3291761347/10000000000) (-3185764277/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (-1192660739/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-68425463/625000000) := imul_px (-1192660739/10000000000) (-68425463/625000000) hp5 hs5 (by norm_num)
  have hS5 : (-125310263/5000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (7390309/500000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (560498643/5000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (1491672341/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (5033839/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (1294191/4194304) := rpow_mid 6 (by norm_num) rp67 rp68 h1 h2
  have hx6r : (25444776222494345321/1024000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (10187585990141935481/409600000000000000) := imul_nn (25444776222494345321/1024000000000000000) (10187585990141935481/409600000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (393141/65536) (394699/65536) hx6r (by norm_num)
  have hd6 := dtrig _ (6155/1024) (779/65536) (by norm_num) hx6
  have hc6r : (119981227/125000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9663148717/10000000000) := cos_encl2 _ (6155/1024) (isub (119981227/125000000) (9663148717/10000000000) (imul_nn (4815241619/5000000000) (9631163639/10000000000) pt131.1 hd6.1 (by norm_num)) (imul_nx (-15992539/5000000000) (15992539/5000000000) pt131.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-1402667109/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-644045151/2500000000) := sin_encl2 _ (6155/1024) (iadd (-1402667109/5000000000) (-644045151/2500000000) (imul_py (-134542623/500000000) (-1345331181/5000000000) pt131.2 hd6.1 (by norm_num)) (imul_px (-57240879/5000000000) (57240879/5000000000) pt131.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (119981227/125000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (9663148717/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-1402667109/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-644045151/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (2879935167/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (1490826619/5000000000) := imul_nn (2879935167/10000000000) (1490826619/5000000000) hp6 hc6 (by norm_num)
  have hi6 : (-108201453/1250000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-386478853/5000000000) := imul_px (-108201453/1250000000) (-386478853/5000000000) hp6 hs6 (by norm_num)
  have hS6 : (2629314641/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (1564729709/5000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (127692831/5000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (143742927/2000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (2269287/8388608) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (4678693/16777216) := rpow_mid 7 (by norm_num) rp70 rp71 h1 h2
  have hx7r : (27633870026721236179/1024000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (13830069906879705879/512000000000000000) := imul_nn (27633870026721236179/1024000000000000000) (13830069906879705879/512000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (60729/32768) (61575/32768) hx7r (by norm_num)
  have hd7 := dtrig _ (1911/1024) (423/32768) (by norm_num) hx7
  have hc7r : (-3034862657/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1393812639/5000000000) := cos_encl2 _ (1911/1024) (isub (-3034862657/10000000000) (-1393812639/5000000000) (imul_py (-363920657/1250000000) (-2911122679/10000000000) pt132.1 hd7.1 (by norm_num)) (imul_px (-123497401/10000000000) (123497401/10000000000) pt132.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (381137417/400000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (960439779/1000000000) := sin_encl2 _ (1911/1024) (iadd (381137417/400000000) (960439779/1000000000) (imul_nn (2391504513/2500000000) (9566815163/10000000000) pt132.2 hd7.1 (by norm_num)) (imul_nx (-37582627/10000000000) (37582627/10000000000) pt132.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-3034862657/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-1393812639/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (381137417/400000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (960439779/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-211584429/2500000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-188527161/2500000000) := imul_px (-211584429/2500000000) (-188527161/2500000000) hp7 hc7 (by norm_num)
  have hi7 : (1288816609/5000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (2678396029/10000000000) := imul_nn (1288816609/5000000000) (2678396029/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (71319077/400000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (1187675387/5000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (553324/1953125) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (424638833/1250000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (4149121/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (2143075/8388608) := rpow_mid 8 (by norm_num) rp73 rp74 h1 h2
  have hx8r : (29530149333382073101/1024000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (59116443588441387883/2048000000000000000) := imul_nn (29530149333382073101/1024000000000000000) (59116443588441387883/2048000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (121415/32768) (122329/32768) hx8r (by norm_num)
  have hd8 := dtrig _ (7617/2048) (457/32768) (by norm_num) hx8
  have hc8r : (-8453661303/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8300535617/10000000000) := cos_encl2 _ (7617/2048) (isub (-8453661303/10000000000) (-8300535617/10000000000) (imul_py (-8377505829/10000000000) (-8376691091/10000000000) pt133.1 hd8.1 (by norm_num)) (imul_nx (-38077737/5000000000) (38077737/5000000000) pt133.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-5577367917/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1068632507/2000000000) := sin_encl2 _ (7617/2048) (iadd (-5577367917/10000000000) (-1068632507/2000000000) (imul_py (-5460530753/10000000000) (-5459999699/10000000000) pt133.2 hd8.1 (by norm_num)) (imul_nx (-29209291/2500000000) (29209291/2500000000) pt133.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-8453661303/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-8300535617/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-5577367917/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-1068632507/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-2159694457/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-2052779593/10000000000) := imul_px (-2159694457/10000000000) (-2052779593/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (-89054687/625000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-1321400873/10000000000) := imul_px (-89054687/625000000) (-1321400873/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (-94179383/2500000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (322571181/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (88008993/625000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (2075709791/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (3833433/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (991833/4194304) := rpow_mid 9 (by norm_num) rp76 rp77 h1 h2
  have hx9r : (7800696555684592021/256000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (62464897509116728619/2048000000000000000) := imul_nn (7800696555684592021/256000000000000000) (62464897509116728619/2048000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (1399417/262144) (1407111/262144) hx9r (by norm_num)
  have hd9 := dtrig _ (10963/2048) (3847/262144) (by norm_num) hx9
  have hc9r : (5858777161/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (6094726191/10000000000) := cos_encl2 _ (10963/2048) (isub (5858777161/10000000000) (6094726191/10000000000) (imul_nn (597642987/1000000000) (2988536741/5000000000) pt134.1 hd9.1 (by norm_num)) (imul_nx (-117652709/10000000000) (117652709/10000000000) pt134.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-8104858061/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1982141497/2500000000) := sin_encl2 _ (10963/2048) (iadd (-8104858061/10000000000) (-1982141497/2500000000) (imul_py (-2004285917/2500000000) (-8016280381/10000000000) pt134.2 hd9.1 (by norm_num)) (imul_px (-87714393/10000000000) (87714393/10000000000) pt134.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (5858777161/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (6094726191/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-8104858061/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-1982141497/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (167334301/1250000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (360307131/2500000000) := imul_nn (167334301/1250000000) (360307131/2500000000) hp9 hc9 (by norm_num)
  have hi9 : (-1916567251/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-1811601311/10000000000) := imul_px (-1916567251/10000000000) (-1811601311/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (240489219/2500000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (352759941/2000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-508423363/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (825339/31250000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (1785725/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (231393/1048576) := rpow_mid 10 (by norm_num) rp79 rp80 h1 h2
  have hx10r : (3269901090559515511/102400000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (32730095804376546201/1024000000000000000) := imul_nn (3269901090559515511/102400000000000000) (32730095804376546201/1024000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (541497/1048576) (573639/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (1089/2048) (16071/1048576) (by norm_num) hx10
  have hc10r : (8540547423/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (8696980401/10000000000) := cos_encl2 _ (1089/2048) (isub (8540547423/10000000000) (8696980401/10000000000) (imul_nn (8618257741/10000000000) (8619270083/10000000000) pt135.1 hd10.1 (by norm_num)) (imul_px (-38855159/5000000000) (38855159/5000000000) pt135.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (4937625023/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (325151689/625000000) := sin_encl2 _ (1089/2048) (iadd (4937625023/10000000000) (325151689/625000000) (imul_nn (2534864133/5000000000) (5070323781/10000000000) pt135.2 hd10.1 (by norm_num)) (imul_px (-132103243/10000000000) (132103243/10000000000) pt135.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (8540547423/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (8696980401/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (4937625023/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (325151689/625000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (363613821/2000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (479798409/2500000000) := imul_nn (363613821/2000000000) (479798409/2500000000) hp10 hc10 (by norm_num)
  have hi10 : (1051096969/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (574019049/5000000000) := imul_nn (1051096969/10000000000) (574019049/5000000000) hp10 hs10 (by norm_num)
  have hS10 : (2780025981/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (3682993341/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (271336803/5000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (706073289/5000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (837479/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (3477813/16777216) := rpow_mid 11 (by norm_num) rp82 rp83 h1 h2
  have hx11r : (17026255384498180117/512000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (68169764710410247827/2048000000000000000) := imul_nn (17026255384498180117/512000000000000000) (68169764710410247827/2048000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (481945/262144) (490343/262144) hx11r (by norm_num)
  have hd11 := dtrig _ (1899/1024) (4199/262144) (by norm_num) hx11
  have hc11r : (-147641659/500000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2644921339/10000000000) := cos_encl2 _ (1899/1024) (isub (-147641659/500000000) (-2644921339/10000000000) (imul_py (-2799056801/10000000000) (-1399348859/5000000000) pt136.1 hd11.1 (by norm_num)) (imul_px (-153776379/10000000000) (153776379/10000000000) pt136.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (9554208409/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (9645110101/10000000000) := sin_encl2 _ (1899/1024) (iadd (9554208409/10000000000) (9645110101/10000000000) (imul_nn (479952173/500000000) (192005501/200000000) pt136.2 hd11.1 (by norm_num)) (imul_nx (-44835051/10000000000) (44835051/10000000000) pt136.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-147641659/500000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-2644921339/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (9554208409/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (9645110101/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-153026009/2500000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-264056453/5000000000) := imul_px (-153026009/2500000000) (-264056453/5000000000) hp11 hc11 (by norm_num)
  have hi11 : (953847039/5000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (999685803/5000000000) := imul_nn (953847039/5000000000) (999685803/5000000000) hp11 hs11 (by norm_num)
  have hS11 : (433584389/2000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (630976087/2000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (612591921/2500000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (426439773/1250000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (3159691/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (3284789/16777216) := rpow_mid 12 (by norm_num) rp85 rp86 h1 h2
  have hx12r : (35288159333626081663/1024000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (70643411146848439097/2048000000000000000) := imul_nn (35288159333626081663/1024000000000000000) (70643411146848439097/2048000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (3193033/1048576) (3227447/1048576) hx12r (by norm_num)
  have hd12 := dtrig _ (3135/1024) (17207/1048576) (by norm_num) hx12
  have hc12r : (-9981086949/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1990698879/2000000000) := cos_encl2 _ (3135/1024) (isub (-9981086949/10000000000) (-1990698879/2000000000) (imul_py (-4983980863/5000000000) (-4983309809/5000000000) pt137.1 hd12.1 (by norm_num)) (imul_px (-13125223/10000000000) (13125223/10000000000) pt137.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (159039049/2500000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (963409881/10000000000) := sin_encl2 _ (3135/1024) (iadd (159039049/2500000000) (963409881/10000000000) (imul_nn (99966149/1250000000) (159967377/2000000000) pt137.2 hd12.1 (by norm_num)) (imul_nx (-40893249/2500000000) (40893249/2500000000) pt137.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-9981086949/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-1990698879/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (159039049/2500000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (963409881/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-977091927/5000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-187456409/1000000000) := imul_px (-977091927/5000000000) (-187456409/1000000000) hp12 hc12 (by norm_num)
  have hi12 : (119808733/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (188624751/10000000000) := imul_nn (119808733/10000000000) (188624751/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (213738091/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (256063269/2000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (2570176417/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (720028587/2000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (2994255/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (3116699/16777216) := rpow_mid 13 (by norm_num) rp88 rp89 h1 h2
  have hx13r : (36424845825297966399/1024000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (7291894528329942247/204800000000000000) := imul_nn (36424845825297966399/1024000000000000000) (7291894528329942247/204800000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (4357051/1048576) (4393029/1048576) hx13r (by norm_num)
  have hd13 := dtrig _ (8545/2048) (17989/1048576) (by norm_num) hx13
  have hc13r : (-5288723549/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2496840251/5000000000) := cos_encl2 _ (8545/2048) (isub (-5288723549/10000000000) (-2496840251/5000000000) (imul_py (-5141580339/10000000000) (-160650741/312500000) pt138.1 hd13.1 (by norm_num)) (imul_nx (-14714321/1000000000) (14714321/1000000000) pt138.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-4332580911/5000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4243742687/5000000000) := sin_encl2 _ (8545/2048) (iadd (-4332580911/5000000000) (-4243742687/5000000000) (imul_py (-8576954683/10000000000) (-8575692513/10000000000) pt138.2 hd13.1 (by norm_num)) (imul_nx (-88207139/10000000000) (88207139/10000000000) pt138.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-5288723549/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-2496840251/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-4332580911/5000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-4243742687/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-491242391/5000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-891229677/10000000000) := imul_px (-491242391/5000000000) (-891229677/10000000000) hp13 hc13 (by norm_num)
  have hi13 : (-1609724831/10000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-1514774293/10000000000) := imul_px (-1609724831/10000000000) (-1514774293/10000000000) hp13 hs13 (by norm_num)
  have hS13 : (-768746691/10000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (97271667/2500000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (480225793/5000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (1042684321/5000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (1424409/8388608) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (2968751/16777216) := rpow_mid 14 (by norm_num) rp103 rp104 h1 h2
  have hx14r : (468465664223161979/12800000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (9378220102957198151/256000000000000000) := imul_nn (468465664223161979/12800000000000000) (9378220102957198151/256000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (2717195/524288) (2735605/524288) hx14r (by norm_num)
  have hd14 := dtrig _ (5325/1024) (9205/524288) (by norm_num) hx14
  have hc14r : (2265538203/5000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (4841985461/10000000000) := cos_encl2 _ (5325/1024) (isub (2265538203/5000000000) (4841985461/10000000000) (imul_nn (937233949/2000000000) (2343446061/5000000000) pt139.1 hd14.1 (by norm_num)) (imul_nx (-155093339/10000000000) (155093339/10000000000) pt139.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-8915919759/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8749981377/10000000000) := sin_encl2 _ (5325/1024) (iadd (-8915919759/10000000000) (-8749981377/10000000000) (imul_py (-4416815659/5000000000) (-4416134909/5000000000) pt139.2 hd14.1 (by norm_num)) (imul_px (-82288441/10000000000) (82288441/10000000000) pt139.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (2265538203/5000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (4841985461/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-8915919759/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-8749981377/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (48086837/625000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (856795859/10000000000) := imul_nn (48086837/625000000) (856795859/10000000000) hp14 hc14 (by norm_num)
  have hi14 : (-1577684027/10000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-297154241/2000000000) := imul_px (-1577684027/10000000000) (-297154241/2000000000) hp14 hs14 (by norm_num)
  have hS14 : (642701/10000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (1245882527/10000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-617232441/10000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (599597437/10000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have e1 := imul_py (-428272119/10000000000) (-105443/5000000000) hM hS14 (by norm_num)
  have e2 := imul_px (-8568018099/10000000000) (8323220477/10000000000) hT hI14 (by norm_num)
  have e3 := icmul (336607859/312500000) (5997571013/5000000000) (((14:ℕ)):ℝ) (by positivity) hr14 (by norm_num)
  have hPR : (177516127/1000000000) ≤ PRe 14 σ t ∧ PRe 14 σ t ≤ (20318151617/10000000000) := iadd (177516127/1000000000) (20318151617/10000000000) (iadd (-4498145109/5000000000) (8323009591/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (4456541/5000000000) (17294528497/10000000000) hT hS14 (by norm_num)
  have f2 := imul_nx (-206111619/10000000000) (53043413/2500000000) hM hI14 (by norm_num)
  have f3 := icmul (-11043788189/5000000000) (-2080079687/1000000000) (((14:ℕ)):ℝ) (by positivity) hi14 (by norm_num)
  have hPI : (205975363/100000000) ≤ PIm 14 σ t ∧ PIm 14 σ t ≤ (19794108247/5000000000) := isub (205975363/100000000) (19794108247/5000000000) (isub (-20326057/1000000000) (4375160029/2500000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (21/32) ≤ σ ∧ σ ≤ (43/64) := ⟨h1, h2⟩
  have h2s : (5/16) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (11/32) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-294523577/10000000000) (-126227947/5000000000) hM hr14 (by norm_num)
  have u2 := imul_px (-21900380471/10000000000) (-2060491883/1000000000) hT hi14 (by norm_num)
  have hY := iadd (-1387181503/625000000) (-5214343681/2500000000) u1 u2 (by norm_num)
  have v1 := imul_nn (2667504579/2500000000) (1189348119/1000000000) hT hr14 (by norm_num)
  have v2 := imul_nx (121879669/2500000000) (108465777/2000000000) hM hi14 (by norm_num)
  have hYI := isub (10127689431/10000000000) (5702981257/5000000000) v1 v2 (by norm_num)
  have hm := imul_py (-2309570313/10000000000) (-269165039/1250000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-38584553957/200000000) (-481353266239/2500000000) hm hsq (by norm_num)
  have hwi := imul_nn (8667602539/2000000000) (47717132569/10000000000) hT h2s (by norm_num)
  have g1 := imul_py (-165295430259/10000000000) (-148139238739/10000000000) hw hr14 (by norm_num)
  have g2 := imul_px (-7528255787/10000000000) (-3219518567/5000000000) hwi hi14 (by norm_num)
  have hZ := iadd (-86411843023/5000000000) (-154578275873/10000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (3334380723/10000000000) (4088384159/10000000000) hwi hr14 (by norm_num)
  have g4 := imul_nx (71518082241/2500000000) (60874234467/2000000000) hw hi14 (by norm_num)
  have hZI := isub (-75259197903/2500000000) (-56396788961/2000000000) g3 g4 (by norm_num)
  have hPR2 : (2235027243/2000000000) ≤ PRe2 14 σ t ∧ PRe2 14 σ t ≤ (30495494857/10000000000) := PRe2_encl 14 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (6551334689/5000000000) ≤ PIm2 14 σ t ∧ PIm2 14 σ t ≤ (16422947959/5000000000) := PIm2_encl 14 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (2235027243/2000000000)^2 ≤ PRe2 14 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (6551334689/5000000000)^2 ≤ PIm2 14 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 14 σ t (21/32) (43/64) (28429/2048) (2968751/16777216) (2235027243/2000000000) (6551334689/5000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp14.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile6 (σ t : ℝ) (h1 : (21/32) ≤ σ) (h2 : σ ≤ (43/64)) (h3 : (28429/2048) ≤ t) (h4 : t ≤ (3557/256)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (28429/2048) ≤ t ∧ t ≤ (3557/256) := ⟨h3, h4⟩
  have hM : (-11/32) ≤ σ - 1 ∧ σ - 1 ≤ (-21/64) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (10530895/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5322787/8388608) := rpow_mid 2 (by norm_num) rp55 rp56 h1 h2
  have hx2r : (9852740598056104503/1024000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (1232762260627443269/128000000000000000) := imul_nn (9852740598056104503/1024000000000000000) (1232762260627443269/128000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (437601/131072) (438815/131072) hx2r (by norm_num)
  have hd2 := dtrig _ (6847/2048) (607/131072) (by norm_num) hx2
  have hc2r : (-2451653103/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1957590989/2000000000) := cos_encl2 _ (6847/2048) (isub (-2451653103/2500000000) (-1957590989/2000000000) (imul_py (-9797336209/10000000000) (-2449307787/2500000000) pt0.1 hd2.1 (by norm_num)) (imul_nx (-9276203/10000000000) (9276203/10000000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-512105091/2500000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1957655121/10000000000) := sin_encl2 _ (6847/2048) (iadd (-512105091/2500000000) (-1957655121/10000000000) (imul_py (-2003048483/10000000000) (-1001513501/5000000000) pt0.2 hd2.1 (by norm_num)) (imul_nx (-45371881/10000000000) (45371881/10000000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-2451653103/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-1957590989/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-512105091/2500000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-1957655121/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-6222547181/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-6143803941/10000000000) := imul_px (-6222547181/10000000000) (-6143803941/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (-1299775277/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-1228801043/10000000000) := imul_px (-1299775277/10000000000) (-1228801043/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (3777452819/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (3856196059/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-1299775277/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-1228801043/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (4009811/8388608) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (8158479/16777216) := rpow_mid 3 (by norm_num) rp58 rp59 h1 h2
  have hx3r : (15616224377259601681/1024000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (3907763910795629443/256000000000000000) := imul_nn (15616224377259601681/1024000000000000000) (3907763910795629443/256000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (1406927/524288) (1414705/524288) hx3r (by norm_num)
  have hd3 := dtrig _ (5511/2048) (3889/524288) (by norm_num) hx3
  have hc3r : (-9033843731/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4484488641/5000000000) := cos_encl2 _ (5511/2048) (isub (-9033843731/10000000000) (-4484488641/5000000000) (imul_py (-1125191791/1250000000) (-1800257337/2000000000) pt3.1 hd3.1 (by norm_num)) (imul_px (-32309403/10000000000) (32309403/10000000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (536104901/1250000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (2211250011/5000000000) := sin_encl2 _ (5511/2048) (iadd (536104901/1250000000) (2211250011/5000000000) (imul_nn (4355609699/10000000000) (4355729531/10000000000) pt3.2 hd3.1 (by norm_num)) (imul_nx (-66770491/10000000000) (66770491/10000000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-9033843731/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-4484488641/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (536104901/1250000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (2211250011/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-549125853/1250000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-4287231417/10000000000) := imul_px (-549125853/1250000000) (-4287231417/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (512523491/2500000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (537646913/2500000000) := imul_nn (512523491/2500000000) (537646913/2500000000) hp3 hs3 (by norm_num)
  have hS3 : (-123110801/2000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-215517679/5000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (750318687/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (921786609/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (1652535/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (6754889/16777216) := rpow_mid 4 (by norm_num) rp61 rp62 h1 h2
  have hx4r : (19705481196125428491/1024000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (246552452125330723/12800000000000000) := imul_nn (19705481196125428491/1024000000000000000) (246552452125330723/12800000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (206609/524288) (216303/524288) hx4r (by norm_num)
  have hd4 := dtrig _ (413/1024) (4847/524288) (by norm_num) hx4
  have hc4r : (2290238073/2500000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9233913227/10000000000) := cos_encl2 _ (413/1024) (isub (2290238073/2500000000) (9233913227/10000000000) (imul_nn (1149654529/1250000000) (9197629287/10000000000) pt6.1 hd4.1 (by norm_num)) (imul_px (-1814197/500000000) (1814197/500000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (767908989/2000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (2004887671/5000000000) := sin_encl2 _ (413/1024) (iadd (767908989/2000000000) (2004887671/5000000000) (imul_nn (1962288141/5000000000) (784948801/2000000000) pt6.2 hd4.1 (by norm_num)) (imul_px (-85031337/10000000000) (85031337/10000000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (2290238073/2500000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (9233913227/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (767908989/2000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (2004887671/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (144374793/400000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (3717783623/10000000000) := imul_nn (144374793/400000000) (3717783623/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (1512761689/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (1614426813/10000000000) := imul_nn (1512761689/10000000000) (1614426813/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (149690791/500000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (657349653/2000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (282885047/1250000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (1268106711/5000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (5689829/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (5834733/16777216) := rpow_mid 5 (by norm_num) rp64 rp65 h1 h2
  have hx5r : (45754710412562504643/2048000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (572477065453125943/25600000000000000) := imul_nn (45754710412562504643/2048000000000000000) (572477065453125943/25600000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3661217/1048576) (3683935/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (7173/2048) (11359/1048576) (by norm_num) hx5
  have hc5r : (-4697111041/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4658589409/5000000000) := cos_encl2 _ (7173/2048) (isub (-4697111041/5000000000) (-4658589409/5000000000) (imul_py (-935597493/1000000000) (-935542597/1000000000) pt9.1 hd5.1 (by norm_num)) (imul_nx (-2390447/625000000) (2390447/625000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-3632035793/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-342912607/1000000000) := sin_encl2 _ (7173/2048) (iadd (-3632035793/10000000000) (-342912607/1000000000) (imul_py (-3530684513/10000000000) (-70609547/200000000) pt9.2 hd5.1 (by norm_num)) (imul_nx (-1266891/125000000) (1266891/125000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-4697111041/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-4658589409/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-3632035793/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-342912607/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-1633548069/5000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-1579915113/5000000000) := imul_px (-1633548069/5000000000) (-1579915113/5000000000) hp5 hc5 (by norm_num)
  have hi5 : (-252627839/2000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-9303637/80000000) := imul_px (-252627839/2000000000) (-9303637/80000000) hp5 hs5 (by norm_num)
  have hS5 : (-136640159/5000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (126918039/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (999941181/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (1373258797/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (5033839/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (1294191/4194304) := rpow_mid 6 (by norm_num) rp67 rp68 h1 h2
  have hx6r : (50937929950657822909/2048000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (1274657686409471473/51200000000000000) := imul_nn (50937929950657822909/2048000000000000000) (1274657686409471473/51200000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (3157395/524288) (3169901/524288) hx6r (by norm_num)
  have hd6 := dtrig _ (6179/1024) (6253/524288) (by norm_num) hx6
  have hc6r : (9661498189/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4860485823/5000000000) := cos_encl2 _ (6179/1024) (isub (9661498189/10000000000) (4860485823/5000000000) (imul_nn (302840321/312500000) (9691579563/10000000000) pt12.1 hd6.1 (by norm_num)) (imul_nx (-29392083/10000000000) (29392083/10000000000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-515998357/2000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2348640333/10000000000) := sin_encl2 _ (6179/1024) (iadd (-515998357/2000000000) (-2348640333/10000000000) (imul_py (-2464403697/10000000000) (-2464228421/10000000000) pt12.2 hd6.1 (by norm_num)) (imul_px (-14448511/1250000000) (14448511/1250000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (9661498189/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (4860485823/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-515998357/2000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-2348640333/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (724709427/2500000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (1499747517/5000000000) := imul_nn (724709427/2500000000) (1499747517/5000000000) hp6 hc6 (by norm_num)
  have hi6 : (-199020037/2500000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-704686481/10000000000) := imul_px (-199020037/2500000000) (-704686481/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (262555739/1000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (3126413073/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (203861033/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (167143079/2500000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (2269287/8388608) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (4678693/16777216) := rpow_mid 7 (by norm_num) rp70 rp71 h1 h2
  have hx7r : (55320279627466940591/2048000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (1730400600048229407/64000000000000000) := imul_nn (55320279627466940591/2048000000000000000) (1730400600048229407/64000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (985195/524288) (998805/524288) hx7r (by norm_num)
  have hd7 := dtrig _ (3875/2048) (6805/524288) (by norm_num) hx7
  have hc7r : (-3281094659/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-37931529/125000000) := cos_encl2 _ (3875/2048) (isub (-3281094659/10000000000) (-37931529/125000000) (imul_py (-3157941493/10000000000) (-1578837743/5000000000) pt15.1 hd7.1 (by norm_num)) (imul_px (-61576583/5000000000) (61576583/5000000000) pt15.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (2361622377/2500000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (1905853159/2000000000) := sin_encl2 _ (3875/2048) (iadd (2361622377/2500000000) (1905853159/2000000000) (imul_nn (4743739017/5000000000) (9488277269/10000000000) pt15.2 hd7.1 (by norm_num)) (imul_nx (-20494263/5000000000) (20494263/5000000000) pt15.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-3281094659/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-37931529/125000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (2361622377/2500000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (1905853159/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-457502443/5000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-410449627/5000000000) := imul_px (-457502443/5000000000) (-410449627/5000000000) hp7 hc7 (by norm_num)
  have hi7 : (2555465201/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (332180479/1250000000) := imul_nn (2555465201/10000000000) (332180479/1250000000) hp7 hs7 (by norm_num)
  have hS7 : (213819063/1250000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (2305513819/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (1379663117/5000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (831504037/2500000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (4149121/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (2143075/8388608) := rpow_mid 8 (by norm_num) rp73 rp74 h1 h2
  have hx8r : (59116443588389476529/2048000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (7396573563758345939/256000000000000000) := imul_nn (59116443588389476529/2048000000000000000) (7396573563758345939/256000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (1957013/524288) (1971563/524288) hx8r (by norm_num)
  have hd8 := dtrig _ (7673/2048) (7275/524288) (by norm_num) hx8
  have hc8r : (-4152000693/5000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4072684779/5000000000) := cos_encl2 _ (7673/2048) (isub (-4152000693/5000000000) (-4072684779/5000000000) (imul_py (-514067587/625000000) (-514018097/625000000) pt18.1 hd8.1 (by norm_num)) (imul_nx (-39459997/5000000000) (39459997/5000000000) pt18.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-2900832153/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1114570987/2000000000) := sin_encl2 _ (7673/2048) (iadd (-2900832153/5000000000) (-1114570987/2000000000) (imul_py (-2843766697/5000000000) (-5686985847/10000000000) pt18.2 hd8.1 (by norm_num)) (imul_nx (-3566591/312500000) (3566591/312500000) pt18.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-4152000693/5000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-4072684779/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-2900832153/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-1114570987/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-530365043/2500000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-2014405959/10000000000) := imul_px (-530365043/2500000000) (-2014405959/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (-370544247/2500000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-275641077/2000000000) := imul_px (-370544247/2500000000) (-275641077/2000000000) hp8 hs8 (by norm_num)
  have hS8 : (-102726917/2500000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (14555393/500000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (638574623/5000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (1947810763/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (3833433/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (991833/4194304) := rpow_mid 9 (by norm_num) rp76 rp77 h1 h2
  have hx9r : (15616224377266197209/512000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (7815527821588103827/256000000000000000) := imul_nn (15616224377266197209/512000000000000000) (7815527821588103827/256000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (5628435/1048576) (5659117/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (11023/2048) (15341/1048576) (by norm_num) hx9
  have hc9r : (1523501553/2500000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (3162016863/5000000000) := cos_encl2 _ (11023/2048) (isub (1523501553/2500000000) (3162016863/5000000000) (imul_nn (388042981/625000000) (3104676121/5000000000) pt21.1 hd9.1 (by norm_num)) (imul_nx (-28670371/2500000000) (28670371/2500000000) pt21.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-19823659/25000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7746935093/10000000000) := sin_encl2 _ (11023/2048) (iadd (-19823659/25000000) (-7746935093/10000000000) (imul_py (-1959654701/2500000000) (-7837779889/10000000000) pt21.2 hd9.1 (by norm_num)) (imul_px (-22711199/2500000000) (22711199/2500000000) pt21.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (1523501553/2500000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (3162016863/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-19823659/25000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-7746935093/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (1392421991/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (1495453201/10000000000) := imul_nn (1392421991/10000000000) (1495453201/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (-75003659/400000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-221262549/1250000000) := imul_px (-75003659/400000000) (-221262549/1250000000) hp9 hs9 (by norm_num)
  have hS9 : (981514323/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (1786561061/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-597942229/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (177710371/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (1785725/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (231393/1048576) := rpow_mid 10 (by norm_num) rp79 rp80 h1 h2
  have hx10r : (6546019160870112419/204800000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (4095147587891497233/128000000000000000) := imul_nn (6546019160870112419/204800000000000000) (4095147587891497233/128000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (286577/524288) (302735/524288) hx10r (by norm_num)
  have hd10 := dtrig _ (1151/2048) (8079/524288) (by norm_num) hx10
  have hc10r : (261835247/312500000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (133499429/156250000) := cos_encl2 _ (1151/2048) (isub (261835247/312500000) (133499429/156250000) (imul_nn (8460843359/10000000000) (8461848001/10000000000) pt24.1 hd10.1 (by norm_num)) (imul_px (-16423091/2000000000) (16423091/2000000000) pt24.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (5197870341/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (27296441/50000000) := sin_encl2 _ (1151/2048) (iadd (5197870341/10000000000) (27296441/50000000) (imul_nn (5328262931/10000000000) (532889561/1000000000) pt24.2 hd10.1 (by norm_num)) (imul_px (-13039259/1000000000) (13039259/1000000000) pt24.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (261835247/312500000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (133499429/156250000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (5197870341/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (27296441/50000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (891810887/5000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (942713421/5000000000) := imul_nn (891810887/5000000000) (942713421/5000000000) hp10 hc10 (by norm_num)
  have hi10 : (1106496693/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (1204720569/10000000000) := imul_nn (1106496693/10000000000) (1204720569/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (2765136097/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (3671987903/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (15892327/312500000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (69121547/500000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (837479/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (3477813/16777216) := rpow_mid 11 (by norm_num) rp82 rp83 h1 h2
  have hx11r : (34084882355179125593/1024000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (8529313485346978491/256000000000000000) := imul_nn (34084882355179125593/1024000000000000000) (8529313485346978491/256000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (1960599/1048576) (1994089/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (1931/1024) (16745/1048576) (by norm_num) hx11
  have hc11r : (-649897587/2000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1472708497/5000000000) := cos_encl2 _ (1931/1024) (isub (-649897587/2000000000) (-1472708497/5000000000) (imul_py (-1548824977/5000000000) (-123890199/400000000) pt27.1 hd11.1 (by norm_num)) (imul_px (-151837981/10000000000) (151837981/10000000000) pt27.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (4728725953/5000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (9557598737/10000000000) := sin_encl2 _ (1931/1024) (iadd (4728725953/5000000000) (9557598737/10000000000) (imul_nn (1901383827/2000000000) (2377032877/2500000000) pt27.2 hd11.1 (by norm_num)) (imul_nx (-49467229/10000000000) (49467229/10000000000) pt27.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-649897587/2000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-1472708497/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (4728725953/5000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (9557598737/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-67359873/1000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-7351413/125000000) := imul_px (-67359873/1000000000) (-7351413/125000000) hp11 hc11 (by norm_num)
  have hi11 : (944187327/5000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (990615521/5000000000) := imul_nn (944187327/5000000000) (990615521/5000000000) hp11 hs11 (by norm_num)
  have hS11 : (2091537367/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (3083874863/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (1198464559/5000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (1681830991/5000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (3159691/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (3284789/16777216) := rpow_mid 12 (by norm_num) rp85 rp86 h1 h2
  have hx12r : (70643411146796414027/2048000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (8838812953299092401/256000000000000000) := imul_nn (70643411146796414027/2048000000000000000) (8838812953299092401/256000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (3227289/1048576) (3261799/1048576) hx12r (by norm_num)
  have hd12 := dtrig _ (6337/2048) (17255/1048576) (by norm_num) hx12
  have hc12r : (-9996579471/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9979647929/10000000000) := cos_encl2 _ (6337/2048) (isub (-9996579471/10000000000) (-9979647929/10000000000) (imul_py (-9988789913/10000000000) (-9987437487/10000000000) pt30.1 hd12.1 (by norm_num)) (imul_px (-3894779/5000000000) (3894779/5000000000) pt30.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (154465317/5000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (637738797/10000000000) := sin_encl2 _ (6337/2048) (iadd (154465317/5000000000) (637738797/10000000000) (imul_nn (473302669/10000000000) (236683381/5000000000) pt30.2 hd12.1 (by norm_num)) (imul_nx (-32874407/2000000000) (32874407/2000000000) pt30.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-9996579471/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-9979647929/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (154465317/5000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (637738797/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-391443423/2000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-375897929/2000000000) := imul_px (-391443423/2000000000) (-375897929/2000000000) hp12 hc12 (by norm_num)
  have hi12 : (14545401/2500000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (124862039/10000000000) := imul_nn (14545401/2500000000) (124862039/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (33580063/2500000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (602192609/5000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (1227555361/5000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (3488524021/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (2994255/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (3116699/16777216) := rpow_mid 13 (by norm_num) rp88 rp89 h1 h2
  have hx13r : (72918945283247368971/2048000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (912352486449386351/25600000000000000) := imul_nn (72918945283247368971/2048000000000000000) (912352486449386351/25600000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (4392509/1048576) (4428227/1048576) hx13r (by norm_num)
  have hd13 := dtrig _ (4307/1024) (17859/1048576) (by norm_num) hx13
  have hc13r : (-4998694231/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2350048667/5000000000) := cos_encl2 _ (4307/1024) (isub (-4998694231/10000000000) (-2350048667/5000000000) (imul_py (-1212436871/2500000000) (-4849044081/10000000000) pt33.1 hd13.1 (by norm_num)) (imul_nx (-148946747/10000000000) (148946747/10000000000) pt33.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-1765576169/2000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2165353461/2500000000) := sin_encl2 _ (4307/1024) (iadd (-1765576169/2000000000) (-2165353461/2500000000) (imul_py (-2186320387/2500000000) (-8744013141/10000000000) pt33.2 hd13.1 (by norm_num)) (imul_nx (-82599297/10000000000) (82599297/10000000000) pt33.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-4998694231/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-2350048667/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-1765576169/2000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-2165353461/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-29018941/312500000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-838833447/10000000000) := imul_px (-29018941/312500000) (-838833447/10000000000) hp13 hc13 (by norm_num)
  have hi13 : (-1639953101/10000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-1545815569/10000000000) := imul_px (-1639953101/10000000000) (-1545815569/10000000000) hp13 hs13 (by norm_num)
  have hS13 : (-39714293/500000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (365551771/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (815157621/10000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (485677113/2500000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (1424409/8388608) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (2968751/16777216) := rpow_mid 14 (by norm_num) rp103 rp104 h1 h2
  have hx14r : (937822010295068791/25600000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (1173390865180581583/32000000000000000) := imul_nn (937822010295068791/25600000000000000) (1173390865180581583/32000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (5471199/1048576) (5508129/1048576) hx14r (by norm_num)
  have hd14 := dtrig _ (5361/1024) (18465/1048576) (by norm_num) hx14
  have hc14r : (2420577719/5000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (2573524477/5000000000) := cos_encl2 _ (5361/1024) (isub (2420577719/5000000000) (2573524477/5000000000) (imul_nn (998743/2000000) (312155587/625000000) pt36.1 hd14.1 (by norm_num)) (imul_nx (-76279781/5000000000) (76279781/5000000000) pt36.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-1750276839/2000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8574139053/10000000000) := sin_encl2 _ (5361/1024) (iadd (-1750276839/2000000000) (-8574139053/10000000000) (imul_py (-8663433253/10000000000) (-1732417999/2000000000) pt36.2 hd14.1 (by norm_num)) (imul_px (-43975471/5000000000) (43975471/5000000000) pt36.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (2420577719/5000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (2573524477/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-1750276839/2000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-8574139053/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (32881667/400000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (182155451/2000000000) := imul_nn (32881667/400000000) (182155451/2000000000) hp14 hc14 (by norm_num)
  have hi14 : (-774284619/5000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-1455912689/10000000000) := imul_px (-774284619/5000000000) (-1455912689/10000000000) hp14 hs14 (by norm_num)
  have hS14 : (5551163/2000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (638164513/5000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-733411617/10000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (486795763/10000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (84993/524288) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (1418667/8388608) := rpow_mid 15 (by norm_num) rp140 rp141 h1 h2
  have hx15r : (76987159167108033259/2048000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (37627088145795863/1000000000000000) := imul_nn (76987159167108033259/2048000000000000000) (37627088145795863/1000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 5 (6475435/1048576) (6512981/1048576) hx15r (by norm_num)
  have hd15 := dtrig _ (3171/512) (18773/1048576) (by norm_num) hx15
  have hc15r : (9942027229/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (9975743843/10000000000) := cos_encl2 _ (3171/512) (isub (9942027229/10000000000) (9975743843/10000000000) (imul_nn (9958087443/10000000000) (9959683629/10000000000) pt39.1 hd15.1 (by norm_num)) (imul_nx (-8030107/5000000000) (8030107/5000000000) pt39.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (-1075363329/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-179649149/2500000000) := sin_encl2 _ (3171/512) (iadd (-1075363329/10000000000) (-179649149/2500000000) (imul_py (-448525923/5000000000) (-896908079/10000000000) pt39.2 hd15.1 (by norm_num)) (imul_px (-178311483/10000000000) (178311483/10000000000) pt39.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (9942027229/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (9975743843/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (-1075363329/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (-179649149/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (1611714783/10000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (1687080693/10000000000) := imul_nn (1611714783/10000000000) (1687080693/10000000000) hp15 hc15 (by norm_num)
  have hi15 : (-181863603/10000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (-23298523/2000000000) := imul_px (-181863603/10000000000) (-23298523/2000000000) hp15 hs15 (by norm_num)
  have hS15 : (819735299/5000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (2963409719/10000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-45763761/500000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (92575787/2500000000) := SI_step 14 hI14 hi15 (by norm_num)
  have e1 := imul_py (-1018672091/10000000000) (-537951289/10000000000) hM hS15 (by norm_num)
  have e2 := imul_px (-12717320147/10000000000) (2572594331/5000000000) hT hI15 (by norm_num)
  have e3 := icmul (4835144349/2000000000) (5061242079/2000000000) (((15:ℕ)):ℝ) (by positivity) hr15 (by norm_num)
  have hPR : (10439729507/10000000000) ≤ PRe 15 σ t ∧ PRe 15 σ t ≤ (3739180971/1250000000) := iadd (10439729507/10000000000) (3739180971/1250000000) (iadd (-6867996119/5000000000) (4607237373/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (22758061343/10000000000) (10293797237/2500000000) hT hS15 (by norm_num)
  have f2 := imul_nx (-31822927/2500000000) (314625857/10000000000) hM hI15 (by norm_num)
  have f3 := icmul (-545590809/2000000000) (-69895569/400000000) (((15:ℕ)):ℝ) (by positivity) hi15 (by norm_num)
  have hPI : (24190824711/10000000000) ≤ PIm 15 σ t ∧ PIm 15 σ t ≤ (44030434701/10000000000) := isub (24190824711/10000000000) (44030434701/10000000000) (isub (11221717743/5000000000) (2581405041/625000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (21/32) ≤ σ ∧ σ ≤ (43/64) := ⟨h1, h2⟩
  have h2s : (5/16) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (11/32) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-579933989/10000000000) (-528843913/10000000000) hM hr15 (by norm_num)
  have u2 := imul_px (-631727379/2500000000) (-202134311/1250000000) hT hi15 (by norm_num)
  have hY := iadd (-621368701/2000000000) (-2145918401/10000000000) u1 u2 (by norm_num)
  have v1 := imul_nn (894910929/400000000) (23441195411/10000000000) hT hr15 (by norm_num)
  have v2 := imul_nx (38224139/10000000000) (31257807/5000000000) hM hi15 (by norm_num)
  have hYI := isub (22310257611/10000000000) (2925371409/1250000000) v1 v2 (by norm_num)
  have hm := imul_py (-2309570313/10000000000) (-269165039/1250000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-966444778443/5000000000) (-241133930981/1250000000) hm hsq (by norm_num)
  have hwi := imul_nn (1735168457/400000000) (11940612793/2500000000) hT h2s (by norm_num)
  have g1 := imul_py (-326094065313/10000000000) (-62182259399/2000000000) hw hr15 (by norm_num)
  have g2 := imul_px (-434312573/5000000000) (-505335777/10000000000) hwi hi15 (by norm_num)
  have hZ := iadd (-326962690459/10000000000) (-77854158193/2500000000) g1 g2 (by norm_num)
  have g3 := imul_nn (436968227/625000000) (8057910923/10000000000) hwi hr15 (by norm_num)
  have g4 := imul_nx (5618064437/2500000000) (17576112951/5000000000) hw hi15 (by norm_num)
  have hZI := isub (-2816073427/1000000000) (-576573873/400000000) g3 g4 (by norm_num)
  have hPR2 : (1939245863/2000000000) ≤ PRe2 15 σ t ∧ PRe2 15 σ t ≤ (29736777117/10000000000) := PRe2_encl 15 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (12332890551/10000000000) ≤ PIm2 15 σ t ∧ PIm2 15 σ t ≤ (2049701637/625000000) := PIm2_encl 15 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (1939245863/2000000000)^2 ≤ PRe2 15 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (12332890551/10000000000)^2 ≤ PIm2 15 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 15 σ t (21/32) (43/64) (3557/256) (1418667/8388608) (1939245863/2000000000) (12332890551/10000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp15.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile7 (σ t : ℝ) (h1 : (43/64) ≤ σ) (h2 : σ ≤ (11/16)) (h3 : (14201/1024) ≤ t) (h4 : t ≤ (28429/2048)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (14201/1024) ≤ t ∧ t ≤ (28429/2048) := ⟨h3, h4⟩
  have hM : (-21/64) ≤ σ - 1 ∧ σ - 1 ≤ (-5/16) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (651091/1048576) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (2632725/4194304) := rpow_mid 2 (by norm_num) rp105 rp106 h1 h2
  have hx2r : (4921691555559278907/512000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (9852740598081974893/1024000000000000000) := imul_nn (4921691555559278907/512000000000000000) (9852740598081974893/1024000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (3491061/1048576) (3500811/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (1707/512) (4875/1048576) (by norm_num) hx2
  have hc2r : (-38376511/39062500) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9806501683/10000000000) := cos_encl2 _ (1707/512) (isub (-38376511/39062500) (-9806501683/10000000000) (imul_py (-981549729/1000000000) (-9815391209/10000000000) pt127.1 hd2.1 (by norm_num)) (imul_nx (-4444763/5000000000) (4444763/5000000000) pt127.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-489426043/2500000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-933207913/5000000000) := sin_encl2 _ (1707/512) (iadd (-489426043/2500000000) (-933207913/5000000000) (imul_py (-478017583/2500000000) (-956024833/5000000000) pt127.2 hd2.1 (by norm_num)) (imul_nx (-570423/125000000) (570423/125000000) pt127.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-38376511/39062500) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-9806501683/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-489426043/2500000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-933207913/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-15416687/25000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-1522284743/2500000000) := imul_px (-15416687/25000000) (-1522284743/2500000000) hp2 hc2 (by norm_num)
  have hi2 : (-38401013/312500000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-144863909/1250000000) := imul_px (-38401013/312500000) (-144863909/1250000000) hp2 hs2 (by norm_num)
  have hS2 : (9583313/25000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (977715257/2500000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-38401013/312500000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-144863909/1250000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (3941567/8388608) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (8019627/16777216) := rpow_mid 3 (by norm_num) rp107 rp108 h1 h2
  have hx3r : (7800696555681297389/512000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (31232448754570972571/2048000000000000000) := imul_nn (7800696555681297389/512000000000000000) (31232448754570972571/2048000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (1399515/524288) (1407269/524288) hx3r (by norm_num)
  have hd3 := dtrig _ (2741/1024) (3877/524288) (by norm_num) hx3
  have hc3r : (-2243026289/2500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1113195341/1250000000) := cos_encl2 _ (2741/1024) (isub (-2243026289/2500000000) (-1113195341/1250000000) (imul_py (-1787791229/2000000000) (-8938711739/10000000000) pt128.1 hd3.1 (by norm_num)) (imul_px (-33149011/10000000000) (33149011/10000000000) pt128.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (1104131863/2500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (2274426719/5000000000) := sin_encl2 _ (2741/1024) (iadd (1104131863/2500000000) (2274426719/5000000000) (imul_nn (2241314581/5000000000) (280171983/625000000) pt128.2 hd3.1 (by norm_num)) (imul_nx (-6610171/1000000000) (6610171/1000000000) pt128.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-2243026289/2500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-1113195341/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (1104131863/2500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (2274426719/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-1072182309/2500000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-2092234621/5000000000) := imul_px (-1072182309/2500000000) (-2092234621/5000000000) hp3 hc3 (by norm_num)
  have hi3 : (259399993/1250000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (217438387/1000000000) := imul_nn (259399993/1250000000) (217438387/1000000000) hp3 hs3 (by norm_num)
  have hS3 : (-113851009/2500000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-136804107/5000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (105795941/1250000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (507736299/5000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (6468499/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (6610145/16777216) := rpow_mid 4 (by norm_num) rp109 rp110 h1 h2
  have hx4r : (9843383111125161279/512000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1970548119615132731/102400000000000000) := imul_nn (9843383111125161279/512000000000000000) (1970548119615132731/102400000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (393687/1048576) (413225/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (197/512) (9769/1048576) (by norm_num) hx4
  have hc4r : (2308373379/2500000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (930383281/1000000000) := cos_encl2 _ (197/512) (isub (2308373379/2500000000) (930383281/1000000000) (imul_nn (9268462037/10000000000) (9268864289/10000000000) pt129.1 hd4.1 (by norm_num)) (imul_px (-34968521/10000000000) (34968521/10000000000) pt129.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (3666903329/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (191988597/500000000) := sin_encl2 _ (197/512) (iadd (3666903329/10000000000) (191988597/500000000) (imul_nn (938314047/2500000000) (3753419081/10000000000) pt129.2 hd4.1 (by norm_num)) (imul_px (-86352859/10000000000) (86352859/10000000000) pt129.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (2308373379/2500000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (930383281/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (3666903329/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (191988597/500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (1779998647/5000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (733133363/2000000000) := imul_nn (1779998647/5000000000) (733133363/2000000000) hp4 hc4 (by norm_num)
  have hi4 : (1413784057/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (1512852269/10000000000) := imul_nn (1413784057/10000000000) (1512852269/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (1552296629/5000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (3392058601/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (452030317/2000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (2528324867/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (5548529/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (2844917/8388608) := rpow_mid 5 (by norm_num) rp111 rp112 h1 h2
  have hx5r : (22855627794463404567/1024000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (4575471041261433071/204800000000000000) := imul_nn (22855627794463404567/1024000000000000000) (4575471041261433071/204800000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (454859/131072) (457653/131072) hx5r (by norm_num)
  have hd5 := dtrig _ (7129/2048) (1397/131072) (by norm_num) hx5
  have hc5r : (-946514453/1000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-939364881/1000000000) := cos_encl2 _ (7129/2048) (isub (-946514453/1000000000) (-939364881/1000000000) (imul_py (-942966447/1000000000) (-942912887/1000000000) pt130.1 hd5.1 (by norm_num)) (imul_nx (-1774003/500000000) (1774003/500000000) pt130.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-214336359/625000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-645636991/2000000000) := sin_encl2 _ (7129/2048) (iadd (-214336359/625000000) (-645636991/2000000000) (imul_py (-3328877889/10000000000) (-332868881/1000000000) pt130.2 hd5.1 (by norm_num)) (imul_nx (-20100771/2000000000) (20100771/2000000000) pt130.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-946514453/1000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-939364881/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-214336359/625000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-645636991/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-128400567/400000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-3106649687/10000000000) := imul_px (-128400567/400000000) (-3106649687/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (-581521179/5000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-533809597/5000000000) := imul_px (-581521179/5000000000) (-533809597/5000000000) hp5 hs5 (by norm_num)
  have hS5 : (-105420917/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (142704457/5000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (1097109227/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (1460705673/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (4894865/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (1258461/4194304) := rpow_mid 6 (by norm_num) rp113 rp114 h1 h2
  have hx6r : (25444776222494345321/1024000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (10187585990141935481/409600000000000000) := imul_nn (25444776222494345321/1024000000000000000) (10187585990141935481/409600000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (393141/65536) (394699/65536) hx6r (by norm_num)
  have hd6 := dtrig _ (6155/1024) (779/65536) (by norm_num) hx6
  have hc6r : (119981227/125000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9663148717/10000000000) := cos_encl2 _ (6155/1024) (isub (119981227/125000000) (9663148717/10000000000) (imul_nn (4815241619/5000000000) (9631163639/10000000000) pt131.1 hd6.1 (by norm_num)) (imul_nx (-15992539/5000000000) (15992539/5000000000) pt131.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-1402667109/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-644045151/2500000000) := sin_encl2 _ (6155/1024) (iadd (-1402667109/5000000000) (-644045151/2500000000) (imul_py (-134542623/500000000) (-1345331181/5000000000) pt131.2 hd6.1 (by norm_num)) (imul_px (-57240879/5000000000) (57240879/5000000000) pt131.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (119981227/125000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (9663148717/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-1402667109/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-644045151/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (2800426047/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (2899335813/10000000000) := imul_nn (2800426047/10000000000) (2899335813/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (-210428459/2500000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-187904481/2500000000) := imul_px (-210428459/2500000000) (-187904481/2500000000) hp6 hs6 (by norm_num)
  have hS6 : (269500513/1000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (3184744727/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (255395391/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (709087749/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (137583/524288) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (4538579/16777216) := rpow_mid 7 (by norm_num) rp115 rp116 h1 h2
  have hx7r : (27633870026721236179/1024000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (13830069906879705879/512000000000000000) := imul_nn (27633870026721236179/1024000000000000000) (13830069906879705879/512000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (60729/32768) (61575/32768) hx7r (by norm_num)
  have hd7 := dtrig _ (1911/1024) (423/32768) (by norm_num) hx7
  have hc7r : (-3034862657/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1393812639/5000000000) := cos_encl2 _ (1911/1024) (isub (-3034862657/10000000000) (-1393812639/5000000000) (imul_py (-363920657/1250000000) (-2911122679/10000000000) pt132.1 hd7.1 (by norm_num)) (imul_px (-123497401/10000000000) (123497401/10000000000) pt132.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (381137417/400000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (960439779/1000000000) := sin_encl2 _ (1911/1024) (iadd (381137417/400000000) (960439779/1000000000) (imul_nn (2391504513/2500000000) (9566815163/10000000000) pt132.2 hd7.1 (by norm_num)) (imul_nx (-37582627/10000000000) (37582627/10000000000) pt132.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-3034862657/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-1393812639/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (381137417/400000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (960439779/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-820992227/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-182881283/2500000000) := imul_px (-820992227/10000000000) (-182881283/2500000000) hp7 hc7 (by norm_num)
  have hi7 : (625110021/2500000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (649546357/2500000000) := imul_nn (625110021/2500000000) (649546357/2500000000) hp7 hs7 (by norm_num)
  have hS7 : (1874012903/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (490643919/2000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (110233419/400000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (3307273177/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (4016477/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (2074563/8388608) := rpow_mid 8 (by norm_num) rp117 rp118 h1 h2
  have hx8r : (29530149333382073101/1024000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (59116443588441387883/2048000000000000000) := imul_nn (29530149333382073101/1024000000000000000) (59116443588441387883/2048000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (121415/32768) (122329/32768) hx8r (by norm_num)
  have hd8 := dtrig _ (7617/2048) (457/32768) (by norm_num) hx8
  have hc8r : (-8453661303/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8300535617/10000000000) := cos_encl2 _ (7617/2048) (isub (-8453661303/10000000000) (-8300535617/10000000000) (imul_py (-8377505829/10000000000) (-8376691091/10000000000) pt133.1 hd8.1 (by norm_num)) (imul_nx (-38077737/5000000000) (38077737/5000000000) pt133.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-5577367917/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1068632507/2000000000) := sin_encl2 _ (7617/2048) (iadd (-5577367917/10000000000) (-1068632507/2000000000) (imul_py (-5460530753/10000000000) (-5459999699/10000000000) pt133.2 hd8.1 (by norm_num)) (imul_nx (-29209291/2500000000) (29209291/2500000000) pt133.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-8453661303/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-8300535617/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-5577367917/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-1068632507/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-41813023/200000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-1987153911/10000000000) := imul_px (-41813023/200000000) (-1987153911/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (-1379323139/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-127915677/1000000000) := imul_px (-1379323139/10000000000) (-127915677/1000000000) hp8 hs8 (by norm_num)
  have hS8 : (-216638247/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (116516421/2500000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (86032021/625000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (2028116407/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (3704059/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (1916719/8388608) := rpow_mid 9 (by norm_num) rp119 rp120 h1 h2
  have hx9r : (7800696555684592021/256000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (62464897509116728619/2048000000000000000) := imul_nn (7800696555684592021/256000000000000000) (62464897509116728619/2048000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (1399417/262144) (1407111/262144) hx9r (by norm_num)
  have hd9 := dtrig _ (10963/2048) (3847/262144) (by norm_num) hx9
  have hc9r : (5858777161/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (6094726191/10000000000) := cos_encl2 _ (10963/2048) (isub (5858777161/10000000000) (6094726191/10000000000) (imul_nn (597642987/1000000000) (2988536741/5000000000) pt134.1 hd9.1 (by norm_num)) (imul_nx (-117652709/10000000000) (117652709/10000000000) pt134.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-8104858061/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1982141497/2500000000) := sin_encl2 _ (10963/2048) (iadd (-8104858061/10000000000) (-1982141497/2500000000) (imul_py (-2004285917/2500000000) (-8016280381/10000000000) pt134.2 hd9.1 (by norm_num)) (imul_px (-87714393/10000000000) (87714393/10000000000) pt134.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (5858777161/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (6094726191/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-8104858061/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-1982141497/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (1293495671/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (1392588317/10000000000) := imul_nn (1293495671/10000000000) (1392588317/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (-74075391/400000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-1750461829/10000000000) := imul_px (-74075391/400000000) (-1750461829/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (67303589/625000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (1858654001/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-475372439/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (138827289/5000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (3445241/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (3571455/16777216) := rpow_mid 10 (by norm_num) rp121 rp122 h1 h2
  have hx10r : (3269901090559515511/102400000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (32730095804376546201/1024000000000000000) := imul_nn (3269901090559515511/102400000000000000) (32730095804376546201/1024000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (541497/1048576) (573639/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (1089/2048) (16071/1048576) (by norm_num) hx10
  have hc10r : (8540547423/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (8696980401/10000000000) := cos_encl2 _ (1089/2048) (isub (8540547423/10000000000) (8696980401/10000000000) (imul_nn (8618257741/10000000000) (8619270083/10000000000) pt135.1 hd10.1 (by norm_num)) (imul_px (-38855159/5000000000) (38855159/5000000000) pt135.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (4937625023/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (325151689/625000000) := sin_encl2 _ (1089/2048) (iadd (4937625023/10000000000) (325151689/625000000) (imul_nn (2534864133/5000000000) (5070323781/10000000000) pt135.2 hd10.1 (by norm_num)) (imul_px (-132103243/10000000000) (132103243/10000000000) pt135.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (8540547423/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (8696980401/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (4937625023/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (325151689/625000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (1753821619/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (185137237/1000000000) := imul_nn (1753821619/10000000000) (185137237/1000000000) hp10 hc10 (by norm_num)
  have hi10 : (50697649/500000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (138433531/1250000000) := imul_nn (50697649/500000000) (138433531/1250000000) hp10 hs10 (by norm_num)
  have hS10 : (2830679043/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (3710026371/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (538580541/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (692561413/5000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1613363/8388608) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (3349921/16777216) := rpow_mid 11 (by norm_num) rp123 rp124 h1 h2
  have hx11r : (17026255384498180117/512000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (68169764710410247827/2048000000000000000) := imul_nn (17026255384498180117/512000000000000000) (68169764710410247827/2048000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (481945/262144) (490343/262144) hx11r (by norm_num)
  have hd11 := dtrig _ (1899/1024) (4199/262144) (by norm_num) hx11
  have hc11r : (-147641659/500000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2644921339/10000000000) := cos_encl2 _ (1899/1024) (isub (-147641659/500000000) (-2644921339/10000000000) (imul_py (-2799056801/10000000000) (-1399348859/5000000000) pt136.1 hd11.1 (by norm_num)) (imul_px (-153776379/10000000000) (153776379/10000000000) pt136.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (9554208409/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (9645110101/10000000000) := sin_encl2 _ (1899/1024) (iadd (9554208409/10000000000) (9645110101/10000000000) (imul_nn (479952173/500000000) (192005501/200000000) pt136.2 hd11.1 (by norm_num)) (imul_nx (-44835051/10000000000) (44835051/10000000000) pt136.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-147641659/500000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-2644921339/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (9554208409/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (9645110101/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-117918943/2000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-508692053/10000000000) := imul_px (-117918943/2000000000) (-508692053/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (459385107/2500000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (385169469/2000000000) := imul_nn (459385107/2500000000) (385169469/2000000000) hp11 hs11 (by norm_num)
  have hS11 : (280135541/1250000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (1600667159/5000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (2376120969/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (3310970171/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (1519681/8388608) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (197481/1048576) := rpow_mid 12 (by norm_num) rp125 rp126 h1 h2
  have hx12r : (35288159333626081663/1024000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (70643411146848439097/2048000000000000000) := imul_nn (35288159333626081663/1024000000000000000) (70643411146848439097/2048000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (3193033/1048576) (3227447/1048576) hx12r (by norm_num)
  have hd12 := dtrig _ (3135/1024) (17207/1048576) (by norm_num) hx12
  have hc12r : (-9981086949/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1990698879/2000000000) := cos_encl2 _ (3135/1024) (isub (-9981086949/10000000000) (-1990698879/2000000000) (imul_py (-4983980863/5000000000) (-4983309809/5000000000) pt137.1 hd12.1 (by norm_num)) (imul_px (-13125223/10000000000) (13125223/10000000000) pt137.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (159039049/2500000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (963409881/10000000000) := sin_encl2 _ (3135/1024) (iadd (159039049/2500000000) (963409881/10000000000) (imul_nn (99966149/1250000000) (159967377/2000000000) pt137.2 hd12.1 (by norm_num)) (imul_nx (-40893249/2500000000) (40893249/2500000000) pt137.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-9981086949/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-1990698879/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (159039049/2500000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (963409881/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-939881817/5000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-1803175963/10000000000) := imul_px (-939881817/5000000000) (-1803175963/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (23049223/2000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (181441447/10000000000) := imul_nn (23049223/2000000000) (181441447/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (180660347/5000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (279631671/2000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (622841771/2500000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (1746205809/5000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (1438313/8388608) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (748565/4194304) := rpow_mid 13 (by norm_num) rp142 rp143 h1 h2
  have hx13r : (36424845825297966399/1024000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (7291894528329942247/204800000000000000) := imul_nn (36424845825297966399/1024000000000000000) (7291894528329942247/204800000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (4357051/1048576) (4393029/1048576) hx13r (by norm_num)
  have hd13 := dtrig _ (8545/2048) (17989/1048576) (by norm_num) hx13
  have hc13r : (-5288723549/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2496840251/5000000000) := cos_encl2 _ (8545/2048) (isub (-5288723549/10000000000) (-2496840251/5000000000) (imul_py (-5141580339/10000000000) (-160650741/312500000) pt138.1 hd13.1 (by norm_num)) (imul_nx (-14714321/1000000000) (14714321/1000000000) pt138.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-4332580911/5000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4243742687/5000000000) := sin_encl2 _ (8545/2048) (iadd (-4332580911/5000000000) (-4243742687/5000000000) (imul_py (-8576954683/10000000000) (-8575692513/10000000000) pt138.2 hd13.1 (by norm_num)) (imul_nx (-88207139/10000000000) (88207139/10000000000) pt138.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-5288723549/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-2496840251/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-4332580911/5000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-4243742687/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-943888031/10000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-856217811/10000000000) := imul_px (-943888031/10000000000) (-856217811/10000000000) hp13 hc13 (by norm_num)
  have hi13 : (-77324353/500000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-1455266541/10000000000) := imul_px (-77324353/500000000) (-1455266541/10000000000) hp13 hs13 (by norm_num)
  have hS13 : (-582567337/10000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (8467821/156250000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (118110003/1250000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (2037145077/10000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have e1 := imul_nx (-177824241/10000000000) (47788727/2500000000) hM hS13 (by norm_num)
  have e2 := imul_nn (1637968899/1250000000) (28278319041/10000000000) hT hI13 (by norm_num)
  have e3 := icmul (-12270544403/10000000000) (-11130831543/10000000000) (((13:ℕ)):ℝ) (by positivity) hr13 (by norm_num)
  have hPR : (163845637/2500000000) ≤ PRe 13 σ t ∧ PRe 13 σ t ≤ (8669321203/5000000000) := iadd (163845637/2500000000) (8669321203/5000000000) (iadd (12925926951/10000000000) (28469473949/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-8086819739/10000000000) (7522865101/10000000000) hT hS13 (by norm_num)
  have f2 := imul_py (-668438229/10000000000) (-295275007/10000000000) hM hI13 (by norm_num)
  have f3 := icmul (-1005216589/500000000) (-18918465033/10000000000) (((13:ℕ)):ℝ) (by positivity) hi13 (by norm_num)
  have hPI : (11126920301/10000000000) ≤ PIm 13 σ t ∧ PIm 13 σ t ≤ (2829563511/1000000000) := isub (11126920301/10000000000) (2829563511/1000000000) (isub (-1947886183/2500000000) (819130333/1000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (43/64) ≤ σ ∧ σ ≤ (11/16) := ⟨h1, h2⟩
  have h2s : (11/32) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (3/8) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (53513613/2000000000) (309713261/10000000000) hM hr13 (by norm_num)
  have u2 := imul_px (-10733662263/5000000000) (-4036375029/2000000000) hT hi13 (by norm_num)
  have hY := iadd (-21199756461/10000000000) (-4968040471/2500000000) u1 u2 (by norm_num)
  have v1 := imul_px (-13102437907/10000000000) (-2968542269/2500000000) hT hr13 (by norm_num)
  have v2 := imul_nx (227385397/5000000000) (507441067/10000000000) hM hi13 (by norm_num)
  have hYI := isub (-6804939487/5000000000) (-1232893987/1000000000) v1 v2 (by norm_num)
  have hm := imul_py (-231/1024) (-215/1024) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-60286687091/312500000) (-1925359354019/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (11917953491/2500000000) (52055053711/10000000000) hT h2s (by norm_num)
  have g1 := imul_nx (41213174287/2500000000) (182092423597/10000000000) hw hr13 (by norm_num)
  have g2 := imul_px (-4025123349/5000000000) (-6937519581/10000000000) hwi hi13 (by norm_num)
  have hZ := iadd (3136049009/200000000) (10947181501/625000000) g1 g2 (by norm_num)
  have g3 := imul_px (-614176777/1250000000) (-4081745619/10000000000) hwi hr13 (by norm_num)
  have g4 := imul_nx (28019110473/1000000000) (11933770429/400000000) hw hi13 (by norm_num)
  have hZI := isub (-303257674941/10000000000) (-284272850349/10000000000) g3 g4 (by norm_num)
  have hPR2 : (11596607403/10000000000) ≤ PRe2 13 σ t ∧ PRe2 13 σ t ≤ (7265327121/2500000000) := PRe2_encl 13 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (15347430781/10000000000) ≤ PIm2 13 σ t ∧ PIm2 13 σ t ≤ (1039947273/312500000) := PIm2_encl 13 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (11596607403/10000000000)^2 ≤ PRe2 13 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (15347430781/10000000000)^2 ≤ PIm2 13 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 13 σ t (43/64) (11/16) (28429/2048) (748565/4194304) (11596607403/10000000000) (15347430781/10000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp13.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile8 (σ t : ℝ) (h1 : (43/64) ≤ σ) (h2 : σ ≤ (11/16)) (h3 : (28429/2048) ≤ t) (h4 : t ≤ (3557/256)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (28429/2048) ≤ t ∧ t ≤ (3557/256) := ⟨h3, h4⟩
  have hM : (-21/64) ≤ σ - 1 ∧ σ - 1 ≤ (-5/16) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (651091/1048576) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (2632725/4194304) := rpow_mid 2 (by norm_num) rp105 rp106 h1 h2
  have hx2r : (9852740598056104503/1024000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (1232762260627443269/128000000000000000) := imul_nn (9852740598056104503/1024000000000000000) (1232762260627443269/128000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (437601/131072) (438815/131072) hx2r (by norm_num)
  have hd2 := dtrig _ (6847/2048) (607/131072) (by norm_num) hx2
  have hc2r : (-2451653103/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1957590989/2000000000) := cos_encl2 _ (6847/2048) (isub (-2451653103/2500000000) (-1957590989/2000000000) (imul_py (-9797336209/10000000000) (-2449307787/2500000000) pt0.1 hd2.1 (by norm_num)) (imul_nx (-9276203/10000000000) (9276203/10000000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-512105091/2500000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1957655121/10000000000) := sin_encl2 _ (6847/2048) (iadd (-512105091/2500000000) (-1957655121/10000000000) (imul_py (-2003048483/10000000000) (-1001513501/5000000000) pt0.2 hd2.1 (by norm_num)) (imul_nx (-45371881/10000000000) (45371881/10000000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-2451653103/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-1957590989/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-512105091/2500000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-1957655121/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-246220719/400000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-6077622769/10000000000) := imul_px (-246220719/400000000) (-6077622769/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (-1285774113/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-1944903/16000000) := imul_px (-1285774113/10000000000) (-1944903/16000000) hp2 hs2 (by norm_num)
  have hS2 : (153779281/400000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (3922377231/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-1285774113/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-1944903/16000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (3941567/8388608) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (8019627/16777216) := rpow_mid 3 (by norm_num) rp107 rp108 h1 h2
  have hx3r : (15616224377259601681/1024000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (3907763910795629443/256000000000000000) := imul_nn (15616224377259601681/1024000000000000000) (3907763910795629443/256000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (1406927/524288) (1414705/524288) hx3r (by norm_num)
  have hd3 := dtrig _ (5511/2048) (3889/524288) (by norm_num) hx3
  have hc3r : (-9033843731/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4484488641/5000000000) := cos_encl2 _ (5511/2048) (isub (-9033843731/10000000000) (-4484488641/5000000000) (imul_py (-1125191791/1250000000) (-1800257337/2000000000) pt3.1 hd3.1 (by norm_num)) (imul_px (-32309403/10000000000) (32309403/10000000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (536104901/1250000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (2211250011/5000000000) := sin_encl2 _ (5511/2048) (iadd (536104901/1250000000) (2211250011/5000000000) (imul_nn (4355609699/10000000000) (4355729531/10000000000) pt3.2 hd3.1 (by norm_num)) (imul_nx (-66770491/10000000000) (66770491/10000000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-9033843731/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-4484488641/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (536104901/1250000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (2211250011/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-4318240709/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-526783241/1250000000) := imul_px (-4318240709/10000000000) (-526783241/1250000000) hp3 hc3 (by norm_num)
  have hi3 : (201520289/1000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (2113986051/10000000000) := imul_nn (201520289/1000000000) (2113986051/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (-118439671/2500000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-291888697/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (729428777/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (224605419/2500000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (6468499/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (6610145/16777216) := rpow_mid 4 (by norm_num) rp109 rp110 h1 h2
  have hx4r : (19705481196125428491/1024000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (246552452125330723/12800000000000000) := imul_nn (19705481196125428491/1024000000000000000) (246552452125330723/12800000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (206609/524288) (216303/524288) hx4r (by norm_num)
  have hd4 := dtrig _ (413/1024) (4847/524288) (by norm_num) hx4
  have hc4r : (2290238073/2500000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9233913227/10000000000) := cos_encl2 _ (413/1024) (isub (2290238073/2500000000) (9233913227/10000000000) (imul_nn (1149654529/1250000000) (9197629287/10000000000) pt6.1 hd4.1 (by norm_num)) (imul_px (-1814197/500000000) (1814197/500000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (767908989/2000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (2004887671/5000000000) := sin_encl2 _ (413/1024) (iadd (767908989/2000000000) (2004887671/5000000000) (imul_nn (1962288141/5000000000) (784948801/2000000000) pt6.2 hd4.1 (by norm_num)) (imul_px (-85031337/10000000000) (85031337/10000000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (2290238073/2500000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (9233913227/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (767908989/2000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (2004887671/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (1766014419/5000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (145524753/400000000) := imul_nn (1766014419/5000000000) (145524753/400000000) hp4 hc4 (by norm_num)
  have hi4 : (1480346479/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (789916409/5000000000) := imul_nn (1480346479/10000000000) (789916409/5000000000) hp4 hs4 (by norm_num)
  have hS4 : (1529135077/5000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (209139383/625000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (276221907/1250000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (1239127247/5000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (5548529/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (2844917/8388608) := rpow_mid 5 (by norm_num) rp111 rp112 h1 h2
  have hx5r : (45754710412562504643/2048000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (572477065453125943/25600000000000000) := imul_nn (45754710412562504643/2048000000000000000) (572477065453125943/25600000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3661217/1048576) (3683935/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (7173/2048) (11359/1048576) (by norm_num) hx5
  have hc5r : (-4697111041/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4658589409/5000000000) := cos_encl2 _ (7173/2048) (isub (-4697111041/5000000000) (-4658589409/5000000000) (imul_py (-935597493/1000000000) (-935542597/1000000000) pt9.1 hd5.1 (by norm_num)) (imul_nx (-2390447/625000000) (2390447/625000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-3632035793/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-342912607/1000000000) := sin_encl2 _ (7173/2048) (iadd (-3632035793/10000000000) (-342912607/1000000000) (imul_py (-3530684513/10000000000) (-70609547/200000000) pt9.2 hd5.1 (by norm_num)) (imul_nx (-1266891/125000000) (1266891/125000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-4697111041/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-4658589409/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-3632035793/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-342912607/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-1592980749/5000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-770339919/2500000000) := imul_px (-1592980749/5000000000) (-770339919/2500000000) hp5 hc5 (by norm_num)
  have hi5 : (-3849283/31250000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-567037029/5000000000) := imul_px (-3849283/31250000) (-567037029/5000000000) hp5 hs5 (by norm_num)
  have hS5 : (-7980709/625000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (66217613/2500000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (122250587/1250000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (336045109/2500000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (4894865/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (1258461/4194304) := rpow_mid 6 (by norm_num) rp113 rp114 h1 h2
  have hx6r : (50937929950657822909/2048000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (1274657686409471473/51200000000000000) := imul_nn (50937929950657822909/2048000000000000000) (1274657686409471473/51200000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (3157395/524288) (3169901/524288) hx6r (by norm_num)
  have hd6 := dtrig _ (6179/1024) (6253/524288) (by norm_num) hx6
  have hc6r : (9661498189/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4860485823/5000000000) := cos_encl2 _ (6179/1024) (isub (9661498189/10000000000) (4860485823/5000000000) (imul_nn (302840321/312500000) (9691579563/10000000000) pt12.1 hd6.1 (by norm_num)) (imul_nx (-29392083/10000000000) (29392083/10000000000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-515998357/2000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2348640333/10000000000) := sin_encl2 _ (6179/1024) (iadd (-515998357/2000000000) (-2348640333/10000000000) (imul_py (-2464403697/10000000000) (-2464228421/10000000000) pt12.2 hd6.1 (by norm_num)) (imul_px (-14448511/1250000000) (14448511/1250000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (9661498189/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (4860485823/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-515998357/2000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-2348640333/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (2818806727/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (2916685033/10000000000) := imul_nn (2818806727/10000000000) (2916685033/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (-774101983/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-85653941/1250000000) := imul_px (-774101983/10000000000) (-85653941/1250000000) hp6 hs6 (by norm_num)
  have hS6 : (2691115383/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (636311097/2000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (203902713/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (164737227/2500000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (137583/524288) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (4538579/16777216) := rpow_mid 7 (by norm_num) rp115 rp116 h1 h2
  have hx7r : (55320279627466940591/2048000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (1730400600048229407/64000000000000000) := imul_nn (55320279627466940591/2048000000000000000) (1730400600048229407/64000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (985195/524288) (998805/524288) hx7r (by norm_num)
  have hd7 := dtrig _ (3875/2048) (6805/524288) (by norm_num) hx7
  have hc7r : (-3281094659/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-37931529/125000000) := cos_encl2 _ (3875/2048) (isub (-3281094659/10000000000) (-37931529/125000000) (imul_py (-3157941493/10000000000) (-1578837743/5000000000) pt15.1 hd7.1 (by norm_num)) (imul_px (-61576583/5000000000) (61576583/5000000000) pt15.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (2361622377/2500000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (1905853159/2000000000) := sin_encl2 _ (3875/2048) (iadd (2361622377/2500000000) (1905853159/2000000000) (imul_nn (4743739017/5000000000) (9488277269/10000000000) pt15.2 hd7.1 (by norm_num)) (imul_nx (-20494263/5000000000) (20494263/5000000000) pt15.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-3281094659/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-37931529/125000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (2361622377/2500000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (1905853159/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-221900751/2500000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-99539443/1250000000) := imul_px (-221900751/2500000000) (-99539443/1250000000) hp7 hc7 (by norm_num)
  have hi7 : (2478935939/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (2577860691/10000000000) := imul_nn (2478935939/10000000000) (2577860691/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (1803512379/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (2385239941/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (670709663/2500000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (3236809599/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (4016477/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (2074563/8388608) := rpow_mid 8 (by norm_num) rp117 rp118 h1 h2
  have hx8r : (59116443588389476529/2048000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (7396573563758345939/256000000000000000) := imul_nn (59116443588389476529/2048000000000000000) (7396573563758345939/256000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (1957013/524288) (1971563/524288) hx8r (by norm_num)
  have hd8 := dtrig _ (7673/2048) (7275/524288) (by norm_num) hx8
  have hc8r : (-4152000693/5000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4072684779/5000000000) := cos_encl2 _ (7673/2048) (isub (-4152000693/5000000000) (-4072684779/5000000000) (imul_py (-514067587/625000000) (-514018097/625000000) pt18.1 hd8.1 (by norm_num)) (imul_nx (-39459997/5000000000) (39459997/5000000000) pt18.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-2900832153/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1114570987/2000000000) := sin_encl2 _ (7673/2048) (iadd (-2900832153/5000000000) (-1114570987/2000000000) (imul_py (-2843766697/5000000000) (-5686985847/10000000000) pt18.2 hd8.1 (by norm_num)) (imul_nx (-3566591/312500000) (3566591/312500000) pt18.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-4152000693/5000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-4072684779/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-2900832153/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-1114570987/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-2053639177/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-39000141/200000000) := imul_px (-2053639177/10000000000) (-39000141/200000000) hp8 hc8 (by norm_num)
  have hi8 : (-1434793247/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-1334145287/10000000000) := imul_px (-1434793247/10000000000) (-1334145287/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (-125063399/5000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (435232891/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (249609081/2000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (237833039/1250000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (3704059/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (1916719/8388608) := rpow_mid 9 (by norm_num) rp119 rp120 h1 h2
  have hx9r : (15616224377266197209/512000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (7815527821588103827/256000000000000000) := imul_nn (15616224377266197209/512000000000000000) (7815527821588103827/256000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (5628435/1048576) (5659117/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (11023/2048) (15341/1048576) (by norm_num) hx9
  have hc9r : (1523501553/2500000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (3162016863/5000000000) := cos_encl2 _ (11023/2048) (isub (1523501553/2500000000) (3162016863/5000000000) (imul_nn (388042981/625000000) (3104676121/5000000000) pt21.1 hd9.1 (by norm_num)) (imul_nx (-28670371/2500000000) (28670371/2500000000) pt21.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-19823659/25000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7746935093/10000000000) := sin_encl2 _ (11023/2048) (iadd (-19823659/25000000) (-7746935093/10000000000) (imul_py (-1959654701/2500000000) (-7837779889/10000000000) pt21.2 hd9.1 (by norm_num)) (imul_px (-22711199/2500000000) (22711199/2500000000) pt21.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (1523501553/2500000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (3162016863/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-19823659/25000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-7746935093/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (672714667/5000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (722491479/5000000000) := imul_nn (672714667/5000000000) (722491479/5000000000) hp9 hc9 (by norm_num)
  have hi9 : (-181180877/1000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-1710361519/10000000000) := imul_px (-181180877/1000000000) (-1710361519/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (136912817/1250000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (1880215849/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-112752673/2000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (192302793/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (3445241/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (3571455/16777216) := rpow_mid 10 (by norm_num) rp121 rp122 h1 h2
  have hx10r : (6546019160870112419/204800000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (4095147587891497233/128000000000000000) := imul_nn (6546019160870112419/204800000000000000) (4095147587891497233/128000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (286577/524288) (302735/524288) hx10r (by norm_num)
  have hd10 := dtrig _ (1151/2048) (8079/524288) (by norm_num) hx10
  have hc10r : (261835247/312500000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (133499429/156250000) := cos_encl2 _ (1151/2048) (isub (261835247/312500000) (133499429/156250000) (imul_nn (8460843359/10000000000) (8461848001/10000000000) pt24.1 hd10.1 (by norm_num)) (imul_px (-16423091/2000000000) (16423091/2000000000) pt24.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (5197870341/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (27296441/50000000) := sin_encl2 _ (1151/2048) (iadd (5197870341/10000000000) (27296441/50000000) (imul_nn (5328262931/10000000000) (532889561/1000000000) pt24.2 hd10.1 (by norm_num)) (imul_px (-13039259/1000000000) (13039259/1000000000) pt24.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (261835247/312500000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (133499429/156250000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (5197870341/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (27296441/50000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (860295799/5000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (1818798841/10000000000) := imul_nn (860295799/5000000000) (1818798841/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (266848743/2500000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (23242953/200000000) := imul_nn (266848743/2500000000) (23242953/200000000) hp10 hs10 (by norm_num)
  have hS10 : (1407947067/5000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (369901469/1000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (503631607/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (1354450443/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1613363/8388608) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (3349921/16777216) := rpow_mid 11 (by norm_num) rp123 rp124 h1 h2
  have hx11r : (34084882355179125593/1024000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (8529313485346978491/256000000000000000) := imul_nn (34084882355179125593/1024000000000000000) (8529313485346978491/256000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (1960599/1048576) (1994089/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (1931/1024) (16745/1048576) (by norm_num) hx11
  have hc11r : (-649897587/2000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1472708497/5000000000) := cos_encl2 _ (1931/1024) (isub (-649897587/2000000000) (-1472708497/5000000000) (imul_py (-1548824977/5000000000) (-123890199/400000000) pt27.1 hd11.1 (by norm_num)) (imul_px (-151837981/10000000000) (151837981/10000000000) pt27.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (4728725953/5000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (9557598737/10000000000) := sin_encl2 _ (1931/1024) (iadd (4728725953/5000000000) (9557598737/10000000000) (imul_nn (1901383827/2000000000) (2377032877/2500000000) pt27.2 hd11.1 (by norm_num)) (imul_nx (-49467229/10000000000) (49467229/10000000000) pt27.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-649897587/2000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-1472708497/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (4728725953/5000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (9557598737/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-648828023/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-283242869/5000000000) := imul_px (-648828023/10000000000) (-283242869/5000000000) hp11 hc11 (by norm_num)
  have hi11 : (1818931457/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (477093469/2500000000) := imul_nn (1818931457/10000000000) (477093469/2500000000) hp11 hs11 (by norm_num)
  have hS11 : (2167066111/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (391566119/1250000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (290320383/1250000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (3262824319/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (1519681/8388608) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (197481/1048576) := rpow_mid 12 (by norm_num) rp125 rp126 h1 h2
  have hx12r : (70643411146796414027/2048000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (8838812953299092401/256000000000000000) := imul_nn (70643411146796414027/2048000000000000000) (8838812953299092401/256000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (3227289/1048576) (3261799/1048576) hx12r (by norm_num)
  have hd12 := dtrig _ (6337/2048) (17255/1048576) (by norm_num) hx12
  have hc12r : (-9996579471/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9979647929/10000000000) := cos_encl2 _ (6337/2048) (isub (-9996579471/10000000000) (-9979647929/10000000000) (imul_py (-9988789913/10000000000) (-9987437487/10000000000) pt30.1 hd12.1 (by norm_num)) (imul_px (-3894779/5000000000) (3894779/5000000000) pt30.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (154465317/5000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (637738797/10000000000) := sin_encl2 _ (6337/2048) (iadd (154465317/5000000000) (637738797/10000000000) (imul_nn (473302669/10000000000) (236683381/5000000000) pt30.2 hd12.1 (by norm_num)) (imul_nx (-32874407/2000000000) (32874407/2000000000) pt30.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-9996579471/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-9979647929/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (154465317/5000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (637738797/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-94134069/500000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-90395697/500000000) := imul_px (-94134069/500000000) (-90395697/500000000) hp12 hc12 (by norm_num)
  have hi12 : (27982951/5000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (120106979/10000000000) := imul_nn (27982951/5000000000) (120106979/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (284384731/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (331153753/2500000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (1189264483/5000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (1691465649/5000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (1438313/8388608) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (748565/4194304) := rpow_mid 13 (by norm_num) rp142 rp143 h1 h2
  have hx13r : (72918945283247368971/2048000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (912352486449386351/25600000000000000) := imul_nn (72918945283247368971/2048000000000000000) (912352486449386351/25600000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (4392509/1048576) (4428227/1048576) hx13r (by norm_num)
  have hd13 := dtrig _ (4307/1024) (17859/1048576) (by norm_num) hx13
  have hc13r : (-4998694231/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2350048667/5000000000) := cos_encl2 _ (4307/1024) (isub (-4998694231/10000000000) (-2350048667/5000000000) (imul_py (-1212436871/2500000000) (-4849044081/10000000000) pt33.1 hd13.1 (by norm_num)) (imul_nx (-148946747/10000000000) (148946747/10000000000) pt33.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-1765576169/2000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2165353461/2500000000) := sin_encl2 _ (4307/1024) (iadd (-1765576169/2000000000) (-2165353461/2500000000) (imul_py (-2186320387/2500000000) (-8744013141/10000000000) pt33.2 hd13.1 (by norm_num)) (imul_nx (-82599297/10000000000) (82599297/10000000000) pt33.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-4998694231/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-2350048667/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-1765576169/2000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-2165353461/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-111515747/1250000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-402939981/5000000000) := imul_px (-111515747/1250000000) (-402939981/5000000000) hp13 hc13 (by norm_num)
  have hi13 : (-1575527817/10000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-1485088363/10000000000) := imul_px (-1575527817/10000000000) (-1485088363/10000000000) hp13 hs13 (by norm_num)
  have hS13 : (-121548249/2000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (10374701/200000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (803001149/10000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (379568587/2000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (2733735/16777216) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (2848823/16777216) := rpow_mid 14 (by norm_num) rp144 rp145 h1 h2
  have hx14r : (937822010295068791/25600000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (1173390865180581583/32000000000000000) := imul_nn (937822010295068791/25600000000000000) (1173390865180581583/32000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (5471199/1048576) (5508129/1048576) hx14r (by norm_num)
  have hd14 := dtrig _ (5361/1024) (18465/1048576) (by norm_num) hx14
  have hc14r : (2420577719/5000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (2573524477/5000000000) := cos_encl2 _ (5361/1024) (isub (2420577719/5000000000) (2573524477/5000000000) (imul_nn (998743/2000000) (312155587/625000000) pt36.1 hd14.1 (by norm_num)) (imul_nx (-76279781/5000000000) (76279781/5000000000) pt36.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-1750276839/2000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8574139053/10000000000) := sin_encl2 _ (5361/1024) (iadd (-1750276839/2000000000) (-8574139053/10000000000) (imul_py (-8663433253/10000000000) (-1732417999/2000000000) pt36.2 hd14.1 (by norm_num)) (imul_px (-43975471/5000000000) (43975471/5000000000) pt36.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (2420577719/5000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (2573524477/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-1750276839/2000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-8574139053/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (39441693/500000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (873984781/10000000000) := imul_nn (39441693/500000000) (873984781/10000000000) hp14 hc14 (by norm_num)
  have hi14 : (-1486012017/10000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-698549271/5000000000) := imul_px (-1486012017/10000000000) (-698549271/5000000000) hp14 hs14 (by norm_num)
  have hS14 : (36218523/2000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (1392719831/10000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-170752717/2500000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (500744393/10000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have e1 := imul_py (-91397239/2000000000) (-28295721/5000000000) hM hS14 (by norm_num)
  have e2 := imul_px (-189802317/200000000) (6957608617/10000000000) hT hI14 (by norm_num)
  have e3 := icmul (276091851/250000000) (6117893467/5000000000) (((14:ℕ)):ℝ) (by positivity) hr14 (by norm_num)
  have hPR : (219314399/2000000000) ≤ PRe 14 σ t ∧ PRe 14 σ t ≤ (19136804109/10000000000) := iadd (219314399/2000000000) (19136804109/10000000000) (iadd (-1989420409/2000000000) (276040687/400000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (1256904773/5000000000) (3870237843/2000000000) hT hS14 (by norm_num)
  have f2 := imul_nx (-82153377/5000000000) (112056471/5000000000) hM hI14 (by norm_num)
  have f3 := icmul (-10402084119/5000000000) (-4889844897/2500000000) (((14:ℕ)):ℝ) (by positivity) hi14 (by norm_num)
  have hPI : (682783631/312500000) ≤ PIm 14 σ t ∧ PIm 14 σ t ≤ (40319664207/10000000000) := isub (682783631/312500000) (40319664207/10000000000) (isub (572424151/2500000000) (19515495969/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (43/64) ≤ σ ∧ σ ≤ (11/16) := ⟨h1, h2⟩
  have h2s : (11/32) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (3/8) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-286776257/10000000000) (-246510581/10000000000) hM hr14 (by norm_num)
  have u2 := imul_px (-20647440409/10000000000) (-19393610571/10000000000) hT hi14 (by norm_num)
  have hY := iadd (-10467108333/5000000000) (-306876893/156250000) u1 u2 (by norm_num)
  have v1 := imul_nn (10950077053/10000000000) (3035902213/2500000000) hT hr14 (by norm_num)
  have v2 := imul_nx (218296647/5000000000) (243798847/5000000000) hM hi14 (by norm_num)
  have hYI := isub (10462479359/10000000000) (5853507779/5000000000) v1 v2 (by norm_num)
  have hm := imul_py (-231/1024) (-215/1024) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-483208961487/2500000000) (-1929017736911/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (5964641571/1250000000) (13026123047/2500000000) hT h2s (by norm_num)
  have g1 := imul_py (-168926911353/10000000000) (-152167450741/10000000000) hw hr14 (by norm_num)
  have g2 := imul_px (-3871395077/5000000000) (-6666553633/10000000000) hwi hi14 (by norm_num)
  have hZ := iadd (-176669701507/10000000000) (-79417002187/5000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (3764088987/10000000000) (113846333/250000000) hwi hr14 (by norm_num)
  have g4 := imul_nx (269502786773/10000000000) (287221729397/10000000000) hw hi14 (by norm_num)
  have hZI := isub (-28345764041/1000000000) (-264948933453/10000000000) g3 g4 (by norm_num)
  have hPR2 : (2466256801/2500000000) ≤ PRe2 14 σ t ∧ PRe2 14 σ t ≤ (1432923597/500000000) := PRe2_encl 14 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (14308320553/10000000000) ≤ PIm2 14 σ t ∧ PIm2 14 σ t ≤ (4188918443/1250000000) := PIm2_encl 14 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (2466256801/2500000000)^2 ≤ PRe2 14 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (14308320553/10000000000)^2 ≤ PIm2 14 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 14 σ t (43/64) (11/16) (3557/256) (2848823/16777216) (2466256801/2500000000) (14308320553/10000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp14.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile9 (σ t : ℝ) (h1 : (11/16) ≤ σ) (h2 : σ ≤ (45/64)) (h3 : (1765/128) ≤ t) (h4 : t ≤ (14147/1024)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (1765/128) ≤ t ∧ t ≤ (14147/1024) := ⟨h3, h4⟩
  have hM : (-5/16) ≤ σ - 1 ∧ σ - 1 ≤ (-19/64) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (10305239/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (10417461/16777216) := rpow_mid 2 (by norm_num) rp147 rp148 h1 h2
  have hx2r : (122340477368665971/12800000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (4902976581697059299/512000000000000000) := imul_nn (122340477368665971/12800000000000000) (4902976581697059299/512000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (3433499/1048576) (3452901/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (6725/2048) (9701/1048576) (by norm_num) hx2
  have hc2r : (-1982462339/2000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9885683641/10000000000) := cos_encl2 _ (6725/2048) (isub (-1982462339/2000000000) (-9885683641/10000000000) (imul_py (-2474802373/2500000000) (-2474696461/2500000000) pt146.1 hd2.1 (by norm_num)) (imul_nx (-13102203/10000000000) (13102203/10000000000) pt146.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-376948429/2500000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-16557077/125000000) := sin_encl2 _ (6725/2048) (iadd (-376948429/2500000000) (-16557077/125000000) (imul_py (-1416210243/10000000000) (-1416149633/10000000000) pt146.2 hd2.1 (by norm_num)) (imul_nx (-91583473/10000000000) (91583473/10000000000) pt146.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-1982462339/2000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-9885683641/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-376948429/2500000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-16557077/125000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-6154842407/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-3036091703/5000000000) := imul_px (-6154842407/10000000000) (-3036091703/5000000000) hp2 hc2 (by norm_num)
  have hi2 : (-936232939/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-813601663/10000000000) := imul_px (-936232939/10000000000) (-813601663/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (3845157593/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (1963908297/5000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-936232939/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-813601663/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (968621/2097152) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (7883139/16777216) := rpow_mid 3 (by norm_num) rp150 rp151 h1 h2
  have hx3r : (193905068949756917/12800000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (15542068047800328853/1024000000000000000) := imul_nn (193905068949756917/12800000000000000) (15542068047800328853/1024000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (2707907/1048576) (2738749/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (5319/2048) (15421/1048576) (by norm_num) hx3
  have hc3r : (-4315211701/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8477159583/10000000000) := cos_encl2 _ (5319/2048) (isub (-4315211701/5000000000) (-8477159583/10000000000) (imul_py (-8554254031/10000000000) (-4276664477/5000000000) pt149.1 hd3.1 (by norm_num)) (imul_px (-76169371/10000000000) (76169371/10000000000) pt149.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (5052896181/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (5305064463/10000000000) := sin_encl2 _ (5319/2048) (iadd (5052896181/10000000000) (5305064463/10000000000) (imul_nn (5178700273/10000000000) (5179260371/10000000000) pt149.2 hd3.1 (by norm_num)) (imul_nx (-31451023/2500000000) (31451023/2500000000) pt149.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-4315211701/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-8477159583/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (5052896181/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (5305064463/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-2027595857/5000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-978845929/2500000000) := imul_px (-2027595857/5000000000) (-978845929/2500000000) hp3 hc3 (by norm_num)
  have hi3 : (2333803821/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (2492699657/10000000000) := imul_nn (2333803821/10000000000) (2492699657/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (-210034121/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (6216439/5000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (698785441/5000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (839548997/5000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (1582473/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (808563/2097152) := rpow_mid 4 (by norm_num) rp153 rp154 h1 h2
  have hx4r : (244680954737496087/12800000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (980595316338783733/51200000000000000) := imul_nn (244680954737496087/12800000000000000) (980595316338783733/51200000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (278563/1048576) (317405/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (291/1024) (19421/1048576) (by norm_num) hx4
  have hc4r : (4772672523/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9650847887/10000000000) := cos_encl2 _ (291/1024) (isub (4772672523/5000000000) (9650847887/10000000000) (imul_nn (1919454653/2000000000) (2399729917/2500000000) pt152.1 hd4.1 (by norm_num)) (imul_px (-51928219/10000000000) (51928219/10000000000) pt152.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (328179487/1250000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (2981485901/10000000000) := sin_encl2 _ (291/1024) (iadd (328179487/1250000000) (2981485901/10000000000) (imul_nn (2803220453/10000000000) (87615667/312500000) pt152.2 hd4.1 (by norm_num)) (imul_px (-177784557/10000000000) (177784557/10000000000) pt152.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (4772672523/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (9650847887/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (328179487/1250000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (2981485901/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (720274487/2000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (930228057/2500000000) := imul_nn (720274487/2000000000) (930228057/2500000000) hp4 hc4 (by norm_num)
  have hi4 : (24763831/250000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (574760243/5000000000) := imul_nn (24763831/250000000) (574760243/5000000000) hp4 hs4 (by norm_num)
  have hS4 : (1695669157/5000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (1866672553/5000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (1194062061/5000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (35357731/125000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (5410737/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (2774267/8388608) := rpow_mid 5 (by norm_num) rp156 rp157 h1 h2
  have hx5r : (568131583088907951/25600000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (2276871814721780353/102400000000000000) := imul_nn (568131583088907951/25600000000000000) (2276871814721780353/102400000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (876345/262144) (887495/262144) hx5r (by norm_num)
  have hd5 := dtrig _ (3445/1024) (5575/262144) (by norm_num) hx5
  have hc5r : (-9800087403/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9703954361/10000000000) := cos_encl2 _ (3445/1024) (isub (-9800087403/10000000000) (-9703954361/10000000000) (imul_py (-390124947/400000000) (-9750918089/10000000000) pt155.1 hd5.1 (by norm_num)) (imul_nx (-2935233/625000000) (2935233/625000000) pt155.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-1207858369/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2000379209/10000000000) := sin_encl2 _ (3445/1024) (iadd (-1207858369/5000000000) (-2000379209/10000000000) (imul_py (-552074417/2500000000) (-2207798279/10000000000) pt155.2 hd5.1 (by norm_num)) (imul_nx (-20741907/1000000000) (20741907/1000000000) pt155.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-9800087403/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-9703954361/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-1207858369/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-2000379209/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-405133651/1250000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-195598397/625000000) := imul_px (-405133651/1250000000) (-195598397/625000000) hp5 hc5 (by norm_num)
  have hi5 : (-79892197/1000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-64513241/1000000000) := imul_px (-79892197/1000000000) (-64513241/1000000000) hp5 hs5 (by norm_num)
  have hS5 : (75134553/5000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (301885377/5000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (198650269/1250000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (218348607/1000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (4759727/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (2447435/8388608) := rpow_mid 6 (by norm_num) rp159 rp160 h1 h2
  have hx6r : (632491092637173713/25600000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (5069604242236376983/204800000000000000) := imul_nn (632491092637173713/25600000000000000) (5069604242236376983/204800000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (6141641/1048576) (6191415/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (3011/512) (24887/1048576) (by norm_num) hx6
  have hc6r : (9106002661/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (185889211/200000000) := cos_encl2 _ (3011/512) (isub (9106002661/10000000000) (185889211/200000000) (imul_nn (9198935783/10000000000) (2300381857/2500000000) pt158.1 hd6.1 (by norm_num)) (imul_nx (-46466561/5000000000) (46466561/5000000000) pt158.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-4133986031/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-231006461/625000000) := sin_encl2 _ (3011/512) (iadd (-4133986031/10000000000) (-231006461/625000000) (imul_py (-31324769/80000000) (-1957246641/5000000000) pt158.2 hd6.1 (by norm_num)) (imul_px (-109194953/5000000000) (109194953/5000000000) pt158.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (9106002661/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (185889211/200000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-4133986031/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-231006461/625000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (2583389683/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (677930953/2500000000) := imul_nn (2583389683/10000000000) (677930953/2500000000) hp6 hc6 (by norm_num)
  have hi6 : (-75382457/625000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-1048591317/10000000000) := imul_px (-75382457/625000000) (-1048591317/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (2733658789/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (1657747283/5000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (9577071/250000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (1134894753/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (533851/2097152) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (4402661/16777216) := rpow_mid 7 (by norm_num) rp162 rp163 h1 h2
  have hx7r : (686906282616195787/25600000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (6882197719674529497/256000000000000000) := imul_nn (686906282616195787/25600000000000000) (6882197719674529497/256000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (1781893/1048576) (1835899/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (3533/2048) (27003/1048576) (by norm_num) hx7
  have hc7r : (-27989981/156250000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1281926947/10000000000) := cos_encl2 _ (3533/2048) (isub (-27989981/156250000) (-1281926947/10000000000) (imul_py (-192112209/1250000000) (-1536388059/10000000000) pt161.1 hd7.1 (by norm_num)) (imul_px (-31807639/1250000000) (31807639/1250000000) pt161.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (9838336761/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (4960384899/5000000000) := sin_encl2 _ (3533/2048) (iadd (9838336761/10000000000) (4960384899/5000000000) (imul_nn (4938957527/5000000000) (1976238301/2000000000) pt161.2 hd7.1 (by norm_num)) (imul_nx (-39578293/10000000000) (39578293/10000000000) pt161.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-27989981/156250000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-1281926947/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (9838336761/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (4960384899/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-235043331/5000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-65265463/2000000000) := imul_px (-235043331/5000000000) (-65265463/2000000000) hp7 hc7 (by norm_num)
  have hi7 : (78263967/312500000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (325424867/1250000000) := imul_nn (78263967/312500000) (325424867/1250000000) hp7 hs7 (by norm_num)
  have hS7 : (2263572127/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (2989167251/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (360941223/1250000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (3738293689/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (1944037/8388608) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (2008241/8388608) := rpow_mid 8 (by norm_num) rp165 rp166 h1 h2
  have hx8r : (734042864212652053/25600000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (29417859490157244869/1024000000000000000) := imul_nn (734042864212652053/25600000000000000) (29417859490157244869/1024000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (3712803/1048576) (3770589/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (1827/512) (28893/1048576) (by norm_num) hx8
  have hc8r : (-4608572431/5000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8985576483/10000000000) := cos_encl2 _ (1827/512) (isub (-4608572431/5000000000) (-8985576483/10000000000) (imul_py (-2275772139/2500000000) (-9099632789/10000000000) pt164.1 hd8.1 (by norm_num)) (imul_nx (-57028153/5000000000) (57028153/5000000000) pt164.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-878025611/2000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3886894343/10000000000) := sin_encl2 _ (1827/512) (iadd (-878025611/2000000000) (-3886894343/10000000000) (imul_py (-4139296891/10000000000) (-4137725507/10000000000) pt164.2 hd8.1 (by norm_num)) (imul_nx (-62707791/2500000000) (62707791/2500000000) pt164.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-4608572431/5000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-8985576483/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-878025611/2000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-3886894343/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-110329677/500000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-416476563/2000000000) := imul_px (-110329677/500000000) (-416476563/2000000000) hp8 hc8 (by norm_num)
  have hi8 : (-262750243/2500000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-900777151/10000000000) := imul_px (-262750243/2500000000) (-900777151/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (56978587/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (226696109/2500000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (459132203/2500000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (1418758269/5000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (3579051/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (14469/65536) := rpow_mid 9 (by norm_num) rp168 rp169 h1 h2
  have hx9r : (193905068949838813/6400000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (31084136095588109317/1024000000000000000) := imul_nn (193905068949838813/6400000000000000) (31084136095588109317/1024000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (1353929/262144) (1369143/262144) hx9r (by norm_num)
  have hd9 := dtrig _ (10637/2048) (7607/262144) (by norm_num) hx9
  have hc9r : (437157951/1000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (977584247/2000000000) := cos_encl2 _ (10637/2048) (isub (437157951/1000000000) (977584247/2000000000) (imul_nn (2314387763/5000000000) (4630725219/10000000000) pt167.1 hd9.1 (by norm_num)) (imul_nx (-16074751/625000000) (16074751/625000000) pt167.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-449879009/500000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1090636997/1250000000) := sin_encl2 _ (10637/2048) (iadd (-449879009/500000000) (-1090636997/1250000000) (imul_py (-8863203933/10000000000) (-8859472223/10000000000) pt167.2 hd9.1 (by norm_num)) (imul_px (-134376247/10000000000) (134376247/10000000000) pt167.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (437157951/1000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (977584247/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-449879009/500000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-1090636997/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (932580591/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (1079152411/10000000000) := imul_nn (932580591/10000000000) (1079152411/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (-79459221/400000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-465326957/2500000000) := imul_px (-79459221/400000000) (-465326957/2500000000) hp9 hs9 (by norm_num)
  have hS9 : (494779589/5000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (1985936847/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-149951713/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (97620871/1000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (3323491/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (1722623/8388608) := rpow_mid 10 (by norm_num) rp171 rp172 h1 h2
  have hx10r : (81281253782656783/2560000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (16287335655299693943/512000000000000000) := imul_nn (81281253782656783/2560000000000000) (16287335655299693943/512000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (87611/262144) (103621/262144) hx10r (by norm_num)
  have hd10 := dtrig _ (747/2048) (8005/262144) (by norm_num) hx10
  have hc10r : (9228859979/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (9451071561/10000000000) := cos_encl2 _ (747/2048) (isub (9228859979/10000000000) (9451071561/10000000000) (imul_nn (1167223489/1250000000) (2335535907/2500000000) pt170.1 hd10.1 (by norm_num)) (imul_px (-108927933/10000000000) (108927933/10000000000) pt170.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (3280180097/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1926199409/5000000000) := sin_encl2 _ (747/2048) (iadd (3280180097/10000000000) (1926199409/5000000000) (imul_nn (3565457883/10000000000) (445890129/1250000000) pt170.2 hd10.1 (by norm_num)) (imul_px (-142638893/5000000000) (142638893/5000000000) pt170.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (9228859979/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (9451071561/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (3280180097/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (1926199409/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (457048909/2500000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (1940802723/10000000000) := imul_nn (457048909/2500000000) (1940802723/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (649788917/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (791100361/10000000000) := imul_nn (649788917/10000000000) (791100361/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (1408877407/5000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (392673957/1000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (124959301/2500000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (1767309071/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (3108067/16777216) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (3226731/16777216) := rpow_mid 11 (by norm_num) rp174 rp175 h1 h2
  have hx11r : (423228515648747101/12800000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (33923024424291173661/1024000000000000000) := imul_nn (423228515648747101/12800000000000000) (33923024424291173661/1024000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (864193/524288) (897599/524288) hx11r (by norm_num)
  have hd11 := dtrig _ (3441/2048) (16703/524288) (by norm_num) hx11
  have hc11r : (-1408295439/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-774380283/10000000000) := cos_encl2 _ (3441/2048) (isub (-1408295439/10000000000) (-774380283/10000000000) (imul_py (-8528241/78125000) (-545530437/5000000000) pt173.1 hd11.1 (by norm_num)) (imul_px (-316680591/10000000000) (316680591/10000000000) pt173.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (9900418663/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (4987508721/5000000000) := sin_encl2 _ (3441/2048) (iadd (9900418663/10000000000) (4987508721/5000000000) (imul_nn (4967597907/5000000000) (9940240291/10000000000) pt173.2 hd11.1 (by norm_num)) (imul_nx (-34777151/10000000000) (34777151/10000000000) pt173.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-1408295439/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-774380283/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (9900418663/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (4987508721/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-16928429/625000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-143457997/10000000000) := imul_px (-16928429/625000000) (-143457997/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (1834104331/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (959238351/5000000000) := imul_nn (1834104331/10000000000) (959238351/5000000000) hp11 hs11 (by norm_num)
  have hS11 : (50937999/200000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (3783281573/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (466788307/2000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (3685785773/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have e1 := imul_py (-295568873/2500000000) (-378055461/5000000000) hM hS11 (by norm_num)
  have e2 := imul_nn (32182865697/10000000000) (50920714191/10000000000) hT hI11 (by norm_num)
  have e3 := icmul (-186212719/625000000) (-1578037967/10000000000) (((11:ℕ)):ℝ) (by positivity) hr11 (by norm_num)
  have hPR : (28021186701/10000000000) ≤ PRe 11 σ t ∧ PRe 11 σ t ≤ (24293282651/5000000000) := iadd (28021186701/10000000000) (24293282651/5000000000) (iadd (6200118041/2000000000) (50164603269/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (35119362591/10000000000) (653345757/125000000) hT hS11 (by norm_num)
  have f2 := imul_py (-230361611/2000000000) (-692888893/10000000000) hM hI11 (by norm_num)
  have f3 := icmul (20175147641/10000000000) (10551621861/5000000000) (((11:ℕ)):ℝ) (by positivity) hi11 (by norm_num)
  have hPI : (7354503881/5000000000) ≤ PIm 11 σ t ∧ PIm 11 σ t ≤ (16622160487/5000000000) := isub (7354503881/5000000000) (16622160487/5000000000) (isub (8953062871/2500000000) (10683893723/2000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (11/16) ≤ σ ∧ σ ≤ (45/64) := ⟨h1, h2⟩
  have h2s : (3/8) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (13/32) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (10647273/2500000000) (16928429/2000000000) hM hr11 (by norm_num)
  have u2 := imul_nn (25290579251/10000000000) (1656536249/625000000) hT hi11 (by norm_num)
  have hY := iadd (25333168343/10000000000) (26589222129/10000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-374197633/1000000000) (-989075643/5000000000) hT hr11 (by norm_num)
  have v2 := imul_py (-59952397/1000000000) (-544499723/10000000000) hM hi11 (by norm_num)
  have hYI := isub (-3197476607/10000000000) (-344656829/2500000000) v1 v2 (by norm_num)
  have hm := imul_py (-225/1024) (-209/1024) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-14928580001/78125000) (-951711730957/5000000000) hm hsq (by norm_num)
  have hwi := imul_nn (5295/1024) (28062591553/5000000000) hT h2s (by norm_num)
  have g1 := imul_nx (1706633233/625000000) (12939131219/2500000000) hw hr11 (by norm_num)
  have g2 := imul_nn (9483967219/10000000000) (10767485619/10000000000) hwi hi11 (by norm_num)
  have hZ := iadd (36790098947/10000000000) (12504802099/2000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-380044471/2500000000) (-185451683/2500000000) hwi hr11 (by norm_num)
  have g4 := imul_py (-91648425363/2500000000) (-174553860761/5000000000) hw hi11 (by norm_num)
  have hZI := isub (173793771819/5000000000) (1143287171/31250000) g3 g4 (by norm_num)
  have hPR2 : (7502644253/5000000000) ≤ PRe2 11 σ t ∧ PRe2 11 σ t ≤ (18196823939/5000000000) := PRe2_encl 11 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (9015780193/5000000000) ≤ PIm2 11 σ t ∧ PIm2 11 σ t ≤ (18807332271/5000000000) := PIm2_encl 11 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (7502644253/5000000000)^2 ≤ PRe2 11 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (9015780193/5000000000)^2 ≤ PIm2 11 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 11 σ t (11/16) (45/64) (14147/1024) (3226731/16777216) (7502644253/5000000000) (9015780193/5000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp11.2 hdR hdI (by norm_num)

end RB2_H_c94
end EM

#print axioms EM.RB2_H_c94.tile0
#print axioms EM.RB2_H_c94.tile1
#print axioms EM.RB2_H_c94.tile2
#print axioms EM.RB2_H_c94.tile3
#print axioms EM.RB2_H_c94.tile4
#print axioms EM.RB2_H_c94.tile5
#print axioms EM.RB2_H_c94.tile6
#print axioms EM.RB2_H_c94.tile7
#print axioms EM.RB2_H_c94.tile8
#print axioms EM.RB2_H_c94.tile9
