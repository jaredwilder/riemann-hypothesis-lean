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
namespace RB2_H_c96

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

theorem pt0 : ((-9806044037/10000000000) ≤ Real.cos (3419/1024) ∧ Real.cos (3419/1024) ≤ (-2451511009/2500000000)) ∧ ((-1959974581/10000000000) ≤ Real.sin (3419/1024) ∧ Real.sin (3419/1024) ≤ (-97998729/500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp1 : (10084419/16777216) ≤ (((2:ℕ)):ℝ)^(-((47/64):ℝ)) :=
  rpow_lo 2 (by norm_num) (47/64) 47 64 (10084419/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp2 : (((2:ℕ)):ℝ)^(-((23/32):ℝ)) ≤ (2548559/4194304) :=
  rpow_hi 2 (by norm_num) (23/32) 46 64 (2548559/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt3 : ((-1794309749/2000000000) ≤ Real.cos (5497/2048) ∧ Real.cos (5497/2048) ≤ (-1121443593/1250000000)) ∧ ((2208580603/5000000000) ≤ Real.sin (5497/2048) ∧ Real.sin (5497/2048) ≤ (4417161207/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp4 : (935931/2097152) ≤ (((3:ℕ)):ℝ)^(-((47/64):ℝ)) :=
  rpow_lo 3 (by norm_num) (47/64) 47 64 (935931/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp5 : (((3:ℕ)):ℝ)^(-((23/32):ℝ)) ≤ (7617091/16777216) :=
  rpow_hi 3 (by norm_num) (23/32) 46 64 (7617091/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt6 : ((184672883/200000000) ≤ Real.cos (807/2048) ∧ Real.cos (807/2048) ≤ (9233644151/10000000000)) ∧ ((3839246761/10000000000) ≤ Real.sin (807/2048) ∧ Real.sin (807/2048) ≤ (1919623381/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp7 : (6061525/16777216) ≤ (((4:ℕ)):ℝ)^(-((47/64):ℝ)) :=
  rpow_lo 4 (by norm_num) (47/64) 47 64 (6061525/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp8 : (((4:ℕ)):ℝ)^(-((23/32):ℝ)) ≤ (1548565/4194304) :=
  rpow_hi 4 (by norm_num) (23/32) 46 64 (1548565/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt9 : ((-4696680833/5000000000) ≤ Real.cos (7151/2048) ∧ Real.cos (7151/2048) ≤ (-1878672333/2000000000)) ∧ ((-34299791/100000000) ≤ Real.sin (7151/2048) ∧ Real.sin (7151/2048) ≤ (-3429979099/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp10 : (2572667/8388608) ≤ (((5:ℕ)):ℝ)^(-((47/64):ℝ)) :=
  rpow_lo 5 (by norm_num) (47/64) 47 64 (2572667/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp11 : (((5:ℕ)):ℝ)^(-((23/32):ℝ)) ≤ (1319093/4194304) :=
  rpow_hi 5 (by norm_num) (23/32) 46 64 (1319093/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt12 : ((1207754379/1250000000) ≤ Real.cos (6167/1024) ∧ Real.cos (6167/1024) ≤ (9662035033/10000000000)) ∧ ((-64445127/250000000) ≤ Real.sin (6167/1024) ∧ Real.sin (6167/1024) ≤ (-2577805079/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp13 : (2250271/8388608) ≤ (((6:ℕ)):ℝ)^(-((47/64):ℝ)) :=
  rpow_lo 6 (by norm_num) (47/64) 47 64 (2250271/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp14 : (((6:ℕ)):ℝ)^(-((23/32):ℝ)) ≤ (2314163/8388608) :=
  rpow_hi 6 (by norm_num) (23/32) 46 64 (2314163/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt15 : ((-3032581091/10000000000) ≤ Real.cos (481/256) ∧ Real.cos (481/256) ≤ (-303258109/1000000000)) ∧ ((9529084527/10000000000) ≤ Real.sin (481/256) ∧ Real.sin (481/256) ≤ (595567783/625000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp16 : (502355/2097152) ≤ (((7:ℕ)):ℝ)^(-((47/64):ℝ)) :=
  rpow_lo 7 (by norm_num) (47/64) 47 64 (502355/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp17 : (((7:ℕ)):ℝ)^(-((23/32):ℝ)) ≤ (2071457/8388608) :=
  rpow_hi 7 (by norm_num) (23/32) 46 64 (2071457/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt18 : ((-8302069511/10000000000) ≤ Real.cos (7645/2048) ∧ Real.cos (7645/2048) ≤ (-830206951/1000000000)) ∧ ((-5574553063/10000000000) ≤ Real.sin (7645/2048) ∧ Real.sin (7645/2048) ≤ (-2787276531/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp19 : (3643451/16777216) ≤ (((8:ℕ)):ℝ)^(-((47/64):ℝ)) :=
  rpow_lo 8 (by norm_num) (47/64) 47 64 (3643451/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp20 : (((8:ℕ)):ℝ)^(-((23/32):ℝ)) ≤ (940945/4194304) :=
  rpow_hi 8 (by norm_num) (23/32) 46 64 (940945/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt21 : ((6093866651/10000000000) ≤ Real.cos (10993/2048) ∧ Real.cos (10993/2048) ≤ (1523466663/2500000000)) ∧ ((-7928731881/10000000000) ≤ Real.sin (10993/2048) ∧ Real.sin (10993/2048) ≤ (-198218297/250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp22 : (835387/4194304) ≤ (((9:ℕ)):ℝ)^(-((47/64):ℝ)) :=
  rpow_lo 9 (by norm_num) (47/64) 47 64 (835387/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp23 : (((9:ℕ)):ℝ)^(-((23/32):ℝ)) ≤ (1729133/8388608) :=
  rpow_hi 9 (by norm_num) (23/32) 46 64 (1729133/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt24 : ((4270768771/5000000000) ≤ Real.cos (35/64) ∧ Real.cos (35/64) ≤ (8541537543/10000000000)) ∧ ((5200205419/10000000000) ≤ Real.sin (35/64) ∧ Real.sin (35/64) ≤ (260010271/500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp25 : (773187/4194304) ≤ (((10:ℕ)):ℝ)^(-((47/64):ℝ)) :=
  rpow_lo 10 (by norm_num) (47/64) 47 64 (773187/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp26 : (((10:ℕ)):ℝ)^(-((23/32):ℝ)) ≤ (1603025/8388608) :=
  rpow_hi 10 (by norm_num) (23/32) 46 64 (1603025/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt27 : ((-2948713321/10000000000) ≤ Real.cos (1915/1024) ∧ Real.cos (1915/1024) ≤ (-73717833/250000000)) ∧ ((9555369681/10000000000) ≤ Real.sin (1915/1024) ∧ Real.sin (1915/1024) ≤ (4777684841/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp28 : (1441839/8388608) ≤ (((11:ℕ)):ℝ)^(-((47/64):ℝ)) :=
  rpow_lo 11 (by norm_num) (47/64) 47 64 (1441839/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp29 : (((11:ℕ)):ℝ)^(-((23/32):ℝ)) ≤ (187111/1048576) :=
  rpow_hi 11 (by norm_num) (23/32) 46 64 (187111/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt30 : ((-1995973209/2000000000) ≤ Real.cos (197/64) ∧ Real.cos (197/64) ≤ (-2494966511/2500000000)) ∧ ((634250527/10000000000) ≤ Real.sin (197/64) ∧ Real.sin (197/64) ≤ (19820329/312500000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp31 : (1352589/8388608) ≤ (((12:ℕ)):ℝ)^(-((47/64):ℝ)) :=
  rpow_lo 12 (by norm_num) (47/64) 47 64 (1352589/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp32 : (((12:ℕ)):ℝ)^(-((23/32):ℝ)) ≤ (2812281/16777216) :=
  rpow_hi 12 (by norm_num) (23/32) 46 64 (2812281/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp33 : (4987895/8388608) ≤ (((2:ℕ)):ℝ)^(-((3/4):ℝ)) :=
  rpow_lo 2 (by norm_num) (3/4) 48 64 (4987895/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp34 : (((2:ℕ)):ℝ)^(-((47/64):ℝ)) ≤ (1260553/2097152) :=
  rpow_hi 2 (by norm_num) (47/64) 47 64 (1260553/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp35 : (7360017/16777216) ≤ (((3:ℕ)):ℝ)^(-((3/4):ℝ)) :=
  rpow_lo 3 (by norm_num) (3/4) 48 64 (7360017/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp36 : (((3:ℕ)):ℝ)^(-((47/64):ℝ)) ≤ (7487453/16777216) :=
  rpow_hi 3 (by norm_num) (47/64) 47 64 (7487453/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp37 : (5931639/16777216) ≤ (((4:ℕ)):ℝ)^(-((3/4):ℝ)) :=
  rpow_lo 4 (by norm_num) (3/4) 48 64 (5931639/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp38 : (((4:ℕ)):ℝ)^(-((47/64):ℝ)) ≤ (3030765/8388608) :=
  rpow_hi 4 (by norm_num) (47/64) 47 64 (3030765/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp39 : (5017555/16777216) ≤ (((5:ℕ)):ℝ)^(-((3/4):ℝ)) :=
  rpow_lo 5 (by norm_num) (3/4) 48 64 (5017555/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp40 : (((5:ℕ)):ℝ)^(-((47/64):ℝ)) ≤ (5145339/16777216) :=
  rpow_hi 5 (by norm_num) (47/64) 47 64 (5145339/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp41 : (4376291/16777216) ≤ (((6:ℕ)):ℝ)^(-((3/4):ℝ)) :=
  rpow_lo 6 (by norm_num) (3/4) 48 64 (4376291/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp42 : (((6:ℕ)):ℝ)^(-((47/64):ℝ)) ≤ (4500547/16777216) :=
  rpow_hi 6 (by norm_num) (47/64) 47 64 (4500547/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp43 : (3898487/16777216) ≤ (((7:ℕ)):ℝ)^(-((3/4):ℝ)) :=
  rpow_lo 7 (by norm_num) (3/4) 48 64 (3898487/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp44 : (((7:ℕ)):ℝ)^(-((47/64):ℝ)) ≤ (4018845/16777216) :=
  rpow_hi 7 (by norm_num) (47/64) 47 64 (4018845/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp45 : (3526973/16777216) ≤ (((8:ℕ)):ℝ)^(-((3/4):ℝ)) :=
  rpow_lo 8 (by norm_num) (3/4) 48 64 (3526973/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp46 : (((8:ℕ)):ℝ)^(-((47/64):ℝ)) ≤ (56929/262144) :=
  rpow_hi 8 (by norm_num) (47/64) 47 64 (56929/262144) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp47 : (1614387/8388608) ≤ (((9:ℕ)):ℝ)^(-((3/4):ℝ)) :=
  rpow_lo 9 (by norm_num) (3/4) 48 64 (1614387/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp48 : (((9:ℕ)):ℝ)^(-((47/64):ℝ)) ≤ (3341553/16777216) :=
  rpow_hi 9 (by norm_num) (47/64) 47 64 (3341553/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp49 : (2983455/16777216) ≤ (((10:ℕ)):ℝ)^(-((3/4):ℝ)) :=
  rpow_lo 10 (by norm_num) (3/4) 48 64 (2983455/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp50 : (((10:ℕ)):ℝ)^(-((47/64):ℝ)) ≤ (3092753/16777216) :=
  rpow_hi 10 (by norm_num) (47/64) 47 64 (3092753/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp51 : (1388817/8388608) ≤ (((11:ℕ)):ℝ)^(-((3/4):ℝ)) :=
  rpow_lo 11 (by norm_num) (3/4) 48 64 (1388817/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp52 : (((11:ℕ)):ℝ)^(-((47/64):ℝ)) ≤ (2883683/16777216) :=
  rpow_hi 11 (by norm_num) (47/64) 47 64 (2883683/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt53 : ((-1955666377/2000000000) ≤ Real.cos (3433/1024) ∧ Real.cos (3433/1024) ≤ (-2444582971/2500000000)) ∧ ((-523463559/2500000000) ≤ Real.sin (3433/1024) ∧ Real.sin (3433/1024) ≤ (-418770847/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp54 : (10819925/16777216) ≤ (((2:ℕ)):ℝ)^(-((81/128):ℝ)) :=
  rpow_lo 2 (by norm_num) (81/128) 81 128 (10819925/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp55 : (((2:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (10878681/16777216) :=
  rpow_hi 2 (by norm_num) (5/8) 80 128 (10878681/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt56 : ((-1133046367/1250000000) ≤ Real.cos (5541/2048) ∧ Real.cos (5541/2048) ≤ (-1812874187/2000000000)) ∧ ((2111704261/5000000000) ≤ Real.sin (5541/2048) ∧ Real.sin (5541/2048) ≤ (4223408523/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp57 : (1046409/2097152) ≤ (((3:ℕ)):ℝ)^(-((81/128):ℝ)) :=
  rpow_lo 3 (by norm_num) (81/128) 81 128 (1046409/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp58 : (((3:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (2110859/4194304) :=
  rpow_hi 3 (by norm_num) (5/8) 80 128 (2110859/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt59 : ((4562613067/5000000000) ≤ Real.cos (863/2048) ∧ Real.cos (863/2048) ≤ (1825045227/2000000000)) ∧ ((4090262581/10000000000) ≤ Real.sin (863/2048) ∧ Real.sin (863/2048) ≤ (2045131291/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp60 : (6977963/16777216) ≤ (((4:ℕ)):ℝ)^(-((81/128):ℝ)) :=
  rpow_lo 4 (by norm_num) (81/128) 81 128 (6977963/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp61 : (((4:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (7053953/16777216) :=
  rpow_hi 4 (by norm_num) (5/8) 80 128 (7053953/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt62 : ((-2319946911/2500000000) ≤ Real.cos (451/128) ∧ Real.cos (451/128) ≤ (-9279787643/10000000000)) ∧ ((-3726330809/10000000000) ≤ Real.sin (451/128) ∧ Real.sin (451/128) ≤ (-465791351/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp63 : (6059025/16777216) ≤ (((5:ℕ)):ℝ)^(-((81/128):ℝ)) :=
  rpow_lo 5 (by norm_num) (81/128) 81 128 (6059025/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp64 : (((5:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (383481/1048576) :=
  rpow_hi 5 (by norm_num) (5/8) 80 128 (383481/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt65 : ((1949552583/2000000000) ≤ Real.cos (12407/2048) ∧ Real.cos (12407/2048) ≤ (2436940729/2500000000)) ∧ ((-3570947/16000000) ≤ Real.sin (12407/2048) ∧ Real.sin (12407/2048) ≤ (-1115920937/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp66 : (5398783/16777216) ≤ (((6:ℕ)):ℝ)^(-((81/128):ℝ)) :=
  rpow_lo 6 (by norm_num) (81/128) 81 128 (5398783/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp67 : (((6:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (1368723/4194304) :=
  rpow_hi 6 (by norm_num) (5/8) 80 128 (1368723/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt68 : ((-424726377/1250000000) ≤ Real.cos (3927/2048) ∧ Real.cos (3927/2048) ≤ (-679562203/2000000000)) ∧ ((940504547/1000000000) ≤ Real.sin (3927/2048) ∧ Real.sin (3927/2048) ≤ (9405045471/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp69 : (4897011/16777216) ≤ (((7:ℕ)):ℝ)^(-((81/128):ℝ)) :=
  rpow_lo 7 (by norm_num) (81/128) 81 128 (4897011/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp70 : (((7:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (4972031/16777216) :=
  rpow_hi 7 (by norm_num) (5/8) 80 128 (4972031/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt71 : ((-2016626901/2500000000) ≤ Real.cos (7729/2048) ∧ Real.cos (7729/2048) ≤ (-8066507603/10000000000)) ∧ ((-5910283841/10000000000) ≤ Real.sin (7729/2048) ∧ Real.sin (7729/2048) ≤ (-18469637/31250000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp72 : (4500213/16777216) ≤ (((8:ℕ)):ℝ)^(-((81/128):ℝ)) :=
  rpow_lo 8 (by norm_num) (81/128) 81 128 (4500213/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp73 : (((8:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (4573923/16777216) :=
  rpow_hi 8 (by norm_num) (5/8) 80 128 (4573923/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt74 : ((643256409/1000000000) ≤ Real.cos (5541/1024) ∧ Real.cos (5541/1024) ≤ (6432564091/10000000000)) ∧ ((-1914127073/2500000000) ≤ Real.sin (5541/1024) ∧ Real.sin (5541/1024) ≤ (-7656508291/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp75 : (2088493/8388608) ≤ (((9:ℕ)):ℝ)^(-((81/128):ℝ)) :=
  rpow_lo 9 (by norm_num) (81/128) 81 128 (2088493/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp76 : (((9:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (132791/524288) :=
  rpow_hi 9 (by norm_num) (5/8) 80 128 (132791/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt77 : ((8293944527/10000000000) ≤ Real.cos (607/1024) ∧ Real.cos (607/1024) ≤ (518371533/625000000)) ∧ ((2793317211/5000000000) ≤ Real.sin (607/1024) ∧ Real.sin (607/1024) ≤ (5586634423/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp78 : (3907573/16777216) ≤ (((10:ℕ)):ℝ)^(-((81/128):ℝ)) :=
  rpow_lo 10 (by norm_num) (81/128) 81 128 (3907573/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp79 : (((10:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (3978507/16777216) :=
  rpow_hi 10 (by norm_num) (5/8) 80 128 (3978507/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp80 : (919715/4194304) ≤ (((11:ℕ)):ℝ)^(-((81/128):ℝ)) :=
  rpow_lo 11 (by norm_num) (81/128) 81 128 (919715/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp81 : (((11:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (3748433/16777216) :=
  rpow_hi 11 (by norm_num) (5/8) 80 128 (3748433/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt82 : ((-9998928441/10000000000) ≤ Real.cos (1601/512) ∧ Real.cos (1601/512) ≤ (-249973211/250000000)) ∧ ((18298757/1250000000) ≤ Real.sin (1601/512) ∧ Real.sin (1601/512) ≤ (146390057/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp83 : (3481771/16777216) ≤ (((12:ℕ)):ℝ)^(-((81/128):ℝ)) :=
  rpow_lo 12 (by norm_num) (81/128) 81 128 (3481771/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp84 : (((12:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (3550029/16777216) :=
  rpow_hi 12 (by norm_num) (5/8) 80 128 (3550029/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt85 : ((-4552410149/10000000000) ≤ Real.cos (8683/2048) ∧ Real.cos (8683/2048) ≤ (-1138102537/2500000000)) ∧ ((-1112960311/1250000000) ≤ Real.sin (8683/2048) ∧ Real.sin (8683/2048) ≤ (-8903682487/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp86 : (827451/4194304) ≤ (((13:ℕ)):ℝ)^(-((81/128):ℝ)) :=
  rpow_lo 13 (by norm_num) (81/128) 81 128 (827451/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp87 : (((13:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (1688401/8388608) :=
  rpow_hi 13 (by norm_num) (5/8) 80 128 (1688401/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt88 : ((5291771807/10000000000) ≤ Real.cos (10793/2048) ∧ Real.cos (10793/2048) ≤ (165367869/312500000)) ∧ ((-4242556751/5000000000) ≤ Real.sin (10793/2048) ∧ Real.sin (10793/2048) ≤ (-8485113501/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp89 : (3158169/16777216) ≤ (((14:ℕ)):ℝ)^(-((81/128):ℝ)) :=
  rpow_lo 14 (by norm_num) (81/128) 81 128 (3158169/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp90 : (((14:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (805991/4194304) :=
  rpow_hi 14 (by norm_num) (5/8) 80 128 (805991/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt91 : ((9985325469/10000000000) ≤ Real.cos (12757/2048) ∧ Real.cos (12757/2048) ≤ (998532547/1000000000)) ∧ ((-108309791/2000000000) ≤ Real.sin (12757/2048) ∧ Real.sin (12757/2048) ≤ (-270774477/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp92 : (755813/4194304) ≤ (((15:ℕ)):ℝ)^(-((81/128):ℝ)) :=
  rpow_lo 15 (by norm_num) (81/128) 81 128 (755813/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp93 : (((15:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (771975/4194304) :=
  rpow_hi 15 (by norm_num) (5/8) 80 128 (771975/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt94 : ((3326975201/5000000000) ≤ Real.cos (863/1024) ∧ Real.cos (863/1024) ≤ (6653950403/10000000000)) ∧ ((7464914201/10000000000) ≤ Real.sin (863/1024) ∧ Real.sin (863/1024) ≤ (3732457101/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp95 : (2902267/16777216) ≤ (((16:ℕ)):ℝ)^(-((81/128):ℝ)) :=
  rpow_lo 16 (by norm_num) (81/128) 81 128 (2902267/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp96 : (((16:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (2965823/16777216) :=
  rpow_hi 16 (by norm_num) (5/8) 80 128 (2965823/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt97 : ((-143123601/1250000000) ≤ Real.cos (863/512) ∧ Real.cos (863/512) ≤ (-1144988807/10000000000)) ∧ ((9934233771/10000000000) ≤ Real.sin (863/512) ∧ Real.sin (863/512) ≤ (2483558443/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp98 : (2793033/16777216) ≤ (((17:ℕ)):ℝ)^(-((81/128):ℝ)) :=
  rpow_lo 17 (by norm_num) (81/128) 81 128 (2793033/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp99 : (((17:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (1427775/8388608) :=
  rpow_hi 17 (by norm_num) (5/8) 80 128 (1427775/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp100 : (10761491/16777216) ≤ (((2:ℕ)):ℝ)^(-((41/64):ℝ)) :=
  rpow_lo 2 (by norm_num) (41/64) 82 128 (10761491/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp101 : (((2:ℕ)):ℝ)^(-((81/128):ℝ)) ≤ (5409965/8388608) :=
  rpow_hi 2 (by norm_num) (81/128) 81 128 (5409965/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp102 : (4149865/8388608) ≤ (((3:ℕ)):ℝ)^(-((41/64):ℝ)) :=
  rpow_lo 3 (by norm_num) (41/64) 82 128 (4149865/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp103 : (((3:ℕ)):ℝ)^(-((81/128):ℝ)) ≤ (8371277/16777216) :=
  rpow_hi 3 (by norm_num) (81/128) 81 128 (8371277/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp104 : (1725699/4194304) ≤ (((4:ℕ)):ℝ)^(-((41/64):ℝ)) :=
  rpow_lo 4 (by norm_num) (41/64) 82 128 (1725699/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp105 : (((4:ℕ)):ℝ)^(-((81/128):ℝ)) ≤ (436123/1048576) :=
  rpow_hi 4 (by norm_num) (81/128) 81 128 (436123/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp106 : (2991659/8388608) ≤ (((5:ℕ)):ℝ)^(-((41/64):ℝ)) :=
  rpow_lo 5 (by norm_num) (41/64) 82 128 (2991659/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp107 : (((5:ℕ)):ℝ)^(-((81/128):ℝ)) ≤ (3029515/8388608) :=
  rpow_hi 5 (by norm_num) (81/128) 81 128 (3029515/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp108 : (665467/2097152) ≤ (((6:ℕ)):ℝ)^(-((41/64):ℝ)) :=
  rpow_lo 6 (by norm_num) (41/64) 82 128 (665467/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp109 : (((6:ℕ)):ℝ)^(-((81/128):ℝ)) ≤ (1349697/4194304) :=
  rpow_hi 6 (by norm_num) (81/128) 81 128 (1349697/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp110 : (4823127/16777216) ≤ (((7:ℕ)):ℝ)^(-((41/64):ℝ)) :=
  rpow_lo 7 (by norm_num) (41/64) 82 128 (4823127/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp111 : (((7:ℕ)):ℝ)^(-((81/128):ℝ)) ≤ (612127/2097152) :=
  rpow_hi 7 (by norm_num) (81/128) 81 128 (612127/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp112 : (2213847/8388608) ≤ (((8:ℕ)):ℝ)^(-((41/64):ℝ)) :=
  rpow_lo 8 (by norm_num) (41/64) 82 128 (2213847/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp113 : (((8:ℕ)):ℝ)^(-((81/128):ℝ)) ≤ (2250109/8388608) :=
  rpow_hi 8 (by norm_num) (81/128) 81 128 (2250109/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp114 : (4105897/16777216) ≤ (((9:ℕ)):ℝ)^(-((41/64):ℝ)) :=
  rpow_lo 9 (by norm_num) (41/64) 82 128 (4105897/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp115 : (((9:ℕ)):ℝ)^(-((81/128):ℝ)) ≤ (4176991/16777216) :=
  rpow_hi 9 (by norm_num) (81/128) 81 128 (4176991/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp116 : (959477/4194304) ≤ (((10:ℕ)):ℝ)^(-((41/64):ℝ)) :=
  rpow_lo 10 (by norm_num) (41/64) 82 128 (959477/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp117 : (((10:ℕ)):ℝ)^(-((81/128):ℝ)) ≤ (1953789/8388608) :=
  rpow_hi 10 (by norm_num) (81/128) 81 128 (1953789/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp118 : (451323/2097152) ≤ (((11:ℕ)):ℝ)^(-((41/64):ℝ)) :=
  rpow_lo 11 (by norm_num) (41/64) 82 128 (451323/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp119 : (((11:ℕ)):ℝ)^(-((81/128):ℝ)) ≤ (3678865/16777216) :=
  rpow_hi 11 (by norm_num) (81/128) 81 128 (3678865/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp120 : (1707415/8388608) ≤ (((12:ℕ)):ℝ)^(-((41/64):ℝ)) :=
  rpow_lo 12 (by norm_num) (41/64) 82 128 (1707415/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp121 : (((12:ℕ)):ℝ)^(-((81/128):ℝ)) ≤ (217611/1048576) :=
  rpow_hi 12 (by norm_num) (81/128) 81 128 (217611/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp122 : (811035/4194304) ≤ (((13:ℕ)):ℝ)^(-((41/64):ℝ)) :=
  rpow_lo 13 (by norm_num) (41/64) 82 128 (811035/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp123 : (((13:ℕ)):ℝ)^(-((81/128):ℝ)) ≤ (3309809/16777216) :=
  rpow_hi 13 (by norm_num) (81/128) 81 128 (3309809/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp124 : (1546861/8388608) ≤ (((14:ℕ)):ℝ)^(-((41/64):ℝ)) :=
  rpow_lo 14 (by norm_num) (41/64) 82 128 (1546861/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp125 : (((14:ℕ)):ℝ)^(-((81/128):ℝ)) ≤ (1579087/8388608) :=
  rpow_hi 14 (by norm_num) (81/128) 81 128 (1579087/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp126 : (1479981/8388608) ≤ (((15:ℕ)):ℝ)^(-((41/64):ℝ)) :=
  rpow_lo 15 (by norm_num) (41/64) 82 128 (1479981/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp127 : (((15:ℕ)):ℝ)^(-((81/128):ℝ)) ≤ (3023257/16777216) :=
  rpow_hi 15 (by norm_num) (81/128) 81 128 (3023257/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt128 : ((-1219943929/1250000000) ≤ Real.cos (1721/512) ∧ Real.cos (1721/512) ≤ (-9759551431/10000000000)) ∧ ((-2179714627/10000000000) ≤ Real.sin (1721/512) ∧ Real.sin (1721/512) ≤ (-1089857313/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt129 : ((-365010503/400000000) ≤ Real.cos (5571/2048) ∧ Real.cos (5571/2048) ≤ (-4562631287/5000000000)) ∧ ((818036257/2000000000) ≤ Real.sin (5571/2048) ∧ Real.sin (5571/2048) ≤ (2045090643/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt130 : ((904776619/1000000000) ≤ Real.cos (901/2048) ∧ Real.cos (901/2048) ≤ (9047766191/10000000000)) ∧ ((851772903/2000000000) ≤ Real.sin (901/2048) ∧ Real.sin (901/2048) ≤ (1064716129/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt131 : ((-2299877411/2500000000) ≤ Real.cos (7259/2048) ∧ Real.cos (7259/2048) ≤ (-9199509643/10000000000)) ∧ ((-784066893/2000000000) ≤ Real.sin (7259/2048) ∧ Real.sin (7259/2048) ≤ (-30627613/78125000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt132 : ((9797389739/10000000000) ≤ Real.cos (12455/2048) ∧ Real.cos (12455/2048) ≤ (489869487/500000000)) ∧ ((-250348329/1250000000) ≤ Real.sin (12455/2048) ∧ Real.sin (12455/2048) ≤ (-2002786631/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt133 : ((-227502401/625000000) ≤ Real.cos (995/512) ∧ Real.cos (995/512) ≤ (-728007683/2000000000)) ∧ ((1862794893/2000000000) ≤ Real.sin (995/512) ∧ Real.sin (995/512) ≤ (4656987233/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt134 : ((-7901903021/10000000000) ≤ Real.cos (7785/2048) ∧ Real.cos (7785/2048) ≤ (-395095151/500000000)) ∧ ((-6128615559/10000000000) ≤ Real.sin (7785/2048) ∧ Real.sin (7785/2048) ≤ (-3064307779/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt135 : ((6650437697/10000000000) ≤ Real.cos (11141/2048) ∧ Real.cos (11141/2048) ≤ (3325218849/5000000000)) ∧ ((-933505477/1250000000) ≤ Real.sin (11141/2048) ∧ Real.sin (11141/2048) ≤ (-1493608763/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt136 : ((8121043401/10000000000) ≤ Real.cos (319/512) ∧ Real.cos (319/512) ≤ (4060521701/5000000000)) ∧ ((729390307/1250000000) ≤ Real.sin (319/512) ∧ Real.sin (319/512) ≤ (5835122457/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt137 : ((-3694549687/10000000000) ≤ Real.cos (499/256) ∧ Real.cos (499/256) ≤ (-1847274843/5000000000)) ∧ ((580780397/625000000) ≤ Real.sin (499/256) ∧ Real.sin (499/256) ≤ (9292486353/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt138 : ((-499918323/500000000) ≤ Real.cos (6471/2048) ∧ Real.cos (6471/2048) ≤ (-9998366459/10000000000)) ∧ ((-18074331/1000000000) ≤ Real.sin (6471/2048) ∧ Real.sin (6471/2048) ≤ (-180743309/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt139 : ((-4249905813/10000000000) ≤ Real.cos (547/128) ∧ Real.cos (547/128) ≤ (-1062476453/2500000000)) ∧ ((-9051977717/10000000000) ≤ Real.sin (547/128) ∧ Real.sin (547/128) ≤ (-2262994429/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt140 : ((111653897/200000000) ≤ Real.cos (679/128) ∧ Real.cos (679/128) ≤ (5582694851/10000000000)) ∧ ((-1659319357/2000000000) ≤ Real.sin (679/128) ∧ Real.sin (679/128) ≤ (-518537299/625000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt141 : ((9998281971/10000000000) ≤ Real.cos (6415/1024) ∧ Real.cos (6415/1024) ≤ (2499570493/2500000000)) ∧ ((-92679041/5000000000) ≤ Real.sin (6415/1024) ∧ Real.sin (6415/1024) ≤ (-185358081/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt142 : ((797022107/1250000000) ≤ Real.cos (1801/2048) ∧ Real.cos (1801/2048) ≤ (6376176857/10000000000)) ∧ ((61628237/80000000) ≤ Real.sin (1801/2048) ∧ Real.sin (1801/2048) ≤ (3851764813/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt143 : ((-30351911/200000000) ≤ Real.cos (3529/2048) ∧ Real.cos (3529/2048) ≤ (-1517595549/10000000000)) ∧ ((1235521801/1250000000) ≤ Real.sin (3529/2048) ∧ Real.sin (3529/2048) ≤ (9884174409/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt144 : ((-4060547693/5000000000) ≤ Real.cos (2579/1024) ∧ Real.cos (2579/1024) ≤ (-1624219077/2000000000)) ∧ ((2917525053/5000000000) ≤ Real.sin (2579/1024) ∧ Real.sin (2579/1024) ≤ (5835050107/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp145 : (673453/4194304) ≤ (((18:ℕ)):ℝ)^(-((81/128):ℝ)) :=
  rpow_lo 18 (by norm_num) (81/128) 81 128 (673453/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp146 : (((18:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (2755339/16777216) :=
  rpow_hi 18 (by norm_num) (5/8) 80 128 (2755339/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt147 : ((-9917019427/10000000000) ≤ Real.cos (3349/1024) ∧ Real.cos (3349/1024) ≤ (-4958509713/5000000000)) ∧ ((-257116759/2000000000) ≤ Real.sin (3349/1024) ∧ Real.sin (3349/1024) ≤ (-642791897/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp148 : (650801/4194304) ≤ (((19:ℕ)):ℝ)^(-((81/128):ℝ)) :=
  rpow_lo 19 (by norm_num) (81/128) 81 128 (650801/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp149 : (((19:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (1331893/8388608) :=
  rpow_hi 19 (by norm_num) (5/8) 80 128 (1331893/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp150 : (2840077/16777216) ≤ (((16:ℕ)):ℝ)^(-((41/64):ℝ)) :=
  rpow_lo 16 (by norm_num) (41/64) 82 128 (2840077/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp151 : (((16:ℕ)):ℝ)^(-((81/128):ℝ)) ≤ (11337/65536) :=
  rpow_hi 16 (by norm_num) (81/128) 81 128 (11337/65536) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp152 : (1365945/8388608) ≤ (((17:ℕ)):ℝ)^(-((41/64):ℝ)) :=
  rpow_lo 17 (by norm_num) (41/64) 82 128 (1365945/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp153 : (((17:ℕ)):ℝ)^(-((81/128):ℝ)) ≤ (1396519/8388608) :=
  rpow_hi 17 (by norm_num) (81/128) 81 128 (1396519/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp154 : (10703373/16777216) ≤ (((2:ℕ)):ℝ)^(-((83/128):ℝ)) :=
  rpow_lo 2 (by norm_num) (83/128) 83 128 (10703373/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp155 : (((2:ℕ)):ℝ)^(-((41/64):ℝ)) ≤ (1345187/2097152) :=
  rpow_hi 2 (by norm_num) (41/64) 82 128 (1345187/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp156 : (8228799/16777216) ≤ (((3:ℕ)):ℝ)^(-((83/128):ℝ)) :=
  rpow_lo 3 (by norm_num) (83/128) 83 128 (8228799/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp157 : (((3:ℕ)):ℝ)^(-((41/64):ℝ)) ≤ (8299735/16777216) :=
  rpow_hi 3 (by norm_num) (41/64) 82 128 (8299735/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp158 : (6828439/16777216) ≤ (((4:ℕ)):ℝ)^(-((83/128):ℝ)) :=
  rpow_lo 4 (by norm_num) (83/128) 83 128 (6828439/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp159 : (((4:ℕ)):ℝ)^(-((41/64):ℝ)) ≤ (6902801/16777216) :=
  rpow_hi 4 (by norm_num) (41/64) 82 128 (6902801/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp160 : (1477139/4194304) ≤ (((5:ℕ)):ℝ)^(-((83/128):ℝ)) :=
  rpow_lo 5 (by norm_num) (83/128) 83 128 (1477139/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp161 : (((5:ℕ)):ℝ)^(-((41/64):ℝ)) ≤ (5983323/16777216) :=
  rpow_hi 5 (by norm_num) (41/64) 82 128 (5983323/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp162 : (5249733/16777216) ≤ (((6:ℕ)):ℝ)^(-((83/128):ℝ)) :=
  rpow_lo 6 (by norm_num) (83/128) 83 128 (5249733/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp163 : (((6:ℕ)):ℝ)^(-((41/64):ℝ)) ≤ (5323741/16777216) :=
  rpow_hi 6 (by norm_num) (41/64) 82 128 (5323741/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp164 : (4750359/16777216) ≤ (((7:ℕ)):ℝ)^(-((83/128):ℝ)) :=
  rpow_lo 7 (by norm_num) (83/128) 83 128 (4750359/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp165 : (((7:ℕ)):ℝ)^(-((41/64):ℝ)) ≤ (1205783/4194304) :=
  rpow_hi 7 (by norm_num) (41/64) 82 128 (1205783/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp166 : (4356345/16777216) ≤ (((8:ℕ)):ℝ)^(-((83/128):ℝ)) :=
  rpow_lo 8 (by norm_num) (83/128) 83 128 (4356345/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp167 : (((8:ℕ)):ℝ)^(-((41/64):ℝ)) ≤ (4427699/16777216) :=
  rpow_hi 8 (by norm_num) (41/64) 82 128 (4427699/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp168 : (4036017/16777216) ≤ (((9:ℕ)):ℝ)^(-((83/128):ℝ)) :=
  rpow_lo 9 (by norm_num) (83/128) 83 128 (4036017/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp169 : (((9:ℕ)):ℝ)^(-((41/64):ℝ)) ≤ (2052951/8388608) :=
  rpow_hi 9 (by norm_num) (41/64) 82 128 (2052951/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp170 : (1884743/8388608) ≤ (((10:ℕ)):ℝ)^(-((83/128):ℝ)) :=
  rpow_lo 10 (by norm_num) (83/128) 83 128 (1884743/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp171 : (((10:ℕ)):ℝ)^(-((41/64):ℝ)) ≤ (3837913/16777216) :=
  rpow_hi 10 (by norm_num) (41/64) 82 128 (3837913/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp172 : (1771787/8388608) ≤ (((11:ℕ)):ℝ)^(-((83/128):ℝ)) :=
  rpow_lo 11 (by norm_num) (83/128) 83 128 (1771787/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp173 : (((11:ℕ)):ℝ)^(-((41/64):ℝ)) ≤ (3610589/16777216) :=
  rpow_hi 11 (by norm_num) (41/64) 82 128 (3610589/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp174 : (418647/2097152) ≤ (((12:ℕ)):ℝ)^(-((83/128):ℝ)) :=
  rpow_lo 12 (by norm_num) (83/128) 83 128 (418647/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp175 : (((12:ℕ)):ℝ)^(-((41/64):ℝ)) ≤ (3414835/16777216) :=
  rpow_hi 12 (by norm_num) (41/64) 82 128 (3414835/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp176 : (3179779/16777216) ≤ (((13:ℕ)):ℝ)^(-((83/128):ℝ)) :=
  rpow_lo 13 (by norm_num) (83/128) 83 128 (3179779/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp177 : (((13:ℕ)):ℝ)^(-((41/64):ℝ)) ≤ (3244145/16777216) :=
  rpow_hi 13 (by norm_num) (41/64) 82 128 (3244145/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp178 : (1515295/8388608) ≤ (((14:ℕ)):ℝ)^(-((83/128):ℝ)) :=
  rpow_lo 14 (by norm_num) (83/128) 83 128 (1515295/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp179 : (((14:ℕ)):ℝ)^(-((41/64):ℝ)) ≤ (3093727/16777216) :=
  rpow_hi 14 (by norm_num) (41/64) 82 128 (3093727/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp180 : (724499/4194304) ≤ (((15:ℕ)):ℝ)^(-((83/128):ℝ)) :=
  rpow_lo 15 (by norm_num) (83/128) 83 128 (724499/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp181 : (((15:ℕ)):ℝ)^(-((41/64):ℝ)) ≤ (2959967/16777216) :=
  rpow_hi 15 (by norm_num) (41/64) 82 128 (2959967/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp182 : (10645569/16777216) ≤ (((2:ℕ)):ℝ)^(-((21/32):ℝ)) :=
  rpow_lo 2 (by norm_num) (21/32) 84 128 (10645569/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp183 : (((2:ℕ)):ℝ)^(-((83/128):ℝ)) ≤ (5351689/8388608) :=
  rpow_hi 2 (by norm_num) (83/128) 83 128 (5351689/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp184 : (4079237/8388608) ≤ (((3:ℕ)):ℝ)^(-((21/32):ℝ)) :=
  rpow_lo 3 (by norm_num) (21/32) 84 128 (4079237/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp185 : (((3:ℕ)):ℝ)^(-((83/128):ℝ)) ≤ (2057201/4194304) :=
  rpow_hi 3 (by norm_num) (83/128) 83 128 (2057201/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp186 : (1688721/4194304) ≤ (((4:ℕ)):ℝ)^(-((21/32):ℝ)) :=
  rpow_lo 4 (by norm_num) (21/32) 84 128 (1688721/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp187 : (((4:ℕ)):ℝ)^(-((83/128):ℝ)) ≤ (1707111/4194304) :=
  rpow_hi 4 (by norm_num) (83/128) 83 128 (1707111/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp188 : (729341/2097152) ≤ (((5:ℕ)):ℝ)^(-((21/32):ℝ)) :=
  rpow_lo 5 (by norm_num) (21/32) 84 128 (729341/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp189 : (((5:ℕ)):ℝ)^(-((83/128):ℝ)) ≤ (5908561/16777216) :=
  rpow_hi 5 (by norm_num) (83/128) 83 128 (5908561/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp190 : (5176759/16777216) ≤ (((6:ℕ)):ℝ)^(-((21/32):ℝ)) :=
  rpow_lo 6 (by norm_num) (21/32) 84 128 (5176759/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp191 : (((6:ℕ)):ℝ)^(-((83/128):ℝ)) ≤ (2624869/8388608) :=
  rpow_hi 6 (by norm_num) (83/128) 83 128 (2624869/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp192 : (146209/524288) ≤ (((7:ℕ)):ℝ)^(-((21/32):ℝ)) :=
  rpow_lo 7 (by norm_num) (21/32) 84 128 (146209/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp193 : (((7:ℕ)):ℝ)^(-((83/128):ℝ)) ≤ (1187591/4194304) :=
  rpow_hi 7 (by norm_num) (83/128) 83 128 (1187591/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp194 : (4286145/16777216) ≤ (((8:ℕ)):ℝ)^(-((21/32):ℝ)) :=
  rpow_lo 8 (by norm_num) (21/32) 84 128 (4286145/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp195 : (((8:ℕ)):ℝ)^(-((83/128):ℝ)) ≤ (2178175/8388608) :=
  rpow_hi 8 (by norm_num) (83/128) 83 128 (2178175/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp196 : (3967327/16777216) ≤ (((9:ℕ)):ℝ)^(-((21/32):ℝ)) :=
  rpow_lo 9 (by norm_num) (21/32) 84 128 (3967327/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp197 : (((9:ℕ)):ℝ)^(-((83/128):ℝ)) ≤ (2018011/8388608) :=
  rpow_hi 9 (by norm_num) (83/128) 83 128 (2018011/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp198 : (3702283/16777216) ≤ (((10:ℕ)):ℝ)^(-((21/32):ℝ)) :=
  rpow_lo 10 (by norm_num) (21/32) 84 128 (3702283/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp199 : (((10:ℕ)):ℝ)^(-((83/128):ℝ)) ≤ (3769491/16777216) :=
  rpow_hi 10 (by norm_num) (83/128) 83 128 (3769491/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp200 : (217363/1048576) ≤ (((11:ℕ)):ℝ)^(-((21/32):ℝ)) :=
  rpow_lo 11 (by norm_num) (21/32) 84 128 (217363/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp201 : (((11:ℕ)):ℝ)^(-((83/128):ℝ)) ≤ (3543579/16777216) :=
  rpow_hi 11 (by norm_num) (83/128) 83 128 (3543579/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp202 : (205299/1048576) ≤ (((12:ℕ)):ℝ)^(-((21/32):ℝ)) :=
  rpow_lo 12 (by norm_num) (21/32) 84 128 (205299/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp203 : (((12:ℕ)):ℝ)^(-((83/128):ℝ)) ≤ (3349181/16777216) :=
  rpow_hi 12 (by norm_num) (83/128) 83 128 (3349181/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp204 : (1558347/8388608) ≤ (((13:ℕ)):ℝ)^(-((21/32):ℝ)) :=
  rpow_lo 13 (by norm_num) (21/32) 84 128 (1558347/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp205 : (((13:ℕ)):ℝ)^(-((83/128):ℝ)) ≤ (397473/2097152) :=
  rpow_hi 13 (by norm_num) (83/128) 83 128 (397473/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp206 : (1484373/8388608) ≤ (((14:ℕ)):ℝ)^(-((21/32):ℝ)) :=
  rpow_lo 14 (by norm_num) (21/32) 84 128 (1484373/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp207 : (((14:ℕ)):ℝ)^(-((83/128):ℝ)) ≤ (3030595/16777216) :=
  rpow_hi 14 (by norm_num) (83/128) 83 128 (3030595/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp208 : (694805/4194304) ≤ (((16:ℕ)):ℝ)^(-((83/128):ℝ)) :=
  rpow_lo 16 (by norm_num) (83/128) 83 128 (694805/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp209 : (((16:ℕ)):ℝ)^(-((41/64):ℝ)) ≤ (1420041/8388608) :=
  rpow_hi 16 (by norm_num) (41/64) 82 128 (1420041/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp210 : (2837329/16777216) ≤ (((15:ℕ)):ℝ)^(-((21/32):ℝ)) :=
  rpow_lo 15 (by norm_num) (21/32) 84 128 (2837329/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp211 : (((15:ℕ)):ℝ)^(-((83/128):ℝ)) ≤ (2898001/16777216) :=
  rpow_hi 15 (by norm_num) (83/128) 83 128 (2898001/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile0 (σ t : ℝ) (h1 : (23/32) ≤ σ) (h2 : σ ≤ (47/64)) (h3 : (14201/1024) ≤ t) (h4 : t ≤ (3557/256)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (14201/1024) ≤ t ∧ t ≤ (3557/256) := ⟨h3, h4⟩
  have hM : (-9/32) ≤ σ - 1 ∧ σ - 1 ≤ (-17/64) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (10084419/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (2548559/4194304) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2r : (4921691555559278907/512000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (1232762260627443269/128000000000000000) := imul_nn (4921691555559278907/512000000000000000) (1232762260627443269/128000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (1745613/524288) (1755443/524288) hx2r (by norm_num)
  have hd2 := dtrig _ (3419/1024) (4915/524288) (by norm_num) hx2
  have hc2r : (-2456104513/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4893619563/5000000000) := cos_encl2 _ (3419/1024) (isub (-2456104513/2500000000) (-4893619563/5000000000) (imul_py (-9806044037/10000000000) (-9805613141/10000000000) pt0.1 hd2.1 (by norm_num)) (imul_nx (-3674803/2000000000) (3674803/2000000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-256487813/1250000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-466990133/2500000000) := sin_encl2 _ (3419/1024) (iadd (-256487813/1250000000) (-466990133/2500000000) (imul_py (-1959974581/10000000000) (-391977691/2000000000) pt0.2 hd2.1 (by norm_num)) (imul_nx (-91927923/10000000000) (91927923/10000000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-2456104513/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-4893619563/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-256487813/1250000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-466990133/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-5969550383/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-1470724049/2500000000) := imul_px (-5969550383/10000000000) (-1470724049/2500000000) hp2 hc2 (by norm_num)
  have hi2 : (-1246784829/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-1122790377/10000000000) := imul_px (-1246784829/10000000000) (-1122790377/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (4030449617/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (1029275951/2500000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-1246784829/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-1122790377/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (935931/2097152) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (7617091/16777216) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3r : (7800696555681297389/512000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (3907763910795629443/256000000000000000) := imul_nn (7800696555681297389/512000000000000000) (3907763910795629443/256000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (1399515/524288) (1414949/524288) hx3r (by norm_num)
  have hd3 := dtrig _ (5497/2048) (7717/524288) (by norm_num) hx3
  have hc3r : (-9036564983/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4452780333/5000000000) := cos_encl2 _ (5497/2048) (isub (-9036564983/10000000000) (-4452780333/5000000000) (imul_py (-1794309749/2000000000) (-1121322113/1250000000) pt3.1 hd3.1 (by norm_num)) (imul_px (-32508119/5000000000) (32508119/5000000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (4284630407/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (2274606759/5000000000) := sin_encl2 _ (5497/2048) (iadd (4284630407/10000000000) (2274606759/5000000000) (imul_nn (2208341359/5000000000) (4417161207/10000000000) pt3.2 hd3.1 (by norm_num)) (imul_nx (-132052311/10000000000) (132052311/10000000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-9036564983/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-4452780333/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (4284630407/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (2274606759/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-1025681761/2500000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-62100517/156250000) := imul_px (-1025681761/2500000000) (-62100517/156250000) hp3 hc3 (by norm_num)
  have hi3 : (59755421/312500000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (1032703321/5000000000) := imul_nn (59755421/312500000) (1032703321/5000000000) hp3 hs3 (by norm_num)
  have hS3 : (-72277427/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (35667679/2500000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (665388643/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (188523253/2000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (6061525/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (1548565/4194304) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4r : (9843383111125161279/512000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (246552452125330723/12800000000000000) := imul_nn (9843383111125161279/512000000000000000) (246552452125330723/12800000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (196989/524288) (216195/524288) hx4r (by norm_num)
  have hd4 := dtrig _ (807/2048) (9603/524288) (by norm_num) hx4
  have hc4r : (1832354919/2000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (2325991207/2500000000) := cos_encl2 _ (807/2048) (isub (1832354919/2000000000) (2325991207/2500000000) (imul_nn (1154011909/1250000000) (9233644151/10000000000) pt6.1 hd4.1 (by norm_num)) (imul_px (-70320677/10000000000) (70320677/10000000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (917369211/2500000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (62630823/156250000) := sin_encl2 _ (807/2048) (iadd (917369211/2500000000) (62630823/156250000) (imul_nn (1919301377/5000000000) (1919623381/5000000000) pt6.2 hd4.1 (by norm_num)) (imul_px (-16912591/1000000000) (16912591/1000000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (1832354919/2000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (2325991207/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (917369211/2500000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (62630823/156250000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (3310103759/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (858771461/2500000000) := imul_nn (3310103759/10000000000) (858771461/2500000000) hp4 hc4 (by norm_num)
  have hi4 : (1325763799/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (295983583/2000000000) := imul_nn (1325763799/10000000000) (295983583/2000000000) hp4 hs4 (by norm_num)
  have hS4 : (809456583/2500000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (44721957/125000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (995576221/5000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (121126709/500000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (2572667/8388608) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (1319093/4194304) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5r : (22855627794463404567/1024000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (572477065453125943/25600000000000000) := imul_nn (22855627794463404567/1024000000000000000) (572477065453125943/25600000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (454871/131072) (460457/131072) hx5r (by norm_num)
  have hd5 := dtrig _ (7151/2048) (2793/131072) (by norm_num) hx5
  have hc5r : (-1183306343/1250000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9318139969/10000000000) := cos_encl2 _ (7151/2048) (isub (-1183306343/1250000000) (-9318139969/10000000000) (imul_py (-4696680833/5000000000) (-9391229047/10000000000) pt9.1 hd5.1 (by norm_num)) (imul_nx (-36544539/5000000000) (36544539/5000000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-726028259/2000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-161451909/500000000) := sin_encl2 _ (7151/2048) (iadd (-726028259/2000000000) (-161451909/500000000) (imul_py (-34299791/100000000) (-27433603/80000000) pt9.2 hd5.1 (by norm_num)) (imul_nx (-40032439/2000000000) (40032439/2000000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-1183306343/1250000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-9318139969/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-726028259/2000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-161451909/500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-2977163533/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-142887063/500000000) := imul_px (-2977163533/10000000000) (-142887063/500000000) hp5 hc5 (by norm_num)
  have hi5 : (-1141665929/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-495150087/5000000000) := imul_px (-1141665929/10000000000) (-495150087/5000000000) hp5 hs5 (by norm_num)
  have hS5 : (260662799/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (7200153/100000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (849486513/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (716117003/5000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (2250271/8388608) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (2314163/8388608) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6r : (25444776222494345321/1024000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (1274657686409471473/51200000000000000) := imul_nn (25444776222494345321/1024000000000000000) (1274657686409471473/51200000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (3145107/524288) (3169901/524288) hx6r (by norm_num)
  have hd6 := dtrig _ (6167/1024) (12397/524288) (by norm_num) hx6
  have hc6r : (9598380751/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (2430747067/2500000000) := cos_encl2 _ (6167/1024) (isub (9598380751/10000000000) (2430747067/2500000000) (imul_nn (4829666993/5000000000) (9662035033/10000000000) pt12.1 hd6.1 (by norm_num)) (imul_nx (-12190647/2000000000) (12190647/2000000000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-2806267773/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1174310877/5000000000) := sin_encl2 _ (6167/1024) (iadd (-2806267773/10000000000) (-1174310877/5000000000) (imul_py (-64445127/250000000) (-2577084447/10000000000) pt12.2 hd6.1 (by norm_num)) (imul_px (-228462693/10000000000) (228462693/10000000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (9598380751/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (2430747067/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-2806267773/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-1174310877/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (128739821/500000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (2682278121/10000000000) := imul_nn (128739821/500000000) (2682278121/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (-30966573/400000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-315012659/5000000000) := imul_px (-30966573/400000000) (-315012659/5000000000) hp6 hs6 (by norm_num)
  have hS6 : (2835459219/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (3402293421/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (18830547/2500000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (50138043/625000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (502355/2097152) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (2071457/8388608) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7r : (27633870026721236179/1024000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (1730400600048229407/64000000000000000) := imul_nn (27633870026721236179/1024000000000000000) (1730400600048229407/64000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (485763/262144) (499325/262144) hx7r (by norm_num)
  have hd7 := dtrig _ (481/256) (6781/262144) (by norm_num) hx7
  have hc7r : (-131162973/400000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2785073267/10000000000) := cos_encl2 _ (481/256) (isub (-131162973/400000000) (-2785073267/10000000000) (imul_py (-3032581091/10000000000) (-3031566501/10000000000) pt15.1 hd7.1 (by norm_num)) (imul_px (-123246617/5000000000) (123246617/5000000000) pt15.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (1180931409/1250000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (1921505941/2000000000) := sin_encl2 _ (481/256) (iadd (1180931409/1250000000) (1921505941/2000000000) (imul_nn (9525896449/10000000000) (595567783/625000000) pt15.2 hd7.1 (by norm_num)) (imul_nx (-78445177/10000000000) (78445177/10000000000) pt15.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-131162973/400000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-2785073267/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (1180931409/1250000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (1921505941/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-404862253/5000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-667140713/10000000000) := imul_px (-404862253/5000000000) (-667140713/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (1131528469/5000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (2372453769/10000000000) := imul_nn (1131528469/5000000000) (2372453769/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (2025734713/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (683788177/2500000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (1169189563/5000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (3174662457/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (3643451/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (940945/4194304) := rpow_mid 8 (by norm_num) rp19 rp20 h1 h2
  have hx8r : (29530149333382073101/1024000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (7396573563758345939/256000000000000000) := imul_nn (29530149333382073101/1024000000000000000) (7396573563758345939/256000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (121415/32768) (123225/32768) hx8r (by norm_num)
  have hd8 := dtrig _ (7645/2048) (905/32768) (by norm_num) hx8
  have hc8r : (-4228014897/5000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1628988583/2000000000) := cos_encl2 _ (7645/2048) (isub (-4228014897/5000000000) (-1628988583/2000000000) (imul_py (-8302069511/10000000000) (-4149451599/5000000000) pt18.1 hd8.1 (by norm_num)) (imul_nx (-153960283/10000000000) (153960283/10000000000) pt18.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-90685047/156250000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-667892131/1250000000) := sin_encl2 _ (7645/2048) (iadd (-90685047/156250000) (-667892131/1250000000) (imul_py (-5574553063/10000000000) (-5572426993/10000000000) pt18.2 hd8.1 (by norm_num)) (imul_nx (-45857989/2000000000) (45857989/2000000000) pt18.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-4228014897/5000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-1628988583/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-90685047/156250000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-667892131/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-1897015323/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-1768809581/10000000000) := imul_px (-1897015323/10000000000) (-1768809581/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (-651013501/5000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-29008773/250000000) := imul_px (-651013501/5000000000) (-29008773/250000000) hp8 hs8 (by norm_num)
  have hS8 : (12871939/1000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (966343127/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (259088031/2500000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (2014311537/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (835387/4194304) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (1729133/8388608) := rpow_mid 9 (by norm_num) rp22 rp23 h1 h2
  have hx9r : (7800696555684592021/256000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (7815527821588103827/256000000000000000) := imul_nn (7800696555684592021/256000000000000000) (7815527821588103827/256000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (5598013/1048576) (5658819/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (10993/2048) (30403/1048576) (by norm_num) hx9
  have hc9r : (2930707523/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (6323756747/10000000000) := cos_encl2 _ (10993/2048) (isub (2930707523/5000000000) (6323756747/10000000000) (imul_nn (6091305141/10000000000) (1523466663/2500000000) pt21.1 hd9.1 (by norm_num)) (imul_nx (-45978019/2000000000) (45978019/2000000000) pt21.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-1621084173/2000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3874355057/5000000000) := sin_encl2 _ (10993/2048) (iadd (-1621084173/2000000000) (-3874355057/5000000000) (imul_py (-7928731881/10000000000) (-3962699549/5000000000) pt21.2 hd9.1 (by norm_num)) (imul_px (-22086123/1250000000) (22086123/1250000000) pt21.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (2930707523/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (6323756747/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-1621084173/2000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-3874355057/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (1167428477/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (651753931/5000000000) := imul_nn (1167428477/10000000000) (651753931/5000000000) hp9 hc9 (by norm_num)
  have hi9 : (-41769/250000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-771662199/5000000000) := imul_px (-41769/250000) (-771662199/5000000000) hp9 hs9 (by norm_num)
  have hS9 : (1296147867/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (2269850989/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-158601969/2500000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (470987139/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (773187/4194304) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (1603025/8388608) := rpow_mid 10 (by norm_num) rp25 rp26 h1 h2
  have hx10r : (3269901090559515511/102400000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (4095147587891497233/128000000000000000) := imul_nn (3269901090559515511/102400000000000000) (4095147587891497233/128000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (270705/524288) (302735/524288) hx10r (by norm_num)
  have hd10 := dtrig _ (35/64) (16015/524288) (by norm_num) hx10
  have hc10r : (4189353081/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (4350191999/5000000000) := cos_encl2 _ (35/64) (isub (4189353081/5000000000) (4350191999/5000000000) (imul_nn (8537552617/10000000000) (8541537543/10000000000) pt24.1 hd10.1 (by norm_num)) (imul_px (-31769291/2000000000) (31769291/2000000000) pt24.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (4936867927/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1092223367/2000000000) := sin_encl2 _ (35/64) (iadd (4936867927/10000000000) (1092223367/2000000000) (imul_nn (2598889671/5000000000) (260010271/500000000) pt24.2 hd10.1 (by norm_num)) (imul_px (-52182283/2000000000) (52182283/2000000000) pt24.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (4189353081/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (4350191999/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (4936867927/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (1092223367/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (1544548673/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (831301991/5000000000) := imul_nn (1544548673/10000000000) (831301991/5000000000) hp10 hc10 (by norm_num)
  have hi10 : (910072827/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (130449337/1250000000) := imul_nn (910072827/10000000000) (130449337/1250000000) hp10 hs10 (by norm_num)
  have hS10 : (142034827/500000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (3932454971/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (275664951/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (302916367/2000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1441839/8388608) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (187111/1048576) := rpow_mid 11 (by norm_num) rp28 rp29 h1 h2
  have hx11r : (17026255384498180117/512000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (8529313485346978491/256000000000000000) := imul_nn (17026255384498180117/512000000000000000) (8529313485346978491/256000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (481945/262144) (498535/262144) hx11r (by norm_num)
  have hd11 := dtrig _ (1915/1024) (8295/262144) (by norm_num) hx11
  have hc11r : (-3251073061/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-528975469/2000000000) := cos_encl2 _ (1915/1024) (isub (-3251073061/10000000000) (-528975469/2000000000) (imul_py (-2948713321/10000000000) (-589447417/2000000000) pt27.1 hd11.1 (by norm_num)) (imul_px (-15117987/500000000) (15117987/500000000) pt27.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (9457280027/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (2412168891/2500000000) := sin_encl2 _ (1915/1024) (iadd (9457280027/10000000000) (2412168891/2500000000) (imul_nn (9550585909/10000000000) (4777684841/5000000000) pt27.2 hd11.1 (by norm_num)) (imul_nx (-46652941/5000000000) (46652941/5000000000) pt27.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-3251073061/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-528975469/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (9457280027/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (2412168891/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-145032771/2500000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-56825389/1250000000) := imul_px (-145032771/2500000000) (-56825389/1250000000) hp11 hc11 (by norm_num)
  have hi11 : (101595187/625000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (86086909/500000000) := imul_nn (101595187/625000000) (86086909/500000000) hp11 hs11 (by norm_num)
  have hS11 : (141285341/625000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (3477851859/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (1901187943/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (647264003/2000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (1352589/8388608) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (2812281/16777216) := rpow_mid 12 (by norm_num) rp31 rp32 h1 h2
  have hx12r : (35288159333626081663/1024000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (8838812953299092401/256000000000000000) := imul_nn (35288159333626081663/1024000000000000000) (8838812953299092401/256000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (798271/262144) (815553/262144) hx12r (by norm_num)
  have hd12 := dtrig _ (197/64) (8641/262144) (by norm_num) hx12
  have hc12r : (-5000386359/5000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4976768789/5000000000) := cos_encl2 _ (197/64) (isub (-5000386359/5000000000) (-4976768789/5000000000) (imul_py (-1995973209/2000000000) (-9974444251/10000000000) pt30.1 hd12.1 (by norm_num)) (imul_px (-20906673/10000000000) (20906673/10000000000) pt30.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (60988327/2000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1881279/19531250) := sin_encl2 _ (197/64) (iadd (60988327/2000000000) (1881279/19531250) (imul_nn (126781191/2000000000) (19820329/312500000) pt30.2 hd12.1 (by norm_num)) (imul_nx (-2056027/62500000) (2056027/62500000) pt30.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-5000386359/5000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-4976768789/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (60988327/2000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (1881279/19531250) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-1676379627/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-1604920081/10000000000) := imul_px (-1676379627/10000000000) (-1604920081/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (49169147/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (161458899/10000000000) := imul_nn (49169147/10000000000) (161458899/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (584185829/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (936465889/5000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (195035709/1000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (1698889457/5000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have e1 := imul_py (-526762063/10000000000) (-3879359/250000000) hM hS12 (by norm_num)
  have e2 := imul_nn (3380984013/1250000000) (23605272651/5000000000) hT hI12 (by norm_num)
  have e3 := icmul (-5029138881/2500000000) (-4814760243/2500000000) (((12:ℕ)):ℝ) (by positivity) hr12 (by norm_num)
  have hPR : (6404554517/10000000000) ≤ PRe 12 σ t ∧ PRe 12 σ t ≤ (2779632997/1000000000) := iadd (6404554517/10000000000) (2779632997/1000000000) (iadd (26521110041/10000000000) (23527685471/5000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (8101584919/10000000000) (26023509119/10000000000) hT hS12 (by norm_num)
  have f2 := imul_py (-23890633/250000000) (-259031801/5000000000) hM hI12 (by norm_num)
  have f3 := icmul (147507441/2500000000) (484376697/2500000000) (((12:ℕ)):ℝ) (by positivity) hi12 (by norm_num)
  have hPI : (6682141733/10000000000) ≤ PIm 12 σ t ∧ PIm 12 σ t ≤ (1055564187/400000000) := isub (6682141733/10000000000) (1055564187/400000000) (isub (8619648521/10000000000) (26979134439/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (23/32) ≤ σ ∧ σ ≤ (47/64) := ⟨h1, h2⟩
  have h2s : (7/16) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (15/32) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (26644181/625000000) (471481771/10000000000) hM hr12 (by norm_num)
  have u2 := imul_nn (681885797/10000000000) (1121697859/5000000000) hT hi12 (by norm_num)
  have hY := iadd (1108192693/10000000000) (2714877489/10000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-4658501823/2000000000) (-2225729499/1000000000) hT hr12 (by norm_num)
  have v2 := imul_py (-11352579/2500000000) (-6530277/5000000000) hM hi12 (by norm_num)
  have hYI := isub (-23279448561/10000000000) (-11105942337/5000000000) v1 v2 (by norm_num)
  have hm := imul_py (-258178711/1250000000) (-1909179687/10000000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-1932645416261/10000000000) (-1925168924331/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (60673217773/10000000000) (13026123047/2000000000) hT h2s (by norm_num)
  have g1 := imul_nx (308974226597/10000000000) (80996185051/2500000000) hw hr12 (by norm_num)
  have g2 := imul_nn (74581259/2500000000) (1051591743/10000000000) hwi hi12 (by norm_num)
  have hZ := iadd (309272551633/10000000000) (325036331947/10000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-21324929/19531250) (-4868783279/5000000000) hwi hr12 (by norm_num)
  have g4 := imul_py (-31204280107/10000000000) (-1183236423/1250000000) hw hi12 (by norm_num)
  have hZI := isub (-181559033/1250000000) (21466713549/10000000000) g3 g4 (by norm_num)
  have hPR2 : (287793673/400000000) ≤ PRe2 12 σ t ∧ PRe2 12 σ t ≤ (14749715187/5000000000) := PRe2_encl 12 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (17777997457/10000000000) ≤ PIm2 12 σ t ∧ PIm2 12 σ t ≤ (9544475839/2500000000) := PIm2_encl 12 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (287793673/400000000)^2 ≤ PRe2 12 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (17777997457/10000000000)^2 ≤ PIm2 12 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 12 σ t (23/32) (47/64) (3557/256) (2812281/16777216) (287793673/400000000) (17777997457/10000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp12.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile1 (σ t : ℝ) (h1 : (47/64) ≤ σ) (h2 : σ ≤ (3/4)) (h3 : (14201/1024) ≤ t) (h4 : t ≤ (3557/256)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (14201/1024) ≤ t ∧ t ≤ (3557/256) := ⟨h3, h4⟩
  have hM : (-17/64) ≤ σ - 1 ∧ σ - 1 ≤ (-1/4) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (4987895/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (1260553/2097152) := rpow_mid 2 (by norm_num) rp33 rp34 h1 h2
  have hx2r : (4921691555559278907/512000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (1232762260627443269/128000000000000000) := imul_nn (4921691555559278907/512000000000000000) (1232762260627443269/128000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (1745613/524288) (1755443/524288) hx2r (by norm_num)
  have hd2 := dtrig _ (3419/1024) (4915/524288) (by norm_num) hx2
  have hc2r : (-2456104513/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4893619563/5000000000) := cos_encl2 _ (3419/1024) (isub (-2456104513/2500000000) (-4893619563/5000000000) (imul_py (-9806044037/10000000000) (-9805613141/10000000000) pt0.1 hd2.1 (by norm_num)) (imul_nx (-3674803/2000000000) (3674803/2000000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-256487813/1250000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-466990133/2500000000) := sin_encl2 _ (3419/1024) (iadd (-256487813/1250000000) (-466990133/2500000000) (imul_py (-1959974581/10000000000) (-391977691/2000000000) pt0.2 hd2.1 (by norm_num)) (imul_nx (-91927923/10000000000) (91927923/10000000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-2456104513/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-4893619563/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-256487813/1250000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-466990133/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-738155821/1250000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-5819525849/10000000000) := imul_px (-738155821/1250000000) (-5819525849/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (-1233354501/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-1110695719/10000000000) := imul_px (-1233354501/10000000000) (-1110695719/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (511844179/1250000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (4180474151/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-1233354501/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-1110695719/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (7360017/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (7487453/16777216) := rpow_mid 3 (by norm_num) rp35 rp36 h1 h2
  have hx3r : (7800696555681297389/512000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (3907763910795629443/256000000000000000) := imul_nn (7800696555681297389/512000000000000000) (3907763910795629443/256000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (1399515/524288) (1414949/524288) hx3r (by norm_num)
  have hd3 := dtrig _ (5497/2048) (7717/524288) (by norm_num) hx3
  have hc3r : (-9036564983/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4452780333/5000000000) := cos_encl2 _ (5497/2048) (isub (-9036564983/10000000000) (-4452780333/5000000000) (imul_py (-1794309749/2000000000) (-1121322113/1250000000) pt3.1 hd3.1 (by norm_num)) (imul_px (-32508119/5000000000) (32508119/5000000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (4284630407/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (2274606759/5000000000) := sin_encl2 _ (5497/2048) (iadd (4284630407/10000000000) (2274606759/5000000000) (imul_nn (2208341359/5000000000) (4417161207/10000000000) pt3.2 hd3.1 (by norm_num)) (imul_nx (-132052311/10000000000) (132052311/10000000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-9036564983/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-4452780333/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (4284630407/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (2274606759/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-4032901263/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-976697771/2500000000) := imul_px (-4032901263/10000000000) (-976697771/2500000000) hp3 hc3 (by norm_num)
  have hi3 : (1879629649/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (1015127373/5000000000) := imul_nn (1879629649/10000000000) (1015127373/5000000000) hp3 hs3 (by norm_num)
  have hS3 : (61852169/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (273683067/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (161568787/2500000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (919559027/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (5931639/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (3030765/8388608) := rpow_mid 4 (by norm_num) rp37 rp38 h1 h2
  have hx4r : (9843383111125161279/512000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (246552452125330723/12800000000000000) := imul_nn (9843383111125161279/512000000000000000) (246552452125330723/12800000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (196989/524288) (216195/524288) hx4r (by norm_num)
  have hd4 := dtrig _ (807/2048) (9603/524288) (by norm_num) hx4
  have hc4r : (1832354919/2000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (2325991207/2500000000) := cos_encl2 _ (807/2048) (isub (1832354919/2000000000) (2325991207/2500000000) (imul_nn (1154011909/1250000000) (9233644151/10000000000) pt6.1 hd4.1 (by norm_num)) (imul_px (-70320677/10000000000) (70320677/10000000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (917369211/2500000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (62630823/156250000) := sin_encl2 _ (807/2048) (iadd (917369211/2500000000) (62630823/156250000) (imul_nn (1919301377/5000000000) (1919623381/5000000000) pt6.2 hd4.1 (by norm_num)) (imul_px (-16912591/1000000000) (16912591/1000000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (1832354919/2000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (2325991207/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (917369211/2500000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (62630823/156250000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (3239175051/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (3361479159/10000000000) := imul_nn (3239175051/10000000000) (3361479159/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (129735541/1000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (724103189/5000000000) := imul_nn (129735541/1000000000) (724103189/5000000000) hp4 hs4 (by norm_num)
  have hS4 : (165051361/500000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (1817581113/5000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (971815279/5000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (473553081/2000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (5017555/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (5145339/16777216) := rpow_mid 5 (by norm_num) rp39 rp40 h1 h2
  have hx5r : (22855627794463404567/1024000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (572477065453125943/25600000000000000) := imul_nn (22855627794463404567/1024000000000000000) (572477065453125943/25600000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (454871/131072) (460457/131072) hx5r (by norm_num)
  have hd5 := dtrig _ (7151/2048) (2793/131072) (by norm_num) hx5
  have hc5r : (-1183306343/1250000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9318139969/10000000000) := cos_encl2 _ (7151/2048) (isub (-1183306343/1250000000) (-9318139969/10000000000) (imul_py (-4696680833/5000000000) (-9391229047/10000000000) pt9.1 hd5.1 (by norm_num)) (imul_nx (-36544539/5000000000) (36544539/5000000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-726028259/2000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-161451909/500000000) := sin_encl2 _ (7151/2048) (iadd (-726028259/2000000000) (-161451909/500000000) (imul_py (-34299791/100000000) (-27433603/80000000) pt9.2 hd5.1 (by norm_num)) (imul_nx (-40032439/2000000000) (40032439/2000000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-1183306343/1250000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-9318139969/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-726028259/2000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-161451909/500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-725807223/2500000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-1393386119/5000000000) := imul_px (-725807223/2500000000) (-1393386119/5000000000) hp5 hc5 (by norm_num)
  have hi5 : (-1113313889/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-965707103/10000000000) := imul_px (-1113313889/10000000000) (-965707103/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (49724791/1250000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (212097497/2500000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (830316669/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (701029151/5000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (4376291/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (4500547/16777216) := rpow_mid 6 (by norm_num) rp41 rp42 h1 h2
  have hx6r : (25444776222494345321/1024000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (1274657686409471473/51200000000000000) := imul_nn (25444776222494345321/1024000000000000000) (1274657686409471473/51200000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (3145107/524288) (3169901/524288) hx6r (by norm_num)
  have hd6 := dtrig _ (6167/1024) (12397/524288) (by norm_num) hx6
  have hc6r : (9598380751/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (2430747067/2500000000) := cos_encl2 _ (6167/1024) (isub (9598380751/10000000000) (2430747067/2500000000) (imul_nn (4829666993/5000000000) (9662035033/10000000000) pt12.1 hd6.1 (by norm_num)) (imul_nx (-12190647/2000000000) (12190647/2000000000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-2806267773/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1174310877/5000000000) := sin_encl2 _ (6167/1024) (iadd (-2806267773/10000000000) (-1174310877/5000000000) (imul_py (-64445127/250000000) (-2577084447/10000000000) pt12.2 hd6.1 (by norm_num)) (imul_px (-228462693/10000000000) (228462693/10000000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (9598380751/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (2430747067/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-2806267773/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-1174310877/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (125185571/500000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (521645137/2000000000) := imul_nn (125185571/500000000) (521645137/2000000000) hp6 hc6 (by norm_num)
  have hi6 : (-752791167/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-612631573/10000000000) := imul_px (-752791167/10000000000) (-612631573/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (725377437/2500000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (3456615673/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (38762751/5000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (789426729/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (3898487/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (4018845/16777216) := rpow_mid 7 (by norm_num) rp43 rp44 h1 h2
  have hx7r : (27633870026721236179/1024000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (1730400600048229407/64000000000000000) := imul_nn (27633870026721236179/1024000000000000000) (1730400600048229407/64000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (485763/262144) (499325/262144) hx7r (by norm_num)
  have hd7 := dtrig _ (481/256) (6781/262144) (by norm_num) hx7
  have hc7r : (-131162973/400000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2785073267/10000000000) := cos_encl2 _ (481/256) (isub (-131162973/400000000) (-2785073267/10000000000) (imul_py (-3032581091/10000000000) (-3031566501/10000000000) pt15.1 hd7.1 (by norm_num)) (imul_px (-123246617/5000000000) (123246617/5000000000) pt15.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (1180931409/1250000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (1921505941/2000000000) := sin_encl2 _ (481/256) (iadd (1180931409/1250000000) (1921505941/2000000000) (imul_nn (9525896449/10000000000) (595567783/625000000) pt15.2 hd7.1 (by norm_num)) (imul_nx (-78445177/10000000000) (78445177/10000000000) pt15.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-131162973/400000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-2785073267/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (1180931409/1250000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (1921505941/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-785475461/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-647161717/10000000000) := imul_px (-785475461/10000000000) (-647161717/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (1097642361/5000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (460281047/2000000000) := imul_nn (1097642361/5000000000) (460281047/2000000000) hp7 hs7 (by norm_num)
  have hS7 : (2116034287/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (702363489/2500000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (142050639/625000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (772707991/2500000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (3526973/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (56929/262144) := rpow_mid 8 (by norm_num) rp45 rp46 h1 h2
  have hx8r : (29530149333382073101/1024000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (7396573563758345939/256000000000000000) := imul_nn (29530149333382073101/1024000000000000000) (7396573563758345939/256000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (121415/32768) (123225/32768) hx8r (by norm_num)
  have hd8 := dtrig _ (7645/2048) (905/32768) (by norm_num) hx8
  have hc8r : (-4228014897/5000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1628988583/2000000000) := cos_encl2 _ (7645/2048) (isub (-4228014897/5000000000) (-1628988583/2000000000) (imul_py (-8302069511/10000000000) (-4149451599/5000000000) pt18.1 hd8.1 (by norm_num)) (imul_nx (-153960283/10000000000) (153960283/10000000000) pt18.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-90685047/156250000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-667892131/1250000000) := sin_encl2 _ (7645/2048) (iadd (-90685047/156250000) (-667892131/1250000000) (imul_py (-5574553063/10000000000) (-5572426993/10000000000) pt18.2 hd8.1 (by norm_num)) (imul_nx (-45857989/2000000000) (45857989/2000000000) pt18.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-4228014897/5000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-1628988583/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-90685047/156250000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-667892131/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-1836369783/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-1712262257/10000000000) := imul_px (-1836369783/10000000000) (-1712262257/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (-630201299/5000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-1123255497/10000000000) := imul_px (-630201299/5000000000) (-1123255497/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (34958063/1250000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (1097191699/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (506203813/5000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (1967576467/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (1614387/8388608) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (3341553/16777216) := rpow_mid 9 (by norm_num) rp47 rp48 h1 h2
  have hx9r : (7800696555684592021/256000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (7815527821588103827/256000000000000000) := imul_nn (7800696555684592021/256000000000000000) (7815527821588103827/256000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (5598013/1048576) (5658819/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (10993/2048) (30403/1048576) (by norm_num) hx9
  have hc9r : (2930707523/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (6323756747/10000000000) := cos_encl2 _ (10993/2048) (isub (2930707523/5000000000) (6323756747/10000000000) (imul_nn (6091305141/10000000000) (1523466663/2500000000) pt21.1 hd9.1 (by norm_num)) (imul_nx (-45978019/2000000000) (45978019/2000000000) pt21.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-1621084173/2000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3874355057/5000000000) := sin_encl2 _ (10993/2048) (iadd (-1621084173/2000000000) (-3874355057/5000000000) (imul_py (-7928731881/10000000000) (-3962699549/5000000000) pt21.2 hd9.1 (by norm_num)) (imul_px (-22086123/1250000000) (22086123/1250000000) pt21.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (2930707523/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (6323756747/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-1621084173/2000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-3874355057/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (1128028899/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (629757891/5000000000) := imul_nn (1128028899/10000000000) (629757891/5000000000) hp9 hc9 (by norm_num)
  have hi9 : (-161437353/1000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-745619349/5000000000) := imul_px (-161437353/1000000000) (-745619349/5000000000) hp9 hs9 (by norm_num)
  have hS9 : (1407693403/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (2356707481/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-37622869/625000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (476337769/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2983455/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (3092753/16777216) := rpow_mid 10 (by norm_num) rp49 rp50 h1 h2
  have hx10r : (3269901090559515511/102400000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (4095147587891497233/128000000000000000) := imul_nn (3269901090559515511/102400000000000000) (4095147587891497233/128000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (270705/524288) (302735/524288) hx10r (by norm_num)
  have hd10 := dtrig _ (35/64) (16015/524288) (by norm_num) hx10
  have hc10r : (4189353081/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (4350191999/5000000000) := cos_encl2 _ (35/64) (isub (4189353081/5000000000) (4350191999/5000000000) (imul_nn (8537552617/10000000000) (8541537543/10000000000) pt24.1 hd10.1 (by norm_num)) (imul_px (-31769291/2000000000) (31769291/2000000000) pt24.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (4936867927/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1092223367/2000000000) := sin_encl2 _ (35/64) (iadd (4936867927/10000000000) (1092223367/2000000000) (imul_nn (2598889671/5000000000) (260010271/500000000) pt24.2 hd10.1 (by norm_num)) (imul_px (-52182283/2000000000) (52182283/2000000000) pt24.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (4189353081/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (4350191999/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (4936867927/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (1092223367/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (744983339/5000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (32077001/200000000) := imul_nn (744983339/5000000000) (32077001/200000000) hp10 hc10 (by norm_num)
  have hi10 : (877912241/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (322149/3200000) := imul_nn (877912241/10000000000) (322149/3200000) hp10 hs10 (by norm_num)
  have hS10 : (2897660081/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (3960557531/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (275946337/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (741526697/5000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1388817/8388608) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (2883683/16777216) := rpow_mid 11 (by norm_num) rp51 rp52 h1 h2
  have hx11r : (17026255384498180117/512000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (8529313485346978491/256000000000000000) := imul_nn (17026255384498180117/512000000000000000) (8529313485346978491/256000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (481945/262144) (498535/262144) hx11r (by norm_num)
  have hd11 := dtrig _ (1915/1024) (8295/262144) (by norm_num) hx11
  have hc11r : (-3251073061/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-528975469/2000000000) := cos_encl2 _ (1915/1024) (isub (-3251073061/10000000000) (-528975469/2000000000) (imul_py (-2948713321/10000000000) (-589447417/2000000000) pt27.1 hd11.1 (by norm_num)) (imul_px (-15117987/500000000) (15117987/500000000) pt27.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (9457280027/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (2412168891/2500000000) := sin_encl2 _ (1915/1024) (iadd (9457280027/10000000000) (2412168891/2500000000) (imul_nn (9550585909/10000000000) (4777684841/5000000000) pt27.2 hd11.1 (by norm_num)) (imul_nx (-46652941/5000000000) (46652941/5000000000) pt27.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-3251073061/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-528975469/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (9457280027/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (2412168891/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-558797367/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-109471399/2500000000) := imul_px (-558797367/10000000000) (-109471399/2500000000) hp11 hc11 (by norm_num)
  have hi11 : (78287311/500000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (1658423049/10000000000) := imul_nn (78287311/500000000) (1658423049/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (1169431357/5000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (704534387/2000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (1841692557/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (3141476443/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have e1 := imul_py (-935709733/10000000000) (-292357839/5000000000) hM hS11 (by norm_num)
  have e2 := imul_nn (25540894533/10000000000) (43649342609/10000000000) hT hI11 (by norm_num)
  have e3 := icmul (-6146771037/10000000000) (-1204185389/2500000000) (((11:ℕ)):ℝ) (by positivity) hr11 (by norm_num)
  have hPR : (18458413763/10000000000) ≤ PRe 11 σ t ∧ PRe 11 σ t ≤ (305983083/80000000) := iadd (18458413763/10000000000) (305983083/80000000) (iadd (30756481/12500000) (43064626931/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (32435731837/10000000000) (9789175057/2000000000) hT hS11 (by norm_num)
  have f2 := imul_py (-834454681/10000000000) (-460423139/10000000000) hM hI11 (by norm_num)
  have f3 := icmul (861160421/500000000) (18242653539/10000000000) (((11:ℕ)):ℝ) (by positivity) hi11 (by norm_num)
  have hPI : (14653501437/10000000000) ≤ PIm 11 σ t ∧ PIm 11 σ t ≤ (16278560773/5000000000) := isub (14653501437/10000000000) (16278560773/5000000000) (isub (1028004843/312500000) (24890164983/5000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (47/64) ≤ σ ∧ σ ≤ (3/4) := ⟨h1, h2⟩
  have h2s : (15/32) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/2) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (109471399/10000000000) (148430551/10000000000) hM hr11 (by norm_num)
  have u2 := imul_nn (21714025459/10000000000) (23043010881/10000000000) hT hi11 (by norm_num)
  have hY := iadd (10911748429/5000000000) (2898930179/1250000000) u1 u2 (by norm_num)
  have v1 := imul_px (-7764227479/10000000000) (-1214533857/2000000000) hT hr11 (by norm_num)
  have v2 := imul_py (-440518623/10000000000) (-78287311/2000000000) hM hi11 (by norm_num)
  have hYI := isub (-1843197731/2500000000) (-2816075331/5000000000) v1 v2 (by norm_num)
  have hm := imul_py (-51/256) (-47/256) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-1932572174073/10000000000) (-60159240067/312500000) hm hsq (by norm_num)
  have hwi := imul_nn (32503509521/5000000000) (3557/512) hT h2s (by norm_num)
  have g1 := imul_nx (84297167013/10000000000) (107991624241/10000000000) hw hr11 (by norm_num)
  have g2 := imul_nn (10178449433/10000000000) (11521505441/10000000000) hwi hi11 (by norm_num)
  have hZ := iadd (47237808223/5000000000) (59756564841/5000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-194105687/500000000) (-2846563727/10000000000) hwi hr11 (by norm_num)
  have g4 := imul_py (-160251111867/5000000000) (-60284225749/2000000000) hw hi11 (by norm_num)
  have hZI := isub (59507803001/2000000000) (317655660007/10000000000) g3 g4 (by norm_num)
  have hPR2 : (3789208707/5000000000) ≤ PRe2 11 σ t ∧ PRe2 11 σ t ≤ (7060384861/2500000000) := PRe2_encl 11 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (3944732043/2000000000) ≤ PIm2 11 σ t ∧ PIm2 11 σ t ≤ (38649999281/10000000000) := PIm2_encl 11 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (3789208707/5000000000)^2 ≤ PRe2 11 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (3944732043/2000000000)^2 ≤ PIm2 11 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 11 σ t (47/64) (3/4) (3557/256) (2883683/16777216) (3789208707/5000000000) (3944732043/2000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp11.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile2 (σ t : ℝ) (h1 : (5/8) ≤ σ) (h2 : σ ≤ (81/128)) (h3 : (3557/256) ≤ t) (h4 : t ≤ (28483/2048)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (3557/256) ≤ t ∧ t ≤ (28483/2048) := ⟨h3, h4⟩
  have hM : (-3/8) ≤ σ - 1 ∧ σ - 1 ≤ (-47/128) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (10819925/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (10878681/16777216) := rpow_mid 2 (by norm_num) rp54 rp55 h1 h2
  have hx2r : (1232762260624206399/128000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (9871455571957117411/1024000000000000000) := imul_nn (1232762260624206399/128000000000000000) (9871455571957117411/1024000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (1755195/524288) (1760197/524288) hx2r (by norm_num)
  have hd2 := dtrig _ (3433/1024) (2501/524288) (by norm_num) hx2
  have hc2r : (-4894160077/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9768232359/10000000000) := cos_encl2 _ (3433/1024) (isub (-4894160077/5000000000) (-9768232359/10000000000) (imul_py (-1955666377/2000000000) (-2444555157/2500000000) pt53.1 hd2.1 (by norm_num)) (imul_nx (-9988269/10000000000) (9988269/10000000000) pt53.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-2140499607/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-25589813/125000000) := sin_encl2 _ (3433/1024) (iadd (-2140499607/10000000000) (-25589813/125000000) (imul_py (-523463559/2500000000) (-2093830411/10000000000) pt53.2 hd2.1 (by norm_num)) (imul_nx (-46645371/10000000000) (46645371/10000000000) pt53.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-4894160077/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-9768232359/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-2140499607/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-25589813/125000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-6346941739/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-6299706787/10000000000) := imul_px (-6346941739/10000000000) (-6299706787/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (-1387942577/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-1320266043/10000000000) := imul_px (-1387942577/10000000000) (-1320266043/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (3653058261/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (3700293213/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-1387942577/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-1320266043/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (1046409/2097152) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (2110859/4194304) := rpow_mid 3 (by norm_num) rp57 rp58 h1 h2
  have hx3r : (1953881955394576073/128000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (31291773818159098517/2048000000000000000) := imul_nn (1953881955394576073/128000000000000000) (31291773818159098517/2048000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (2829387/1048576) (2844597/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (5541/2048) (7605/1048576) (by norm_num) hx3
  have hc3r : (-9095002023/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9033501447/10000000000) := cos_encl2 _ (5541/2048) (isub (-9095002023/10000000000) (-9033501447/10000000000) (imul_py (-1133046367/1250000000) (-4532066267/5000000000) pt56.1 hd3.1 (by norm_num)) (imul_px (-30631087/10000000000) (30631087/10000000000) pt56.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (4157556341/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (34313197/80000000) := sin_encl2 _ (5541/2048) (iadd (4157556341/10000000000) (34313197/80000000) (imul_nn (4223297443/10000000000) (4223408523/10000000000) pt56.2 hd3.1 (by norm_num)) (imul_nx (-32870551/5000000000) (32870551/5000000000) pt56.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-9095002023/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-9033501447/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (4157556341/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (34313197/80000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-457722351/1000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-4507416351/10000000000) := imul_px (-457722351/1000000000) (-4507416351/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (1037241071/5000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (2158591769/10000000000) := imul_nn (1037241071/5000000000) (2158591769/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (-924165249/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-403561569/5000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (137307913/2000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (419162863/5000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (6977963/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (7053953/16777216) := rpow_mid 4 (by norm_num) rp60 rp61 h1 h2
  have hx4r : (2465524521250066803/128000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1974291114390158837/102400000000000000) := imul_nn (2465524521250066803/128000000000000000) (1974291114390158837/102400000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (216079/524288) (225777/524288) hx4r (by norm_num)
  have hd4 := dtrig _ (863/2048) (4849/524288) (by norm_num) hx4
  have hc4r : (9087006103/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (2290763971/2500000000) := cos_encl2 _ (863/2048) (isub (9087006103/10000000000) (2290763971/2500000000) (imul_nn (2281208963/2500000000) (1825045227/2000000000) pt59.1 hd4.1 (by norm_num)) (imul_px (-37829749/10000000000) (37829749/10000000000) pt59.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (4005690857/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4174659367/10000000000) := sin_encl2 _ (863/2048) (iadd (4005690857/10000000000) (4174659367/10000000000) (imul_nn (2045043821/5000000000) (2045131291/5000000000) pt59.2 hd4.1 (by norm_num)) (imul_px (-16879357/2000000000) (16879357/2000000000) pt59.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (9087006103/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (2290763971/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (4005690857/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (4174659367/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (236216159/625000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (770518369/2000000000) := imul_nn (236216159/625000000) (770518369/2000000000) hp4 hc4 (by norm_num)
  have hi4 : (1666042959/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (1755228697/10000000000) := imul_nn (1666042959/10000000000) (1755228697/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (571058659/2000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (3045468707/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (588145631/2500000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (2593554423/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (6059025/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (383481/1048576) := rpow_mid 5 (by norm_num) rp63 rp64 h1 h2
  have hx5r : (5724770654524775019/256000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (4584162005988582017/204800000000000000) := imul_nn (5724770654524775019/256000000000000000) (4584162005988582017/204800000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (1841731/524288) (1852861/524288) hx5r (by norm_num)
  have hd5 := dtrig _ (451/128) (5565/524288) (by norm_num) hx5
  have hc5r : (-1164917549/1250000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9239712139/10000000000) := cos_encl2 _ (451/128) (isub (-1164917549/1250000000) (-9239712139/10000000000) (imul_py (-2319946911/2500000000) (-9279264887/10000000000) pt62.1 hd5.1 (by norm_num)) (imul_nx (-9888187/2500000000) (9888187/2500000000) pt62.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-1912415071/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-90690539/250000000) := sin_encl2 _ (451/128) (iadd (-1912415071/5000000000) (-90690539/250000000) (imul_py (-3726330809/10000000000) (-3726120893/10000000000) pt62.2 hd5.1 (by norm_num)) (imul_nx (-98499333/10000000000) (98499333/10000000000) pt62.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-1164917549/1250000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-9239712139/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-1912415071/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-90690539/250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-340823171/1000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-3336885383/10000000000) := imul_px (-340823171/1000000000) (-3336885383/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (-699400753/5000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-655050567/5000000000) := imul_px (-699400753/5000000000) (-655050567/5000000000) hp5 hs5 (by norm_num)
  have hS5 : (-110587683/2000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-72854169/2500000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (476890509/5000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (1283453289/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (5398783/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (1368723/4194304) := rpow_mid 6 (by norm_num) rp66 rp67 h1 h2
  have hx6r : (6373288432040869397/256000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (10206936992409608087/409600000000000000) := imul_nn (6373288432040869397/256000000000000000) (10206936992409608087/409600000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (6339795/1048576) (6364973/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (12407/2048) (12589/1048576) (by norm_num) hx6
  have hc6r : (1944053067/2000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9774557977/10000000000) := cos_encl2 _ (12407/2048) (isub (1944053067/2000000000) (9774557977/10000000000) (imul_nn (2436765099/2500000000) (2436940729/2500000000) pt65.1 hd6.1 (by norm_num)) (imul_nx (-26795061/10000000000) (26795061/10000000000) pt65.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-1174435813/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1057325637/5000000000) := sin_encl2 _ (12407/2048) (iadd (-1174435813/5000000000) (-1057325637/5000000000) (imul_py (-3570947/16000000) (-89267241/400000000) pt65.2 hd6.1 (by norm_num)) (imul_px (-117029751/10000000000) (117029751/10000000000) pt65.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (1944053067/2000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (9774557977/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-1174435813/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-1057325637/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (31279089/100000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (3189721661/10000000000) := imul_nn (31279089/100000000) (3189721661/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (-766504913/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-68047901/1000000000) := imul_px (-766504913/10000000000) (-68047901/1000000000) hp6 hs6 (by norm_num)
  have hS6 : (514994097/2000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (579660997/2000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (37455221/2000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (602974279/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (4897011/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (4972031/16777216) := rpow_mid 7 (by norm_num) rp69 rp70 h1 h2
  have hx7r : (6921602400186426103/256000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (13856339693891964633/512000000000000000) := imul_nn (6921602400186426103/256000000000000000) (13856339693891964633/512000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (249631/131072) (253025/131072) hx7r (by norm_num)
  have hd7 := dtrig _ (3927/2048) (1697/131072) (by norm_num) hx7
  have hc7r : (-879894729/2500000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-818939583/2500000000) := cos_encl2 _ (3927/2048) (isub (-879894729/2500000000) (-818939583/2500000000) (imul_py (-424726377/1250000000) (-424690779/1250000000) pt68.1 hd7.1 (by norm_num)) (imul_px (-1217679/100000000) (1217679/100000000) pt68.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (468013273/500000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (9449037211/10000000000) := sin_encl2 _ (3927/2048) (iadd (468013273/500000000) (9449037211/10000000000) (imul_nn (23510643/25000000) (9405045471/10000000000) pt68.2 hd7.1 (by norm_num)) (imul_nx (-2199587/500000000) (2199587/500000000) pt68.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-879894729/2500000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-818939583/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (468013273/500000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (9449037211/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-260762207/2500000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-478071707/5000000000) := imul_px (-260762207/2500000000) (-478071707/5000000000) hp7 hc7 (by norm_num)
  have hi7 : (54642347/200000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (280028021/1000000000) := imul_nn (54642347/200000000) (280028021/1000000000) hp7 hs7 (by norm_num)
  have hS7 : (1531921657/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (1942161571/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (583878691/2000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (3403254489/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (4500213/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (4573923/16777216) := rpow_mid 8 (by norm_num) rp72 rp73 h1 h2
  have hx8r : (7396573563751850857/256000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (59228733431692147141/2048000000000000000) := imul_nn (7396573563751850857/256000000000000000) (59228733431692147141/2048000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (3942773/1048576) (3971723/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (7729/2048) (14475/1048576) (by norm_num) hx8
  have hc8r : (-4074047869/5000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3992075441/5000000000) := cos_encl2 _ (7729/2048) (isub (-4074047869/5000000000) (-3992075441/5000000000) (imul_py (-2016626901/2500000000) (-1008217377/1250000000) pt71.1 hd8.1 (by norm_num)) (imul_nx (-40794067/5000000000) (40794067/5000000000) pt71.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-6021637427/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2899183557/5000000000) := sin_encl2 _ (7729/2048) (iadd (-6021637427/10000000000) (-2899183557/5000000000) (imul_py (-5910283841/10000000000) (-59097207/100000000) pt71.2 hd8.1 (by norm_num)) (imul_nx (-55676793/5000000000) (55676793/5000000000) pt71.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-4074047869/5000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-3992075441/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-6021637427/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-2899183557/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-2221391351/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-267702189/1250000000) := imul_px (-2221391351/10000000000) (-267702189/1250000000) hp8 hc8 (by norm_num)
  have hi8 : (-820830641/5000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-1555316869/10000000000) := imul_px (-820830641/5000000000) (-1555316869/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (-344734847/5000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-199455941/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (1277732173/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (92396881/500000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (2088493/8388608) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (132791/524288) := rpow_mid 9 (by norm_num) rp75 rp76 h1 h2
  have hx9r : (1953881955395401297/64000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (62583547636292932613/2048000000000000000) := imul_nn (1953881955395401297/64000000000000000) (62583547636292932613/2048000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (5658775/1048576) (5689193/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (5541/1024) (15209/1048576) (by norm_num) hx9
  have hc9r : (6320834143/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (6543617401/10000000000) := cos_encl2 _ (5541/1024) (isub (6320834143/10000000000) (6543617401/10000000000) (imul_nn (6431887453/10000000000) (6432564091/10000000000) pt74.1 hd9.1 (by norm_num)) (imul_nx (-11105331/1000000000) (11105331/1000000000) pt74.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-1549961797/2000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1512480443/2000000000) := sin_encl2 _ (5541/1024) (iadd (-1549961797/2000000000) (-1512480443/2000000000) (imul_py (-1914127073/2500000000) (-1913925727/2500000000) pt74.2 hd9.1 (by norm_num)) (imul_px (-93300693/10000000000) (93300693/10000000000) pt74.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (6320834143/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (6543617401/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-1549961797/2000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-1512480443/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (39342099/250000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (20716989/125000000) := imul_nn (39342099/250000000) (20716989/125000000) hp9 hc9 (by norm_num)
  have hi9 : (-490715449/2500000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-188279439/1000000000) := imul_px (-490715449/2500000000) (-188279439/1000000000) hp9 hs9 (by norm_num)
  have hS9 : (442107133/5000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (1457903179/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-685129623/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-3485677/1000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (3907573/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (3978507/16777216) := rpow_mid 10 (by norm_num) rp78 rp79 h1 h2
  have hx10r : (819029517577649227/25600000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (32792265601887409527/1024000000000000000) := imul_nn (819029517577649227/25600000000000000) (32792265601887409527/1024000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (302729/524288) (318839/524288) hx10r (by norm_num)
  have hd10 := dtrig _ (607/1024) (8055/524288) (by norm_num) hx10
  have hc10r : (2051783581/2500000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (4189887933/5000000000) := cos_encl2 _ (607/1024) (isub (2051783581/2500000000) (4189887933/5000000000) (imul_nn (4146482831/5000000000) (518371533/625000000) pt77.1 hd10.1 (by norm_num)) (imul_px (-42915669/5000000000) (42915669/5000000000) pt77.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (2729274729/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (5714060043/10000000000) := sin_encl2 _ (607/1024) (iadd (2729274729/5000000000) (5714060043/10000000000) (imul_nn (2792987539/5000000000) (5586634423/10000000000) pt77.2 hd10.1 (by norm_num)) (imul_px (-6371281/500000000) (6371281/500000000) pt77.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (2051783581/2500000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (4189887933/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (2729274729/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (5714060043/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (477879889/2500000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (198715907/1000000000) := imul_nn (477879889/2500000000) (198715907/1000000000) hp10 hc10 (by norm_num)
  have hi10 : (317837007/2500000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (677508947/5000000000) := imul_nn (317837007/2500000000) (677508947/5000000000) hp10 hs10 (by norm_num)
  have hS10 : (1397866911/5000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (3445062249/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (117243681/2000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (330040281/2500000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (919715/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (3748433/16777216) := rpow_mid 11 (by norm_num) rp80 rp81 h1 h2
  have hx11r : (4264656742670236369/128000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (68299251055141408029/2048000000000000000) := imul_nn (4264656742670236369/128000000000000000) (68299251055141408029/2048000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (1994011/1048576) (2027237/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (3927/2048) (16613/1048576) (by norm_num) hx11
  have hc11r : (-3546818833/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-12993507/40000000) := cos_encl2 _ (3927/2048) (isub (-3546818833/10000000000) (-12993507/40000000) (imul_py (-424726377/1250000000) (-3397384567/10000000000) pt68.1 hd11.1 (by norm_num)) (imul_px (-149007817/10000000000) (149007817/10000000000) pt68.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (374001289/400000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (9458878321/10000000000) := sin_encl2 _ (3927/2048) (iadd (374001289/400000000) (9458878321/10000000000) (imul_nn (376154603/400000000) (9405045471/10000000000) pt68.2 hd11.1 (by norm_num)) (imul_nx (-1076657/200000000) (1076657/200000000) pt68.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-3546818833/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-12993507/40000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (374001289/400000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (9458878321/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-792444513/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-356147387/5000000000) := imul_px (-792444513/10000000000) (-356147387/5000000000) hp11 hc11 (by norm_num)
  have hi11 : (2050248357/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (422668119/2000000000) := imul_nn (2050248357/10000000000) (422668119/2000000000) hp11 hs11 (by norm_num)
  have hS11 : (2003289309/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (109310699/400000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (1318233381/5000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (3433501719/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (3481771/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (3550029/16777216) := rpow_mid 12 (by norm_num) rp83 rp84 h1 h2
  have hx12r : (8838812953292583091/256000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (70777596105937039319/2048000000000000000) := imul_nn (8838812953292583091/256000000000000000) (70777596105937039319/2048000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (1630773/524288) (1648075/524288) hx12r (by norm_num)
  have hd12 := dtrig _ (1601/512) (8651/524288) (by norm_num) hx12
  have hc12r : (-10001343947/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9995151751/10000000000) := cos_encl2 _ (1601/512) (isub (-10001343947/10000000000) (-9995151751/10000000000) (imul_py (-9998928441/10000000000) (-9997567257/10000000000) pt82.1 hd12.1 (by norm_num)) (imul_px (-1207753/5000000000) (1207753/5000000000) pt82.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-9308461/5000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (155688553/5000000000) := sin_encl2 _ (1601/512) (iadd (-9308461/5000000000) (155688553/5000000000) (imul_nn (146370127/10000000000) (146390057/10000000000) pt82.2 hd12.1 (by norm_num)) (imul_nx (-164987049/10000000000) (164987049/10000000000) pt82.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-10001343947/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-9995151751/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-9308461/5000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (155688553/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-264533319/1250000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-51857277/250000000) := imul_px (-264533319/1250000000) (-51857277/250000000) hp12 hc12 (by norm_num)
  have hi12 : (-984827/2500000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (65886841/10000000000) := imul_px (-984827/2500000000) (65886841/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (-112977243/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (131695279/2000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (1316263727/5000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (43742357/125000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (827451/4194304) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (1688401/8388608) := rpow_mid 13 (by norm_num) rp86 rp87 h1 h2
  have hx13r : (9123524864487350643/256000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (7305745254860239369/204800000000000000) := imul_nn (9123524864487350643/256000000000000000) (7305745254860239369/204800000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (1106989/262144) (1115859/262144) hx13r (by norm_num)
  have hd13 := dtrig _ (8683/2048) (4435/262144) (by norm_num) hx13
  have hc13r : (-2351522137/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1100281129/2500000000) := cos_encl2 _ (8683/2048) (isub (-2351522137/5000000000) (-1100281129/2500000000) (imul_py (-4552410149/10000000000) (-4551758641/10000000000) pt85.1 hd13.1 (by norm_num)) (imul_nx (-1205073/80000000) (1205073/80000000) pt85.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-4490350497/5000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8825389753/10000000000) := sin_encl2 _ (8683/2048) (iadd (-4490350497/5000000000) (-8825389753/10000000000) (imul_py (-1112960311/1250000000) (-8902408259/10000000000) pt85.2 hd13.1 (by norm_num)) (imul_nx (-38509253/5000000000) (38509253/5000000000) pt85.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-2351522137/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-1100281129/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-4490350497/5000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-8825389753/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-7395283/78125000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-868252487/10000000000) := imul_px (-7395283/78125000) (-868252487/10000000000) hp13 hc13 (by norm_num)
  have hi13 : (-1807573383/10000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-1741070169/10000000000) := imul_px (-1807573383/10000000000) (-1741070169/10000000000) hp13 hs13 (by norm_num)
  have hS13 : (-1059573467/10000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-52444023/2500000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (824954071/10000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (1758318391/10000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (3158169/16777216) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (805991/4194304) := rpow_mid 14 (by norm_num) rp89 rp90 h1 h2
  have hx14r : (117339086517976703/3200000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (9396033739932107177/256000000000000000) := imul_nn (117339086517976703/3200000000000000) (9396033739932107177/256000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (5507681/1048576) (5544351/1048576) hx14r (by norm_num)
  have hd14 := dtrig _ (10793/2048) (18335/1048576) (by norm_num) hx14
  have hc14r : (321412211/625000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (5440139267/10000000000) := cos_encl2 _ (10793/2048) (isub (321412211/625000000) (5440139267/10000000000) (imul_nn (1058192567/2000000000) (165367869/312500000) pt88.1 hd14.1 (by norm_num)) (imul_nx (-148367459/10000000000) (148367459/10000000000) pt88.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-4288821703/5000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-524455403/625000000) := sin_encl2 _ (10793/2048) (iadd (-4288821703/5000000000) (-524455403/625000000) (imul_py (-4242556751/5000000000) (-265119261/312500000) pt88.2 hd14.1 (by norm_num)) (imul_px (-5783119/625000000) (5783119/625000000) pt88.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (321412211/625000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (5440139267/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-4288821703/5000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-524455403/625000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (6050313/62500000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (130674341/1250000000) := imul_nn (6050313/62500000) (130674341/1250000000) hp14 hc14 (by norm_num)
  have hi14 : (-329661531/2000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-315917739/2000000000) := imul_px (-329661531/2000000000) (-315917739/2000000000) hp14 hs14 (by norm_num)
  have hS14 : (-91523387/10000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (208904659/2500000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-51459599/625000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (5585303/312500000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (755813/4194304) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (771975/4194304) := rpow_mid 15 (by norm_num) rp92 rp93 h1 h2
  have hx15r : (9632534565317220947/256000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (301302319836014497/8000000000000000) := imul_nn (9632534565317220947/256000000000000000) (301302319836014497/8000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 5 (3256425/524288) (3275159/524288) hx15r (by norm_num)
  have hd15 := dtrig _ (12757/2048) (9367/524288) (by norm_num) hx15
  have hc15r : (997405643/1000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (9995000857/10000000000) := cos_encl2 _ (12757/2048) (isub (997405643/1000000000) (9995000857/10000000000) (imul_nn (9983731817/10000000000) (998532547/1000000000) pt91.1 hd15.1 (by norm_num)) (imul_nx (-9675387/10000000000) (9675387/10000000000) pt91.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (-1151917/16000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-363063353/10000000000) := sin_encl2 _ (12757/2048) (iadd (-1151917/16000000) (-363063353/10000000000) (imul_py (-108309791/2000000000) (-541462523/10000000000) pt91.2 hd15.1 (by norm_num)) (imul_px (-17839917/1000000000) (17839917/1000000000) pt91.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (997405643/1000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (9995000857/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (-1151917/16000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (-363063353/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (1797323587/10000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (919805859/5000000000) := imul_nn (1797323587/10000000000) (919805859/5000000000) hp15 hc15 (by norm_num)
  have hi15 : (-16563593/1250000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (-13084793/2000000000) := imul_px (-16563593/1250000000) (-13084793/2000000000) hp15 hs15 (by norm_num)
  have hS15 : (8529001/50000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (1337615177/5000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-119482791/1250000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (113305731/10000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (2902267/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (2965823/16777216) := rpow_mid 16 (by norm_num) rp95 rp96 h1 h2
  have hx16r : (4931049042501780497/128000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (19742911143895293627/512000000000000000) := imul_nn (4931049042501780497/128000000000000000) (19742911143895293627/512000000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (864317/1048576) (903107/1048576) hx16r (by norm_num)
  have hd16 := dtrig _ (863/1024) (19395/1048576) (by norm_num) hx16
  have hc16r : (6514737287/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (6792025289/10000000000) := cos_encl2 _ (863/1024) (isub (6514737287/10000000000) (6792025289/10000000000) (imul_nn (6652812173/10000000000) (6653950403/10000000000) pt94.1 hd16.1 (by norm_num)) (imul_px (-69037443/5000000000) (69037443/5000000000) pt94.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (3670281183/5000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1517597817/2000000000) := sin_encl2 _ (863/1024) (iadd (3670281183/5000000000) (1517597817/2000000000) (imul_nn (7463637249/10000000000) (3732457101/5000000000) pt94.2 hd16.1 (by norm_num)) (imul_px (-123074883/10000000000) (123074883/10000000000) pt94.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (6514737287/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (6792025289/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (3670281183/5000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (1517597817/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (28174381/250000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (300168169/2500000000) := imul_nn (28174381/250000000) (300168169/2500000000) hp16 hc16 (by norm_num)
  have hi16 : (1269833559/10000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (134138063/1000000000) := imul_nn (1269833559/10000000000) (134138063/1000000000) hp16 hs16 (by norm_num)
  have hS16 : (35409693/125000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (387590303/1000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (313971231/10000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (1454686361/10000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (2793033/16777216) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (1427775/8388608) := rpow_mid 17 (by norm_num) rp98 rp99 h1 h2
  have hx17r : (2519434966201154183/64000000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (80698415678778692613/2048000000000000000) := imul_nn (2519434966201154183/64000000000000000) (80698415678778692613/2048000000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (873817/524288) (893607/524288) hx17r (by norm_num)
  have hd17 := dtrig _ (863/512) (9895/524288) (by norm_num) hx17
  have hc17r : (-166559967/1250000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-957293957/10000000000) := cos_encl2 _ (863/512) (isub (-166559967/1250000000) (-957293957/10000000000) (imul_py (-143123601/1250000000) (-228956977/2000000000) pt97.1 hd17.1 (by norm_num)) (imul_px (-11718183/625000000) (11718183/625000000) pt97.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (1238856859/1250000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (155560053/156250000) := sin_encl2 _ (863/512) (iadd (1238856859/1250000000) (155560053/156250000) (imul_nn (2483116123/2500000000) (2483558443/2500000000) pt97.2 hd17.1 (by norm_num)) (imul_nx (-1080481/500000000) (1080481/500000000) pt97.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (-166559967/1250000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-957293957/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (1238856859/1250000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (155560053/156250000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (-226793439/10000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-79684067/5000000000) := imul_px (-226793439/10000000000) (-79684067/5000000000) hp17 hc17 (by norm_num)
  have hi17 : (824968359/5000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (1694524801/10000000000) := imul_nn (824968359/5000000000) (1694524801/10000000000) hp17 hs17 (by norm_num)
  have hS17 : (2605982001/10000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (232283431/625000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (1963907949/10000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (1574605581/5000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have e1 := imul_py (-696850293/5000000000) (-191376803/2000000000) hM hS17 (by norm_num)
  have e2 := imul_nn (27287580369/10000000000) (5474791353/1250000000) hT hI17 (by norm_num)
  have e3 := icmul (-3855488463/10000000000) (-1354629139/5000000000) (((17:ℕ)):ℝ) (by positivity) hr17 (by norm_num)
  have hPR : (550959783/250000000) ≤ PRe 17 σ t ∧ PRe 17 σ t ≤ (40132188531/10000000000) := iadd (550959783/250000000) (40132188531/10000000000) (iadd (25893879783/10000000000) (42841446809/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (36208898349/10000000000) (51688507541/10000000000) hT hS17 (by norm_num)
  have f2 := imul_py (-590477093/5000000000) (-14422449/200000000) hM hI17 (by norm_num)
  have f3 := icmul (14024462103/5000000000) (28806921617/10000000000) (((17:ℕ)):ℝ) (by positivity) hi17 (by norm_num)
  have hPI : (4061549591/5000000000) ≤ PIm 17 σ t ∧ PIm 17 σ t ≤ (24820537521/10000000000) := isub (4061549591/5000000000) (24820537521/10000000000) (isub (36930020799/10000000000) (52869461727/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (5/8) ≤ σ ∧ σ ≤ (81/128) := ⟨h1, h2⟩
  have h2s : (1/4) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (17/64) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (29258993/5000000000) (4252377/500000000) hM hr17 (by norm_num)
  have u2 := imul_nn (2865637161/1250000000) (1472935483/625000000) hT hi17 (by norm_num)
  have hY := iadd (11491807637/5000000000) (5913003817/2500000000) u1 u2 (by norm_num)
  have v1 := imul_px (-3154178479/10000000000) (-1107172759/5000000000) hT hr17 (by norm_num)
  have v2 := imul_py (-635446801/10000000000) (-302918069/5000000000) hM hi17 (by norm_num)
  have hYI := isub (-2548342341/10000000000) (-1578898717/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-243/1024) (-235/1024) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-968309184313/5000000000) (-1932874908447/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (3557/1024) (18471183777/5000000000) hT h2s (by norm_num)
  have g1 := imul_nx (30803866741/10000000000) (21960616993/5000000000) hw hr17 (by norm_num)
  have g2 := imul_nn (2865637161/5000000000) (6259975803/10000000000) hwi hi17 (by norm_num)
  have hZ := iadd (36535141063/10000000000) (50181209789/10000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-837828659/10000000000) (-553586379/10000000000) hwi hr17 (by norm_num)
  have g4 := imul_py (-328164785571/10000000000) (-159456064137/5000000000) hw hi17 (by norm_num)
  have hZI := isub (63614859923/2000000000) (40951399899/1250000000) g3 g4 (by norm_num)
  have hPR2 : (5195738757/5000000000) ≤ PRe2 17 σ t ∧ PRe2 17 σ t ≤ (28886367217/10000000000) := PRe2_encl 17 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (10471736283/10000000000) ≤ PIm2 17 σ t ∧ PIm2 17 σ t ≤ (27700645943/10000000000) := PIm2_encl 17 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (5195738757/5000000000)^2 ≤ PRe2 17 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (10471736283/10000000000)^2 ≤ PIm2 17 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 17 σ t (5/8) (81/128) (28483/2048) (1427775/8388608) (5195738757/5000000000) (10471736283/10000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp17.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile3 (σ t : ℝ) (h1 : (81/128) ≤ σ) (h2 : σ ≤ (41/64)) (h3 : (3557/256) ≤ t) (h4 : t ≤ (28483/2048)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (3557/256) ≤ t ∧ t ≤ (28483/2048) := ⟨h3, h4⟩
  have hM : (-47/128) ≤ σ - 1 ∧ σ - 1 ≤ (-23/64) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (10761491/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5409965/8388608) := rpow_mid 2 (by norm_num) rp100 rp101 h1 h2
  have hx2r : (1232762260624206399/128000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (9871455571957117411/1024000000000000000) := imul_nn (1232762260624206399/128000000000000000) (9871455571957117411/1024000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (1755195/524288) (1760197/524288) hx2r (by norm_num)
  have hd2 := dtrig _ (3433/1024) (2501/524288) (by norm_num) hx2
  have hc2r : (-4894160077/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9768232359/10000000000) := cos_encl2 _ (3433/1024) (isub (-4894160077/5000000000) (-9768232359/10000000000) (imul_py (-1955666377/2000000000) (-2444555157/2500000000) pt53.1 hd2.1 (by norm_num)) (imul_nx (-9988269/10000000000) (9988269/10000000000) pt53.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-2140499607/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-25589813/125000000) := sin_encl2 _ (3433/1024) (iadd (-2140499607/10000000000) (-25589813/125000000) (imul_py (-523463559/2500000000) (-2093830411/10000000000) pt53.2 hd2.1 (by norm_num)) (imul_nx (-46645371/10000000000) (46645371/10000000000) pt53.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-4894160077/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-9768232359/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-2140499607/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-25589813/125000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-6312664681/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-6265684641/10000000000) := imul_px (-6312664681/10000000000) (-6265684641/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (-690223453/5000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-52525433/400000000) := imul_px (-690223453/5000000000) (-52525433/400000000) hp2 hs2 (by norm_num)
  have hS2 : (3687335319/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (3734315359/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-690223453/5000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-52525433/400000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (4149865/8388608) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (8371277/16777216) := rpow_mid 3 (by norm_num) rp102 rp103 h1 h2
  have hx3r : (1953881955394576073/128000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (31291773818159098517/2048000000000000000) := imul_nn (1953881955394576073/128000000000000000) (31291773818159098517/2048000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (2829387/1048576) (2844597/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (5541/2048) (7605/1048576) (by norm_num) hx3
  have hc3r : (-9095002023/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9033501447/10000000000) := cos_encl2 _ (5541/2048) (isub (-9095002023/10000000000) (-9033501447/10000000000) (imul_py (-1133046367/1250000000) (-4532066267/5000000000) pt56.1 hd3.1 (by norm_num)) (imul_px (-30631087/10000000000) (30631087/10000000000) pt56.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (4157556341/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (34313197/80000000) := sin_encl2 _ (5541/2048) (iadd (4157556341/10000000000) (34313197/80000000) (imul_nn (4223297443/10000000000) (4223408523/10000000000) pt56.2 hd3.1 (by norm_num)) (imul_nx (-32870551/5000000000) (32870551/5000000000) pt56.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-9095002023/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-9033501447/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (4157556341/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (34313197/80000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-4538105801/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-4468895373/10000000000) := imul_px (-4538105801/10000000000) (-4468895373/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (1028376671/5000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (2140144087/10000000000) := imul_nn (1028376671/5000000000) (2140144087/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (-425385241/5000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-367290007/5000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (169076609/2500000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (413504131/5000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (1725699/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (436123/1048576) := rpow_mid 4 (by norm_num) rp104 rp105 h1 h2
  have hx4r : (2465524521250066803/128000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1974291114390158837/102400000000000000) := imul_nn (2465524521250066803/128000000000000000) (1974291114390158837/102400000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (216079/524288) (225777/524288) hx4r (by norm_num)
  have hd4 := dtrig _ (863/2048) (4849/524288) (by norm_num) hx4
  have hc4r : (9087006103/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (2290763971/2500000000) := cos_encl2 _ (863/2048) (isub (9087006103/10000000000) (2290763971/2500000000) (imul_nn (2281208963/2500000000) (1825045227/2000000000) pt59.1 hd4.1 (by norm_num)) (imul_px (-37829749/10000000000) (37829749/10000000000) pt59.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (4005690857/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4174659367/10000000000) := sin_encl2 _ (863/2048) (iadd (4005690857/10000000000) (4174659367/10000000000) (imul_nn (2045043821/5000000000) (2045131291/5000000000) pt59.2 hd4.1 (by norm_num)) (imul_px (-16879357/2000000000) (16879357/2000000000) pt59.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (9087006103/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (2290763971/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (4005690857/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (4174659367/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (373874601/1000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (152443673/400000000) := imul_nn (373874601/1000000000) (152443673/400000000) hp4 hc4 (by norm_num)
  have hi4 : (412024063/2500000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (868160709/5000000000) := imul_nn (412024063/2500000000) (868160709/5000000000) hp4 hs4 (by norm_num)
  have hS4 : (360996941/1250000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (3076511811/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (4539849/19531250) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (32041621/125000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (2991659/8388608) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3029515/8388608) := rpow_mid 5 (by norm_num) rp106 rp107 h1 h2
  have hx5r : (5724770654524775019/256000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (4584162005988582017/204800000000000000) := imul_nn (5724770654524775019/256000000000000000) (4584162005988582017/204800000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (1841731/524288) (1852861/524288) hx5r (by norm_num)
  have hd5 := dtrig _ (451/128) (5565/524288) (by norm_num) hx5
  have hc5r : (-1164917549/1250000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9239712139/10000000000) := cos_encl2 _ (451/128) (isub (-1164917549/1250000000) (-9239712139/10000000000) (imul_py (-2319946911/2500000000) (-9279264887/10000000000) pt62.1 hd5.1 (by norm_num)) (imul_nx (-9888187/2500000000) (9888187/2500000000) pt62.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-1912415071/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-90690539/250000000) := sin_encl2 _ (451/128) (iadd (-1912415071/5000000000) (-90690539/250000000) (imul_py (-3726330809/10000000000) (-3726120893/10000000000) pt62.2 hd5.1 (by norm_num)) (imul_nx (-98499333/10000000000) (98499333/10000000000) pt62.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-1164917549/1250000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-9239712139/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-1912415071/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-90690539/250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-3365645589/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-659038257/2000000000) := imul_px (-3365645589/10000000000) (-659038257/2000000000) hp5 hc5 (by norm_num)
  have hi5 : (-345330843/2500000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-1293731533/10000000000) := imul_px (-345330843/2500000000) (-1293731533/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (-477670061/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-109339737/5000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (235769829/2500000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (1269598147/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (665467/2097152) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (1349697/4194304) := rpow_mid 6 (by norm_num) rp108 rp109 h1 h2
  have hx6r : (6373288432040869397/256000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (10206936992409608087/409600000000000000) := imul_nn (6373288432040869397/256000000000000000) (10206936992409608087/409600000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (6339795/1048576) (6364973/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (12407/2048) (12589/1048576) (by norm_num) hx6
  have hc6r : (1944053067/2000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9774557977/10000000000) := cos_encl2 _ (12407/2048) (isub (1944053067/2000000000) (9774557977/10000000000) (imul_nn (2436765099/2500000000) (2436940729/2500000000) pt65.1 hd6.1 (by norm_num)) (imul_nx (-26795061/10000000000) (26795061/10000000000) pt65.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-1174435813/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1057325637/5000000000) := sin_encl2 _ (12407/2048) (iadd (-1174435813/5000000000) (-1057325637/5000000000) (imul_py (-3570947/16000000) (-89267241/400000000) pt65.2 hd6.1 (by norm_num)) (imul_px (-117029751/10000000000) (117029751/10000000000) pt65.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (1944053067/2000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (9774557977/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-1174435813/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-1057325637/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (3084428697/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (3145382781/10000000000) := imul_nn (3084428697/10000000000) (3145382781/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (-377925037/5000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-671019859/10000000000) := imul_px (-377925037/5000000000) (-671019859/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (651689659/2500000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (2926703307/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (93614621/5000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (37411143/625000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (4823127/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (612127/2097152) := rpow_mid 7 (by norm_num) rp110 rp111 h1 h2
  have hx7r : (6921602400186426103/256000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (13856339693891964633/512000000000000000) := imul_nn (6921602400186426103/256000000000000000) (13856339693891964633/512000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (249631/131072) (253025/131072) hx7r (by norm_num)
  have hd7 := dtrig _ (3927/2048) (1697/131072) (by norm_num) hx7
  have hc7r : (-879894729/2500000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-818939583/2500000000) := cos_encl2 _ (3927/2048) (isub (-879894729/2500000000) (-818939583/2500000000) (imul_py (-424726377/1250000000) (-424690779/1250000000) pt68.1 hd7.1 (by norm_num)) (imul_px (-1217679/100000000) (1217679/100000000) pt68.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (468013273/500000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (9449037211/10000000000) := sin_encl2 _ (3927/2048) (iadd (468013273/500000000) (9449037211/10000000000) (imul_nn (23510643/25000000) (9405045471/10000000000) pt68.2 hd7.1 (by norm_num)) (imul_nx (-2199587/500000000) (2199587/500000000) pt68.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-879894729/2500000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-818939583/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (468013273/500000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (9449037211/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-1027311937/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-235429383/2500000000) := imul_px (-1027311937/10000000000) (-235429383/2500000000) hp7 hc7 (by norm_num)
  have hi7 : (168181021/625000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (1379015637/5000000000) := imul_nn (168181021/625000000) (1379015637/5000000000) hp7 hs7 (by norm_num)
  have hS7 : (1579446699/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (79399431/400000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (1439062789/5000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (1678304781/5000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (2213847/8388608) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (2250109/8388608) := rpow_mid 8 (by norm_num) rp112 rp113 h1 h2
  have hx8r : (7396573563751850857/256000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (59228733431692147141/2048000000000000000) := imul_nn (7396573563751850857/256000000000000000) (59228733431692147141/2048000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (3942773/1048576) (3971723/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (7729/2048) (14475/1048576) (by norm_num) hx8
  have hc8r : (-4074047869/5000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3992075441/5000000000) := cos_encl2 _ (7729/2048) (isub (-4074047869/5000000000) (-3992075441/5000000000) (imul_py (-2016626901/2500000000) (-1008217377/1250000000) pt71.1 hd8.1 (by norm_num)) (imul_nx (-40794067/5000000000) (40794067/5000000000) pt71.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-6021637427/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2899183557/5000000000) := sin_encl2 _ (7729/2048) (iadd (-6021637427/10000000000) (-2899183557/5000000000) (imul_py (-5910283841/10000000000) (-59097207/100000000) pt71.2 hd8.1 (by norm_num)) (imul_nx (-55676793/5000000000) (55676793/5000000000) pt71.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-4074047869/5000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-3992075441/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-6021637427/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-2899183557/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-109279773/500000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-421421253/2000000000) := imul_px (-109279773/500000000) (-421421253/2000000000) hp8 hc8 (by norm_num)
  have hi8 : (-50475227/312500000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-306050721/2000000000) := imul_px (-50475227/312500000) (-306050721/2000000000) hp8 hs8 (by norm_num)
  have hS8 : (-606148761/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-12212049/1000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (631459157/5000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (1826355957/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (4105897/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (4176991/16777216) := rpow_mid 9 (by norm_num) rp114 rp115 h1 h2
  have hx9r : (1953881955395401297/64000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (62583547636292932613/2048000000000000000) := imul_nn (1953881955395401297/64000000000000000) (62583547636292932613/2048000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (5658775/1048576) (5689193/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (5541/1024) (15209/1048576) (by norm_num) hx9
  have hc9r : (6320834143/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (6543617401/10000000000) := cos_encl2 _ (5541/1024) (isub (6320834143/10000000000) (6543617401/10000000000) (imul_nn (6431887453/10000000000) (6432564091/10000000000) pt74.1 hd9.1 (by norm_num)) (imul_nx (-11105331/1000000000) (11105331/1000000000) pt74.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-1549961797/2000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1512480443/2000000000) := sin_encl2 _ (5541/1024) (iadd (-1549961797/2000000000) (-1512480443/2000000000) (imul_py (-1914127073/2500000000) (-1913925727/2500000000) pt74.2 hd9.1 (by norm_num)) (imul_px (-93300693/10000000000) (93300693/10000000000) pt74.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (6320834143/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (6543617401/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-1549961797/2000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-1512480443/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (1546901103/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (814575881/5000000000) := imul_nn (1546901103/10000000000) (814575881/5000000000) hp9 hc9 (by norm_num)
  have hi9 : (-964727473/5000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-925375359/5000000000) := imul_px (-964727473/5000000000) (-925375359/5000000000) hp9 hs9 (by norm_num)
  have hS9 : (470376171/5000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (188378909/1250000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-83317079/1250000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-24394761/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (959477/4194304) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (1953789/8388608) := rpow_mid 10 (by norm_num) rp116 rp117 h1 h2
  have hx10r : (819029517577649227/25600000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (32792265601887409527/1024000000000000000) := imul_nn (819029517577649227/25600000000000000) (32792265601887409527/1024000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (302729/524288) (318839/524288) hx10r (by norm_num)
  have hd10 := dtrig _ (607/1024) (8055/524288) (by norm_num) hx10
  have hc10r : (2051783581/2500000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (4189887933/5000000000) := cos_encl2 _ (607/1024) (isub (2051783581/2500000000) (4189887933/5000000000) (imul_nn (4146482831/5000000000) (518371533/625000000) pt77.1 hd10.1 (by norm_num)) (imul_px (-42915669/5000000000) (42915669/5000000000) pt77.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (2729274729/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (5714060043/10000000000) := sin_encl2 _ (607/1024) (iadd (2729274729/5000000000) (5714060043/10000000000) (imul_nn (2792987539/5000000000) (5586634423/10000000000) pt77.2 hd10.1 (by norm_num)) (imul_px (-6371281/500000000) (6371281/500000000) pt77.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (2051783581/2500000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (4189887933/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (2729274729/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (5714060043/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (9387203/50000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (195173191/1000000000) := imul_nn (9387203/50000000) (195173191/1000000000) hp10 hc10 (by norm_num)
  have hi10 : (1248682179/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (665430287/5000000000) := imul_nn (1248682179/10000000000) (665430287/5000000000) hp10 hs10 (by norm_num)
  have hS10 : (1409096471/5000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (1729381591/5000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (582145547/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (1306465813/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (451323/2097152) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (3678865/16777216) := rpow_mid 11 (by norm_num) rp118 rp119 h1 h2
  have hx11r : (4264656742670236369/128000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (68299251055141408029/2048000000000000000) := imul_nn (4264656742670236369/128000000000000000) (68299251055141408029/2048000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (1994011/1048576) (2027237/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (3927/2048) (16613/1048576) (by norm_num) hx11
  have hc11r : (-3546818833/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-12993507/40000000) := cos_encl2 _ (3927/2048) (isub (-3546818833/10000000000) (-12993507/40000000) (imul_py (-424726377/1250000000) (-3397384567/10000000000) pt68.1 hd11.1 (by norm_num)) (imul_px (-149007817/10000000000) (149007817/10000000000) pt68.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (374001289/400000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (9458878321/10000000000) := sin_encl2 _ (3927/2048) (iadd (374001289/400000000) (9458878321/10000000000) (imul_nn (376154603/400000000) (9405045471/10000000000) pt68.2 hd11.1 (by norm_num)) (imul_nx (-1076657/200000000) (1076657/200000000) pt68.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-3546818833/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-12993507/40000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (374001289/400000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (9458878321/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-9721717/125000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-87384411/1250000000) := imul_px (-9721717/125000000) (-87384411/1250000000) hp11 hc11 (by norm_num)
  have hi11 : (2012197777/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (1037059319/5000000000) := imul_nn (2012197777/10000000000) (1037059319/5000000000) hp11 hs11 (by norm_num)
  have hS11 : (1020227791/5000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (1379843947/5000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (648585831/2500000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (3380584451/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (1707415/8388608) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (217611/1048576) := rpow_mid 12 (by norm_num) rp120 rp121 h1 h2
  have hx12r : (8838812953292583091/256000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (70777596105937039319/2048000000000000000) := imul_nn (8838812953292583091/256000000000000000) (70777596105937039319/2048000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (1630773/524288) (1648075/524288) hx12r (by norm_num)
  have hd12 := dtrig _ (1601/512) (8651/524288) (by norm_num) hx12
  have hc12r : (-10001343947/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9995151751/10000000000) := cos_encl2 _ (1601/512) (isub (-10001343947/10000000000) (-9995151751/10000000000) (imul_py (-9998928441/10000000000) (-9997567257/10000000000) pt82.1 hd12.1 (by norm_num)) (imul_px (-1207753/5000000000) (1207753/5000000000) pt82.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-9308461/5000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (155688553/5000000000) := sin_encl2 _ (1601/512) (iadd (-9308461/5000000000) (155688553/5000000000) (imul_nn (146370127/10000000000) (146390057/10000000000) pt82.2 hd12.1 (by norm_num)) (imul_nx (-164987049/10000000000) (164987049/10000000000) pt82.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-10001343947/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-9995151751/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-9308461/5000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (155688553/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-2075579127/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-2034410479/10000000000) := imul_px (-2075579127/10000000000) (-2034410479/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (-3863571/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (32310049/5000000000) := imul_px (-3863571/10000000000) (32310049/5000000000) hp12 hs12 (by norm_num)
  have hS12 : (-7024709/2000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (145055483/2000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (2590479753/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (3445204549/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (811035/4194304) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (3309809/16777216) := rpow_mid 13 (by norm_num) rp122 rp123 h1 h2
  have hx13r : (9123524864487350643/256000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (7305745254860239369/204800000000000000) := imul_nn (9123524864487350643/256000000000000000) (7305745254860239369/204800000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (1106989/262144) (1115859/262144) hx13r (by norm_num)
  have hd13 := dtrig _ (8683/2048) (4435/262144) (by norm_num) hx13
  have hc13r : (-2351522137/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1100281129/2500000000) := cos_encl2 _ (8683/2048) (isub (-2351522137/5000000000) (-1100281129/2500000000) (imul_py (-4552410149/10000000000) (-4551758641/10000000000) pt85.1 hd13.1 (by norm_num)) (imul_nx (-1205073/80000000) (1205073/80000000) pt85.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-4490350497/5000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8825389753/10000000000) := sin_encl2 _ (8683/2048) (iadd (-4490350497/5000000000) (-8825389753/10000000000) (imul_py (-1112960311/1250000000) (-8902408259/10000000000) pt85.2 hd13.1 (by norm_num)) (imul_nx (-38509253/5000000000) (38509253/5000000000) pt85.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-2351522137/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-1100281129/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-4490350497/5000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-8825389753/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-927816527/10000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-851027017/10000000000) := imul_px (-927816527/10000000000) (-851027017/10000000000) hp13 hc13 (by norm_num)
  have hi13 : (-8858563/50000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-853264329/5000000000) := imul_px (-8858563/50000000) (-853264329/5000000000) hp13 hs13 (by norm_num)
  have hS13 : (-120367509/1250000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-62874801/5000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (818767153/10000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (1738675891/10000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (1546861/8388608) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (1579087/8388608) := rpow_mid 14 (by norm_num) rp124 rp125 h1 h2
  have hx14r : (117339086517976703/3200000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (9396033739932107177/256000000000000000) := imul_nn (117339086517976703/3200000000000000) (9396033739932107177/256000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (5507681/1048576) (5544351/1048576) hx14r (by norm_num)
  have hd14 := dtrig _ (10793/2048) (18335/1048576) (by norm_num) hx14
  have hc14r : (321412211/625000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (5440139267/10000000000) := cos_encl2 _ (10793/2048) (isub (321412211/625000000) (5440139267/10000000000) (imul_nn (1058192567/2000000000) (165367869/312500000) pt88.1 hd14.1 (by norm_num)) (imul_nx (-148367459/10000000000) (148367459/10000000000) pt88.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-4288821703/5000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-524455403/625000000) := sin_encl2 _ (10793/2048) (iadd (-4288821703/5000000000) (-524455403/625000000) (imul_py (-4242556751/5000000000) (-265119261/312500000) pt88.2 hd14.1 (by norm_num)) (imul_px (-5783119/625000000) (5783119/625000000) pt88.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (321412211/625000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (5440139267/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-4288821703/5000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-524455403/625000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (47414781/500000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (1024061823/10000000000) := imul_nn (47414781/500000000) (1024061823/10000000000) hp14 hc14 (by norm_num)
  have hi14 : (-1614671373/10000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-773677453/5000000000) := imul_px (-1614671373/10000000000) (-773677453/5000000000) hp14 hs14 (by norm_num)
  have hS14 : (-3661113/2500000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (898312221/10000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-39795211/500000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (38264197/2000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (1479981/8388608) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (3023257/16777216) := rpow_mid 15 (by norm_num) rp126 rp127 h1 h2
  have hx15r : (9632534565317220947/256000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (301302319836014497/8000000000000000) := imul_nn (9632534565317220947/256000000000000000) (301302319836014497/8000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 5 (3256425/524288) (3275159/524288) hx15r (by norm_num)
  have hd15 := dtrig _ (12757/2048) (9367/524288) (by norm_num) hx15
  have hc15r : (997405643/1000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (9995000857/10000000000) := cos_encl2 _ (12757/2048) (isub (997405643/1000000000) (9995000857/10000000000) (imul_nn (9983731817/10000000000) (998532547/1000000000) pt91.1 hd15.1 (by norm_num)) (imul_nx (-9675387/10000000000) (9675387/10000000000) pt91.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (-1151917/16000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-363063353/10000000000) := sin_encl2 _ (12757/2048) (iadd (-1151917/16000000) (-363063353/10000000000) (imul_py (-108309791/2000000000) (-541462523/10000000000) pt91.2 hd15.1 (by norm_num)) (imul_px (-17839917/1000000000) (17839917/1000000000) pt91.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (997405643/1000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (9995000857/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (-1151917/16000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (-363063353/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (439924419/2500000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (7204403/40000000) := imul_nn (439924419/2500000000) (7204403/40000000) hp15 hc15 (by norm_num)
  have hi15 : (-129734767/10000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (-64054353/10000000000) := imul_px (-129734767/10000000000) (-64054353/10000000000) hp15 hs15 (by norm_num)
  have hS15 : (218131653/1250000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (2699412971/10000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-925638987/10000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (15908329/1250000000) := SI_step 14 hI14 hi15 (by norm_num)
  have e1 := imul_py (-991190701/10000000000) (-313564251/5000000000) hM hS15 (by norm_num)
  have e2 := imul_px (-321838077/250000000) (1769988027/10000000000) hT hI15 (by norm_num)
  have e3 := icmul (1319773257/500000000) (21613209/8000000) (((15:ℕ)):ℝ) (by positivity) hr15 (by norm_num)
  have hPR : (12530751359/10000000000) ≤ PRe 15 σ t ∧ PRe 15 σ t ≤ (1126374831/400000000) := iadd (12530751359/10000000000) (1126374831/400000000) (iadd (-13864713781/10000000000) (45714381/400000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (24246696553/10000000000) (37542665847/10000000000) hT hS15 (by norm_num)
  have f2 := imul_nx (-46730717/10000000000) (169941533/5000000000) hM hI15 (by norm_num)
  have f3 := icmul (-389204301/2000000000) (-192163059/2000000000) (((15:ℕ)):ℝ) (by positivity) hi15 (by norm_num)
  have hPI : (12433814391/5000000000) ≤ PIm 15 σ t ∧ PIm 15 σ t ≤ (39535418069/10000000000) := isub (12433814391/5000000000) (39535418069/10000000000) (isub (23906813487/10000000000) (9397349141/2500000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (81/128) ≤ σ ∧ σ ≤ (41/64) := ⟨h1, h2⟩
  have h2s : (17/64) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (9/32) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-330670841/5000000000) (-79048919/1250000000) hM hr15 (by norm_num)
  have u2 := imul_px (-360862829/2000000000) (-890005209/10000000000) hT hi15 (by norm_num)
  have hY := iadd (-2465655827/10000000000) (-1522396561/10000000000) u1 u2 (by norm_num)
  have v1 := imul_nn (24450174349/10000000000) (6262298909/2500000000) hT hr15 (by norm_num)
  have v2 := imul_nx (23019533/10000000000) (9527397/2000000000) hM hi15 (by norm_num)
  have hYI := isub (6100634341/2500000000) (25026176103/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-1176147461/5000000000) (-2274169921/10000000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-1936597616673/10000000000) (-1932854156493/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (4613418579/1250000000) (39115447999/10000000000) hT h2s (by norm_num)
  have g1 := imul_py (-10900023187/312500000) (-170061948361/5000000000) hw hr15 (by norm_num)
  have g2 := imul_px (-253731677/5000000000) (-236407633/10000000000) hwi hi15 (by norm_num)
  have hZ := iadd (-174654102669/5000000000) (-68072060871/2000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (6494577561/10000000000) (7045086273/10000000000) hwi hr15 (by norm_num)
  have g4 := imul_nx (12380772243/10000000000) (12562202029/5000000000) hw hi15 (by norm_num)
  have hZI := isub (-18629826497/10000000000) (-533568597/1000000000) g3 g4 (by norm_num)
  have hPR2 : (5675674249/5000000000) ≤ PRe2 15 σ t ∧ PRe2 15 σ t ≤ (2750130811/1000000000) := PRe2_encl 15 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (12251041693/10000000000) ≤ PIm2 15 σ t ∧ PIm2 15 σ t ≤ (426632917/156250000) := PIm2_encl 15 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (5675674249/5000000000)^2 ≤ PRe2 15 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (12251041693/10000000000)^2 ≤ PIm2 15 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 15 σ t (81/128) (41/64) (28483/2048) (3023257/16777216) (5675674249/5000000000) (12251041693/10000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp15.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile4 (σ t : ℝ) (h1 : (5/8) ≤ σ) (h2 : σ ≤ (81/128)) (h3 : (28483/2048) ≤ t) (h4 : t ≤ (14255/1024)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (28483/2048) ≤ t ∧ t ≤ (14255/1024) := ⟨h3, h4⟩
  have hM : (-3/8) ≤ σ - 1 ∧ σ - 1 ≤ (-47/128) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (10819925/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (10878681/16777216) := rpow_mid 2 (by norm_num) rp54 rp55 h1 h2
  have hx2r : (9871455571931197881/1024000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (988081305889468867/102400000000000000) := imul_nn (9871455571931197881/1024000000000000000) (988081305889468867/102400000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (3519659/1048576) (3529557/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (1721/512) (4949/1048576) (by norm_num) hx2
  have hc2r : (-4884919553/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1949831011/2000000000) := cos_encl2 _ (1721/512) (isub (-4884919553/5000000000) (-1949831011/2000000000) (imul_py (-1219943929/1250000000) (-9759442729/10000000000) pt128.1 hd2.1 (by norm_num)) (imul_nx (-5143837/5000000000) (5143837/5000000000) pt128.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-556444279/2500000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2133627859/10000000000) := sin_encl2 _ (1721/512) (iadd (-556444279/2500000000) (-2133627859/10000000000) (imul_py (-2179714627/10000000000) (-544922587/2500000000) pt128.2 hd2.1 (by norm_num)) (imul_nx (-46062489/10000000000) (46062489/10000000000) pt128.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-4884919553/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-1949831011/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-556444279/2500000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-2133627859/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-6334958259/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-3143701747/5000000000) := imul_px (-6334958259/10000000000) (-3143701747/5000000000) hp2 hc2 (by norm_num)
  have hi2 : (-360809553/2500000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-275202911/2000000000) := imul_px (-360809553/2500000000) (-275202911/2000000000) hp2 hs2 (by norm_num)
  have hS2 : (3665041741/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (1856298253/5000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-360809553/2500000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-275202911/2000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (1046409/2097152) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (2110859/4194304) := rpow_mid 3 (by norm_num) rp57 rp58 h1 h2
  have hx3r : (15645886909053615487/1024000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (3132143634995316149/204800000000000000) := imul_nn (15645886909053615487/1024000000000000000) (3132143634995316149/204800000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (177787/65536) (178757/65536) hx3r (by norm_num)
  have hd3 := dtrig _ (5571/2048) (485/65536) (by norm_num) hx3
  have hc3r : (-4577766007/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-36378973/40000000) := cos_encl2 _ (5571/2048) (isub (-4577766007/5000000000) (-36378973/40000000) (imul_py (-365010503/400000000) (-9125012689/10000000000) pt129.1 hd3.1 (by norm_num)) (imul_px (-30269439/10000000000) (30269439/10000000000) pt129.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (2011268829/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (1039428227/2500000000) := sin_encl2 _ (5571/2048) (iadd (2011268829/5000000000) (1039428227/2500000000) (imul_nn (25562933/62500000) (2045090643/5000000000) pt129.2 hd3.1 (by norm_num)) (imul_nx (-33765811/5000000000) (33765811/5000000000) pt129.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-4577766007/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-36378973/40000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (2011268829/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (1039428227/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-2303843159/5000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-4537973971/10000000000) := imul_px (-2303843159/5000000000) (-4537973971/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (501778079/2500000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (16739551/80000000) := imul_nn (501778079/2500000000) (16739551/80000000) hp3 hs3 (by norm_num)
  have hS3 : (-942644577/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-165075493/2000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (70484263/1250000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (17910733/250000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (6977963/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (7053953/16777216) := rpow_mid 4 (by norm_num) rp60 rp61 h1 h2
  have hx4r : (19742911143875640357/1024000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (197616261177767189/10240000000000000) := imul_nn (19742911143875640357/1024000000000000000) (197616261177767189/10240000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (225773/524288) (235539/524288) hx4r (by norm_num)
  have hd4 := dtrig _ (901/2048) (4883/524288) (by norm_num) hx4
  have hc4r : (1801541697/2000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9087431481/10000000000) := cos_encl2 _ (901/2048) (isub (1801541697/2000000000) (9087431481/10000000000) (imul_nn (361894951/400000000) (9047766191/10000000000) pt130.1 hd4.1 (by norm_num)) (imul_px (-3966529/1000000000) (3966529/1000000000) pt130.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (4174412677/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4343131641/10000000000) := sin_encl2 _ (901/2048) (iadd (4174412677/10000000000) (4343131641/10000000000) (imul_nn (2129339901/5000000000) (1064716129/2500000000) pt130.2 hd4.1 (by norm_num)) (imul_px (-674137/80000000) (674137/80000000) pt130.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (1801541697/2000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (9087431481/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (4174412677/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (4343131641/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (1873238579/5000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (3820795689/10000000000) := imul_nn (1873238579/5000000000) (3820795689/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (173621757/1000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (1826062589/10000000000) := imul_nn (173621757/1000000000) (1826062589/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (2803832581/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (187213639/625000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (1150045837/5000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (2542491909/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (6059025/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (383481/1048576) := rpow_mid 5 (by norm_num) rp63 rp64 h1 h2
  have hx5r : (45841620059833895661/2048000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (458850748835215649/20480000000000000) := imul_nn (45841620059833895661/2048000000000000000) (458850748835215649/20480000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3705245/1048576) (3727971/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (7259/2048) (11363/1048576) (by norm_num) hx5
  have hc5r : (-4620996373/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4578243191/5000000000) := cos_encl2 _ (7259/2048) (isub (-4620996373/5000000000) (-4578243191/5000000000) (imul_py (-2299877411/2500000000) (-2299742371/2500000000) pt131.1 hd5.1 (by norm_num)) (imul_nx (-21241551/5000000000) (21241551/5000000000) pt131.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-4020025883/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3820412859/10000000000) := sin_encl2 _ (7259/2048) (iadd (-4020025883/10000000000) (-3820412859/10000000000) (imul_py (-784066893/2000000000) (-3920104277/10000000000) pt131.2 hd5.1 (by norm_num)) (imul_nx (-49845709/5000000000) (49845709/5000000000) pt131.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-4620996373/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-4578243191/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-4020025883/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-3820412859/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-84498611/250000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-3306828731/10000000000) := imul_px (-84498611/250000000) (-3306828731/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (-367546927/2500000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-1379726947/10000000000) := imul_px (-367546927/2500000000) (-1379726947/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (-576111859/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-311410507/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (414951983/5000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (581382481/5000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (5398783/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (1368723/4194304) := rpow_mid 6 (by norm_num) rp66 rp67 h1 h2
  have hx6r : (51034684961996087443/2048000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (1021661249354344439/40960000000000000) := imul_nn (51034684961996087443/2048000000000000000) (1021661249354344439/40960000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (1591141/262144) (1597339/262144) hx6r (by norm_num)
  have hd6 := dtrig _ (12455/2048) (3099/262144) (by norm_num) hx6
  have hc6r : (9773028691/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9821066177/10000000000) := cos_encl2 _ (12455/2048) (isub (9773028691/10000000000) (9821066177/10000000000) (imul_nn (1224588141/1250000000) (489869487/500000000) pt132.1 hd6.1 (by norm_num)) (imul_nx (-23676437/10000000000) (23676437/10000000000) pt132.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-1059304447/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-94341221/500000000) := sin_encl2 _ (12455/2048) (iadd (-1059304447/5000000000) (-94341221/500000000) (imul_py (-250348329/1250000000) (-1001323341/5000000000) pt132.2 hd6.1 (by norm_num)) (imul_px (-57911131/5000000000) (57911131/5000000000) pt132.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (9773028691/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (9821066177/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-1059304447/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-94341221/500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (1572443877/5000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (640979727/2000000000) := imul_nn (1572443877/5000000000) (640979727/2000000000) hp6 hc6 (by norm_num)
  have hi6 : (-691363507/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-151791507/2500000000) := imul_px (-691363507/10000000000) (-151791507/2500000000) hp6 hs6 (by norm_num)
  have hS6 : (513755179/2000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (2825672/9765625) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (138540459/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (277799467/5000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (4897011/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (4972031/16777216) := rpow_mid 7 (by norm_num) rp69 rp70 h1 h2
  have hx7r : (55425358775515877057/2048000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (1386947458739809401/51200000000000000) := imul_nn (55425358775515877057/2048000000000000000) (1386947458739809401/51200000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (2024191/1048576) (2051329/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (995/512) (13569/1048576) (by norm_num) hx7
  have hc7r : (-752113007/2000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1759603513/5000000000) := cos_encl2 _ (995/512) (isub (-752113007/2000000000) (-1759603513/5000000000) (imul_py (-227502401/625000000) (-727946729/2000000000) pt133.1 hd7.1 (by norm_num)) (imul_px (-120526619/10000000000) (120526619/10000000000) pt133.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (1853218211/2000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (2340269511/2500000000) := sin_encl2 _ (995/512) (iadd (1853218211/2000000000) (2340269511/2500000000) (imul_nn (9313194633/10000000000) (4656987233/5000000000) pt133.2 hd7.1 (by norm_num)) (imul_nx (-23551789/5000000000) (23551789/5000000000) pt133.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-752113007/2000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-1759603513/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (1853218211/2000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (2340269511/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-69654159/625000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-1027202339/10000000000) := imul_px (-69654159/625000000) (-1027202339/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (2704629291/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (2774212971/10000000000) := imul_nn (2704629291/10000000000) (2774212971/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (1454309351/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (1866285789/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (11372679/40000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (665962381/2000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (4500213/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (4573923/16777216) := rpow_mid 8 (by norm_num) rp72 rp73 h1 h2
  have hx8r : (59228733431640137183/2048000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (5928487835331752677/204800000000000000) := imul_nn (59228733431640137183/2048000000000000000) (5928487835331752677/204800000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (3971519/1048576) (4000321/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (7785/2048) (14401/1048576) (by norm_num) hx8
  have hc8r : (-7986072593/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7816988223/10000000000) := cos_encl2 _ (7785/2048) (isub (-7986072593/10000000000) (-7816988223/10000000000) (imul_py (-7901903021/10000000000) (-1580231559/2000000000) pt134.1 hd8.1 (by norm_num)) (imul_nx (-21042393/2500000000) (21042393/2500000000) pt134.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-311856961/500000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-601951391/1000000000) := sin_encl2 _ (7785/2048) (iadd (-311856961/500000000) (-601951391/1000000000) (imul_py (-6128615559/10000000000) (-6128037571/10000000000) pt134.2 hd8.1 (by norm_num)) (imul_nx (-108523661/10000000000) (108523661/10000000000) pt134.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-7986072593/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-7816988223/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-311856961/500000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-601951391/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-1088609729/5000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-209677887/1000000000) := imul_px (-1088609729/5000000000) (-209677887/1000000000) hp8 hc8 (by norm_num)
  have hi8 : (-850206451/5000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-1614635869/10000000000) := imul_px (-850206451/5000000000) (-1614635869/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (-722910107/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-230493081/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (71422303/625000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (428794009/2500000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (2088493/8388608) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (132791/524288) := rpow_mid 9 (by norm_num) rp75 rp76 h1 h2
  have hx9r : (15645886909060223543/512000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (6264287269988103461/204800000000000000) := imul_nn (15645886909060223543/512000000000000000) (6264287269988103461/204800000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (355551/65536) (357473/65536) hx9r (by norm_num)
  have hd9 := dtrig _ (11141/2048) (961/65536) (by norm_num) hx9
  have hc9r : (102190837/156250000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (270397873/400000000) := cos_encl2 _ (11141/2048) (isub (102190837/156250000) (270397873/400000000) (imul_nn (1329944539/2000000000) (3325218849/5000000000) pt135.1 hd9.1 (by norm_num)) (imul_nx (-109509127/10000000000) (109509127/10000000000) pt135.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-1513112763/2000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7369720911/10000000000) := sin_encl2 _ (11141/2048) (iadd (-1513112763/2000000000) (-7369720911/10000000000) (imul_py (-933505477/1250000000) (-746724091/1000000000) pt135.2 hd9.1 (by norm_num)) (imul_px (-97519999/10000000000) (97519999/10000000000) pt135.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (102190837/156250000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (270397873/400000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-1513112763/2000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-7369720911/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (814151183/5000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (1712150763/10000000000) := imul_nn (814151183/5000000000) (1712150763/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (-1916196413/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-458705739/2500000000) := imul_px (-1916196413/10000000000) (-458705739/2500000000) hp9 hs9 (by norm_num)
  have hS9 : (905392259/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (740828841/5000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-154687913/2000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-2991173/250000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (3907573/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (3978507/16777216) := rpow_mid 10 (by norm_num) rp78 rp79 h1 h2
  have hx10r : (6558453120372275213/204800000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (3282335050064284119/102400000000000000) := imul_nn (6558453120372275213/204800000000000000) (3282335050064284119/102400000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (637289/1048576) (669335/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (319/512) (16023/1048576) (by norm_num) hx10
  have hc10r : (8030930373/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1026276037/1250000000) := cos_encl2 _ (319/512) (isub (8030930373/10000000000) (1026276037/1250000000) (imul_nn (8120095267/10000000000) (4060521701/5000000000) pt136.1 hd10.1 (by norm_num)) (imul_px (-44582447/5000000000) (44582447/5000000000) pt136.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (5710345783/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (5959217877/10000000000) := sin_encl2 _ (319/512) (iadd (5710345783/10000000000) (5959217877/10000000000) (imul_nn (5834441203/10000000000) (5835122457/10000000000) pt136.2 hd10.1 (by norm_num)) (imul_px (-6204771/500000000) (6204771/500000000) pt136.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (8030930373/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (1026276037/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (5710345783/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (5959217877/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (935239991/5000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (1946948241/10000000000) := imul_nn (935239991/5000000000) (1946948241/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (166249223/1250000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (1413154009/10000000000) := imul_nn (166249223/1250000000) (1413154009/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (2775872241/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (3428605923/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (556554219/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (1293507089/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (919715/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (3748433/16777216) := rpow_mid 11 (by norm_num) rp80 rp81 h1 h2
  have hx11r : (34149625527544656311/1024000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (6836399422750698813/204800000000000000) := imul_nn (34149625527544656311/1024000000000000000) (6836399422750698813/204800000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (1013613/524288) (1030291/524288) hx11r (by norm_num)
  have hd11 := dtrig _ (499/256) (8339/524288) (by norm_num) hx11
  have hc11r : (-480293777/1250000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3546281831/10000000000) := cos_encl2 _ (499/256) (isub (-480293777/1250000000) (-3546281831/10000000000) (imul_py (-3694549687/10000000000) (-92352059/250000000) pt137.1 hd11.1 (by norm_num)) (imul_px (-147800529/10000000000) (147800529/10000000000) pt137.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (4616273861/5000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (9351249571/10000000000) := sin_encl2 _ (499/256) (iadd (4616273861/5000000000) (9351249571/10000000000) (imul_nn (464565547/500000000) (9292486353/10000000000) pt137.2 hd11.1 (by norm_num)) (imul_nx (-29381609/5000000000) (29381609/5000000000) pt137.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-480293777/1250000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-3546281831/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (4616273861/5000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (9351249571/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-429236661/5000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-777618549/10000000000) := imul_px (-429236661/5000000000) (-777618549/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (2024486691/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (522323437/2500000000) := imul_nn (2024486691/10000000000) (522323437/2500000000) hp11 hs11 (by norm_num)
  have hS11 : (1917398919/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (1325493687/5000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (258104091/1000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (3382800837/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (3481771/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (3550029/16777216) := rpow_mid 12 (by norm_num) rp83 rp84 h1 h2
  have hx12r : (70777596105884915429/2048000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (7084468858548133943/204800000000000000) := imul_nn (70777596105884915429/2048000000000000000) (7084468858548133943/204800000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (3295803/1048576) (3330501/1048576) hx12r (by norm_num)
  have hd12 := dtrig _ (6471/2048) (17349/1048576) (by norm_num) hx12
  have hc12r : (-625084807/625000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1249250937/1250000000) := cos_encl2 _ (6471/2048) (isub (-625084807/625000000) (-1249250937/1250000000) (imul_py (-499918323/500000000) (-2499249487/2500000000) pt138.1 hd12.1 (by norm_num)) (imul_nx (-747613/2500000000) (747613/2500000000) pt138.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-8654231/250000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-95579/62500000) := sin_encl2 _ (6471/2048) (iadd (-8654231/250000000) (-95579/62500000) (imul_py (-18074331/1000000000) (-18071857/1000000000) pt138.2 hd12.1 (by norm_num)) (imul_nx (-16542593/1000000000) (16542593/1000000000) pt138.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-625084807/625000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-1249250937/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-8654231/250000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-95579/62500000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-132266831/625000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-2074053613/10000000000) := imul_px (-132266831/625000000) (-2074053613/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (-14649759/2000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-3173677/10000000000) := imul_px (-14649759/2000000000) (-3173677/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (-198870377/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (576933761/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (501558423/2000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (84490679/250000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (827451/4194304) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (1688401/8388608) := rpow_mid 13 (by norm_num) rp86 rp87 h1 h2
  have hx13r : (73057452548550241317/2048000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (731267061812538793/20480000000000000) := imul_nn (73057452548550241317/2048000000000000000) (731267061812538793/20480000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (2231577/524288) (2249447/524288) hx13r (by norm_num)
  have hd13 := dtrig _ (547/128) (8935/524288) (by norm_num) hx13
  have hc13r : (-2202085533/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4095023397/10000000000) := cos_encl2 _ (547/128) (isub (-2202085533/5000000000) (-4095023397/10000000000) (imul_py (-4249905813/10000000000) (-84985773/200000000) pt139.1 hd13.1 (by norm_num)) (imul_nx (-154265253/10000000000) (154265253/10000000000) pt139.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-2281101323/2500000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4489117817/5000000000) := sin_encl2 _ (547/128) (iadd (-2281101323/2500000000) (-4489117817/5000000000) (imul_py (-9051977717/10000000000) (-9050663209/10000000000) pt139.2 hd13.1 (by norm_num)) (imul_nx (-2897103/400000000) (2897103/400000000) pt139.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-2202085533/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-4095023397/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-2281101323/2500000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-4489117817/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-221610273/2500000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-807864953/10000000000) := imul_px (-221610273/2500000000) (-807864953/10000000000) hp13 hc13 (by norm_num)
  have hi13 : (-183649719/1000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-1771223557/10000000000) := imul_px (-183649719/1000000000) (-1771223557/10000000000) hp13 hs13 (by norm_num)
  have hS13 : (-1085311469/10000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-28866399/1250000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (26851797/400000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (1608403603/10000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (3158169/16777216) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (805991/4194304) := rpow_mid 14 (by norm_num) rp89 rp90 h1 h2
  have hx14r : (939603373992558457/25600000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (940494055841956169/25600000000000000) := imul_nn (939603373992558457/25600000000000000) (940494055841956169/25600000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (5544079/1048576) (5580657/1048576) hx14r (by norm_num)
  have hd14 := dtrig _ (679/128) (18289/1048576) (by norm_num) hx14
  have hc14r : (5437138517/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1145480403/2000000000) := cos_encl2 _ (679/128) (isub (5437138517/10000000000) (1145480403/2000000000) (imul_nn (5581845681/10000000000) (5582694851/10000000000) pt140.1 hd14.1 (by norm_num)) (imul_nx (-36176791/2500000000) (36176791/2500000000) pt140.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-8393968751/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2049490711/2500000000) := sin_encl2 _ (679/128) (iadd (-8393968751/10000000000) (-2049490711/2500000000) (imul_py (-1659319357/2000000000) (-829533481/1000000000) pt140.2 hd14.1 (by norm_num)) (imul_px (-48685983/5000000000) (48685983/5000000000) pt140.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (5437138517/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (1145480403/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-8393968751/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-2049490711/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (204699067/2000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (220119213/2000000000) := imul_nn (204699067/2000000000) (220119213/2000000000) hp14 hc14 (by norm_num)
  have hi14 : (-80650607/500000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-1543197161/10000000000) := imul_px (-80650607/500000000) (-1543197161/10000000000) hp14 hs14 (by norm_num)
  have hS14 : (-30908067/5000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (869664873/10000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-188343443/2000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (32603221/5000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (755813/4194304) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (771975/4194304) := rpow_mid 15 (by norm_num) rp92 rp93 h1 h2
  have hx15r : (77133393877967501893/2048000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (30158793450566209/800000000000000) := imul_nn (77133393877967501893/2048000000000000000) (30158793450566209/800000000000000) hT hL15 (by norm_num)
  have hx15 := ared 5 (6550165/1048576) (6587755/1048576) hx15r (by norm_num)
  have hd15 := dtrig _ (6415/1024) (18795/1048576) (by norm_num) hx15
  have hc15r : (4996676713/5000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (2500401097/2500000000) := cos_encl2 _ (6415/1024) (isub (4996676713/5000000000) (2500401097/2500000000) (imul_nn (4998337921/5000000000) (2499570493/2500000000) pt141.1 hd15.1 (by norm_num)) (imul_nx (-207651/625000000) (207651/625000000) pt141.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (-45571297/1250000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-611601/1000000000) := sin_encl2 _ (6415/1024) (iadd (-45571297/1250000000) (-611601/1000000000) (imul_py (-92679041/5000000000) (-11583019/625000000) pt141.2 hd15.1 (by norm_num)) (imul_px (-89606147/5000000000) (89606147/5000000000) pt141.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (4996676713/5000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (2500401097/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (-45571297/1250000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (-611601/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (1800800903/10000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (1840827119/10000000000) := imul_nn (1800800903/10000000000) (1840827119/10000000000) hp15 hc15 (by norm_num)
  have hi15 : (-33550169/5000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (-137763/1250000000) := imul_px (-33550169/5000000000) (-137763/1250000000) hp15 hs15 (by norm_num)
  have hS15 : (1738984769/10000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (338811499/1250000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-1008817553/10000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (32052169/5000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (2902267/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (2965823/16777216) := rpow_mid 16 (by norm_num) rp95 rp96 h1 h2
  have hx16r : (39485822287764468343/1024000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (1976162611777041819/51200000000000000) := imul_nn (39485822287764468343/1024000000000000000) (1976162611777041819/51200000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (902789/1048576) (941435/1048576) hx16r (by norm_num)
  have hd16 := dtrig _ (1801/2048) (19323/1048576) (by norm_num) hx16
  have hc16r : (6233134747/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (6518136337/10000000000) := cos_encl2 _ (1801/2048) (isub (6233134747/10000000000) (6518136337/10000000000) (imul_nn (6375094227/10000000000) (6376176857/10000000000) pt142.1 hd16.1 (by norm_num)) (imul_px (-3548987/250000000) (3548987/250000000) pt142.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (7584722397/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (156420577/200000000) := sin_encl2 _ (1801/2048) (iadd (7584722397/10000000000) (156420577/200000000) (imul_nn (7702221621/10000000000) (3851764813/5000000000) pt142.2 hd16.1 (by norm_num)) (imul_px (-14687403/1250000000) (14687403/1250000000) pt142.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (6233134747/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (6518136337/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (7584722397/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (156420577/200000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (1078261213/10000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (36007983/312500000) := imul_nn (1078261213/10000000000) (36007983/312500000) hp16 hc16 (by norm_num)
  have hi16 : (65603523/500000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (69128833/500000000) := imul_nn (65603523/500000000) (69128833/500000000) hp16 hs16 (by norm_num)
  have hS16 : (1408622991/5000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (482843431/1250000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (303252907/10000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (723340499/5000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (2793033/16777216) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (1427775/8388608) := rpow_mid 17 (by norm_num) rp98 rp99 h1 h2
  have hx17r : (20174603919681606577/512000000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (8077491243906823461/204800000000000000) := imul_nn (20174603919681606577/512000000000000000) (8077491243906823461/204800000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (27925/16384) (28539/16384) hx17r (by norm_num)
  have hd17 := dtrig _ (3529/2048) (307/16384) (by norm_num) hx17
  have hc17r : (-425700791/2500000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1332121517/10000000000) := cos_encl2 _ (3529/2048) (isub (-425700791/2500000000) (-1332121517/10000000000) (imul_py (-30351911/200000000) (-1517329131/10000000000) pt143.1 hd17.1 (by norm_num)) (imul_px (-92603807/5000000000) (92603807/5000000000) pt143.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (394160113/400000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (9912610801/10000000000) := sin_encl2 _ (3529/2048) (iadd (394160113/400000000) (9912610801/10000000000) (imul_nn (9882439217/10000000000) (9884174409/10000000000) pt143.2 hd17.1 (by norm_num)) (imul_nx (-3554549/1250000000) (3554549/1250000000) pt143.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (-425700791/2500000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-1332121517/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (394160113/400000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (9912610801/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (-18113999/625000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-221768579/10000000000) := imul_px (-18113999/625000000) (-221768579/10000000000) hp17 hc17 (by norm_num)
  have hi17 : (820236059/5000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (1687166439/10000000000) := imul_nn (820236059/5000000000) (1687166439/10000000000) hp17 hs17 (by norm_num)
  have hS17 : (1263710999/5000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (3640978869/10000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (77749001/400000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (3133847437/10000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (673453/4194304) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (2755339/16777216) := rpow_mid 18 (by norm_num) rp145 rp146 h1 h2
  have hx18r : (10290807347516208149/256000000000000000) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (412022494088225903/10240000000000000) := imul_nn (10290807347516208149/256000000000000000) (412022494088225903/10240000000000000) hT hL18 (by norm_num)
  have hx18 := ared 6 (1310379/524288) (1330517/524288) hx18r (by norm_num)
  have hd18 := dtrig _ (2579/1024) (10069/524288) (by norm_num) hx18
  have hc18r : (-8233158069/10000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8007535027/10000000000) := cos_encl2 _ (2579/1024) (isub (-8233158069/10000000000) (-8007535027/10000000000) (imul_py (-4060547693/5000000000) (-811959771/1000000000) pt144.1 hd18.1 (by norm_num)) (imul_px (-112062683/10000000000) (112062683/10000000000) pt144.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18r : (2839003811/5000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (5991016503/10000000000) := sin_encl2 _ (2579/1024) (iadd (2839003811/5000000000) (5991016503/10000000000) (imul_nn (2916987009/5000000000) (5835050107/10000000000) pt144.2 hd18.1 (by norm_num)) (imul_nx (-38991599/2500000000) (38991599/2500000000) pt144.1 hd18.2 (by norm_num)) (by norm_num))
  have hc18 : (-8233158069/10000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-8007535027/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc18r; exact hc18r
  have hs18 : (2839003811/5000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (5991016503/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs18r; exact hs18r
  have hr18 : (-1352139803/10000000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-128571951/1000000000) := imul_px (-1352139803/10000000000) (-128571951/1000000000) hp18 hc18 (by norm_num)
  have hi18 : (455840977/5000000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (491955323/5000000000) := imul_nn (455840977/5000000000) (491955323/5000000000) hp18 hs18 (by norm_num)
  have hS18 : (235056439/2000000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (2355259359/10000000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (2855406979/10000000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (4117758083/10000000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (650801/4194304) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (1331893/8388608) := rpow_mid 19 (by norm_num) rp148 rp149 h1 h2
  have hx19r : (83866455443570908017/2048000000000000000) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (1049324441200759367/25600000000000000) := imul_nn (83866455443570908017/2048000000000000000) (1049324441200759367/25600000000000000) hT hL19 (by norm_num)
  have hx19 := ared 6 (1704399/524288) (1724977/524288) hx19r (by norm_num)
  have hd19 := dtrig _ (3349/1024) (10289/524288) (by norm_num) hx19
  have hc19r : (-9942248637/10000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2472470137/2500000000) := cos_encl2 _ (3349/1024) (isub (-9942248637/10000000000) (-2472470137/2500000000) (imul_py (-9917019427/10000000000) (-4957554879/5000000000) pt147.1 hd19.1 (by norm_num)) (imul_nx (-2522921/1000000000) (2522921/1000000000) pt147.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19r : (-1480202427/10000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-272679401/2500000000) := sin_encl2 _ (3349/1024) (iadd (-1480202427/10000000000) (-272679401/2500000000) (imul_py (-257116759/2000000000) (-321334059/2500000000) pt147.2 hd19.1 (by norm_num)) (imul_nx (-24327329/1250000000) (24327329/1250000000) pt147.1 hd19.2 (by norm_num)) (by norm_num))
  have hc19 : (-9942248637/10000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-2472470137/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc19r; exact hc19r
  have hs19 : (-1480202427/10000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-272679401/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs19r; exact hs19r
  have hr19 : (-1578570767/10000000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-767272013/5000000000) := imul_px (-1578570767/10000000000) (-767272013/5000000000) hp19 hc19 (by norm_num)
  have hi19 : (-29377211/1250000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-169239069/10000000000) := imul_px (-29377211/1250000000) (-169239069/10000000000) hp19 hs19 (by norm_num)
  have hS19 : (-100822143/2500000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (820715333/10000000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (2620389291/10000000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (1974259507/5000000000) := SI_step 18 hI18 hi19 (by norm_num)
  have e1 := imul_nx (-1231073/40000000) (30246643/2000000000) hM hS19 (by norm_num)
  have e2 := imul_nn (18221813519/5000000000) (54966932173/10000000000) hT hI19 (by norm_num)
  have e3 := icmul (-29992844573/10000000000) (-14578168247/5000000000) (((19:ℕ)):ℝ) (by positivity) hr19 (by norm_num)
  have hPR : (1228602843/2000000000) ≤ PRe 19 σ t ∧ PRe 19 σ t ≤ (12980914447/5000000000) := iadd (1228602843/2000000000) (12980914447/5000000000) (iadd (9033964697/2500000000) (13779541347/2500000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-1403534813/2500000000) (11425094797/10000000000) hT hS19 (by norm_num)
  have f2 := imul_py (-1480694631/10000000000) (-60135887/625000000) hM hI19 (by norm_num)
  have f3 := icmul (-558167009/1250000000) (-3215542311/10000000000) (((19:ℕ)):ℝ) (by positivity) hi19 (by norm_num)
  have hPI : (-1436422749/10000000000) ≤ PIm 19 σ t ∧ PIm 19 σ t ≤ (34742251/20000000) := isub (-1436422749/10000000000) (34742251/20000000) (isub (-232598253/500000000) (3226447357/2500000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (5/8) ≤ σ ∧ σ ≤ (81/128) := ⟨h1, h2⟩
  have h2s : (1/4) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (17/64) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (70433173/1250000000) (295982019/5000000000) hM hr19 (by norm_num)
  have u2 := imul_px (-1635828683/5000000000) (-294216089/1250000000) hT hi19 (by norm_num)
  have hY := iadd (-1354095991/5000000000) (-880882337/5000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-5493780831/2500000000) (-2667750091/1250000000) hT hr19 (by norm_num)
  have v2 := imul_nx (6214247/1000000000) (88131633/10000000000) hM hi19 (by norm_num)
  have hYI := isub (-22063254957/10000000000) (-10702071599/5000000000) v1 v2 (by norm_num)
  have hm := imul_py (-243/1024) (-235/1024) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-1940287179947/10000000000) (-15492321949/80000000) hm hsq (by norm_num)
  have hwi := imul_nn (34769287109/10000000000) (1479095459/400000000) hT h2s (by norm_num)
  have g1 := imul_nx (74292656549/2500000000) (61257612437/2000000000) hw hr19 (by norm_num)
  have g2 := imul_px (-217258497/2500000000) (-294216089/5000000000) hwi hi19 (by norm_num)
  have hZ := iadd (18518849513/625000000) (305699630007/10000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-5837142133/10000000000) (-2667750091/5000000000) hwi hr19 (by norm_num)
  have g4 := imul_nx (32773826791/10000000000) (45600180709/10000000000) hw hi19 (by norm_num)
  have hZI := isub (-25718661421/5000000000) (-38109326973/10000000000) g3 g4 (by norm_num)
  have hPR2 : (4161732469/5000000000) ≤ PRe2 19 σ t ∧ PRe2 19 σ t ≤ (895522273/312500000) := PRe2_encl 19 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (2260011639/2500000000) ≤ PIm2 19 σ t ∧ PIm2 19 σ t ≤ (28235606809/10000000000) := PIm2_encl 19 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (4161732469/5000000000)^2 ≤ PRe2 19 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (2260011639/2500000000)^2 ≤ PIm2 19 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 19 σ t (5/8) (81/128) (14255/1024) (1331893/8388608) (4161732469/5000000000) (2260011639/2500000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp19.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile5 (σ t : ℝ) (h1 : (81/128) ≤ σ) (h2 : σ ≤ (41/64)) (h3 : (28483/2048) ≤ t) (h4 : t ≤ (14255/1024)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (28483/2048) ≤ t ∧ t ≤ (14255/1024) := ⟨h3, h4⟩
  have hM : (-47/128) ≤ σ - 1 ∧ σ - 1 ≤ (-23/64) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (10761491/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5409965/8388608) := rpow_mid 2 (by norm_num) rp100 rp101 h1 h2
  have hx2r : (9871455571931197881/1024000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (988081305889468867/102400000000000000) := imul_nn (9871455571931197881/1024000000000000000) (988081305889468867/102400000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (3519659/1048576) (3529557/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (1721/512) (4949/1048576) (by norm_num) hx2
  have hc2r : (-4884919553/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1949831011/2000000000) := cos_encl2 _ (1721/512) (isub (-4884919553/5000000000) (-1949831011/2000000000) (imul_py (-1219943929/1250000000) (-9759442729/10000000000) pt128.1 hd2.1 (by norm_num)) (imul_nx (-5143837/5000000000) (5143837/5000000000) pt128.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-556444279/2500000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2133627859/10000000000) := sin_encl2 _ (1721/512) (iadd (-556444279/2500000000) (-2133627859/10000000000) (imul_py (-2179714627/10000000000) (-544922587/2500000000) pt128.2 hd2.1 (by norm_num)) (imul_nx (-46062489/10000000000) (46062489/10000000000) pt128.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-4884919553/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-1949831011/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-556444279/2500000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-2133627859/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-6300745919/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-6253447793/10000000000) := imul_px (-6300745919/10000000000) (-6253447793/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (-717721957/5000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-684291631/5000000000) := imul_px (-717721957/5000000000) (-684291631/5000000000) hp2 hs2 (by norm_num)
  have hS2 : (3699254081/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (3746552207/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-717721957/5000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-684291631/5000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (4149865/8388608) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (8371277/16777216) := rpow_mid 3 (by norm_num) rp102 rp103 h1 h2
  have hx3r : (15645886909053615487/1024000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (3132143634995316149/204800000000000000) := imul_nn (15645886909053615487/1024000000000000000) (3132143634995316149/204800000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (177787/65536) (178757/65536) hx3r (by norm_num)
  have hd3 := dtrig _ (5571/2048) (485/65536) (by norm_num) hx3
  have hc3r : (-4577766007/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-36378973/40000000) := cos_encl2 _ (5571/2048) (isub (-4577766007/5000000000) (-36378973/40000000) (imul_py (-365010503/400000000) (-9125012689/10000000000) pt129.1 hd3.1 (by norm_num)) (imul_px (-30269439/10000000000) (30269439/10000000000) pt129.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (2011268829/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (1039428227/2500000000) := sin_encl2 _ (5571/2048) (iadd (2011268829/5000000000) (1039428227/2500000000) (imul_nn (25562933/62500000) (2045090643/5000000000) pt129.2 hd3.1 (by norm_num)) (imul_nx (-33765811/5000000000) (33765811/5000000000) pt129.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-4577766007/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-36378973/40000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (2011268829/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (1039428227/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-4568308269/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-1124797961/2500000000) := imul_px (-4568308269/10000000000) (-1124797961/2500000000) hp3 hc3 (by norm_num)
  have hi3 : (497489817/2500000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (2074561503/10000000000) := imul_nn (497489817/2500000000) (2074561503/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (-217263547/2500000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-752639637/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (277257677/5000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (705978241/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (1725699/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (436123/1048576) := rpow_mid 4 (by norm_num) rp104 rp105 h1 h2
  have hx4r : (19742911143875640357/1024000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (197616261177767189/10240000000000000) := imul_nn (19742911143875640357/1024000000000000000) (197616261177767189/10240000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (225773/524288) (235539/524288) hx4r (by norm_num)
  have hd4 := dtrig _ (901/2048) (4883/524288) (by norm_num) hx4
  have hc4r : (1801541697/2000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9087431481/10000000000) := cos_encl2 _ (901/2048) (isub (1801541697/2000000000) (9087431481/10000000000) (imul_nn (361894951/400000000) (9047766191/10000000000) pt130.1 hd4.1 (by norm_num)) (imul_px (-3966529/1000000000) (3966529/1000000000) pt130.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (4174412677/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4343131641/10000000000) := sin_encl2 _ (901/2048) (iadd (4174412677/10000000000) (4343131641/10000000000) (imul_nn (2129339901/5000000000) (1064716129/2500000000) pt130.2 hd4.1 (by norm_num)) (imul_px (-674137/80000000) (674137/80000000) pt130.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (1801541697/2000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (9087431481/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (4174412677/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (4343131641/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (37061199/100000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (118113693/312500000) := imul_nn (37061199/100000000) (118113693/312500000) hp4 hc4 (by norm_num)
  have hi4 : (1717514939/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (1806392289/10000000000) := imul_nn (1717514939/10000000000) (1806392289/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (177316607/625000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (3026998539/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (2272030293/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (251237053/1000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (2991659/8388608) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3029515/8388608) := rpow_mid 5 (by norm_num) rp106 rp107 h1 h2
  have hx5r : (45841620059833895661/2048000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (458850748835215649/20480000000000000) := imul_nn (45841620059833895661/2048000000000000000) (458850748835215649/20480000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3705245/1048576) (3727971/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (7259/2048) (11363/1048576) (by norm_num) hx5
  have hc5r : (-4620996373/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4578243191/5000000000) := cos_encl2 _ (7259/2048) (isub (-4620996373/5000000000) (-4578243191/5000000000) (imul_py (-2299877411/2500000000) (-2299742371/2500000000) pt131.1 hd5.1 (by norm_num)) (imul_nx (-21241551/5000000000) (21241551/5000000000) pt131.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-4020025883/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3820412859/10000000000) := sin_encl2 _ (7259/2048) (iadd (-4020025883/10000000000) (-3820412859/10000000000) (imul_py (-784066893/2000000000) (-3920104277/10000000000) pt131.2 hd5.1 (by norm_num)) (imul_nx (-49845709/5000000000) (49845709/5000000000) pt131.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-4620996373/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-4578243191/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-4020025883/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-3820412859/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-333771177/1000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-816377547/2500000000) := imul_px (-333771177/1000000000) (-816377547/2500000000) hp5 hc5 (by norm_num)
  have hi5 : (-725908799/5000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-1362487377/10000000000) := imul_px (-725908799/5000000000) (-1362487377/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (-250323029/5000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-238511649/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (164042539/2000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (1149883153/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (665467/2097152) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (1349697/4194304) := rpow_mid 6 (by norm_num) rp108 rp109 h1 h2
  have hx6r : (51034684961996087443/2048000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (1021661249354344439/40960000000000000) := imul_nn (51034684961996087443/2048000000000000000) (1021661249354344439/40960000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (1591141/262144) (1597339/262144) hx6r (by norm_num)
  have hd6 := dtrig _ (12455/2048) (3099/262144) (by norm_num) hx6
  have hc6r : (9773028691/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9821066177/10000000000) := cos_encl2 _ (12455/2048) (isub (9773028691/10000000000) (9821066177/10000000000) (imul_nn (1224588141/1250000000) (489869487/500000000) pt132.1 hd6.1 (by norm_num)) (imul_nx (-23676437/10000000000) (23676437/10000000000) pt132.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-1059304447/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-94341221/500000000) := sin_encl2 _ (12455/2048) (iadd (-1059304447/5000000000) (-94341221/500000000) (imul_py (-250348329/1250000000) (-1001323341/5000000000) pt132.2 hd6.1 (by norm_num)) (imul_px (-57911131/5000000000) (57911131/5000000000) pt132.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (9773028691/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (9821066177/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-1059304447/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-94341221/500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (3101171533/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (3160348787/10000000000) := imul_nn (3101171533/10000000000) (3160348787/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (-27270127/400000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-598725979/10000000000) := imul_px (-27270127/400000000) (-598725979/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (104021019/400000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (1460918569/5000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (216343/15625000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (275578587/5000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (4823127/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (612127/2097152) := rpow_mid 7 (by norm_num) rp110 rp111 h1 h2
  have hx7r : (55425358775515877057/2048000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (1386947458739809401/51200000000000000) := imul_nn (55425358775515877057/2048000000000000000) (1386947458739809401/51200000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (2024191/1048576) (2051329/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (995/512) (13569/1048576) (by norm_num) hx7
  have hc7r : (-752113007/2000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1759603513/5000000000) := cos_encl2 _ (995/512) (isub (-752113007/2000000000) (-1759603513/5000000000) (imul_py (-227502401/625000000) (-727946729/2000000000) pt133.1 hd7.1 (by norm_num)) (imul_px (-120526619/10000000000) (120526619/10000000000) pt133.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (1853218211/2000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (2340269511/2500000000) := sin_encl2 _ (995/512) (iadd (1853218211/2000000000) (2340269511/2500000000) (imul_nn (9313194633/10000000000) (4656987233/5000000000) pt133.2 hd7.1 (by norm_num)) (imul_nx (-23551789/5000000000) (23551789/5000000000) pt133.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-752113007/2000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-1759603513/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (1853218211/2000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (2340269511/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-548826073/5000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-1011704351/10000000000) := imul_px (-548826073/5000000000) (-1011704351/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (532764601/2000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (2732357321/10000000000) := imul_nn (532764601/2000000000) (2732357321/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (1502873329/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (1910132787/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (112091301/400000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (656702899/2000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (2213847/8388608) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (2250109/8388608) := rpow_mid 8 (by norm_num) rp112 rp113 h1 h2
  have hx8r : (59228733431640137183/2048000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (5928487835331752677/204800000000000000) := imul_nn (59228733431640137183/2048000000000000000) (5928487835331752677/204800000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (3971519/1048576) (4000321/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (7785/2048) (14401/1048576) (by norm_num) hx8
  have hc8r : (-7986072593/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7816988223/10000000000) := cos_encl2 _ (7785/2048) (isub (-7986072593/10000000000) (-7816988223/10000000000) (imul_py (-7901903021/10000000000) (-1580231559/2000000000) pt134.1 hd8.1 (by norm_num)) (imul_nx (-21042393/2500000000) (21042393/2500000000) pt134.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-311856961/500000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-601951391/1000000000) := sin_encl2 _ (7785/2048) (iadd (-311856961/500000000) (-601951391/1000000000) (imul_py (-6128615559/10000000000) (-6128037571/10000000000) pt134.2 hd8.1 (by norm_num)) (imul_nx (-108523661/10000000000) (108523661/10000000000) pt134.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-7986072593/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-7816988223/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-311856961/500000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-601951391/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-6694173/31250000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-2062990179/10000000000) := imul_px (-6694173/31250000) (-2062990179/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (-1673012149/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-794308353/5000000000) := imul_px (-1673012149/10000000000) (-794308353/5000000000) hp8 hs8 (by norm_num)
  have hS8 : (-639262031/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-9553587/625000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (141158797/1250000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (1694897789/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (4105897/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (4176991/16777216) := rpow_mid 9 (by norm_num) rp114 rp115 h1 h2
  have hx9r : (15645886909060223543/512000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (6264287269988103461/204800000000000000) := imul_nn (15645886909060223543/512000000000000000) (6264287269988103461/204800000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (355551/65536) (357473/65536) hx9r (by norm_num)
  have hd9 := dtrig _ (11141/2048) (961/65536) (by norm_num) hx9
  have hc9r : (102190837/156250000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (270397873/400000000) := cos_encl2 _ (11141/2048) (isub (102190837/156250000) (270397873/400000000) (imul_nn (1329944539/2000000000) (3325218849/5000000000) pt135.1 hd9.1 (by norm_num)) (imul_nx (-109509127/10000000000) (109509127/10000000000) pt135.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-1513112763/2000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7369720911/10000000000) := sin_encl2 _ (11141/2048) (iadd (-1513112763/2000000000) (-7369720911/10000000000) (imul_py (-933505477/1250000000) (-746724091/1000000000) pt135.2 hd9.1 (by norm_num)) (imul_px (-97519999/10000000000) (97519999/10000000000) pt135.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (102190837/156250000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (270397873/400000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-1513112763/2000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-7369720911/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (800294973/5000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (5259409/31250000) := imul_nn (800294973/5000000000) (5259409/31250000) hp9 hc9 (by norm_num)
  have hi9 : (-1883583783/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-45089893/250000000) := imul_px (-1883583783/10000000000) (-45089893/250000000) hp9 hs9 (by norm_num)
  have hS9 : (192265583/2000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (95634593/625000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-754313407/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-108697931/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (959477/4194304) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (1953789/8388608) := rpow_mid 10 (by norm_num) rp116 rp117 h1 h2
  have hx10r : (6558453120372275213/204800000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (3282335050064284119/102400000000000000) := imul_nn (6558453120372275213/204800000000000000) (3282335050064284119/102400000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (637289/1048576) (669335/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (319/512) (16023/1048576) (by norm_num) hx10
  have hc10r : (8030930373/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1026276037/1250000000) := cos_encl2 _ (319/512) (isub (8030930373/10000000000) (1026276037/1250000000) (imul_nn (8120095267/10000000000) (4060521701/5000000000) pt136.1 hd10.1 (by norm_num)) (imul_px (-44582447/5000000000) (44582447/5000000000) pt136.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (5710345783/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (5959217877/10000000000) := sin_encl2 _ (319/512) (iadd (5710345783/10000000000) (5959217877/10000000000) (imul_nn (5834441203/10000000000) (5835122457/10000000000) pt136.2 hd10.1 (by norm_num)) (imul_px (-6204771/500000000) (6204771/500000000) pt136.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (8030930373/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (1026276037/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (5710345783/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (5959217877/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (1837132687/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (1912237961/10000000000) := imul_nn (1837132687/10000000000) (1912237961/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (653141193/5000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (346990059/2500000000) := imul_nn (653141193/5000000000) (346990059/2500000000) hp10 hs10 (by norm_num)
  have hS10 : (1399230301/5000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (3442391449/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (551968979/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (255852461/2000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (451323/2097152) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (3678865/16777216) := rpow_mid 11 (by norm_num) rp118 rp119 h1 h2
  have hx11r : (34149625527544656311/1024000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (6836399422750698813/204800000000000000) := imul_nn (34149625527544656311/1024000000000000000) (6836399422750698813/204800000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (1013613/524288) (1030291/524288) hx11r (by norm_num)
  have hd11 := dtrig _ (499/256) (8339/524288) (by norm_num) hx11
  have hc11r : (-480293777/1250000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3546281831/10000000000) := cos_encl2 _ (499/256) (isub (-480293777/1250000000) (-3546281831/10000000000) (imul_py (-3694549687/10000000000) (-92352059/250000000) pt137.1 hd11.1 (by norm_num)) (imul_px (-147800529/10000000000) (147800529/10000000000) pt137.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (4616273861/5000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (9351249571/10000000000) := sin_encl2 _ (499/256) (iadd (4616273861/5000000000) (9351249571/10000000000) (imul_nn (464565547/500000000) (9292486353/10000000000) pt137.2 hd11.1 (by norm_num)) (imul_nx (-29381609/5000000000) (29381609/5000000000) pt137.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-480293777/1250000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-3546281831/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (4616273861/5000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (9351249571/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-33701629/400000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-763186719/10000000000) := imul_px (-33701629/400000000) (-763186719/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (993457111/5000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (2050518081/10000000000) := imul_nn (993457111/5000000000) (2050518081/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (1955919877/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (267920473/1000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (2538883201/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (1664890193/5000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (1707415/8388608) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (217611/1048576) := rpow_mid 12 (by norm_num) rp120 rp121 h1 h2
  have hx12r : (70777596105884915429/2048000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (7084468858548133943/204800000000000000) := imul_nn (70777596105884915429/2048000000000000000) (7084468858548133943/204800000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (3295803/1048576) (3330501/1048576) hx12r (by norm_num)
  have hd12 := dtrig _ (6471/2048) (17349/1048576) (by norm_num) hx12
  have hc12r : (-625084807/625000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1249250937/1250000000) := cos_encl2 _ (6471/2048) (isub (-625084807/625000000) (-1249250937/1250000000) (imul_py (-499918323/500000000) (-2499249487/2500000000) pt138.1 hd12.1 (by norm_num)) (imul_nx (-747613/2500000000) (747613/2500000000) pt138.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-8654231/250000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-95579/62500000) := sin_encl2 _ (6471/2048) (iadd (-8654231/250000000) (-95579/62500000) (imul_py (-18074331/1000000000) (-18071857/1000000000) pt138.2 hd12.1 (by norm_num)) (imul_nx (-16542593/1000000000) (16542593/1000000000) pt138.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-625084807/625000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-1249250937/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-8654231/250000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-95579/62500000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-2075581817/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-1017088789/5000000000) := imul_px (-2075581817/10000000000) (-1017088789/5000000000) hp12 hc12 (by norm_num)
  have hi12 : (-7184051/1000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-3112659/10000000000) := imul_px (-7184051/1000000000) (-3112659/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (-5983097/500000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (40314197/625000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (2467042691/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (3326667727/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (811035/4194304) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (3309809/16777216) := rpow_mid 13 (by norm_num) rp122 rp123 h1 h2
  have hx13r : (73057452548550241317/2048000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (731267061812538793/20480000000000000) := imul_nn (73057452548550241317/2048000000000000000) (731267061812538793/20480000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (2231577/524288) (2249447/524288) hx13r (by norm_num)
  have hd13 := dtrig _ (547/128) (8935/524288) (by norm_num) hx13
  have hc13r : (-2202085533/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4095023397/10000000000) := cos_encl2 _ (547/128) (isub (-2202085533/5000000000) (-4095023397/10000000000) (imul_py (-4249905813/10000000000) (-84985773/200000000) pt139.1 hd13.1 (by norm_num)) (imul_nx (-154265253/10000000000) (154265253/10000000000) pt139.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-2281101323/2500000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4489117817/5000000000) := sin_encl2 _ (547/128) (iadd (-2281101323/2500000000) (-4489117817/5000000000) (imul_py (-9051977717/10000000000) (-9050663209/10000000000) pt139.2 hd13.1 (by norm_num)) (imul_nx (-2897103/400000000) (2897103/400000000) pt139.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-2202085533/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-4095023397/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-2281101323/2500000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-4489117817/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-868854823/10000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-31673501/400000000) := imul_px (-868854823/10000000000) (-31673501/400000000) hp13 hc13 (by norm_num)
  have hi13 : (-1800062583/10000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-868041913/5000000000) := imul_px (-1800062583/10000000000) (-868041913/5000000000) hp13 hs13 (by norm_num)
  have hS13 : (-988516763/10000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-146810373/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (166745027/2500000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (1590583901/10000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (1546861/8388608) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (1579087/8388608) := rpow_mid 14 (by norm_num) rp124 rp125 h1 h2
  have hx14r : (939603373992558457/25600000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (940494055841956169/25600000000000000) := imul_nn (939603373992558457/25600000000000000) (940494055841956169/25600000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (5544079/1048576) (5580657/1048576) hx14r (by norm_num)
  have hd14 := dtrig _ (679/128) (18289/1048576) (by norm_num) hx14
  have hc14r : (5437138517/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1145480403/2000000000) := cos_encl2 _ (679/128) (isub (5437138517/10000000000) (1145480403/2000000000) (imul_nn (5581845681/10000000000) (5582694851/10000000000) pt140.1 hd14.1 (by norm_num)) (imul_nx (-36176791/2500000000) (36176791/2500000000) pt140.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-8393968751/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2049490711/2500000000) := sin_encl2 _ (679/128) (iadd (-8393968751/10000000000) (-2049490711/2500000000) (imul_py (-1659319357/2000000000) (-829533481/1000000000) pt140.2 hd14.1 (by norm_num)) (imul_px (-48685983/5000000000) (48685983/5000000000) pt140.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (5437138517/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (1145480403/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-8393968751/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-2049490711/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (501304717/5000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (1078136691/10000000000) := imul_nn (501304717/5000000000) (1078136691/10000000000) hp14 hc14 (by norm_num)
  have hi14 : (-790048059/5000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-755852997/5000000000) := imul_px (-790048059/5000000000) (-755852997/5000000000) hp14 hs14 (by norm_num)
  have hS14 : (14092671/10000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (465663159/5000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-91311601/1000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (78877907/10000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (1479981/8388608) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (3023257/16777216) := rpow_mid 15 (by norm_num) rp126 rp127 h1 h2
  have hx15r : (77133393877967501893/2048000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (30158793450566209/800000000000000) := imul_nn (77133393877967501893/2048000000000000000) (30158793450566209/800000000000000) hT hL15 (by norm_num)
  have hx15 := ared 5 (6550165/1048576) (6587755/1048576) hx15r (by norm_num)
  have hd15 := dtrig _ (6415/1024) (18795/1048576) (by norm_num) hx15
  have hc15r : (4996676713/5000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (2500401097/2500000000) := cos_encl2 _ (6415/1024) (isub (4996676713/5000000000) (2500401097/2500000000) (imul_nn (4998337921/5000000000) (2499570493/2500000000) pt141.1 hd15.1 (by norm_num)) (imul_nx (-207651/625000000) (207651/625000000) pt141.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (-45571297/1250000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-611601/1000000000) := sin_encl2 _ (6415/1024) (iadd (-45571297/1250000000) (-611601/1000000000) (imul_py (-92679041/5000000000) (-11583019/625000000) pt141.2 hd15.1 (by norm_num)) (imul_px (-89606147/5000000000) (89606147/5000000000) pt141.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (4996676713/5000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (2500401097/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (-45571297/1250000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (-611601/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (1763102197/10000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (1802290707/10000000000) := imul_nn (1763102197/10000000000) (1802290707/10000000000) hp15 hc15 (by norm_num)
  have hi15 : (-1642391/250000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (-134879/1250000000) := imul_px (-1642391/250000000) (-134879/1250000000) hp15 hs15 (by norm_num)
  have hS15 : (444298717/2500000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (109344681/400000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-19576233/200000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (622391/80000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (2840077/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (11337/65536) := rpow_mid 16 (by norm_num) rp150 rp151 h1 h2
  have hx16r : (39485822287764468343/1024000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (1976162611777041819/51200000000000000) := imul_nn (39485822287764468343/1024000000000000000) (1976162611777041819/51200000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (902789/1048576) (941435/1048576) hx16r (by norm_num)
  have hd16 := dtrig _ (1801/2048) (19323/1048576) (by norm_num) hx16
  have hc16r : (6233134747/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (6518136337/10000000000) := cos_encl2 _ (1801/2048) (isub (6233134747/10000000000) (6518136337/10000000000) (imul_nn (6375094227/10000000000) (6376176857/10000000000) pt142.1 hd16.1 (by norm_num)) (imul_px (-3548987/250000000) (3548987/250000000) pt142.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (7584722397/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (156420577/200000000) := sin_encl2 _ (1801/2048) (iadd (7584722397/10000000000) (156420577/200000000) (imul_nn (7702221621/10000000000) (3851764813/5000000000) pt142.2 hd16.1 (by norm_num)) (imul_px (-14687403/1250000000) (14687403/1250000000) pt142.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (6233134747/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (6518136337/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (7584722397/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (156420577/200000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (1055156149/10000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (1127565181/10000000000) := imul_nn (1055156149/10000000000) (1127565181/10000000000) hp16 hc16 (by norm_num)
  have hi16 : (1283955313/10000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (169118889/1250000000) := imul_nn (1283955313/10000000000) (169118889/1250000000) hp16 hs16 (by norm_num)
  have hS16 : (2832351017/10000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (1930591103/5000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (305143663/10000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (1430749987/10000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (1365945/8388608) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (1396519/8388608) := rpow_mid 17 (by norm_num) rp152 rp153 h1 h2
  have hx17r : (20174603919681606577/512000000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (8077491243906823461/204800000000000000) := imul_nn (20174603919681606577/512000000000000000) (8077491243906823461/204800000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (27925/16384) (28539/16384) hx17r (by norm_num)
  have hd17 := dtrig _ (3529/2048) (307/16384) (by norm_num) hx17
  have hc17r : (-425700791/2500000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1332121517/10000000000) := cos_encl2 _ (3529/2048) (isub (-425700791/2500000000) (-1332121517/10000000000) (imul_py (-30351911/200000000) (-1517329131/10000000000) pt143.1 hd17.1 (by norm_num)) (imul_px (-92603807/5000000000) (92603807/5000000000) pt143.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (394160113/400000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (9912610801/10000000000) := sin_encl2 _ (3529/2048) (iadd (394160113/400000000) (9912610801/10000000000) (imul_nn (9882439217/10000000000) (9884174409/10000000000) pt143.2 hd17.1 (by norm_num)) (imul_nx (-3554549/1250000000) (3554549/1250000000) pt143.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (-425700791/2500000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-1332121517/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (394160113/400000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (9912610801/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (-28347933/1000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-108456893/5000000000) := imul_px (-28347933/1000000000) (-108456893/5000000000) hp17 hc17 (by norm_num)
  have hi17 : (1604560123/10000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (412557999/2500000000) := imul_nn (1604560123/10000000000) (412557999/2500000000) hp17 hs17 (by norm_num)
  have hS17 : (2548871687/10000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (182213421/500000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (954851893/5000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (3080981983/10000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have e1 := imul_py (-1338129811/10000000000) (-458000381/5000000000) hM hS17 (by norm_num)
  have e2 := imul_nn (26559615691/10000000000) (21445018637/5000000000) hT hI17 (by norm_num)
  have e3 := icmul (-481914861/1000000000) (-1843767181/5000000000) (((17:ℕ)):ℝ) (by positivity) hr17 (by norm_num)
  have hPR : (2040233727/1000000000) ≤ PRe 17 σ t ∧ PRe 17 σ t ≤ (765730043/200000000) := iadd (2040233727/1000000000) (765730043/200000000) (iadd (630537147/250000000) (1311688641/312500000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (8862245149/2500000000) (25365745277/5000000000) hT hS17 (by norm_num)
  have f2 := imul_py (-141412259/1250000000) (-343149899/5000000000) hM hI17 (by norm_num)
  have f3 := icmul (27277522091/10000000000) (7013485983/2500000000) (((17:ℕ)):ℝ) (by positivity) hi17 (by norm_num)
  have hPI : (4040668231/5000000000) ≤ PIm 17 σ t ∧ PIm 17 σ t ≤ (4917053307/2000000000) := isub (4040668231/5000000000) (4917053307/2000000000) (isub (18067640197/5000000000) (25931394313/5000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (81/128) ≤ σ ∧ σ ≤ (41/64) := ⟨h1, h2⟩
  have h2s : (17/64) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (9/32) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (77953391/10000000000) (104090067/10000000000) hM hr17 (by norm_num)
  have u2 := imul_nn (139473529/62500000) (4594542403/2000000000) hT hi17 (by norm_num)
  have hY := iadd (22393718031/10000000000) (11538401041/5000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-3946286963/10000000000) (-3016775081/10000000000) hT hr17 (by norm_num)
  have v2 := imul_py (-302972281/5000000000) (-288319397/5000000000) hM hi17 (by norm_num)
  have hYI := isub (-3369648169/10000000000) (-2410830519/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-1176147461/5000000000) (-2274169921/10000000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-970133213997/5000000000) (-1936519491671/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (36942367553/10000000000) (4894065857/1250000000) hT h2s (by norm_num)
  have g1 := imul_nx (2100288873/500000000) (55002542703/10000000000) hw hr17 (by norm_num)
  have g2 := imul_nn (2963812491/5000000000) (1292215051/2000000000) hwi hi17 (by norm_num)
  have hZ := iadd (23966701221/5000000000) (30731808979/5000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-1109893209/10000000000) (-2504159/31250000) hwi hr17 (by norm_num)
  have g4 := imul_py (-12807558961/400000000) (-155363097687/5000000000) hw hi17 (by norm_num)
  have hZI := isub (61923260433/2000000000) (63877528629/2000000000) g3 g4 (by norm_num)
  have hPR2 : (568681493/625000000) ≤ PRe2 17 σ t ∧ PRe2 17 σ t ≤ (1369546769/500000000) := PRe2_encl 17 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (2701119673/2500000000) ≤ PIm2 17 σ t ∧ PIm2 17 σ t ≤ (13917858161/5000000000) := PIm2_encl 17 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (568681493/625000000)^2 ≤ PRe2 17 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (2701119673/2500000000)^2 ≤ PIm2 17 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 17 σ t (81/128) (41/64) (14255/1024) (1396519/8388608) (568681493/625000000) (2701119673/2500000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp17.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile6 (σ t : ℝ) (h1 : (41/64) ≤ σ) (h2 : σ ≤ (83/128)) (h3 : (3557/256) ≤ t) (h4 : t ≤ (28483/2048)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (3557/256) ≤ t ∧ t ≤ (28483/2048) := ⟨h3, h4⟩
  have hM : (-23/64) ≤ σ - 1 ∧ σ - 1 ≤ (-45/128) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (10703373/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (1345187/2097152) := rpow_mid 2 (by norm_num) rp154 rp155 h1 h2
  have hx2r : (1232762260624206399/128000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (9871455571957117411/1024000000000000000) := imul_nn (1232762260624206399/128000000000000000) (9871455571957117411/1024000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (1755195/524288) (1760197/524288) hx2r (by norm_num)
  have hd2 := dtrig _ (3433/1024) (2501/524288) (by norm_num) hx2
  have hc2r : (-4894160077/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9768232359/10000000000) := cos_encl2 _ (3433/1024) (isub (-4894160077/5000000000) (-9768232359/10000000000) (imul_py (-1955666377/2000000000) (-2444555157/2500000000) pt53.1 hd2.1 (by norm_num)) (imul_nx (-9988269/10000000000) (9988269/10000000000) pt53.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-2140499607/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-25589813/125000000) := sin_encl2 _ (3433/1024) (iadd (-2140499607/10000000000) (-25589813/125000000) (imul_py (-523463559/2500000000) (-2093830411/10000000000) pt53.2 hd2.1 (by norm_num)) (imul_nx (-46645371/10000000000) (46645371/10000000000) pt53.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-4894160077/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-9768232359/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-2140499607/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-25589813/125000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-6278572571/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-77898081/125000000) := imul_px (-6278572571/10000000000) (-77898081/125000000) hp2 hc2 (by norm_num)
  have hi2 : (-1372991679/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-653022083/5000000000) := imul_px (-1372991679/10000000000) (-653022083/5000000000) hp2 hs2 (by norm_num)
  have hS2 : (3721427429/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (47101919/125000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-1372991679/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-653022083/5000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (8228799/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (8299735/16777216) := rpow_mid 3 (by norm_num) rp156 rp157 h1 h2
  have hx3r : (1953881955394576073/128000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (31291773818159098517/2048000000000000000) := imul_nn (1953881955394576073/128000000000000000) (31291773818159098517/2048000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (2829387/1048576) (2844597/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (5541/2048) (7605/1048576) (by norm_num) hx3
  have hc3r : (-9095002023/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9033501447/10000000000) := cos_encl2 _ (5541/2048) (isub (-9095002023/10000000000) (-9033501447/10000000000) (imul_py (-1133046367/1250000000) (-4532066267/5000000000) pt56.1 hd3.1 (by norm_num)) (imul_px (-30631087/10000000000) (30631087/10000000000) pt56.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (4157556341/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (34313197/80000000) := sin_encl2 _ (5541/2048) (iadd (4157556341/10000000000) (34313197/80000000) (imul_nn (4223297443/10000000000) (4223408523/10000000000) pt56.2 hd3.1 (by norm_num)) (imul_nx (-32870551/5000000000) (32870551/5000000000) pt56.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-9095002023/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-9033501447/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (4157556341/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (34313197/80000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-4499322571/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-2215351691/5000000000) := imul_px (-4499322571/10000000000) (-2215351691/5000000000) hp3 hc3 (by norm_num)
  have hi3 : (407835191/2000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (2121854143/10000000000) := imul_nn (407835191/2000000000) (2121854143/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (-388947571/5000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-331274931/5000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (166546069/2500000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (815809977/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (6828439/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (6902801/16777216) := rpow_mid 4 (by norm_num) rp158 rp159 h1 h2
  have hx4r : (2465524521250066803/128000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1974291114390158837/102400000000000000) := imul_nn (2465524521250066803/128000000000000000) (1974291114390158837/102400000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (216079/524288) (225777/524288) hx4r (by norm_num)
  have hd4 := dtrig _ (863/2048) (4849/524288) (by norm_num) hx4
  have hc4r : (9087006103/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (2290763971/2500000000) := cos_encl2 _ (863/2048) (isub (9087006103/10000000000) (2290763971/2500000000) (imul_nn (2281208963/2500000000) (1825045227/2000000000) pt59.1 hd4.1 (by norm_num)) (imul_px (-37829749/10000000000) (37829749/10000000000) pt59.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (4005690857/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4174659367/10000000000) := sin_encl2 _ (863/2048) (iadd (4005690857/10000000000) (4174659367/10000000000) (imul_nn (2045043821/5000000000) (2045131291/5000000000) pt59.2 hd4.1 (by norm_num)) (imul_px (-16879357/2000000000) (16879357/2000000000) pt59.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (9087006103/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (2290763971/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (4005690857/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (4174659367/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (3698472193/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (754007713/2000000000) := imul_nn (3698472193/10000000000) (754007713/2000000000) hp4 hc4 (by norm_num)
  have hi4 : (81517147/500000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (858808841/5000000000) := imul_nn (81517147/500000000) (858808841/5000000000) hp4 hs4 (by norm_num)
  have hS4 : (2920577051/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (3107488703/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (143532951/625000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (2533427659/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (1477139/4194304) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (5983323/16777216) := rpow_mid 5 (by norm_num) rp160 rp161 h1 h2
  have hx5r : (5724770654524775019/256000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (4584162005988582017/204800000000000000) := imul_nn (5724770654524775019/256000000000000000) (4584162005988582017/204800000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (1841731/524288) (1852861/524288) hx5r (by norm_num)
  have hd5 := dtrig _ (451/128) (5565/524288) (by norm_num) hx5
  have hc5r : (-1164917549/1250000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9239712139/10000000000) := cos_encl2 _ (451/128) (isub (-1164917549/1250000000) (-9239712139/10000000000) (imul_py (-2319946911/2500000000) (-9279264887/10000000000) pt62.1 hd5.1 (by norm_num)) (imul_nx (-9888187/2500000000) (9888187/2500000000) pt62.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-1912415071/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-90690539/250000000) := sin_encl2 _ (451/128) (iadd (-1912415071/5000000000) (-90690539/250000000) (imul_py (-3726330809/10000000000) (-3726120893/10000000000) pt62.2 hd5.1 (by norm_num)) (imul_nx (-98499333/10000000000) (98499333/10000000000) pt62.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-1164917549/1250000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-9239712139/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-1912415071/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-90690539/250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-3323592169/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-3254017627/10000000000) := imul_px (-3323592169/10000000000) (-3254017627/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (-1364063869/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-638783131/5000000000) := imul_px (-1364063869/10000000000) (-638783131/5000000000) hp5 hs5 (by norm_num)
  have hS5 : (-201507559/5000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-36632231/2500000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (932463347/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (1255861397/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (5249733/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (5323741/16777216) := rpow_mid 6 (by norm_num) rp162 rp163 h1 h2
  have hx6r : (6373288432040869397/256000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (10206936992409608087/409600000000000000) := imul_nn (6373288432040869397/256000000000000000) (10206936992409608087/409600000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (6339795/1048576) (6364973/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (12407/2048) (12589/1048576) (by norm_num) hx6
  have hc6r : (1944053067/2000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9774557977/10000000000) := cos_encl2 _ (12407/2048) (isub (1944053067/2000000000) (9774557977/10000000000) (imul_nn (2436765099/2500000000) (2436940729/2500000000) pt65.1 hd6.1 (by norm_num)) (imul_nx (-26795061/10000000000) (26795061/10000000000) pt65.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-1174435813/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1057325637/5000000000) := sin_encl2 _ (12407/2048) (iadd (-1174435813/5000000000) (-1057325637/5000000000) (imul_py (-3570947/16000000) (-89267241/400000000) pt65.2 hd6.1 (by norm_num)) (imul_px (-117029751/10000000000) (117029751/10000000000) pt65.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (1944053067/2000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (9774557977/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-1174435813/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-1057325637/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (38019417/125000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (3101659719/10000000000) := imul_nn (38019417/125000000) (3101659719/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (-745343219/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-82711537/1250000000) := imul_px (-745343219/10000000000) (-82711537/1250000000) hp6 hs6 (by norm_num)
  have hS6 : (1319269121/5000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (591026159/2000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (365469/19531250) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (594169101/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (4750359/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (1205783/4194304) := rpow_mid 7 (by norm_num) rp164 rp165 h1 h2
  have hx7r : (6921602400186426103/256000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (13856339693891964633/512000000000000000) := imul_nn (6921602400186426103/256000000000000000) (13856339693891964633/512000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (249631/131072) (253025/131072) hx7r (by norm_num)
  have hd7 := dtrig _ (3927/2048) (1697/131072) (by norm_num) hx7
  have hc7r : (-879894729/2500000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-818939583/2500000000) := cos_encl2 _ (3927/2048) (isub (-879894729/2500000000) (-818939583/2500000000) (imul_py (-424726377/1250000000) (-424690779/1250000000) pt68.1 hd7.1 (by norm_num)) (imul_px (-1217679/100000000) (1217679/100000000) pt68.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (468013273/500000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (9449037211/10000000000) := sin_encl2 _ (3927/2048) (iadd (468013273/500000000) (9449037211/10000000000) (imul_nn (23510643/25000000) (9405045471/10000000000) pt68.2 hd7.1 (by norm_num)) (imul_nx (-2199587/500000000) (2199587/500000000) pt68.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-879894729/2500000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-818939583/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (468013273/500000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (9449037211/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-126476539/1250000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-18550191/200000000) := imul_px (-126476539/1250000000) (-18550191/200000000) hp7 hc7 (by norm_num)
  have hi7 : (530059591/2000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (679104831/2500000000) := imul_nn (530059591/2000000000) (679104831/2500000000) hp7 hs7 (by norm_num)
  have hS7 : (162672593/1000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (405524249/2000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (2837418083/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (132423537/400000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (4356345/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (4427699/16777216) := rpow_mid 8 (by norm_num) rp166 rp167 h1 h2
  have hx8r : (7396573563751850857/256000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (59228733431692147141/2048000000000000000) := imul_nn (7396573563751850857/256000000000000000) (59228733431692147141/2048000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (3942773/1048576) (3971723/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (7729/2048) (14475/1048576) (by norm_num) hx8
  have hc8r : (-4074047869/5000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3992075441/5000000000) := cos_encl2 _ (7729/2048) (isub (-4074047869/5000000000) (-3992075441/5000000000) (imul_py (-2016626901/2500000000) (-1008217377/1250000000) pt71.1 hd8.1 (by norm_num)) (imul_nx (-40794067/5000000000) (40794067/5000000000) pt71.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-6021637427/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2899183557/5000000000) := sin_encl2 _ (7729/2048) (iadd (-6021637427/10000000000) (-2899183557/5000000000) (imul_py (-5910283841/10000000000) (-59097207/100000000) pt71.2 hd8.1 (by norm_num)) (imul_nx (-55676793/5000000000) (55676793/5000000000) pt71.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-4074047869/5000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-3992075441/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-6021637427/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-2899183557/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-1075187783/5000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-2073151813/10000000000) := imul_px (-1075187783/5000000000) (-2073151813/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (-1589178921/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-301118941/2000000000) := imul_px (-1589178921/10000000000) (-301118941/2000000000) hp8 hs8 (by norm_num)
  have hS8 : (-130912409/2500000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-5691321/1250000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (624119581/5000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (45124843/250000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (4036017/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (2052951/8388608) := rpow_mid 9 (by norm_num) rp168 rp169 h1 h2
  have hx9r : (1953881955395401297/64000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (62583547636292932613/2048000000000000000) := imul_nn (1953881955395401297/64000000000000000) (62583547636292932613/2048000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (5658775/1048576) (5689193/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (5541/1024) (15209/1048576) (by norm_num) hx9
  have hc9r : (6320834143/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (6543617401/10000000000) := cos_encl2 _ (5541/1024) (isub (6320834143/10000000000) (6543617401/10000000000) (imul_nn (6431887453/10000000000) (6432564091/10000000000) pt74.1 hd9.1 (by norm_num)) (imul_nx (-11105331/1000000000) (11105331/1000000000) pt74.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-1549961797/2000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1512480443/2000000000) := sin_encl2 _ (5541/1024) (iadd (-1549961797/2000000000) (-1512480443/2000000000) (imul_py (-1914127073/2500000000) (-1913925727/2500000000) pt74.2 hd9.1 (by norm_num)) (imul_px (-93300693/10000000000) (93300693/10000000000) pt74.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (6320834143/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (6543617401/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-1549961797/2000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-1512480443/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (760286869/5000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (40035623/250000000) := imul_nn (760286869/5000000000) (40035623/250000000) hp9 hc9 (by norm_num)
  have hi9 : (-1896617187/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-227406501/1250000000) := imul_px (-1896617187/10000000000) (-227406501/1250000000) hp9 hs9 (by norm_num)
  have hS9 : (498462051/5000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (97243397/625000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-25935121/400000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-891143/625000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (1884743/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (3837913/16777216) := rpow_mid 10 (by norm_num) rp170 rp171 h1 h2
  have hx10r : (819029517577649227/25600000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (32792265601887409527/1024000000000000000) := imul_nn (819029517577649227/25600000000000000) (32792265601887409527/1024000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (302729/524288) (318839/524288) hx10r (by norm_num)
  have hd10 := dtrig _ (607/1024) (8055/524288) (by norm_num) hx10
  have hc10r : (2051783581/2500000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (4189887933/5000000000) := cos_encl2 _ (607/1024) (isub (2051783581/2500000000) (4189887933/5000000000) (imul_nn (4146482831/5000000000) (518371533/625000000) pt77.1 hd10.1 (by norm_num)) (imul_px (-42915669/5000000000) (42915669/5000000000) pt77.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (2729274729/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (5714060043/10000000000) := sin_encl2 _ (607/1024) (iadd (2729274729/5000000000) (5714060043/10000000000) (imul_nn (2792987539/5000000000) (5586634423/10000000000) pt77.2 hd10.1 (by norm_num)) (imul_px (-6371281/500000000) (6371281/500000000) pt77.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (2051783581/2500000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (4189887933/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (2729274729/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (5714060043/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (921984849/5000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (479234021/2500000000) := imul_nn (921984849/5000000000) (479234021/2500000000) hp10 hc10 (by norm_num)
  have hi10 : (245284149/2000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (653566877/5000000000) := imul_nn (245284149/2000000000) (653566877/5000000000) hp10 hs10 (by norm_num)
  have hS10 : (14204469/50000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (868207609/2500000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (3612767/62500000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (646437733/5000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1771787/8388608) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (3610589/16777216) := rpow_mid 11 (by norm_num) rp172 rp173 h1 h2
  have hx11r : (4264656742670236369/128000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (68299251055141408029/2048000000000000000) := imul_nn (4264656742670236369/128000000000000000) (68299251055141408029/2048000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (1994011/1048576) (2027237/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (3927/2048) (16613/1048576) (by norm_num) hx11
  have hc11r : (-3546818833/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-12993507/40000000) := cos_encl2 _ (3927/2048) (isub (-3546818833/10000000000) (-12993507/40000000) (imul_py (-424726377/1250000000) (-3397384567/10000000000) pt68.1 hd11.1 (by norm_num)) (imul_px (-149007817/10000000000) (149007817/10000000000) pt68.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (374001289/400000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (9458878321/10000000000) := sin_encl2 _ (3927/2048) (iadd (374001289/400000000) (9458878321/10000000000) (imul_nn (376154603/400000000) (9405045471/10000000000) pt68.2 hd11.1 (by norm_num)) (imul_nx (-1076657/200000000) (1076657/200000000) pt68.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-3546818833/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-12993507/40000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (374001289/400000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (9458878321/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-47706459/625000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-686100923/10000000000) := imul_px (-47706459/625000000) (-686100923/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (987426373/5000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (1017812551/5000000000) := imul_nn (987426373/5000000000) (1017812551/5000000000) hp11 hs11 (by norm_num)
  have hS11 : (259698807/1250000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (2786729513/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (1276447733/5000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (416062571/1250000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (418647/2097152) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (3414835/16777216) := rpow_mid 12 (by norm_num) rp174 rp175 h1 h2
  have hx12r : (8838812953292583091/256000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (70777596105937039319/2048000000000000000) := imul_nn (8838812953292583091/256000000000000000) (70777596105937039319/2048000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (1630773/524288) (1648075/524288) hx12r (by norm_num)
  have hd12 := dtrig _ (1601/512) (8651/524288) (by norm_num) hx12
  have hc12r : (-10001343947/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9995151751/10000000000) := cos_encl2 _ (1601/512) (isub (-10001343947/10000000000) (-9995151751/10000000000) (imul_py (-9998928441/10000000000) (-9997567257/10000000000) pt82.1 hd12.1 (by norm_num)) (imul_px (-1207753/5000000000) (1207753/5000000000) pt82.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-9308461/5000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (155688553/5000000000) := sin_encl2 _ (1601/512) (iadd (-9308461/5000000000) (155688553/5000000000) (imul_nn (146370127/10000000000) (146390057/10000000000) pt82.2 hd12.1 (by norm_num)) (imul_nx (-164987049/10000000000) (164987049/10000000000) pt82.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-10001343947/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-9995151751/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-9308461/5000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (155688553/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-2035673819/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-997648309/5000000000) := imul_px (-2035673819/10000000000) (-997648309/5000000000) hp12 hc12 (by norm_num)
  have hi12 : (-3789289/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (12675541/2000000000) := imul_px (-3789289/10000000000) (12675541/2000000000) hp12 hs12 (by norm_num)
  have hS12 : (41916637/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (158286579/2000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (2549106177/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (3391878273/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (3179779/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (3244145/16777216) := rpow_mid 13 (by norm_num) rp176 rp177 h1 h2
  have hx13r : (9123524864487350643/256000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (7305745254860239369/204800000000000000) := imul_nn (9123524864487350643/256000000000000000) (7305745254860239369/204800000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (1106989/262144) (1115859/262144) hx13r (by norm_num)
  have hd13 := dtrig _ (8683/2048) (4435/262144) (by norm_num) hx13
  have hc13r : (-2351522137/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1100281129/2500000000) := cos_encl2 _ (8683/2048) (isub (-2351522137/5000000000) (-1100281129/2500000000) (imul_py (-4552410149/10000000000) (-4551758641/10000000000) pt85.1 hd13.1 (by norm_num)) (imul_nx (-1205073/80000000) (1205073/80000000) pt85.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-4490350497/5000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8825389753/10000000000) := sin_encl2 _ (8683/2048) (iadd (-4490350497/5000000000) (-8825389753/10000000000) (imul_py (-1112960311/1250000000) (-8902408259/10000000000) pt85.2 hd13.1 (by norm_num)) (imul_nx (-38509253/5000000000) (38509253/5000000000) pt85.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-2351522137/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-1100281129/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-4490350497/5000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-8825389753/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-454704689/5000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-834143359/10000000000) := imul_px (-454704689/5000000000) (-834143359/10000000000) hp13 hc13 (by norm_num)
  have hi13 : (-86828161/500000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-1672672569/10000000000) := imul_px (-86828161/500000000) (-1672672569/10000000000) hp13 hs13 (by norm_num)
  have hS13 : (-867492741/10000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-667351/156250000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (812542957/10000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (214900713/1250000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (1515295/8388608) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (3093727/16777216) := rpow_mid 14 (by norm_num) rp178 rp179 h1 h2
  have hx14r : (117339086517976703/3200000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (9396033739932107177/256000000000000000) := imul_nn (117339086517976703/3200000000000000) (9396033739932107177/256000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (5507681/1048576) (5544351/1048576) hx14r (by norm_num)
  have hd14 := dtrig _ (10793/2048) (18335/1048576) (by norm_num) hx14
  have hc14r : (321412211/625000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (5440139267/10000000000) := cos_encl2 _ (10793/2048) (isub (321412211/625000000) (5440139267/10000000000) (imul_nn (1058192567/2000000000) (165367869/312500000) pt88.1 hd14.1 (by norm_num)) (imul_nx (-148367459/10000000000) (148367459/10000000000) pt88.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-4288821703/5000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-524455403/625000000) := sin_encl2 _ (10793/2048) (iadd (-4288821703/5000000000) (-524455403/625000000) (imul_py (-4242556751/5000000000) (-265119261/312500000) pt88.2 hd14.1 (by norm_num)) (imul_px (-5783119/625000000) (5783119/625000000) pt88.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (321412211/625000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (5440139267/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-4288821703/5000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-524455403/625000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (928944237/10000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (200632879/2000000000) := imul_nn (928944237/10000000000) (200632879/2000000000) hp14 hc14 (by norm_num)
  have hi14 : (-395430431/2500000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-1515778827/10000000000) := imul_px (-395430431/2500000000) (-1515778827/10000000000) hp14 hs14 (by norm_num)
  have hS14 : (7681437/1250000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (960453931/10000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-769178767/10000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (203426877/10000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (724499/4194304) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (2959967/16777216) := rpow_mid 15 (by norm_num) rp180 rp181 h1 h2
  have hx15r : (9632534565317220947/256000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (301302319836014497/8000000000000000) := imul_nn (9632534565317220947/256000000000000000) (301302319836014497/8000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 5 (3256425/524288) (3275159/524288) hx15r (by norm_num)
  have hd15 := dtrig _ (12757/2048) (9367/524288) (by norm_num) hx15
  have hc15r : (997405643/1000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (9995000857/10000000000) := cos_encl2 _ (12757/2048) (isub (997405643/1000000000) (9995000857/10000000000) (imul_nn (9983731817/10000000000) (998532547/1000000000) pt91.1 hd15.1 (by norm_num)) (imul_nx (-9675387/10000000000) (9675387/10000000000) pt91.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (-1151917/16000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-363063353/10000000000) := sin_encl2 _ (12757/2048) (iadd (-1151917/16000000) (-363063353/10000000000) (imul_py (-108309791/2000000000) (-541462523/10000000000) pt91.2 hd15.1 (by norm_num)) (imul_px (-17839917/1000000000) (17839917/1000000000) pt91.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (997405643/1000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (9995000857/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (-1151917/16000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (-363063353/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (430714721/2500000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (1763395829/10000000000) := imul_nn (430714721/2500000000) (1763395829/10000000000) hp15 hc15 (by norm_num)
  have hi15 : (-127018851/10000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (-62713393/10000000000) := imul_px (-127018851/10000000000) (-62713393/10000000000) hp15 hs15 (by norm_num)
  have hS15 : (89215519/500000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (17024061/62500000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-448098809/5000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (35178371/2500000000) := SI_step 14 hI14 hi15 (by norm_num)
  have e1 := imul_py (-244720877/2500000000) (-627296617/10000000000) hM hS15 (by norm_num)
  have e2 := imul_px (-2492812183/2000000000) (1957003011/10000000000) hT hI15 (by norm_num)
  have e3 := icmul (1292144163/500000000) (5290187487/2000000000) (((15:ℕ)):ℝ) (by positivity) hr15 (by norm_num)
  have hPR : (12399938837/10000000000) ≤ PRe 15 σ t ∧ PRe 15 σ t ≤ (27780643829/10000000000) := iadd (12399938837/10000000000) (27780643829/10000000000) (iadd (-13442944423/10000000000) (664853197/5000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (12396078167/5000000000) (1894126287/500000000) hT hS15 (by norm_num)
  have f2 := imul_nx (-50568909/10000000000) (322071019/10000000000) hM hI15 (by norm_num)
  have f3 := icmul (-381056553/2000000000) (-188140179/2000000000) (((15:ℕ)):ℝ) (by positivity) hi15 (by norm_num)
  have hPI : (2541078621/1000000000) ≤ PIm 15 σ t ∧ PIm 15 σ t ≤ (19919188707/5000000000) := isub (2541078621/1000000000) (19919188707/5000000000) (isub (4894017063/2000000000) (37933094649/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (41/64) ≤ σ ∧ σ ≤ (83/128) := ⟨h1, h2⟩
  have h2s : (9/32) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (19/64) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-633720377/10000000000) (-18927893/312500000) hM hr15 (by norm_num)
  have u2 := imul_px (-44163549/250000000) (-435686599/5000000000) hT hi15 (by norm_num)
  have hY := iadd (-2400262337/10000000000) (-738532887/5000000000) u1 u2 (by norm_num)
  have v1 := imul_nn (23938316603/10000000000) (24524806347/10000000000) hT hr15 (by norm_num)
  have v2 := imul_nx (22047677/10000000000) (228237/50000000) hM hi15 (by norm_num)
  have hYI := isub (23892669203/10000000000) (2450275867/1000000000) v1 v2 (by norm_num)
  have hm := imul_py (-1165161133/5000000000) (-450439453/2000000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-1936575644017/10000000000) (-1932832183837/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (1953918457/500000000) (41288528443/10000000000) hT h2s (by norm_num)
  have g1 := imul_py (-341494941321/10000000000) (-2081248187/62500000) hw hr15 (by norm_num)
  have g2 := imul_px (-104888429/2000000000) (-15317107/625000000) hwi hi15 (by norm_num)
  have hZ := iadd (-171009691733/5000000000) (-20827798977/625000000) g1 g2 (by norm_num)
  have g3 := imul_nn (841581443/1250000000) (1456160377/2000000000) hwi hr15 (by norm_num)
  have g4 := imul_nx (6060723217/5000000000) (12299080659/5000000000) hw hi15 (by norm_num)
  have hZI := isub (-8932754887/5000000000) (-4840644549/10000000000) g3 g4 (by norm_num)
  have hPR2 : (5619182019/5000000000) ≤ PRe2 15 σ t ∧ PRe2 15 σ t ≤ (27129415089/10000000000) := PRe2_encl 15 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (6530077021/5000000000) ≤ PIm2 15 σ t ∧ PIm2 15 σ t ≤ (3483143793/1250000000) := PIm2_encl 15 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (5619182019/5000000000)^2 ≤ PRe2 15 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (6530077021/5000000000)^2 ≤ PIm2 15 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 15 σ t (41/64) (83/128) (28483/2048) (2959967/16777216) (5619182019/5000000000) (6530077021/5000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp15.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile7 (σ t : ℝ) (h1 : (83/128) ≤ σ) (h2 : σ ≤ (21/32)) (h3 : (3557/256) ≤ t) (h4 : t ≤ (28483/2048)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (3557/256) ≤ t ∧ t ≤ (28483/2048) := ⟨h3, h4⟩
  have hM : (-45/128) ≤ σ - 1 ∧ σ - 1 ≤ (-11/32) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (10645569/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5351689/8388608) := rpow_mid 2 (by norm_num) rp182 rp183 h1 h2
  have hx2r : (1232762260624206399/128000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (9871455571957117411/1024000000000000000) := imul_nn (1232762260624206399/128000000000000000) (9871455571957117411/1024000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (1755195/524288) (1760197/524288) hx2r (by norm_num)
  have hd2 := dtrig _ (3433/1024) (2501/524288) (by norm_num) hx2
  have hc2r : (-4894160077/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9768232359/10000000000) := cos_encl2 _ (3433/1024) (isub (-4894160077/5000000000) (-9768232359/10000000000) (imul_py (-1955666377/2000000000) (-2444555157/2500000000) pt53.1 hd2.1 (by norm_num)) (imul_nx (-9988269/10000000000) (9988269/10000000000) pt53.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-2140499607/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-25589813/125000000) := sin_encl2 _ (3433/1024) (iadd (-2140499607/10000000000) (-25589813/125000000) (imul_py (-523463559/2500000000) (-2093830411/10000000000) pt53.2 hd2.1 (by norm_num)) (imul_nx (-46645371/10000000000) (46645371/10000000000) pt53.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-4894160077/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-9768232359/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-2140499607/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-25589813/125000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-780583103/1250000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-6198191141/10000000000) := imul_px (-780583103/1250000000) (-6198191141/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (-1365576769/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-1298990821/10000000000) := imul_px (-1365576769/10000000000) (-1298990821/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (469416897/1250000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (3801808859/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-1365576769/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-1298990821/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (4079237/8388608) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (2057201/4194304) := rpow_mid 3 (by norm_num) rp184 rp185 h1 h2
  have hx3r : (1953881955394576073/128000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (31291773818159098517/2048000000000000000) := imul_nn (1953881955394576073/128000000000000000) (31291773818159098517/2048000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (2829387/1048576) (2844597/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (5541/2048) (7605/1048576) (by norm_num) hx3
  have hc3r : (-9095002023/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9033501447/10000000000) := cos_encl2 _ (5541/2048) (isub (-9095002023/10000000000) (-9033501447/10000000000) (imul_py (-1133046367/1250000000) (-4532066267/5000000000) pt56.1 hd3.1 (by norm_num)) (imul_px (-30631087/10000000000) (30631087/10000000000) pt56.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (4157556341/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (34313197/80000000) := sin_encl2 _ (5541/2048) (iadd (4157556341/10000000000) (34313197/80000000) (imul_nn (4223297443/10000000000) (4223408523/10000000000) pt56.2 hd3.1 (by norm_num)) (imul_nx (-32870551/5000000000) (32870551/5000000000) pt56.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-9095002023/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-9033501447/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (4157556341/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (34313197/80000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-2230435283/5000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-1098209421/2500000000) := imul_px (-2230435283/5000000000) (-1098209421/2500000000) hp3 hc3 (by norm_num)
  have hi3 : (101087437/500000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (2103720403/10000000000) := imul_nn (101087437/500000000) (2103720403/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (-70553539/1000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-23641153/400000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (656171971/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (402364791/5000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (1688721/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (1707111/4194304) := rpow_mid 4 (by norm_num) rp186 rp187 h1 h2
  have hx4r : (2465524521250066803/128000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1974291114390158837/102400000000000000) := imul_nn (2465524521250066803/128000000000000000) (1974291114390158837/102400000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (216079/524288) (225777/524288) hx4r (by norm_num)
  have hd4 := dtrig _ (863/2048) (4849/524288) (by norm_num) hx4
  have hc4r : (9087006103/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (2290763971/2500000000) := cos_encl2 _ (863/2048) (isub (9087006103/10000000000) (2290763971/2500000000) (imul_nn (2281208963/2500000000) (1825045227/2000000000) pt59.1 hd4.1 (by norm_num)) (imul_px (-37829749/10000000000) (37829749/10000000000) pt59.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (4005690857/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4174659367/10000000000) := sin_encl2 _ (863/2048) (iadd (4005690857/10000000000) (4174659367/10000000000) (imul_nn (2045043821/5000000000) (2045131291/5000000000) pt59.2 hd4.1 (by norm_num)) (imul_px (-16879357/2000000000) (16879357/2000000000) pt59.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (9087006103/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (2290763971/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (4005690857/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (4174659367/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (3658632763/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (1864713847/5000000000) := imul_nn (3658632763/10000000000) (1864713847/5000000000) hp4 hc4 (by norm_num)
  have hi4 : (201597639/1250000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (849557749/5000000000) := imul_nn (201597639/1250000000) (849557749/5000000000) hp4 hs4 (by norm_num)
  have hS4 : (2953097373/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (3138398869/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (2268953083/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (62596127/250000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (729341/2097152) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (5908561/16777216) := rpow_mid 5 (by norm_num) rp188 rp189 h1 h2
  have hx5r : (5724770654524775019/256000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (4584162005988582017/204800000000000000) := imul_nn (5724770654524775019/256000000000000000) (4584162005988582017/204800000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (1841731/524288) (1852861/524288) hx5r (by norm_num)
  have hd5 := dtrig _ (451/128) (5565/524288) (by norm_num) hx5
  have hc5r : (-1164917549/1250000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9239712139/10000000000) := cos_encl2 _ (451/128) (isub (-1164917549/1250000000) (-9239712139/10000000000) (imul_py (-2319946911/2500000000) (-9279264887/10000000000) pt62.1 hd5.1 (by norm_num)) (imul_nx (-9888187/2500000000) (9888187/2500000000) pt62.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-1912415071/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-90690539/250000000) := sin_encl2 _ (451/128) (iadd (-1912415071/5000000000) (-90690539/250000000) (imul_py (-3726330809/10000000000) (-3726120893/10000000000) pt62.2 hd5.1 (by norm_num)) (imul_nx (-98499333/10000000000) (98499333/10000000000) pt62.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-1164917549/1250000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-9239712139/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-1912415071/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-90690539/250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-131282547/400000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-64267167/200000000) := imul_px (-131282547/400000000) (-64267167/200000000) hp5 hc5 (by norm_num)
  have hi5 : (-269403961/2000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-1261602943/10000000000) := imul_px (-269403961/2000000000) (-1261602943/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (-164483151/5000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-74959481/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (460966639/5000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (1242242137/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (5176759/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (2624869/8388608) := rpow_mid 6 (by norm_num) rp190 rp191 h1 h2
  have hx6r : (6373288432040869397/256000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (10206936992409608087/409600000000000000) := imul_nn (6373288432040869397/256000000000000000) (10206936992409608087/409600000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (6339795/1048576) (6364973/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (12407/2048) (12589/1048576) (by norm_num) hx6
  have hc6r : (1944053067/2000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9774557977/10000000000) := cos_encl2 _ (12407/2048) (isub (1944053067/2000000000) (9774557977/10000000000) (imul_nn (2436765099/2500000000) (2436940729/2500000000) pt65.1 hd6.1 (by norm_num)) (imul_nx (-26795061/10000000000) (26795061/10000000000) pt65.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-1174435813/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1057325637/5000000000) := sin_encl2 _ (12407/2048) (iadd (-1174435813/5000000000) (-1057325637/5000000000) (imul_py (-3570947/16000000) (-89267241/400000000) pt65.2 hd6.1 (by norm_num)) (imul_px (-117029751/10000000000) (117029751/10000000000) pt65.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (1944053067/2000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (9774557977/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-1174435813/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-1057325637/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (2999274197/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (3058544901/10000000000) := imul_nn (2999274197/10000000000) (3058544901/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (-734982529/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-652494431/10000000000) := imul_px (-734982529/10000000000) (-652494431/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (534061579/2000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (149179271/500000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (186950749/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (294873853/5000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (146209/524288) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (1187591/4194304) := rpow_mid 7 (by norm_num) rp192 rp193 h1 h2
  have hx7r : (6921602400186426103/256000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (13856339693891964633/512000000000000000) := imul_nn (6921602400186426103/256000000000000000) (13856339693891964633/512000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (249631/131072) (253025/131072) hx7r (by norm_num)
  have hd7 := dtrig _ (3927/2048) (1697/131072) (by norm_num) hx7
  have hc7r : (-879894729/2500000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-818939583/2500000000) := cos_encl2 _ (3927/2048) (isub (-879894729/2500000000) (-818939583/2500000000) (imul_py (-424726377/1250000000) (-424690779/1250000000) pt68.1 hd7.1 (by norm_num)) (imul_px (-1217679/100000000) (1217679/100000000) pt68.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (468013273/500000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (9449037211/10000000000) := sin_encl2 _ (3927/2048) (iadd (468013273/500000000) (9449037211/10000000000) (imul_nn (23510643/25000000) (9405045471/10000000000) pt68.2 hd7.1 (by norm_num)) (imul_nx (-2199587/500000000) (2199587/500000000) pt68.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-879894729/2500000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-818939583/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (468013273/500000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (9449037211/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-249136701/2500000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-456757879/5000000000) := imul_px (-249136701/2500000000) (-456757879/5000000000) hp7 hc7 (by norm_num)
  have hi7 : (326288951/1250000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (2675435913/10000000000) := imul_nn (326288951/1250000000) (2675435913/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (1673761091/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (1035034831/5000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (2797262357/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (3265183619/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (4286145/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (2178175/8388608) := rpow_mid 8 (by norm_num) rp194 rp195 h1 h2
  have hx8r : (7396573563751850857/256000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (59228733431692147141/2048000000000000000) := imul_nn (7396573563751850857/256000000000000000) (59228733431692147141/2048000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (3942773/1048576) (3971723/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (7729/2048) (14475/1048576) (by norm_num) hx8
  have hc8r : (-4074047869/5000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3992075441/5000000000) := cos_encl2 _ (7729/2048) (isub (-4074047869/5000000000) (-3992075441/5000000000) (imul_py (-2016626901/2500000000) (-1008217377/1250000000) pt71.1 hd8.1 (by norm_num)) (imul_nx (-40794067/5000000000) (40794067/5000000000) pt71.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-6021637427/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2899183557/5000000000) := sin_encl2 _ (7729/2048) (iadd (-6021637427/10000000000) (-2899183557/5000000000) (imul_py (-5910283841/10000000000) (-59097207/100000000) pt71.2 hd8.1 (by norm_num)) (imul_nx (-55676793/5000000000) (55676793/5000000000) pt71.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-4074047869/5000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-3992075441/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-6021637427/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-2899183557/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-2115723901/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-2039744161/10000000000) := imul_px (-2115723901/10000000000) (-2039744161/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (-97723157/625000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-148133291/1000000000) := imul_px (-97723157/625000000) (-148133291/1000000000) hp8 hs8 (by norm_num)
  have hS8 : (-44196281/1000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (30325501/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (246738369/2000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (1783850709/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (3967327/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (2018011/8388608) := rpow_mid 9 (by norm_num) rp196 rp197 h1 h2
  have hx9r : (1953881955395401297/64000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (62583547636292932613/2048000000000000000) := imul_nn (1953881955395401297/64000000000000000) (62583547636292932613/2048000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (5658775/1048576) (5689193/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (5541/1024) (15209/1048576) (by norm_num) hx9
  have hc9r : (6320834143/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (6543617401/10000000000) := cos_encl2 _ (5541/1024) (isub (6320834143/10000000000) (6543617401/10000000000) (imul_nn (6431887453/10000000000) (6432564091/10000000000) pt74.1 hd9.1 (by norm_num)) (imul_nx (-11105331/1000000000) (11105331/1000000000) pt74.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-1549961797/2000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1512480443/2000000000) := sin_encl2 _ (5541/1024) (iadd (-1549961797/2000000000) (-1512480443/2000000000) (imul_py (-1914127073/2500000000) (-1913925727/2500000000) pt74.2 hd9.1 (by norm_num)) (imul_px (-93300693/10000000000) (93300693/10000000000) pt74.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (6320834143/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (6543617401/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-1549961797/2000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-1512480443/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (1494694707/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (196771203/1250000000) := imul_nn (1494694707/10000000000) (196771203/1250000000) hp9 hc9 (by norm_num)
  have hi9 : (-372867579/2000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-357657939/2000000000) := imul_px (-372867579/2000000000) (-357657939/2000000000) hp9 hs9 (by norm_num)
  have hS9 : (1052731897/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (12835961/80000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-12612921/200000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-2219493/5000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (3702283/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (3769491/16777216) := rpow_mid 10 (by norm_num) rp198 rp199 h1 h2
  have hx10r : (819029517577649227/25600000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (32792265601887409527/1024000000000000000) := imul_nn (819029517577649227/25600000000000000) (32792265601887409527/1024000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (302729/524288) (318839/524288) hx10r (by norm_num)
  have hd10 := dtrig _ (607/1024) (8055/524288) (by norm_num) hx10
  have hc10r : (2051783581/2500000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (4189887933/5000000000) := cos_encl2 _ (607/1024) (isub (2051783581/2500000000) (4189887933/5000000000) (imul_nn (4146482831/5000000000) (518371533/625000000) pt77.1 hd10.1 (by norm_num)) (imul_px (-42915669/5000000000) (42915669/5000000000) pt77.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (2729274729/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (5714060043/10000000000) := sin_encl2 _ (607/1024) (iadd (2729274729/5000000000) (5714060043/10000000000) (imul_nn (2792987539/5000000000) (5586634423/10000000000) pt77.2 hd10.1 (by norm_num)) (imul_px (-6371281/500000000) (6371281/500000000) pt77.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (2051783581/2500000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (4189887933/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (2729274729/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (5714060043/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (1811095111/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (117672569/625000000) := imul_nn (1811095111/10000000000) (117672569/625000000) hp10 hc10 (by norm_num)
  have hi10 : (15056949/125000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (32095757/250000000) := imul_nn (15056949/125000000) (32095757/250000000) hp10 hs10 (by norm_num)
  have hS10 : (44747297/156250000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (3487256229/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (57390987/1000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (639695647/5000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (217363/1048576) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (3543579/16777216) := rpow_mid 11 (by norm_num) rp200 rp201 h1 h2
  have hx11r : (4264656742670236369/128000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (68299251055141408029/2048000000000000000) := imul_nn (4264656742670236369/128000000000000000) (68299251055141408029/2048000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (1994011/1048576) (2027237/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (3927/2048) (16613/1048576) (by norm_num) hx11
  have hc11r : (-3546818833/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-12993507/40000000) := cos_encl2 _ (3927/2048) (isub (-3546818833/10000000000) (-12993507/40000000) (imul_py (-424726377/1250000000) (-3397384567/10000000000) pt68.1 hd11.1 (by norm_num)) (imul_px (-149007817/10000000000) (149007817/10000000000) pt68.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (374001289/400000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (9458878321/10000000000) := sin_encl2 _ (3927/2048) (iadd (374001289/400000000) (9458878321/10000000000) (imul_nn (376154603/400000000) (9405045471/10000000000) pt68.2 hd11.1 (by norm_num)) (imul_nx (-1076657/200000000) (1076657/200000000) pt68.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-3546818833/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-12993507/40000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (374001289/400000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (9458878321/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-749136969/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-673367419/10000000000) := imul_px (-749136969/10000000000) (-673367419/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (969100501/5000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (1997845327/10000000000) := imul_nn (969100501/5000000000) (1997845327/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (2114690039/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (281388881/1000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (314013859/1250000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (3277236621/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (205299/1048576) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (3349181/16777216) := rpow_mid 12 (by norm_num) rp202 rp203 h1 h2
  have hx12r : (8838812953292583091/256000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (70777596105937039319/2048000000000000000) := imul_nn (8838812953292583091/256000000000000000) (70777596105937039319/2048000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (1630773/524288) (1648075/524288) hx12r (by norm_num)
  have hd12 := dtrig _ (1601/512) (8651/524288) (by norm_num) hx12
  have hc12r : (-10001343947/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9995151751/10000000000) := cos_encl2 _ (1601/512) (isub (-10001343947/10000000000) (-9995151751/10000000000) (imul_py (-9998928441/10000000000) (-9997567257/10000000000) pt82.1 hd12.1 (by norm_num)) (imul_px (-1207753/5000000000) (1207753/5000000000) pt82.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-9308461/5000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (155688553/5000000000) := sin_encl2 _ (1601/512) (iadd (-9308461/5000000000) (155688553/5000000000) (imul_nn (146370127/10000000000) (146390057/10000000000) pt82.2 hd12.1 (by norm_num)) (imul_nx (-164987049/10000000000) (164987049/10000000000) pt82.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-10001343947/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-9995151751/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-9308461/5000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (155688553/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-998267863/5000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-489233651/2500000000) := imul_px (-998267863/5000000000) (-489233651/2500000000) hp12 hc12 (by norm_num)
  have hi12 : (-929109/2500000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (31079599/5000000000) := imul_px (-929109/2500000000) (31079599/5000000000) hp12 hs12 (by norm_num)
  have hS12 : (118154313/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (428477103/5000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (627098609/2500000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (3339395819/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (1558347/8388608) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (397473/2097152) := rpow_mid 13 (by norm_num) rp204 rp205 h1 h2
  have hx13r : (9123524864487350643/256000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (7305745254860239369/204800000000000000) := imul_nn (9123524864487350643/256000000000000000) (7305745254860239369/204800000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (1106989/262144) (1115859/262144) hx13r (by norm_num)
  have hd13 := dtrig _ (8683/2048) (4435/262144) (by norm_num) hx13
  have hc13r : (-2351522137/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1100281129/2500000000) := cos_encl2 _ (8683/2048) (isub (-2351522137/5000000000) (-1100281129/2500000000) (imul_py (-4552410149/10000000000) (-4551758641/10000000000) pt85.1 hd13.1 (by norm_num)) (imul_nx (-1205073/80000000) (1205073/80000000) pt85.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-4490350497/5000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8825389753/10000000000) := sin_encl2 _ (8683/2048) (iadd (-4490350497/5000000000) (-8825389753/10000000000) (imul_py (-1112960311/1250000000) (-8902408259/10000000000) pt85.2 hd13.1 (by norm_num)) (imul_nx (-38509253/5000000000) (38509253/5000000000) pt85.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-2351522137/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-1100281129/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-4490350497/5000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-8825389753/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-222841873/2500000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-817594431/10000000000) := imul_px (-222841873/2500000000) (-817594431/10000000000) hp13 hc13 (by norm_num)
  have hi13 : (-425527831/2500000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-1639487701/10000000000) := imul_px (-425527831/2500000000) (-1639487701/10000000000) hp13 hs13 (by norm_num)
  have hS13 : (-773213179/10000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (1574391/400000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (100785389/1250000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (849954059/5000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (1484373/8388608) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (3030595/16777216) := rpow_mid 14 (by norm_num) rp206 rp207 h1 h2
  have hx14r : (117339086517976703/3200000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (9396033739932107177/256000000000000000) := imul_nn (117339086517976703/3200000000000000) (9396033739932107177/256000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (5507681/1048576) (5544351/1048576) hx14r (by norm_num)
  have hd14 := dtrig _ (10793/2048) (18335/1048576) (by norm_num) hx14
  have hc14r : (321412211/625000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (5440139267/10000000000) := cos_encl2 _ (10793/2048) (isub (321412211/625000000) (5440139267/10000000000) (imul_nn (1058192567/2000000000) (165367869/312500000) pt88.1 hd14.1 (by norm_num)) (imul_nx (-148367459/10000000000) (148367459/10000000000) pt88.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-4288821703/5000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-524455403/625000000) := sin_encl2 _ (10793/2048) (iadd (-4288821703/5000000000) (-524455403/625000000) (imul_py (-4242556751/5000000000) (-265119261/312500000) pt88.2 hd14.1 (by norm_num)) (imul_px (-5783119/625000000) (5783119/625000000) pt88.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (321412211/625000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (5440139267/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-4288821703/5000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-524455403/625000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (181997531/2000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (491346683/5000000000) := imul_nn (181997531/2000000000) (491346683/5000000000) hp14 hc14 (by norm_num)
  have hi14 : (-1549444391/10000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-742423477/5000000000) := imul_px (-1549444391/10000000000) (-742423477/5000000000) hp14 hs14 (by norm_num)
  have hS14 : (34193619/2500000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (1022053141/10000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-743161279/10000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (53765291/2500000000) := SI_step 13 hI13 hi14 (by norm_num)
  have e1 := imul_py (-179657779/5000000000) (-23508113/5000000000) hM hS14 (by norm_num)
  have e2 := imul_px (-645979697/625000000) (2991009343/10000000000) hT hI14 (by norm_num)
  have e3 := icmul (1273982717/1000000000) (3439426781/2500000000) (((14:ℕ)):ℝ) (by positivity) hr14 (by norm_num)
  have hPR : (102241823/500000000) ≤ PRe 14 σ t ∧ PRe 14 σ t ≤ (16701700241/10000000000) := iadd (102241823/500000000) (16701700241/10000000000) (iadd (-1069499071/1000000000) (2943993117/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (190041723/1000000000) (14214423641/10000000000) hT hS14 (by norm_num)
  have f2 := imul_nx (-75607441/10000000000) (130633819/5000000000) hM hI14 (by norm_num)
  have f3 := icmul (-10846110737/5000000000) (-5196964339/2500000000) (((14:ℕ)):ℝ) (by positivity) hi14 (by norm_num)
  have hPI : (5606751737/2500000000) ≤ PIm 14 σ t ∧ PIm 14 σ t ≤ (8995563139/2500000000) := isub (5606751737/2500000000) (8995563139/2500000000) (isub (204893699/1250000000) (7145015541/5000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (83/128) ≤ σ ∧ σ ≤ (21/32) := ⟨h1, h2⟩
  have h2s : (19/64) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (5/16) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-345478137/10000000000) (-4887629/156250000) hM hr14 (by norm_num)
  have u2 := imul_px (-21549230757/10000000000) (-20631252403/10000000000) hT hi14 (by norm_num)
  have hY := iadd (-10947354447/5000000000) (-20944060659/10000000000) u1 u2 (by norm_num)
  have v1 := imul_nn (12643851909/10000000000) (6833509557/5000000000) hT hr14 (by norm_num)
  have v2 := imul_nx (25520807/500000000) (34045409/625000000) hM hi14 (by norm_num)
  have hYI := isub (2419825073/2000000000) (6578301487/5000000000) v1 v2 (by norm_num)
  have hm := imul_py (-2307128907/10000000000) (-1114501953/5000000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-968276225329/5000000000) (-966404495239/5000000000) hm hsq (by norm_num)
  have hwi := imul_nn (2578086853/625000000) (43461608887/10000000000) hT h2s (by norm_num)
  have g1 := imul_py (-95151862309/5000000000) (-2198540401/125000000) hw hr14 (by norm_num)
  have g2 := imul_px (-1683533653/2500000000) (-6124903057/10000000000) hwi hi14 (by norm_num)
  have hZ := iadd (-19703785923/1000000000) (-182008135137/10000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (750728707/2000000000) (4270943473/10000000000) hwi hr14 (by norm_num)
  have g4 := imul_nx (286992554217/10000000000) (60011606651/2000000000) hw hi14 (by norm_num)
  have hZI := isub (-7407609743/250000000) (-35340201343/1250000000) g3 g4 (by norm_num)
  have hPR2 : (2836005597/2500000000) ≤ PRe2 14 σ t ∧ PRe2 14 σ t ≤ (6641418233/2500000000) := PRe2_encl 14 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (2816997771/2000000000) ≤ PIm2 14 σ t ∧ PIm2 14 σ t ≤ (3531227893/1250000000) := PIm2_encl 14 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (2836005597/2500000000)^2 ≤ PRe2 14 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (2816997771/2000000000)^2 ≤ PIm2 14 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 14 σ t (83/128) (21/32) (28483/2048) (3030595/16777216) (2836005597/2500000000) (2816997771/2000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp14.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile8 (σ t : ℝ) (h1 : (41/64) ≤ σ) (h2 : σ ≤ (83/128)) (h3 : (28483/2048) ≤ t) (h4 : t ≤ (14255/1024)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (28483/2048) ≤ t ∧ t ≤ (14255/1024) := ⟨h3, h4⟩
  have hM : (-23/64) ≤ σ - 1 ∧ σ - 1 ≤ (-45/128) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (10703373/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (1345187/2097152) := rpow_mid 2 (by norm_num) rp154 rp155 h1 h2
  have hx2r : (9871455571931197881/1024000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (988081305889468867/102400000000000000) := imul_nn (9871455571931197881/1024000000000000000) (988081305889468867/102400000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (3519659/1048576) (3529557/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (1721/512) (4949/1048576) (by norm_num) hx2
  have hc2r : (-4884919553/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1949831011/2000000000) := cos_encl2 _ (1721/512) (isub (-4884919553/5000000000) (-1949831011/2000000000) (imul_py (-1219943929/1250000000) (-9759442729/10000000000) pt128.1 hd2.1 (by norm_num)) (imul_nx (-5143837/5000000000) (5143837/5000000000) pt128.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-556444279/2500000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2133627859/10000000000) := sin_encl2 _ (1721/512) (iadd (-556444279/2500000000) (-2133627859/10000000000) (imul_py (-2179714627/10000000000) (-544922587/2500000000) pt128.2 hd2.1 (by norm_num)) (imul_nx (-46062489/10000000000) (46062489/10000000000) pt128.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-4884919553/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-1949831011/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-556444279/2500000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-2133627859/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-6266718177/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-6219675719/10000000000) := imul_px (-6266718177/10000000000) (-6219675719/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (-1427691671/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-272238431/2000000000) := imul_px (-1427691671/10000000000) (-272238431/2000000000) hp2 hs2 (by norm_num)
  have hS2 : (3733281823/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (3780324281/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-1427691671/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-272238431/2000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (8228799/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (8299735/16777216) := rpow_mid 3 (by norm_num) rp156 rp157 h1 h2
  have hx3r : (15645886909053615487/1024000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (3132143634995316149/204800000000000000) := imul_nn (15645886909053615487/1024000000000000000) (3132143634995316149/204800000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (177787/65536) (178757/65536) hx3r (by norm_num)
  have hd3 := dtrig _ (5571/2048) (485/65536) (by norm_num) hx3
  have hc3r : (-4577766007/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-36378973/40000000) := cos_encl2 _ (5571/2048) (isub (-4577766007/5000000000) (-36378973/40000000) (imul_py (-365010503/400000000) (-9125012689/10000000000) pt129.1 hd3.1 (by norm_num)) (imul_px (-30269439/10000000000) (30269439/10000000000) pt129.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (2011268829/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (1039428227/2500000000) := sin_encl2 _ (5571/2048) (iadd (2011268829/5000000000) (1039428227/2500000000) (imul_nn (25562933/62500000) (2045090643/5000000000) pt129.2 hd3.1 (by norm_num)) (imul_nx (-33765811/5000000000) (33765811/5000000000) pt129.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-4577766007/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-36378973/40000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (2011268829/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (1039428227/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-1132316731/2500000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-4460740933/10000000000) := imul_px (-1132316731/2500000000) (-4460740933/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (394590543/2000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (514208009/2500000000) := imul_nn (394590543/2000000000) (514208009/2500000000) hp3 hs3 (by norm_num)
  have hS3 : (-795985101/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-170104163/2500000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (136315261/2500000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (695639881/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (6828439/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (6902801/16777216) := rpow_mid 4 (by norm_num) rp158 rp159 h1 h2
  have hx4r : (19742911143875640357/1024000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (197616261177767189/10240000000000000) := imul_nn (19742911143875640357/1024000000000000000) (197616261177767189/10240000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (225773/524288) (235539/524288) hx4r (by norm_num)
  have hd4 := dtrig _ (901/2048) (4883/524288) (by norm_num) hx4
  have hc4r : (1801541697/2000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9087431481/10000000000) := cos_encl2 _ (901/2048) (isub (1801541697/2000000000) (9087431481/10000000000) (imul_nn (361894951/400000000) (9047766191/10000000000) pt130.1 hd4.1 (by norm_num)) (imul_px (-3966529/1000000000) (3966529/1000000000) pt130.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (4174412677/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4343131641/10000000000) := sin_encl2 _ (901/2048) (iadd (4174412677/10000000000) (4343131641/10000000000) (imul_nn (2129339901/5000000000) (1064716129/2500000000) pt130.2 hd4.1 (by norm_num)) (imul_px (-674137/80000000) (674137/80000000) pt130.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (1801541697/2000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (9087431481/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (4174412677/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (4343131641/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (3666197533/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (467365467/1250000000) := imul_nn (3666197533/10000000000) (467365467/1250000000) hp4 hc4 (by norm_num)
  have hi4 : (212376731/1250000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (1786933747/10000000000) := imul_nn (212376731/1250000000) (1786933747/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (179388277/625000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (764626771/2500000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (561068723/2500000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (620643407/2500000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (1477139/4194304) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (5983323/16777216) := rpow_mid 5 (by norm_num) rp160 rp161 h1 h2
  have hx5r : (45841620059833895661/2048000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (458850748835215649/20480000000000000) := imul_nn (45841620059833895661/2048000000000000000) (458850748835215649/20480000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3705245/1048576) (3727971/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (7259/2048) (11363/1048576) (by norm_num) hx5
  have hc5r : (-4620996373/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4578243191/5000000000) := cos_encl2 _ (7259/2048) (isub (-4620996373/5000000000) (-4578243191/5000000000) (imul_py (-2299877411/2500000000) (-2299742371/2500000000) pt131.1 hd5.1 (by norm_num)) (imul_nx (-21241551/5000000000) (21241551/5000000000) pt131.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-4020025883/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3820412859/10000000000) := sin_encl2 _ (7259/2048) (iadd (-4020025883/10000000000) (-3820412859/10000000000) (imul_py (-784066893/2000000000) (-3920104277/10000000000) pt131.2 hd5.1 (by norm_num)) (imul_nx (-49845709/5000000000) (49845709/5000000000) pt131.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-4620996373/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-4578243191/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-4020025883/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-3820412859/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-3296007381/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-3224707397/10000000000) := imul_px (-3296007381/10000000000) (-3224707397/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (-358419319/2500000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-336365749/2500000000) := imul_px (-358419319/2500000000) (-336365749/2500000000) hp5 hs5 (by norm_num)
  have hS5 : (-425794949/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-166200313/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (50662351/625000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (142138829/1250000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (5249733/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (5323741/16777216) := rpow_mid 6 (by norm_num) rp162 rp163 h1 h2
  have hx6r : (51034684961996087443/2048000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (1021661249354344439/40960000000000000) := imul_nn (51034684961996087443/2048000000000000000) (1021661249354344439/40960000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (1591141/262144) (1597339/262144) hx6r (by norm_num)
  have hd6 := dtrig _ (12455/2048) (3099/262144) (by norm_num) hx6
  have hc6r : (9773028691/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9821066177/10000000000) := cos_encl2 _ (12455/2048) (isub (9773028691/10000000000) (9821066177/10000000000) (imul_nn (1224588141/1250000000) (489869487/500000000) pt132.1 hd6.1 (by norm_num)) (imul_nx (-23676437/10000000000) (23676437/10000000000) pt132.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-1059304447/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-94341221/500000000) := sin_encl2 _ (12455/2048) (iadd (-1059304447/5000000000) (-94341221/500000000) (imul_py (-250348329/1250000000) (-1001323341/5000000000) pt132.2 hd6.1 (by norm_num)) (imul_px (-57911131/5000000000) (57911131/5000000000) pt132.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (9773028691/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (9821066177/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-1059304447/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-94341221/500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (3058063461/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (3116417687/10000000000) := imul_nn (3058063461/10000000000) (3116417687/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (-4201727/62500000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-590403343/10000000000) := imul_px (-4201727/62500000) (-590403343/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (82258391/312500000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (1475108687/5000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (8645081/625000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (546707289/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (4750359/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (1205783/4194304) := rpow_mid 7 (by norm_num) rp164 rp165 h1 h2
  have hx7r : (55425358775515877057/2048000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (1386947458739809401/51200000000000000) := imul_nn (55425358775515877057/2048000000000000000) (1386947458739809401/51200000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (2024191/1048576) (2051329/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (995/512) (13569/1048576) (by norm_num) hx7
  have hc7r : (-752113007/2000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1759603513/5000000000) := cos_encl2 _ (995/512) (isub (-752113007/2000000000) (-1759603513/5000000000) (imul_py (-227502401/625000000) (-727946729/2000000000) pt133.1 hd7.1 (by norm_num)) (imul_px (-120526619/10000000000) (120526619/10000000000) pt133.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (1853218211/2000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (2340269511/2500000000) := sin_encl2 _ (995/512) (iadd (1853218211/2000000000) (2340269511/2500000000) (imul_nn (9313194633/10000000000) (4656987233/5000000000) pt133.2 hd7.1 (by norm_num)) (imul_nx (-23551789/5000000000) (23551789/5000000000) pt133.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-752113007/2000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-1759603513/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (1853218211/2000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (2340269511/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-1081091259/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-124555057/1250000000) := imul_px (-1081091259/10000000000) (-124555057/1250000000) hp7 hc7 (by norm_num)
  have hi7 : (40994267/156250000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (2691132729/10000000000) := imul_nn (40994267/156250000) (2691132729/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (1551177253/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (976888459/5000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (172622149/625000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (1618920009/5000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (4356345/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (4427699/16777216) := rpow_mid 8 (by norm_num) rp166 rp167 h1 h2
  have hx8r : (59228733431640137183/2048000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (5928487835331752677/204800000000000000) := imul_nn (59228733431640137183/2048000000000000000) (5928487835331752677/204800000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (3971519/1048576) (4000321/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (7785/2048) (14401/1048576) (by norm_num) hx8
  have hc8r : (-7986072593/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7816988223/10000000000) := cos_encl2 _ (7785/2048) (isub (-7986072593/10000000000) (-7816988223/10000000000) (imul_py (-7901903021/10000000000) (-1580231559/2000000000) pt134.1 hd8.1 (by norm_num)) (imul_nx (-21042393/2500000000) (21042393/2500000000) pt134.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-311856961/500000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-601951391/1000000000) := sin_encl2 _ (7785/2048) (iadd (-311856961/500000000) (-601951391/1000000000) (imul_py (-6128615559/10000000000) (-6128037571/10000000000) pt134.2 hd8.1 (by norm_num)) (imul_nx (-108523661/10000000000) (108523661/10000000000) pt134.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-7986072593/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-7816988223/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-311856961/500000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-601951391/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-2107615807/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-16237973/80000000) := imul_px (-2107615807/10000000000) (-16237973/80000000) hp8 hc8 (by norm_num)
  have hi8 : (-1646052307/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-97688583/625000000) := imul_px (-1646052307/10000000000) (-97688583/625000000) hp8 hs8 (by norm_num)
  have hS8 : (-278219277/5000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-75969707/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (1115902077/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (167482269/1000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (4036017/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (2052951/8388608) := rpow_mid 9 (by norm_num) rp168 rp169 h1 h2
  have hx9r : (15645886909060223543/512000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (6264287269988103461/204800000000000000) := imul_nn (15645886909060223543/512000000000000000) (6264287269988103461/204800000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (355551/65536) (357473/65536) hx9r (by norm_num)
  have hd9 := dtrig _ (11141/2048) (961/65536) (by norm_num) hx9
  have hc9r : (102190837/156250000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (270397873/400000000) := cos_encl2 _ (11141/2048) (isub (102190837/156250000) (270397873/400000000) (imul_nn (1329944539/2000000000) (3325218849/5000000000) pt135.1 hd9.1 (by norm_num)) (imul_nx (-109509127/10000000000) (109509127/10000000000) pt135.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-1513112763/2000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7369720911/10000000000) := sin_encl2 _ (11141/2048) (iadd (-1513112763/2000000000) (-7369720911/10000000000) (imul_py (-933505477/1250000000) (-746724091/1000000000) pt135.2 hd9.1 (by norm_num)) (imul_px (-97519999/10000000000) (97519999/10000000000) pt135.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (102190837/156250000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (270397873/400000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-1513112763/2000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-7369720911/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (393337207/2500000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (1654367399/10000000000) := imul_nn (393337207/2500000000) (1654367399/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (-925763357/5000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-1772899561/10000000000) := imul_px (-925763357/5000000000) (-1772899561/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (508455137/5000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (394599423/2500000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-735624637/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-98076871/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (1884743/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (3837913/16777216) := rpow_mid 10 (by norm_num) rp170 rp171 h1 h2
  have hx10r : (6558453120372275213/204800000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (3282335050064284119/102400000000000000) := imul_nn (6558453120372275213/204800000000000000) (3282335050064284119/102400000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (637289/1048576) (669335/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (319/512) (16023/1048576) (by norm_num) hx10
  have hc10r : (8030930373/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1026276037/1250000000) := cos_encl2 _ (319/512) (isub (8030930373/10000000000) (1026276037/1250000000) (imul_nn (8120095267/10000000000) (4060521701/5000000000) pt136.1 hd10.1 (by norm_num)) (imul_px (-44582447/5000000000) (44582447/5000000000) pt136.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (5710345783/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (5959217877/10000000000) := sin_encl2 _ (319/512) (iadd (5710345783/10000000000) (5959217877/10000000000) (imul_nn (5834441203/10000000000) (5835122457/10000000000) pt136.2 hd10.1 (by norm_num)) (imul_px (-6204771/500000000) (6204771/500000000) pt136.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (8030930373/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (1026276037/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (5710345783/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (5959217877/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (1804380393/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (1878146241/10000000000) := imul_nn (1804380393/10000000000) (1878146241/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (64149703/500000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (1363215433/10000000000) := imul_nn (64149703/500000000) (1363215433/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (2821290667/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (3456543933/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (547369423/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (632569281/5000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1771787/8388608) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (3610589/16777216) := rpow_mid 11 (by norm_num) rp172 rp173 h1 h2
  have hx11r : (34149625527544656311/1024000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (6836399422750698813/204800000000000000) := imul_nn (34149625527544656311/1024000000000000000) (6836399422750698813/204800000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (1013613/524288) (1030291/524288) hx11r (by norm_num)
  have hd11 := dtrig _ (499/256) (8339/524288) (by norm_num) hx11
  have hc11r : (-480293777/1250000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3546281831/10000000000) := cos_encl2 _ (499/256) (isub (-480293777/1250000000) (-3546281831/10000000000) (imul_py (-3694549687/10000000000) (-92352059/250000000) pt137.1 hd11.1 (by norm_num)) (imul_px (-147800529/10000000000) (147800529/10000000000) pt137.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (4616273861/5000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (9351249571/10000000000) := sin_encl2 _ (499/256) (iadd (4616273861/5000000000) (9351249571/10000000000) (imul_nn (464565547/500000000) (9292486353/10000000000) pt137.2 hd11.1 (by norm_num)) (imul_nx (-29381609/5000000000) (29381609/5000000000) pt137.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-480293777/1250000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-3546281831/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (4616273861/5000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (9351249571/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-33076161/400000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-749022489/10000000000) := imul_px (-33076161/400000000) (-749022489/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (487509609/2500000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (2012462547/10000000000) := imul_nn (487509609/2500000000) (2012462547/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (997193321/5000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (676880361/2500000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (2497407859/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (3277601109/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (418647/2097152) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (3414835/16777216) := rpow_mid 12 (by norm_num) rp174 rp175 h1 h2
  have hx12r : (70777596105884915429/2048000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (7084468858548133943/204800000000000000) := imul_nn (70777596105884915429/2048000000000000000) (7084468858548133943/204800000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (3295803/1048576) (3330501/1048576) hx12r (by norm_num)
  have hd12 := dtrig _ (6471/2048) (17349/1048576) (by norm_num) hx12
  have hc12r : (-625084807/625000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1249250937/1250000000) := cos_encl2 _ (6471/2048) (isub (-625084807/625000000) (-1249250937/1250000000) (imul_py (-499918323/500000000) (-2499249487/2500000000) pt138.1 hd12.1 (by norm_num)) (imul_nx (-747613/2500000000) (747613/2500000000) pt138.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-8654231/250000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-95579/62500000) := sin_encl2 _ (6471/2048) (iadd (-8654231/250000000) (-95579/62500000) (imul_py (-18074331/1000000000) (-18071857/1000000000) pt138.2 hd12.1 (by norm_num)) (imul_nx (-16542593/1000000000) (16542593/1000000000) pt138.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-625084807/625000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-1249250937/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-8654231/250000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-95579/62500000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-1017838229/5000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-399013639/2000000000) := imul_px (-1017838229/5000000000) (-399013639/2000000000) hp12 hc12 (by norm_num)
  have hi12 : (-70459297/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-610563/2000000000) := imul_px (-70459297/10000000000) (-610563/2000000000) hp12 hs12 (by norm_num)
  have hS12 : (-5161227/1250000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (712453249/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (1213474281/5000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (1637274147/5000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (3179779/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (3244145/16777216) := rpow_mid 13 (by norm_num) rp176 rp177 h1 h2
  have hx13r : (73057452548550241317/2048000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (731267061812538793/20480000000000000) := imul_nn (73057452548550241317/2048000000000000000) (731267061812538793/20480000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (2231577/524288) (2249447/524288) hx13r (by norm_num)
  have hd13 := dtrig _ (547/128) (8935/524288) (by norm_num) hx13
  have hc13r : (-2202085533/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4095023397/10000000000) := cos_encl2 _ (547/128) (isub (-2202085533/5000000000) (-4095023397/10000000000) (imul_py (-4249905813/10000000000) (-84985773/200000000) pt139.1 hd13.1 (by norm_num)) (imul_nx (-154265253/10000000000) (154265253/10000000000) pt139.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-2281101323/2500000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4489117817/5000000000) := sin_encl2 _ (547/128) (iadd (-2281101323/2500000000) (-4489117817/5000000000) (imul_py (-9051977717/10000000000) (-9050663209/10000000000) pt139.2 hd13.1 (by norm_num)) (imul_nx (-2897103/400000000) (2897103/400000000) pt139.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-2202085533/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-4095023397/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-2281101323/2500000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-4489117817/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-851617429/10000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-776128137/10000000000) := imul_px (-851617429/10000000000) (-776128137/10000000000) hp13 hc13 (by norm_num)
  have hi13 : (-1764350761/10000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-425410347/2500000000) := imul_px (-1764350761/10000000000) (-425410347/2500000000) hp13 hs13 (by norm_num)
  have hS13 : (-178581449/2000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-7959361/1250000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (662597801/10000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (786453453/5000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (1515295/8388608) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (3093727/16777216) := rpow_mid 14 (by norm_num) rp178 rp179 h1 h2
  have hx14r : (939603373992558457/25600000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (940494055841956169/25600000000000000) := imul_nn (939603373992558457/25600000000000000) (940494055841956169/25600000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (5544079/1048576) (5580657/1048576) hx14r (by norm_num)
  have hd14 := dtrig _ (679/128) (18289/1048576) (by norm_num) hx14
  have hc14r : (5437138517/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1145480403/2000000000) := cos_encl2 _ (679/128) (isub (5437138517/10000000000) (1145480403/2000000000) (imul_nn (5581845681/10000000000) (5582694851/10000000000) pt140.1 hd14.1 (by norm_num)) (imul_nx (-36176791/2500000000) (36176791/2500000000) pt140.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-8393968751/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2049490711/2500000000) := sin_encl2 _ (679/128) (iadd (-8393968751/10000000000) (-2049490711/2500000000) (imul_py (-1659319357/2000000000) (-829533481/1000000000) pt140.2 hd14.1 (by norm_num)) (imul_px (-48685983/5000000000) (48685983/5000000000) pt140.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (5437138517/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (1145480403/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-8393968751/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-2049490711/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (982149697/10000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (1056135789/10000000000) := imul_nn (982149697/10000000000) (1056135789/10000000000) hp14 hc14 (by norm_num)
  have hi14 : (-773926013/5000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-296171477/2000000000) := imul_px (-773926013/5000000000) (-296171477/2000000000) hp14 hs14 (by norm_num)
  have hS14 : (22310613/2500000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (992460901/10000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-35410169/400000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (92049521/10000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (724499/4194304) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (2959967/16777216) := rpow_mid 15 (by norm_num) rp180 rp181 h1 h2
  have hx15r : (77133393877967501893/2048000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (30158793450566209/800000000000000) := imul_nn (77133393877967501893/2048000000000000000) (30158793450566209/800000000000000) hT hL15 (by norm_num)
  have hx15 := ared 5 (6550165/1048576) (6587755/1048576) hx15r (by norm_num)
  have hd15 := dtrig _ (6415/1024) (18795/1048576) (by norm_num) hx15
  have hc15r : (4996676713/5000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (2500401097/2500000000) := cos_encl2 _ (6415/1024) (isub (4996676713/5000000000) (2500401097/2500000000) (imul_nn (4998337921/5000000000) (2499570493/2500000000) pt141.1 hd15.1 (by norm_num)) (imul_nx (-207651/625000000) (207651/625000000) pt141.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (-45571297/1250000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-611601/1000000000) := sin_encl2 _ (6415/1024) (iadd (-45571297/1250000000) (-611601/1000000000) (imul_py (-92679041/5000000000) (-11583019/625000000) pt141.2 hd15.1 (by norm_num)) (imul_px (-89606147/5000000000) (89606147/5000000000) pt141.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (4996676713/5000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (2500401097/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (-45571297/1250000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (-611601/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (1726192131/10000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (14116487/80000000) := imul_nn (1726192131/10000000000) (14116487/80000000) hp15 hc15 (by norm_num)
  have hi15 : (-64320343/10000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (-1056443/10000000000) := imul_px (-64320343/10000000000) (-1056443/10000000000) hp15 hs15 (by norm_num)
  have hS15 : (1815434583/10000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (172313861/625000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-118696821/1250000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (45496539/5000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (694805/4194304) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (1420041/8388608) := rpow_mid 16 (by norm_num) rp208 rp209 h1 h2
  have hx16r : (39485822287764468343/1024000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (1976162611777041819/51200000000000000) := imul_nn (39485822287764468343/1024000000000000000) (1976162611777041819/51200000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (902789/1048576) (941435/1048576) hx16r (by norm_num)
  have hd16 := dtrig _ (1801/2048) (19323/1048576) (by norm_num) hx16
  have hc16r : (6233134747/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (6518136337/10000000000) := cos_encl2 _ (1801/2048) (isub (6233134747/10000000000) (6518136337/10000000000) (imul_nn (6375094227/10000000000) (6376176857/10000000000) pt142.1 hd16.1 (by norm_num)) (imul_px (-3548987/250000000) (3548987/250000000) pt142.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (7584722397/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (156420577/200000000) := sin_encl2 _ (1801/2048) (iadd (7584722397/10000000000) (156420577/200000000) (imul_nn (7702221621/10000000000) (3851764813/5000000000) pt142.2 hd16.1 (by norm_num)) (imul_px (-14687403/1250000000) (14687403/1250000000) pt142.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (6233134747/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (6518136337/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (7584722397/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (156420577/200000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (516273163/5000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (1103403669/10000000000) := imul_nn (516273163/5000000000) (1103403669/10000000000) hp16 hc16 (by norm_num)
  have hi16 : (314110699/2500000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (661980011/5000000000) := imul_nn (314110699/2500000000) (661980011/5000000000) hp16 hs16 (by norm_num)
  have hS16 : (2847980909/10000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (772085089/2000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (76717057/2500000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (14149531/100000000) := SI_step 15 hI15 hi16 (by norm_num)
  have e1 := imul_py (-277468079/2000000000) (-125155411/1250000000) hM hS16 (by norm_num)
  have e2 := imul_nn (4267835809/10000000000) (19697418399/10000000000) hT hI16 (by norm_num)
  have e3 := icmul (516273163/312500000) (1103403669/625000000) (((16:ℕ)):ℝ) (by positivity) hr16 (by norm_num)
  have hPR : (1940123663/1000000000) ≤ PRe 16 σ t ∧ PRe 16 σ t ≤ (7270126763/2000000000) := iadd (1940123663/1000000000) (7270126763/2000000000) (iadd (1440247707/5000000000) (18696175111/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (19804453181/5000000000) (26870295273/5000000000) hT hS16 (by norm_num)
  have f2 := imul_py (-508498771/10000000000) (-107883361/10000000000) hM hI16 (by norm_num)
  have f3 := icmul (314110699/156250000) (661980011/312500000) (((16:ℕ)):ℝ) (by positivity) hi16 (by norm_num)
  have hPI : (18533429371/10000000000) ≤ PIm 16 σ t ∧ PIm 16 σ t ≤ (34146004581/10000000000) := isub (18533429371/10000000000) (34146004581/10000000000) (isub (39716789723/10000000000) (54249089317/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (41/64) ≤ σ ∧ σ ≤ (83/128) := ⟨h1, h2⟩
  have h2s : (9/32) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (19/64) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-198267847/5000000000) (-363004567/10000000000) hM hr16 (by norm_num)
  have u2 := imul_nn (4368562031/2500000000) (9215356501/5000000000) hT hi16 (by norm_num)
  have hY := iadd (1707771243/1000000000) (3613541687/2000000000) u1 u2 (by norm_num)
  have v1 := imul_nn (1795044983/1250000000) (3840092603/2500000000) hT hr16 (by norm_num)
  have v2 := imul_py (-475798133/10000000000) (-44171817/1000000000) hM hi16 (by norm_num)
  have hYI := isub (7401039017/5000000000) (3167233709/2000000000) v1 v2 (by norm_num)
  have hm := imul_py (-1165161133/5000000000) (-450439453/2000000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-970122227669/5000000000) (-387299503803/2000000000) hm hsq (by norm_num)
  have hwi := imul_nn (19557723999/5000000000) (41327667237/10000000000) hT h2s (by norm_num)
  have g1 := imul_py (-107043642539/5000000000) (-12497021241/625000000) hw hr16 (by norm_num)
  have g2 := imul_nn (1228658071/2500000000) (5471617923/10000000000) hwi hi16 (by norm_num)
  have hZ := iadd (-104586326397/5000000000) (-194480721933/10000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (1009712803/2500000000) (4560109967/10000000000) hwi hr16 (by norm_num)
  have g4 := imul_py (-128440304589/5000000000) (-243309835723/10000000000) hw hi16 (by norm_num)
  have hZI := isub (49469737387/2000000000) (52288143829/2000000000) g3 g4 (by norm_num)
  have hPR2 : (1159742689/1250000000) ≤ PRe2 16 σ t ∧ PRe2 16 σ t ≤ (13399428587/5000000000) := PRe2_encl 16 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (11903619509/10000000000) ≤ PIm2 16 σ t ∧ PIm2 16 σ t ≤ (28106635977/10000000000) := PIm2_encl 16 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (1159742689/1250000000)^2 ≤ PRe2 16 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (11903619509/10000000000)^2 ≤ PIm2 16 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 16 σ t (41/64) (83/128) (14255/1024) (1420041/8388608) (1159742689/1250000000) (11903619509/10000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp16.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile9 (σ t : ℝ) (h1 : (83/128) ≤ σ) (h2 : σ ≤ (21/32)) (h3 : (28483/2048) ≤ t) (h4 : t ≤ (14255/1024)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (28483/2048) ≤ t ∧ t ≤ (14255/1024) := ⟨h3, h4⟩
  have hM : (-45/128) ≤ σ - 1 ∧ σ - 1 ≤ (-11/32) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (10645569/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5351689/8388608) := rpow_mid 2 (by norm_num) rp182 rp183 h1 h2
  have hx2r : (9871455571931197881/1024000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (988081305889468867/102400000000000000) := imul_nn (9871455571931197881/1024000000000000000) (988081305889468867/102400000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (3519659/1048576) (3529557/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (1721/512) (4949/1048576) (by norm_num) hx2
  have hc2r : (-4884919553/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1949831011/2000000000) := cos_encl2 _ (1721/512) (isub (-4884919553/5000000000) (-1949831011/2000000000) (imul_py (-1219943929/1250000000) (-9759442729/10000000000) pt128.1 hd2.1 (by norm_num)) (imul_nx (-5143837/5000000000) (5143837/5000000000) pt128.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-556444279/2500000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2133627859/10000000000) := sin_encl2 _ (1721/512) (iadd (-556444279/2500000000) (-2133627859/10000000000) (imul_py (-2179714627/10000000000) (-544922587/2500000000) pt128.2 hd2.1 (by norm_num)) (imul_nx (-46062489/10000000000) (46062489/10000000000) pt128.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-4884919553/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-1949831011/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-556444279/2500000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-2133627859/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-6232874451/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-1546521527/2500000000) := imul_px (-6232874451/10000000000) (-1546521527/2500000000) hp2 hc2 (by norm_num)
  have hi2 : (-28399627/200000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-676920491/5000000000) := imul_px (-28399627/200000000) (-676920491/5000000000) hp2 hs2 (by norm_num)
  have hS2 : (3767125549/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (953478473/2500000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-28399627/200000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-676920491/5000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (4079237/8388608) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (2057201/4194304) := rpow_mid 3 (by norm_num) rp184 rp185 h1 h2
  have hx3r : (15645886909053615487/1024000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (3132143634995316149/204800000000000000) := imul_nn (15645886909053615487/1024000000000000000) (3132143634995316149/204800000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (177787/65536) (178757/65536) hx3r (by norm_num)
  have hd3 := dtrig _ (5571/2048) (485/65536) (by norm_num) hx3
  have hc3r : (-4577766007/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-36378973/40000000) := cos_encl2 _ (5571/2048) (isub (-4577766007/5000000000) (-36378973/40000000) (imul_py (-365010503/400000000) (-9125012689/10000000000) pt129.1 hd3.1 (by norm_num)) (imul_px (-30269439/10000000000) (30269439/10000000000) pt129.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (2011268829/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (1039428227/2500000000) := sin_encl2 _ (5571/2048) (iadd (2011268829/5000000000) (1039428227/2500000000) (imul_nn (25562933/62500000) (2045090643/5000000000) pt129.2 hd3.1 (by norm_num)) (imul_nx (-33765811/5000000000) (33765811/5000000000) pt129.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-4577766007/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-36378973/40000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (2011268829/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (1039428227/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-449055901/1000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-138206829/312500000) := imul_px (-449055901/1000000000) (-138206829/312500000) hp3 hc3 (by norm_num)
  have hi3 : (1956091457/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (2039253987/10000000000) := imul_nn (1956091457/10000000000) (2039253987/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (-723433461/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-152176159/2500000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (536110107/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (137082601/2000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (1688721/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (1707111/4194304) := rpow_mid 4 (by norm_num) rp186 rp187 h1 h2
  have hx4r : (19742911143875640357/1024000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (197616261177767189/10240000000000000) := imul_nn (19742911143875640357/1024000000000000000) (197616261177767189/10240000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (225773/524288) (235539/524288) hx4r (by norm_num)
  have hd4 := dtrig _ (901/2048) (4883/524288) (by norm_num) hx4
  have hc4r : (1801541697/2000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9087431481/10000000000) := cos_encl2 _ (901/2048) (isub (1801541697/2000000000) (9087431481/10000000000) (imul_nn (361894951/400000000) (9047766191/10000000000) pt130.1 hd4.1 (by norm_num)) (imul_px (-3966529/1000000000) (3966529/1000000000) pt130.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (4174412677/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4343131641/10000000000) := sin_encl2 _ (901/2048) (iadd (4174412677/10000000000) (4343131641/10000000000) (imul_nn (2129339901/5000000000) (1064716129/2500000000) pt130.2 hd4.1 (by norm_num)) (imul_px (-674137/80000000) (674137/80000000) pt130.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (1801541697/2000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (9087431481/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (4174412677/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (4343131641/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (3626705761/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (1849324017/5000000000) := imul_nn (3626705761/10000000000) (1849324017/5000000000) hp4 hc4 (by norm_num)
  have hi4 : (840356153/5000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (1767684889/10000000000) := imul_nn (840356153/5000000000) (1767684889/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (29032723/100000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (1544971699/5000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (2216822413/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (1226548947/5000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (729341/2097152) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (5908561/16777216) := rpow_mid 5 (by norm_num) rp188 rp189 h1 h2
  have hx5r : (45841620059833895661/2048000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (458850748835215649/20480000000000000) := imul_nn (45841620059833895661/2048000000000000000) (458850748835215649/20480000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3705245/1048576) (3727971/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (7259/2048) (11363/1048576) (by norm_num) hx5
  have hc5r : (-4620996373/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4578243191/5000000000) := cos_encl2 _ (7259/2048) (isub (-4620996373/5000000000) (-4578243191/5000000000) (imul_py (-2299877411/2500000000) (-2299742371/2500000000) pt131.1 hd5.1 (by norm_num)) (imul_nx (-21241551/5000000000) (21241551/5000000000) pt131.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-4020025883/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3820412859/10000000000) := sin_encl2 _ (7259/2048) (iadd (-4020025883/10000000000) (-3820412859/10000000000) (imul_py (-784066893/2000000000) (-3920104277/10000000000) pt131.2 hd5.1 (by norm_num)) (imul_nx (-49845709/5000000000) (49845709/5000000000) pt131.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-4620996373/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-4578243191/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-4020025883/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-3820412859/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-81370589/250000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-636882871/2000000000) := imul_px (-81370589/250000000) (-636882871/2000000000) hp5 hc5 (by norm_num)
  have hi5 : (-353940847/2500000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-1328651301/10000000000) := imul_px (-353940847/2500000000) (-1328651301/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (-17577563/500000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-94470957/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (32042361/400000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (1124446593/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (5176759/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (2624869/8388608) := rpow_mid 6 (by norm_num) rp190 rp191 h1 h2
  have hx6r : (51034684961996087443/2048000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (1021661249354344439/40960000000000000) := imul_nn (51034684961996087443/2048000000000000000) (1021661249354344439/40960000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (1591141/262144) (1597339/262144) hx6r (by norm_num)
  have hd6 := dtrig _ (12455/2048) (3099/262144) (by norm_num) hx6
  have hc6r : (9773028691/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9821066177/10000000000) := cos_encl2 _ (12455/2048) (isub (9773028691/10000000000) (9821066177/10000000000) (imul_nn (1224588141/1250000000) (489869487/500000000) pt132.1 hd6.1 (by norm_num)) (imul_nx (-23676437/10000000000) (23676437/10000000000) pt132.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-1059304447/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-94341221/500000000) := sin_encl2 _ (12455/2048) (iadd (-1059304447/5000000000) (-94341221/500000000) (imul_py (-250348329/1250000000) (-1001323341/5000000000) pt132.2 hd6.1 (by norm_num)) (imul_px (-57911131/5000000000) (57911131/5000000000) pt132.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (9773028691/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (9821066177/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-1059304447/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-94341221/500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (3015554799/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (122923909/400000000) := imul_nn (3015554799/10000000000) (122923909/400000000) hp6 hc6 (by norm_num)
  have hi6 : (-662931301/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-36387277/625000000) := imul_px (-662931301/10000000000) (-36387277/625000000) hp6 hs6 (by norm_num)
  have hS6 : (2664003539/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (186164173/625000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (34531931/2500000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (542250161/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (146209/524288) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (1187591/4194304) := rpow_mid 7 (by norm_num) rp192 rp193 h1 h2
  have hx7r : (55425358775515877057/2048000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (1386947458739809401/51200000000000000) := imul_nn (55425358775515877057/2048000000000000000) (1386947458739809401/51200000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (2024191/1048576) (2051329/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (995/512) (13569/1048576) (by norm_num) hx7
  have hc7r : (-752113007/2000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1759603513/5000000000) := cos_encl2 _ (995/512) (isub (-752113007/2000000000) (-1759603513/5000000000) (imul_py (-227502401/625000000) (-727946729/2000000000) pt133.1 hd7.1 (by norm_num)) (imul_px (-120526619/10000000000) (120526619/10000000000) pt133.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (1853218211/2000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (2340269511/2500000000) := sin_encl2 _ (995/512) (iadd (1853218211/2000000000) (2340269511/2500000000) (imul_nn (9313194633/10000000000) (4656987233/5000000000) pt133.2 hd7.1 (by norm_num)) (imul_nx (-23551789/5000000000) (23551789/5000000000) pt133.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-752113007/2000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-1759603513/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (1853218211/2000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (2340269511/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-26619513/250000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-981406669/10000000000) := imul_px (-26619513/250000000) (-981406669/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (2584049047/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (331316353/1250000000) := imul_nn (2584049047/10000000000) (331316353/1250000000) hp7 hs7 (by norm_num)
  have hS7 : (1599223019/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (1997220099/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (2722176771/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (638556197/2000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (4286145/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (2178175/8388608) := rpow_mid 8 (by norm_num) rp194 rp195 h1 h2
  have hx8r : (59228733431640137183/2048000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (5928487835331752677/204800000000000000) := imul_nn (59228733431640137183/2048000000000000000) (5928487835331752677/204800000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (3971519/1048576) (4000321/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (7785/2048) (14401/1048576) (by norm_num) hx8
  have hc8r : (-7986072593/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7816988223/10000000000) := cos_encl2 _ (7785/2048) (isub (-7986072593/10000000000) (-7816988223/10000000000) (imul_py (-7901903021/10000000000) (-1580231559/2000000000) pt134.1 hd8.1 (by norm_num)) (imul_nx (-21042393/2500000000) (21042393/2500000000) pt134.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-311856961/500000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-601951391/1000000000) := sin_encl2 _ (7785/2048) (iadd (-311856961/500000000) (-601951391/1000000000) (imul_py (-6128615559/10000000000) (-6128037571/10000000000) pt134.2 hd8.1 (by norm_num)) (imul_nx (-108523661/10000000000) (108523661/10000000000) pt134.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-7986072593/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-7816988223/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-311856961/500000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-601951391/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-1036826591/5000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-1997038423/10000000000) := imul_px (-1036826591/5000000000) (-1997038423/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (-809763713/5000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-7689151/50000000) := imul_px (-809763713/5000000000) (-7689151/50000000) hp8 hs8 (by norm_num)
  have hS8 : (-474430163/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (45419/2500000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (220529869/2000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (330990157/2000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (3967327/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (2018011/8388608) := rpow_mid 9 (by norm_num) rp196 rp197 h1 h2
  have hx9r : (15645886909060223543/512000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (6264287269988103461/204800000000000000) := imul_nn (15645886909060223543/512000000000000000) (6264287269988103461/204800000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (355551/65536) (357473/65536) hx9r (by norm_num)
  have hd9 := dtrig _ (11141/2048) (961/65536) (by norm_num) hx9
  have hc9r : (102190837/156250000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (270397873/400000000) := cos_encl2 _ (11141/2048) (isub (102190837/156250000) (270397873/400000000) (imul_nn (1329944539/2000000000) (3325218849/5000000000) pt135.1 hd9.1 (by norm_num)) (imul_nx (-109509127/10000000000) (109509127/10000000000) pt135.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-1513112763/2000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7369720911/10000000000) := sin_encl2 _ (11141/2048) (iadd (-1513112763/2000000000) (-7369720911/10000000000) (imul_py (-933505477/1250000000) (-746724091/1000000000) pt135.2 hd9.1 (by norm_num)) (imul_px (-97519999/10000000000) (97519999/10000000000) pt135.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (102190837/156250000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (270397873/400000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-1513112763/2000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-7369720911/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (386642901/2500000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (813105527/5000000000) := imul_nn (386642901/2500000000) (813105527/5000000000) hp9 hc9 (by norm_num)
  have hi9 : (-364002967/2000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-435681533/2500000000) := imul_px (-364002967/2000000000) (-435681533/2500000000) hp9 hs9 (by norm_num)
  have hS9 : (1072141441/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (162639273/1000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-71736549/1000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-87775347/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (3702283/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (3769491/16777216) := rpow_mid 10 (by norm_num) rp198 rp199 h1 h2
  have hx10r : (6558453120372275213/204800000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (3282335050064284119/102400000000000000) := imul_nn (6558453120372275213/204800000000000000) (3282335050064284119/102400000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (637289/1048576) (669335/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (319/512) (16023/1048576) (by norm_num) hx10
  have hc10r : (8030930373/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1026276037/1250000000) := cos_encl2 _ (319/512) (isub (8030930373/10000000000) (1026276037/1250000000) (imul_nn (8120095267/10000000000) (4060521701/5000000000) pt136.1 hd10.1 (by norm_num)) (imul_px (-44582447/5000000000) (44582447/5000000000) pt136.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (5710345783/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (5959217877/10000000000) := sin_encl2 _ (319/512) (iadd (5710345783/10000000000) (5959217877/10000000000) (imul_nn (5834441203/10000000000) (5835122457/10000000000) pt136.2 hd10.1 (by norm_num)) (imul_px (-6204771/500000000) (6204771/500000000) pt136.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (8030930373/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (1026276037/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (5710345783/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (5959217877/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (177221161/1000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (1844662803/10000000000) := imul_nn (177221161/1000000000) (1844662803/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (1260120637/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (1338912139/10000000000) := imul_nn (1260120637/10000000000) (1338912139/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (2844353051/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (3471055533/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (542755147/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (156392099/1250000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (217363/1048576) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (3543579/16777216) := rpow_mid 11 (by norm_num) rp200 rp201 h1 h2
  have hx11r : (34149625527544656311/1024000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (6836399422750698813/204800000000000000) := imul_nn (34149625527544656311/1024000000000000000) (6836399422750698813/204800000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (1013613/524288) (1030291/524288) hx11r (by norm_num)
  have hd11 := dtrig _ (499/256) (8339/524288) (by norm_num) hx11
  have hc11r : (-480293777/1250000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3546281831/10000000000) := cos_encl2 _ (499/256) (isub (-480293777/1250000000) (-3546281831/10000000000) (imul_py (-3694549687/10000000000) (-92352059/250000000) pt137.1 hd11.1 (by norm_num)) (imul_px (-147800529/10000000000) (147800529/10000000000) pt137.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (4616273861/5000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (9351249571/10000000000) := sin_encl2 _ (499/256) (iadd (4616273861/5000000000) (9351249571/10000000000) (imul_nn (464565547/500000000) (9292486353/10000000000) pt137.2 hd11.1 (by norm_num)) (imul_nx (-29381609/5000000000) (29381609/5000000000) pt137.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-480293777/1250000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-3546281831/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (4616273861/5000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (9351249571/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-405778633/5000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-735121209/10000000000) := imul_px (-405778633/5000000000) (-735121209/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (1913847227/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (1975112653/10000000000) := imul_nn (1913847227/10000000000) (1975112653/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (406559157/2000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (683983581/2500000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (1228301187/5000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (645249889/2000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (205299/1048576) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (3349181/16777216) := rpow_mid 12 (by norm_num) rp202 rp203 h1 h2
  have hx12r : (70777596105884915429/2048000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (7084468858548133943/204800000000000000) := imul_nn (70777596105884915429/2048000000000000000) (7084468858548133943/204800000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (3295803/1048576) (3330501/1048576) hx12r (by norm_num)
  have hd12 := dtrig _ (6471/2048) (17349/1048576) (by norm_num) hx12
  have hc12r : (-625084807/625000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1249250937/1250000000) := cos_encl2 _ (6471/2048) (isub (-625084807/625000000) (-1249250937/1250000000) (imul_py (-499918323/500000000) (-2499249487/2500000000) pt138.1 hd12.1 (by norm_num)) (imul_nx (-747613/2500000000) (747613/2500000000) pt138.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-8654231/250000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-95579/62500000) := sin_encl2 _ (6471/2048) (iadd (-8654231/250000000) (-95579/62500000) (imul_py (-18074331/1000000000) (-18071857/1000000000) pt138.2 hd12.1 (by norm_num)) (imul_nx (-16542593/1000000000) (16542593/1000000000) pt138.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-625084807/625000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-1249250937/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-8654231/250000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-95579/62500000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-998269157/5000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-489177643/2500000000) := imul_px (-998269157/5000000000) (-489177643/2500000000) hp12 hc12 (by norm_num)
  have hi12 : (-69104639/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-2994121/10000000000) := imul_px (-69104639/10000000000) (-2994121/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (36257471/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (97402969/1250000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (477499547/2000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (805813831/2500000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (1558347/8388608) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (397473/2097152) := rpow_mid 13 (by norm_num) rp204 rp205 h1 h2
  have hx13r : (73057452548550241317/2048000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (731267061812538793/20480000000000000) := imul_nn (73057452548550241317/2048000000000000000) (731267061812538793/20480000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (2231577/524288) (2249447/524288) hx13r (by norm_num)
  have hd13 := dtrig _ (547/128) (8935/524288) (by norm_num) hx13
  have hc13r : (-2202085533/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4095023397/10000000000) := cos_encl2 _ (547/128) (isub (-2202085533/5000000000) (-4095023397/10000000000) (imul_py (-4249905813/10000000000) (-84985773/200000000) pt139.1 hd13.1 (by norm_num)) (imul_nx (-154265253/10000000000) (154265253/10000000000) pt139.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-2281101323/2500000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4489117817/5000000000) := sin_encl2 _ (547/128) (iadd (-2281101323/2500000000) (-4489117817/5000000000) (imul_py (-9051977717/10000000000) (-9050663209/10000000000) pt139.2 hd13.1 (by norm_num)) (imul_nx (-2897103/400000000) (2897103/400000000) pt139.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-2202085533/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-4095023397/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-2281101323/2500000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-4489117817/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-208680521/2500000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-380365099/5000000000) := imul_px (-208680521/2500000000) (-380365099/5000000000) hp13 hc13 (by norm_num)
  have hi13 : (-345869517/2000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-833940897/5000000000) := imul_px (-345869517/2000000000) (-833940897/5000000000) hp13 hs13 (by norm_num)
  have hS13 : (-798464613/10000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (9246777/5000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (13163003/200000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (155537353/1000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (1484373/8388608) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (3030595/16777216) := rpow_mid 14 (by norm_num) rp206 rp207 h1 h2
  have hx14r : (939603373992558457/25600000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (940494055841956169/25600000000000000) := imul_nn (939603373992558457/25600000000000000) (940494055841956169/25600000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (5544079/1048576) (5580657/1048576) hx14r (by norm_num)
  have hd14 := dtrig _ (679/128) (18289/1048576) (by norm_num) hx14
  have hc14r : (5437138517/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1145480403/2000000000) := cos_encl2 _ (679/128) (isub (5437138517/10000000000) (1145480403/2000000000) (imul_nn (5581845681/10000000000) (5582694851/10000000000) pt140.1 hd14.1 (by norm_num)) (imul_nx (-36176791/2500000000) (36176791/2500000000) pt140.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-8393968751/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2049490711/2500000000) := sin_encl2 _ (679/128) (iadd (-8393968751/10000000000) (-2049490711/2500000000) (imul_py (-1659319357/2000000000) (-829533481/1000000000) pt140.2 hd14.1 (by norm_num)) (imul_px (-48685983/5000000000) (48685983/5000000000) pt140.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (5437138517/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (1145480403/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-8393968751/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-2049490711/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (962107373/10000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (517291901/5000000000) := imul_nn (962107373/10000000000) (517291901/5000000000) hp14 hc14 (by norm_num)
  have hi14 : (-1516265853/10000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-1450638139/10000000000) := imul_px (-1516265853/10000000000) (-1450638139/10000000000) hp14 hs14 (by norm_num)
  have hS14 : (4091069/250000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (263269339/2500000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-858115703/10000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (104735391/10000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (2837329/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (2898001/16777216) := rpow_mid 15 (by norm_num) rp210 rp211 h1 h2
  have hx15r : (77133393877967501893/2048000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (30158793450566209/800000000000000) := imul_nn (77133393877967501893/2048000000000000000) (30158793450566209/800000000000000) hT hL15 (by norm_num)
  have hx15 := ared 5 (6550165/1048576) (6587755/1048576) hx15r (by norm_num)
  have hd15 := dtrig _ (6415/1024) (18795/1048576) (by norm_num) hx15
  have hc15r : (4996676713/5000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (2500401097/2500000000) := cos_encl2 _ (6415/1024) (isub (4996676713/5000000000) (2500401097/2500000000) (imul_nn (4998337921/5000000000) (2499570493/2500000000) pt141.1 hd15.1 (by norm_num)) (imul_nx (-207651/625000000) (207651/625000000) pt141.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (-45571297/1250000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-611601/1000000000) := sin_encl2 _ (6415/1024) (iadd (-45571297/1250000000) (-611601/1000000000) (imul_py (-92679041/5000000000) (-11583019/625000000) pt141.2 hd15.1 (by norm_num)) (imul_px (-89606147/5000000000) (89606147/5000000000) pt141.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (4996676713/5000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (2500401097/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (-45571297/1250000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (-611601/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (211256977/1250000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (345524067/2000000000) := imul_nn (211256977/1250000000) (345524067/2000000000) hp15 hc15 (by norm_num)
  have hi15 : (-62973817/10000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (-1034327/10000000000) := imul_px (-62973817/10000000000) (-1034327/10000000000) hp15 hs15 (by norm_num)
  have hS15 : (115856161/625000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (2780697691/10000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-11513619/125000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (12962633/1250000000) := SI_step 14 hI14 hi15 (by norm_num)
  have e1 := imul_py (-122198629/1250000000) (-127441777/2000000000) hM hS15 (by norm_num)
  have e2 := imul_px (-641119683/500000000) (72180599/500000000) hT hI15 (by norm_num)
  have e3 := icmul (633770931/250000000) (1036572201/400000000) (((15:ℕ)):ℝ) (by positivity) hr15 (by norm_num)
  have hPR : (2887713637/2500000000) ≤ PRe 15 σ t ∧ PRe 15 σ t ≤ (668017703/250000000) := iadd (2887713637/2500000000) (668017703/250000000) (iadd (-3449995673/2500000000) (161280619/2000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (25780711201/10000000000) (19354905071/5000000000) hT hS15 (by norm_num)
  have f2 := imul_nx (-18228703/5000000000) (64764107/2000000000) hM hI15 (by norm_num)
  have f3 := icmul (-188921451/2000000000) (-3102981/2000000000) (((15:ℕ)):ℝ) (by positivity) hi15 (by norm_num)
  have hPI : (25472405571/10000000000) ≤ PIm 15 σ t ∧ PIm 15 σ t ≤ (39690874803/10000000000) := isub (25472405571/10000000000) (39690874803/10000000000) (isub (12728445333/5000000000) (9686566887/2500000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (83/128) ≤ σ ∧ σ ≤ (21/32) := ⟨h1, h2⟩
  have h2s : (19/64) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (5/16) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-24294661/400000000) (-290478343/5000000000) hM hr15 (by norm_num)
  have u2 := imul_px (-876652111/10000000000) (-3596281/2500000000) hT hi15 (by norm_num)
  have hY := iadd (-371004659/2500000000) (-59534181/1000000000) u1 u2 (by norm_num)
  have v1 := imul_nn (11752407179/5000000000) (24050027223/10000000000) hT hr15 (by norm_num)
  have v2 := imul_nx (355549/10000000000) (22139233/10000000000) hM hi15 (by norm_num)
  have hYI := isub (187861401/80000000) (12024835837/5000000000) v1 v2 (by norm_num)
  have hm := imul_py (-2307128907/10000000000) (-1114501953/5000000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-1940221261979/10000000000) (-242059290707/1250000000) hm hsq (by norm_num)
  have hwi := imul_nn (20644264221/5000000000) (21751403809/5000000000) hT h2s (by norm_num)
  have g1 := imul_py (-16759828533/500000000) (-16363748483/500000000) hw hr15 (by norm_num)
  have g2 := imul_px (-54790757/2000000000) (-4270583/10000000000) hwi hi15 (by norm_num)
  have hZ := iadd (-67094104889/2000000000) (-327279240243/10000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (3488995881/5000000000) (1878908377/2500000000) hwi hr15 (by norm_num)
  have g4 := imul_nx (200294767/10000000000) (1221831387/1000000000) hw hi15 (by norm_num)
  have hZI := isub (-1310080527/2500000000) (7315338741/10000000000) g3 g4 (by norm_num)
  have hPR2 : (9984800317/10000000000) ≤ PRe2 15 σ t ∧ PRe2 15 σ t ≤ (25644499437/10000000000) := PRe2_encl 15 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (13418456833/10000000000) ≤ PIm2 15 σ t ∧ PIm2 15 σ t ≤ (6997544503/2500000000) := PIm2_encl 15 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (9984800317/10000000000)^2 ≤ PRe2 15 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (13418456833/10000000000)^2 ≤ PIm2 15 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 15 σ t (83/128) (21/32) (14255/1024) (2898001/16777216) (9984800317/10000000000) (13418456833/10000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp15.2 hdR hdI (by norm_num)

end RB2_H_c96
end EM

#print axioms EM.RB2_H_c96.tile0
#print axioms EM.RB2_H_c96.tile1
#print axioms EM.RB2_H_c96.tile2
#print axioms EM.RB2_H_c96.tile3
#print axioms EM.RB2_H_c96.tile4
#print axioms EM.RB2_H_c96.tile5
#print axioms EM.RB2_H_c96.tile6
#print axioms EM.RB2_H_c96.tile7
#print axioms EM.RB2_H_c96.tile8
#print axioms EM.RB2_H_c96.tile9
