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
namespace RB2_H_c98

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

theorem pt0 : ((-1219943929/1250000000) ≤ Real.cos (1721/512) ∧ Real.cos (1721/512) ≤ (-9759551431/10000000000)) ∧ ((-2179714627/10000000000) ≤ Real.sin (1721/512) ∧ Real.sin (1721/512) ≤ (-1089857313/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp1 : (10530895/16777216) ≤ (((2:ℕ)):ℝ)^(-((43/64):ℝ)) :=
  rpow_lo 2 (by norm_num) (43/64) 43 64 (10530895/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp2 : (((2:ℕ)):ℝ)^(-((21/32):ℝ)) ≤ (5322787/8388608) :=
  rpow_hi 2 (by norm_num) (21/32) 42 64 (5322787/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt3 : ((-365010503/400000000) ≤ Real.cos (5571/2048) ∧ Real.cos (5571/2048) ≤ (-4562631287/5000000000)) ∧ ((818036257/2000000000) ≤ Real.sin (5571/2048) ∧ Real.sin (5571/2048) ≤ (2045090643/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp4 : (4009811/8388608) ≤ (((3:ℕ)):ℝ)^(-((43/64):ℝ)) :=
  rpow_lo 3 (by norm_num) (43/64) 43 64 (4009811/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp5 : (((3:ℕ)):ℝ)^(-((21/32):ℝ)) ≤ (8158479/16777216) :=
  rpow_hi 3 (by norm_num) (21/32) 42 64 (8158479/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt6 : ((904776619/1000000000) ≤ Real.cos (901/2048) ∧ Real.cos (901/2048) ≤ (9047766191/10000000000)) ∧ ((851772903/2000000000) ≤ Real.sin (901/2048) ∧ Real.sin (901/2048) ≤ (1064716129/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp7 : (1652535/4194304) ≤ (((4:ℕ)):ℝ)^(-((43/64):ℝ)) :=
  rpow_lo 4 (by norm_num) (43/64) 43 64 (1652535/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp8 : (((4:ℕ)):ℝ)^(-((21/32):ℝ)) ≤ (6754889/16777216) :=
  rpow_hi 4 (by norm_num) (21/32) 42 64 (6754889/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt9 : ((-2299877411/2500000000) ≤ Real.cos (7259/2048) ∧ Real.cos (7259/2048) ≤ (-9199509643/10000000000)) ∧ ((-784066893/2000000000) ≤ Real.sin (7259/2048) ∧ Real.sin (7259/2048) ≤ (-30627613/78125000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp10 : (5689829/16777216) ≤ (((5:ℕ)):ℝ)^(-((43/64):ℝ)) :=
  rpow_lo 5 (by norm_num) (43/64) 43 64 (5689829/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp11 : (((5:ℕ)):ℝ)^(-((21/32):ℝ)) ≤ (5834733/16777216) :=
  rpow_hi 5 (by norm_num) (21/32) 42 64 (5834733/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt12 : ((9797389739/10000000000) ≤ Real.cos (12455/2048) ∧ Real.cos (12455/2048) ≤ (489869487/500000000)) ∧ ((-250348329/1250000000) ≤ Real.sin (12455/2048) ∧ Real.sin (12455/2048) ≤ (-2002786631/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp13 : (5033839/16777216) ≤ (((6:ℕ)):ℝ)^(-((43/64):ℝ)) :=
  rpow_lo 6 (by norm_num) (43/64) 43 64 (5033839/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp14 : (((6:ℕ)):ℝ)^(-((21/32):ℝ)) ≤ (1294191/4194304) :=
  rpow_hi 6 (by norm_num) (21/32) 42 64 (1294191/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt15 : ((-227502401/625000000) ≤ Real.cos (995/512) ∧ Real.cos (995/512) ≤ (-728007683/2000000000)) ∧ ((1862794893/2000000000) ≤ Real.sin (995/512) ∧ Real.sin (995/512) ≤ (4656987233/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp16 : (2269287/8388608) ≤ (((7:ℕ)):ℝ)^(-((43/64):ℝ)) :=
  rpow_lo 7 (by norm_num) (43/64) 43 64 (2269287/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp17 : (((7:ℕ)):ℝ)^(-((21/32):ℝ)) ≤ (4678693/16777216) :=
  rpow_hi 7 (by norm_num) (21/32) 42 64 (4678693/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt18 : ((-7901903021/10000000000) ≤ Real.cos (7785/2048) ∧ Real.cos (7785/2048) ≤ (-395095151/500000000)) ∧ ((-6128615559/10000000000) ≤ Real.sin (7785/2048) ∧ Real.sin (7785/2048) ≤ (-3064307779/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp19 : (4149121/16777216) ≤ (((8:ℕ)):ℝ)^(-((43/64):ℝ)) :=
  rpow_lo 8 (by norm_num) (43/64) 43 64 (4149121/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp20 : (((8:ℕ)):ℝ)^(-((21/32):ℝ)) ≤ (2143075/8388608) :=
  rpow_hi 8 (by norm_num) (21/32) 42 64 (2143075/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt21 : ((6650437697/10000000000) ≤ Real.cos (11141/2048) ∧ Real.cos (11141/2048) ≤ (3325218849/5000000000)) ∧ ((-933505477/1250000000) ≤ Real.sin (11141/2048) ∧ Real.sin (11141/2048) ≤ (-1493608763/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp22 : (3833433/16777216) ≤ (((9:ℕ)):ℝ)^(-((43/64):ℝ)) :=
  rpow_lo 9 (by norm_num) (43/64) 43 64 (3833433/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp23 : (((9:ℕ)):ℝ)^(-((21/32):ℝ)) ≤ (991833/4194304) :=
  rpow_hi 9 (by norm_num) (21/32) 42 64 (991833/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt24 : ((8121043401/10000000000) ≤ Real.cos (319/512) ∧ Real.cos (319/512) ≤ (4060521701/5000000000)) ∧ ((729390307/1250000000) ≤ Real.sin (319/512) ∧ Real.sin (319/512) ≤ (5835122457/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp25 : (1785725/8388608) ≤ (((10:ℕ)):ℝ)^(-((43/64):ℝ)) :=
  rpow_lo 10 (by norm_num) (43/64) 43 64 (1785725/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp26 : (((10:ℕ)):ℝ)^(-((21/32):ℝ)) ≤ (231393/1048576) :=
  rpow_hi 10 (by norm_num) (21/32) 42 64 (231393/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt27 : ((-3694549687/10000000000) ≤ Real.cos (499/256) ∧ Real.cos (499/256) ≤ (-1847274843/5000000000)) ∧ ((580780397/625000000) ≤ Real.sin (499/256) ∧ Real.sin (499/256) ≤ (9292486353/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp28 : (837479/4194304) ≤ (((11:ℕ)):ℝ)^(-((43/64):ℝ)) :=
  rpow_lo 11 (by norm_num) (43/64) 43 64 (837479/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp29 : (((11:ℕ)):ℝ)^(-((21/32):ℝ)) ≤ (3477813/16777216) :=
  rpow_hi 11 (by norm_num) (21/32) 42 64 (3477813/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt30 : ((-499918323/500000000) ≤ Real.cos (6471/2048) ∧ Real.cos (6471/2048) ≤ (-9998366459/10000000000)) ∧ ((-18074331/1000000000) ≤ Real.sin (6471/2048) ∧ Real.sin (6471/2048) ≤ (-180743309/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp31 : (3159691/16777216) ≤ (((12:ℕ)):ℝ)^(-((43/64):ℝ)) :=
  rpow_lo 12 (by norm_num) (43/64) 43 64 (3159691/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp32 : (((12:ℕ)):ℝ)^(-((21/32):ℝ)) ≤ (3284789/16777216) :=
  rpow_hi 12 (by norm_num) (21/32) 42 64 (3284789/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt33 : ((-4249905813/10000000000) ≤ Real.cos (547/128) ∧ Real.cos (547/128) ≤ (-1062476453/2500000000)) ∧ ((-9051977717/10000000000) ≤ Real.sin (547/128) ∧ Real.sin (547/128) ≤ (-2262994429/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp34 : (2994255/16777216) ≤ (((13:ℕ)):ℝ)^(-((43/64):ℝ)) :=
  rpow_lo 13 (by norm_num) (43/64) 43 64 (2994255/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp35 : (((13:ℕ)):ℝ)^(-((21/32):ℝ)) ≤ (3116699/16777216) :=
  rpow_hi 13 (by norm_num) (21/32) 42 64 (3116699/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt36 : ((111653897/200000000) ≤ Real.cos (679/128) ∧ Real.cos (679/128) ≤ (5582694851/10000000000)) ∧ ((-1659319357/2000000000) ≤ Real.sin (679/128) ∧ Real.sin (679/128) ≤ (-518537299/625000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp37 : (1424409/8388608) ≤ (((14:ℕ)):ℝ)^(-((43/64):ℝ)) :=
  rpow_lo 14 (by norm_num) (43/64) 43 64 (1424409/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp38 : (((14:ℕ)):ℝ)^(-((21/32):ℝ)) ≤ (2968751/16777216) :=
  rpow_hi 14 (by norm_num) (21/32) 42 64 (2968751/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt39 : ((9998281971/10000000000) ≤ Real.cos (6415/1024) ∧ Real.cos (6415/1024) ≤ (2499570493/2500000000)) ∧ ((-92679041/5000000000) ≤ Real.sin (6415/1024) ∧ Real.sin (6415/1024) ≤ (-185358081/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp40 : (84993/524288) ≤ (((15:ℕ)):ℝ)^(-((43/64):ℝ)) :=
  rpow_lo 15 (by norm_num) (43/64) 43 64 (84993/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp41 : (((15:ℕ)):ℝ)^(-((21/32):ℝ)) ≤ (1418667/8388608) :=
  rpow_hi 15 (by norm_num) (21/32) 42 64 (1418667/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt42 : ((797022107/1250000000) ≤ Real.cos (1801/2048) ∧ Real.cos (1801/2048) ≤ (6376176857/10000000000)) ∧ ((61628237/80000000) ≤ Real.sin (1801/2048) ∧ Real.sin (1801/2048) ≤ (3851764813/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp43 : (1302181/8388608) ≤ (((16:ℕ)):ℝ)^(-((43/64):ℝ)) :=
  rpow_lo 16 (by norm_num) (43/64) 43 64 (1302181/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp44 : (((16:ℕ)):ℝ)^(-((21/32):ℝ)) ≤ (339959/2097152) :=
  rpow_hi 16 (by norm_num) (21/32) 42 64 (339959/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt45 : ((-30351911/200000000) ≤ Real.cos (3529/2048) ∧ Real.cos (3529/2048) ≤ (-1517595549/10000000000)) ∧ ((1235521801/1250000000) ≤ Real.sin (3529/2048) ∧ Real.sin (3529/2048) ≤ (9884174409/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp46 : (625103/4194304) ≤ (((17:ℕ)):ℝ)^(-((43/64):ℝ)) :=
  rpow_lo 17 (by norm_num) (43/64) 43 64 (625103/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp47 : (((17:ℕ)):ℝ)^(-((21/32):ℝ)) ≤ (1306797/8388608) :=
  rpow_hi 17 (by norm_num) (21/32) 42 64 (1306797/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt48 : ((-4060547693/5000000000) ≤ Real.cos (2579/1024) ∧ Real.cos (2579/1024) ≤ (-1624219077/2000000000)) ∧ ((2917525053/5000000000) ≤ Real.sin (2579/1024) ∧ Real.sin (2579/1024) ≤ (5835050107/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp49 : (37597/262144) ≤ (((18:ℕ)):ℝ)^(-((43/64):ℝ)) :=
  rpow_lo 18 (by norm_num) (43/64) 43 64 (37597/262144) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp50 : (((18:ℕ)):ℝ)^(-((21/32):ℝ)) ≤ (1258687/8388608) :=
  rpow_hi 18 (by norm_num) (21/32) 42 64 (1258687/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt51 : ((-9917019427/10000000000) ≤ Real.cos (3349/1024) ∧ Real.cos (3349/1024) ≤ (-4958509713/5000000000)) ∧ ((-257116759/2000000000) ≤ Real.sin (3349/1024) ∧ Real.sin (3349/1024) ≤ (-642791897/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp52 : (145023/1048576) ≤ (((19:ℕ)):ℝ)^(-((43/64):ℝ)) :=
  rpow_lo 19 (by norm_num) (43/64) 43 64 (145023/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp53 : (((19:ℕ)):ℝ)^(-((21/32):ℝ)) ≤ (607405/4194304) :=
  rpow_hi 19 (by norm_num) (21/32) 42 64 (607405/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt54 : ((-1955666377/2000000000) ≤ Real.cos (3433/1024) ∧ Real.cos (3433/1024) ≤ (-2444582971/2500000000)) ∧ ((-523463559/2500000000) ≤ Real.sin (3433/1024) ∧ Real.sin (3433/1024) ≤ (-418770847/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp55 : (651091/1048576) ≤ (((2:ℕ)):ℝ)^(-((11/16):ℝ)) :=
  rpow_lo 2 (by norm_num) (11/16) 44 64 (651091/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp56 : (((2:ℕ)):ℝ)^(-((43/64):ℝ)) ≤ (2632725/4194304) :=
  rpow_hi 2 (by norm_num) (43/64) 43 64 (2632725/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt57 : ((-1133046367/1250000000) ≤ Real.cos (5541/2048) ∧ Real.cos (5541/2048) ≤ (-1812874187/2000000000)) ∧ ((2111704261/5000000000) ≤ Real.sin (5541/2048) ∧ Real.sin (5541/2048) ≤ (4223408523/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp58 : (3941567/8388608) ≤ (((3:ℕ)):ℝ)^(-((11/16):ℝ)) :=
  rpow_lo 3 (by norm_num) (11/16) 44 64 (3941567/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp59 : (((3:ℕ)):ℝ)^(-((43/64):ℝ)) ≤ (8019627/16777216) :=
  rpow_hi 3 (by norm_num) (43/64) 43 64 (8019627/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt60 : ((4562613067/5000000000) ≤ Real.cos (863/2048) ∧ Real.cos (863/2048) ≤ (1825045227/2000000000)) ∧ ((4090262581/10000000000) ≤ Real.sin (863/2048) ∧ Real.sin (863/2048) ≤ (2045131291/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp61 : (6468499/16777216) ≤ (((4:ℕ)):ℝ)^(-((11/16):ℝ)) :=
  rpow_lo 4 (by norm_num) (11/16) 44 64 (6468499/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp62 : (((4:ℕ)):ℝ)^(-((43/64):ℝ)) ≤ (6610145/16777216) :=
  rpow_hi 4 (by norm_num) (43/64) 43 64 (6610145/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt63 : ((-2319946911/2500000000) ≤ Real.cos (451/128) ∧ Real.cos (451/128) ≤ (-9279787643/10000000000)) ∧ ((-3726330809/10000000000) ≤ Real.sin (451/128) ∧ Real.sin (451/128) ≤ (-465791351/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp64 : (5548529/16777216) ≤ (((5:ℕ)):ℝ)^(-((11/16):ℝ)) :=
  rpow_lo 5 (by norm_num) (11/16) 44 64 (5548529/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp65 : (((5:ℕ)):ℝ)^(-((43/64):ℝ)) ≤ (2844917/8388608) :=
  rpow_hi 5 (by norm_num) (43/64) 43 64 (2844917/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt66 : ((1949552583/2000000000) ≤ Real.cos (12407/2048) ∧ Real.cos (12407/2048) ≤ (2436940729/2500000000)) ∧ ((-3570947/16000000) ≤ Real.sin (12407/2048) ∧ Real.sin (12407/2048) ≤ (-1115920937/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp67 : (4894865/16777216) ≤ (((6:ℕ)):ℝ)^(-((11/16):ℝ)) :=
  rpow_lo 6 (by norm_num) (11/16) 44 64 (4894865/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp68 : (((6:ℕ)):ℝ)^(-((43/64):ℝ)) ≤ (1258461/4194304) :=
  rpow_hi 6 (by norm_num) (43/64) 43 64 (1258461/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt69 : ((-424726377/1250000000) ≤ Real.cos (3927/2048) ∧ Real.cos (3927/2048) ≤ (-679562203/2000000000)) ∧ ((940504547/1000000000) ≤ Real.sin (3927/2048) ∧ Real.sin (3927/2048) ≤ (9405045471/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp70 : (137583/524288) ≤ (((7:ℕ)):ℝ)^(-((11/16):ℝ)) :=
  rpow_lo 7 (by norm_num) (11/16) 44 64 (137583/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp71 : (((7:ℕ)):ℝ)^(-((43/64):ℝ)) ≤ (4538579/16777216) :=
  rpow_hi 7 (by norm_num) (43/64) 43 64 (4538579/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt72 : ((-2016626901/2500000000) ≤ Real.cos (7729/2048) ∧ Real.cos (7729/2048) ≤ (-8066507603/10000000000)) ∧ ((-5910283841/10000000000) ≤ Real.sin (7729/2048) ∧ Real.sin (7729/2048) ≤ (-18469637/31250000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp73 : (4016477/16777216) ≤ (((8:ℕ)):ℝ)^(-((11/16):ℝ)) :=
  rpow_lo 8 (by norm_num) (11/16) 44 64 (4016477/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp74 : (((8:ℕ)):ℝ)^(-((43/64):ℝ)) ≤ (2074563/8388608) :=
  rpow_hi 8 (by norm_num) (43/64) 43 64 (2074563/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt75 : ((643256409/1000000000) ≤ Real.cos (5541/1024) ∧ Real.cos (5541/1024) ≤ (6432564091/10000000000)) ∧ ((-1914127073/2500000000) ≤ Real.sin (5541/1024) ∧ Real.sin (5541/1024) ≤ (-7656508291/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp76 : (3704059/16777216) ≤ (((9:ℕ)):ℝ)^(-((11/16):ℝ)) :=
  rpow_lo 9 (by norm_num) (11/16) 44 64 (3704059/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp77 : (((9:ℕ)):ℝ)^(-((43/64):ℝ)) ≤ (1916719/8388608) :=
  rpow_hi 9 (by norm_num) (43/64) 43 64 (1916719/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt78 : ((8293944527/10000000000) ≤ Real.cos (607/1024) ∧ Real.cos (607/1024) ≤ (518371533/625000000)) ∧ ((2793317211/5000000000) ≤ Real.sin (607/1024) ∧ Real.sin (607/1024) ≤ (5586634423/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp79 : (3445241/16777216) ≤ (((10:ℕ)):ℝ)^(-((11/16):ℝ)) :=
  rpow_lo 10 (by norm_num) (11/16) 44 64 (3445241/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp80 : (((10:ℕ)):ℝ)^(-((43/64):ℝ)) ≤ (3571455/16777216) :=
  rpow_hi 10 (by norm_num) (43/64) 43 64 (3571455/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp81 : (1613363/8388608) ≤ (((11:ℕ)):ℝ)^(-((11/16):ℝ)) :=
  rpow_lo 11 (by norm_num) (11/16) 44 64 (1613363/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp82 : (((11:ℕ)):ℝ)^(-((43/64):ℝ)) ≤ (3349921/16777216) :=
  rpow_hi 11 (by norm_num) (43/64) 43 64 (3349921/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt83 : ((-9998928441/10000000000) ≤ Real.cos (1601/512) ∧ Real.cos (1601/512) ≤ (-249973211/250000000)) ∧ ((18298757/1250000000) ≤ Real.sin (1601/512) ∧ Real.sin (1601/512) ≤ (146390057/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp84 : (1519681/8388608) ≤ (((12:ℕ)):ℝ)^(-((11/16):ℝ)) :=
  rpow_lo 12 (by norm_num) (11/16) 44 64 (1519681/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp85 : (((12:ℕ)):ℝ)^(-((43/64):ℝ)) ≤ (197481/1048576) :=
  rpow_hi 12 (by norm_num) (43/64) 43 64 (197481/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt86 : ((-4552410149/10000000000) ≤ Real.cos (8683/2048) ∧ Real.cos (8683/2048) ≤ (-1138102537/2500000000)) ∧ ((-1112960311/1250000000) ≤ Real.sin (8683/2048) ∧ Real.sin (8683/2048) ≤ (-8903682487/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp87 : (1438313/8388608) ≤ (((13:ℕ)):ℝ)^(-((11/16):ℝ)) :=
  rpow_lo 13 (by norm_num) (11/16) 44 64 (1438313/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp88 : (((13:ℕ)):ℝ)^(-((43/64):ℝ)) ≤ (748565/4194304) :=
  rpow_hi 13 (by norm_num) (43/64) 43 64 (748565/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt89 : ((5291771807/10000000000) ≤ Real.cos (10793/2048) ∧ Real.cos (10793/2048) ≤ (165367869/312500000)) ∧ ((-4242556751/5000000000) ≤ Real.sin (10793/2048) ∧ Real.sin (10793/2048) ≤ (-8485113501/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp90 : (2733735/16777216) ≤ (((14:ℕ)):ℝ)^(-((11/16):ℝ)) :=
  rpow_lo 14 (by norm_num) (11/16) 44 64 (2733735/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp91 : (((14:ℕ)):ℝ)^(-((43/64):ℝ)) ≤ (2848823/16777216) :=
  rpow_hi 14 (by norm_num) (43/64) 43 64 (2848823/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp92 : (1303547/8388608) ≤ (((15:ℕ)):ℝ)^(-((11/16):ℝ)) :=
  rpow_lo 15 (by norm_num) (11/16) 44 64 (1303547/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp93 : (((15:ℕ)):ℝ)^(-((43/64):ℝ)) ≤ (2719781/16777216) :=
  rpow_hi 15 (by norm_num) (43/64) 43 64 (2719781/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt94 : ((-1947781953/2000000000) ≤ Real.cos (6903/2048) ∧ Real.cos (6903/2048) ≤ (-2434727441/2500000000)) ∧ ((-7094257/31250000) ≤ Real.sin (6903/2048) ∧ Real.sin (6903/2048) ≤ (-2270162239/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp95 : (2647019/4194304) ≤ (((2:ℕ)):ℝ)^(-((85/128):ℝ)) :=
  rpow_lo 2 (by norm_num) (85/128) 85 128 (2647019/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp96 : (((2:ℕ)):ℝ)^(-((21/32):ℝ)) ≤ (5322787/8388608) :=
  rpow_hi 2 (by norm_num) (21/32) 84 128 (5322787/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt97 : ((-9182263407/10000000000) ≤ Real.cos (175/64) ∧ Real.cos (175/64) ≤ (-4591131703/5000000000)) ∧ ((792112081/2000000000) ≤ Real.sin (175/64) ∧ Real.sin (175/64) ≤ (1980280203/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp98 : (4044375/8388608) ≤ (((3:ℕ)):ℝ)^(-((85/128):ℝ)) :=
  rpow_lo 3 (by norm_num) (85/128) 85 128 (4044375/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp99 : (((3:ℕ)):ℝ)^(-((21/32):ℝ)) ≤ (8158479/16777216) :=
  rpow_hi 3 (by norm_num) (21/32) 84 128 (8158479/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt100 : ((4484675733/5000000000) ≤ Real.cos (469/1024) ∧ Real.cos (469/1024) ≤ (8969351467/10000000000)) ∧ ((176864849/400000000) ≤ Real.sin (469/1024) ∧ Real.sin (469/1024) ≤ (2210810613/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp101 : (835265/2097152) ≤ (((4:ℕ)):ℝ)^(-((85/128):ℝ)) :=
  rpow_lo 4 (by norm_num) (85/128) 85 128 (835265/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp102 : (((4:ℕ)):ℝ)^(-((21/32):ℝ)) ≤ (6754889/16777216) :=
  rpow_hi 4 (by norm_num) (21/32) 84 128 (6754889/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt103 : ((-4556583561/5000000000) ≤ Real.cos (7303/2048) ∧ Real.cos (7303/2048) ≤ (-9113167121/10000000000)) ∧ ((-51463253/125000000) ≤ Real.sin (7303/2048) ∧ Real.sin (7303/2048) ≤ (-4117060239/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp104 : (5761823/16777216) ≤ (((5:ℕ)):ℝ)^(-((85/128):ℝ)) :=
  rpow_lo 5 (by norm_num) (85/128) 85 128 (5761823/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp105 : (((5:ℕ)):ℝ)^(-((21/32):ℝ)) ≤ (5834733/16777216) :=
  rpow_hi 5 (by norm_num) (21/32) 84 128 (5834733/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt106 : ((9841634943/10000000000) ≤ Real.cos (12503/2048) ∧ Real.cos (12503/2048) ≤ (76887773/78125000)) ∧ ((-443157819/2500000000) ≤ Real.sin (12503/2048) ∧ Real.sin (12503/2048) ≤ (-70905251/400000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp107 : (5104799/16777216) ≤ (((6:ℕ)):ℝ)^(-((85/128):ℝ)) :=
  rpow_lo 6 (by norm_num) (85/128) 85 128 (5104799/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp108 : (((6:ℕ)):ℝ)^(-((21/32):ℝ)) ≤ (1294191/4194304) :=
  rpow_hi 6 (by norm_num) (21/32) 84 128 (1294191/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt109 : ((-775065473/2000000000) ≤ Real.cos (63/32) ∧ Real.cos (63/32) ≤ (-968831841/2500000000)) ∧ ((9218559421/10000000000) ≤ Real.sin (63/32) ∧ Real.sin (63/32) ≤ (4609279711/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp110 : (2304049/8388608) ≤ (((7:ℕ)):ℝ)^(-((85/128):ℝ)) :=
  rpow_lo 7 (by norm_num) (85/128) 85 128 (2304049/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp111 : (((7:ℕ)):ℝ)^(-((21/32):ℝ)) ≤ (4678693/16777216) :=
  rpow_hi 7 (by norm_num) (21/32) 84 128 (4678693/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt112 : ((-1546278141/2000000000) ≤ Real.cos (7841/2048) ∧ Real.cos (7841/2048) ≤ (-483211919/625000000)) ∧ ((-1268473063/2000000000) ≤ Real.sin (7841/2048) ∧ Real.sin (7841/2048) ≤ (-3171182657/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp113 : (1054269/4194304) ≤ (((8:ℕ)):ℝ)^(-((85/128):ℝ)) :=
  rpow_lo 8 (by norm_num) (85/128) 85 128 (1054269/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp114 : (((8:ℕ)):ℝ)^(-((21/32):ℝ)) ≤ (2143075/8388608) :=
  rpow_hi 8 (by norm_num) (21/32) 84 128 (2143075/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt115 : ((1716585723/2500000000) ≤ Real.cos (11201/2048) ∧ Real.cos (11201/2048) ≤ (6866342893/10000000000)) ∧ ((-7270029937/10000000000) ≤ Real.sin (11201/2048) ∧ Real.sin (11201/2048) ≤ (-454376871/625000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp116 : (1949903/8388608) ≤ (((9:ℕ)):ℝ)^(-((85/128):ℝ)) :=
  rpow_lo 9 (by norm_num) (85/128) 85 128 (1949903/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp117 : (((9:ℕ)):ℝ)^(-((21/32):ℝ)) ≤ (991833/4194304) :=
  rpow_hi 9 (by norm_num) (21/32) 84 128 (991833/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt118 : ((397035003/500000000) ≤ Real.cos (669/1024) ∧ Real.cos (669/1024) ≤ (7940700061/10000000000)) ∧ ((6078263119/10000000000) ≤ Real.sin (669/1024) ∧ Real.sin (669/1024) ≤ (75978289/125000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp119 : (1818139/8388608) ≤ (((10:ℕ)):ℝ)^(-((85/128):ℝ)) :=
  rpow_lo 10 (by norm_num) (85/128) 85 128 (1818139/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp120 : (((10:ℕ)):ℝ)^(-((21/32):ℝ)) ≤ (231393/1048576) :=
  rpow_hi 10 (by norm_num) (21/32) 84 128 (231393/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt121 : ((-3987567083/10000000000) ≤ Real.cos (4057/2048) ∧ Real.cos (4057/2048) ≤ (-1993783541/5000000000)) ∧ ((4585283763/5000000000) ≤ Real.sin (4057/2048) ∧ Real.sin (4057/2048) ≤ (9170567527/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp122 : (3413263/16777216) ≤ (((11:ℕ)):ℝ)^(-((85/128):ℝ)) :=
  rpow_lo 11 (by norm_num) (85/128) 85 128 (3413263/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp123 : (((11:ℕ)):ℝ)^(-((21/32):ℝ)) ≤ (3477813/16777216) :=
  rpow_hi 11 (by norm_num) (21/32) 84 128 (3477813/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt124 : ((-2496776143/2500000000) ≤ Real.cos (3269/1024) ∧ Real.cos (3269/1024) ≤ (-9987104571/10000000000)) ∧ ((-507683251/10000000000) ≤ Real.sin (3269/1024) ∧ Real.sin (3269/1024) ≤ (-2030733/40000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp125 : (3221631/16777216) ≤ (((12:ℕ)):ℝ)^(-((85/128):ℝ)) :=
  rpow_lo 12 (by norm_num) (85/128) 85 128 (3221631/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp126 : (((12:ℕ)):ℝ)^(-((21/32):ℝ)) ≤ (3284789/16777216) :=
  rpow_hi 12 (by norm_num) (21/32) 84 128 (3284789/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt127 : ((-787618009/2000000000) ≤ Real.cos (4411/1024) ∧ Real.cos (4411/1024) ≤ (-984522511/2500000000)) ∧ ((-287247591/312500000) ≤ Real.sin (4411/1024) ∧ Real.sin (4411/1024) ≤ (-9191922911/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp128 : (1527431/8388608) ≤ (((13:ℕ)):ℝ)^(-((85/128):ℝ)) :=
  rpow_lo 13 (by norm_num) (85/128) 85 128 (1527431/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp129 : (((13:ℕ)):ℝ)^(-((21/32):ℝ)) ≤ (3116699/16777216) :=
  rpow_hi 13 (by norm_num) (21/32) 84 128 (3116699/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt130 : ((5866908901/10000000000) ≤ Real.cos (10935/2048) ∧ Real.cos (10935/2048) ≤ (2933454451/5000000000)) ∧ ((-8098109653/10000000000) ≤ Real.sin (10935/2048) ∧ Real.sin (10935/2048) ≤ (-2024527413/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp131 : (727041/4194304) ≤ (((14:ℕ)):ℝ)^(-((85/128):ℝ)) :=
  rpow_lo 14 (by norm_num) (85/128) 85 128 (727041/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp132 : (((14:ℕ)):ℝ)^(-((21/32):ℝ)) ≤ (2968751/16777216) :=
  rpow_hi 14 (by norm_num) (21/32) 84 128 (2968751/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt133 : ((399941467/400000000) ≤ Real.cos (12903/2048) ∧ Real.cos (12903/2048) ≤ (2499634169/2500000000)) ∧ ((17106827/1000000000) ≤ Real.sin (12903/2048) ∧ Real.sin (12903/2048) ≤ (171068271/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp134 : (2777931/16777216) ≤ (((15:ℕ)):ℝ)^(-((85/128):ℝ)) :=
  rpow_lo 15 (by norm_num) (85/128) 85 128 (2777931/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp135 : (((15:ℕ)):ℝ)^(-((21/32):ℝ)) ≤ (1418667/8388608) :=
  rpow_hi 15 (by norm_num) (21/32) 84 128 (1418667/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp136 : (10530895/16777216) ≤ (((2:ℕ)):ℝ)^(-((43/64):ℝ)) :=
  rpow_lo 2 (by norm_num) (43/64) 86 128 (10530895/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp137 : (((2:ℕ)):ℝ)^(-((85/128):ℝ)) ≤ (10588081/16777216) :=
  rpow_hi 2 (by norm_num) (85/128) 85 128 (10588081/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp138 : (4009811/8388608) ≤ (((3:ℕ)):ℝ)^(-((43/64):ℝ)) :=
  rpow_lo 3 (by norm_num) (43/64) 86 128 (4009811/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp139 : (((3:ℕ)):ℝ)^(-((85/128):ℝ)) ≤ (8088755/16777216) :=
  rpow_hi 3 (by norm_num) (85/128) 85 128 (8088755/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp140 : (1652535/4194304) ≤ (((4:ℕ)):ℝ)^(-((43/64):ℝ)) :=
  rpow_lo 4 (by norm_num) (43/64) 86 128 (1652535/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp141 : (((4:ℕ)):ℝ)^(-((85/128):ℝ)) ≤ (6682125/16777216) :=
  rpow_hi 4 (by norm_num) (85/128) 85 128 (6682125/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp142 : (5689829/16777216) ≤ (((5:ℕ)):ℝ)^(-((43/64):ℝ)) :=
  rpow_lo 5 (by norm_num) (43/64) 86 128 (5689829/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp143 : (((5:ℕ)):ℝ)^(-((85/128):ℝ)) ≤ (1440457/4194304) :=
  rpow_hi 5 (by norm_num) (85/128) 85 128 (1440457/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp144 : (5033839/16777216) ≤ (((6:ℕ)):ℝ)^(-((43/64):ℝ)) :=
  rpow_lo 6 (by norm_num) (43/64) 86 128 (5033839/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp145 : (((6:ℕ)):ℝ)^(-((85/128):ℝ)) ≤ (1276201/4194304) :=
  rpow_hi 6 (by norm_num) (85/128) 85 128 (1276201/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp146 : (2269287/8388608) ≤ (((7:ℕ)):ℝ)^(-((43/64):ℝ)) :=
  rpow_lo 7 (by norm_num) (43/64) 86 128 (2269287/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp147 : (((7:ℕ)):ℝ)^(-((85/128):ℝ)) ≤ (4608103/16777216) :=
  rpow_hi 7 (by norm_num) (85/128) 85 128 (4608103/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp148 : (4149121/16777216) ≤ (((8:ℕ)):ℝ)^(-((43/64):ℝ)) :=
  rpow_lo 8 (by norm_num) (43/64) 86 128 (4149121/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp149 : (((8:ℕ)):ℝ)^(-((85/128):ℝ)) ≤ (4217081/16777216) :=
  rpow_hi 8 (by norm_num) (85/128) 85 128 (4217081/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp150 : (3833433/16777216) ≤ (((9:ℕ)):ℝ)^(-((43/64):ℝ)) :=
  rpow_lo 9 (by norm_num) (43/64) 86 128 (3833433/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp151 : (((9:ℕ)):ℝ)^(-((85/128):ℝ)) ≤ (3899811/16777216) :=
  rpow_hi 9 (by norm_num) (85/128) 85 128 (3899811/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp152 : (1785725/8388608) ≤ (((10:ℕ)):ℝ)^(-((43/64):ℝ)) :=
  rpow_lo 10 (by norm_num) (43/64) 86 128 (1785725/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp153 : (((10:ℕ)):ℝ)^(-((85/128):ℝ)) ≤ (3636283/16777216) :=
  rpow_hi 10 (by norm_num) (85/128) 85 128 (3636283/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp154 : (837479/4194304) ≤ (((11:ℕ)):ℝ)^(-((43/64):ℝ)) :=
  rpow_lo 11 (by norm_num) (43/64) 86 128 (837479/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp155 : (((11:ℕ)):ℝ)^(-((85/128):ℝ)) ≤ (853317/4194304) :=
  rpow_hi 11 (by norm_num) (85/128) 85 128 (853317/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp156 : (3159691/16777216) ≤ (((12:ℕ)):ℝ)^(-((43/64):ℝ)) :=
  rpow_lo 12 (by norm_num) (43/64) 86 128 (3159691/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp157 : (((12:ℕ)):ℝ)^(-((85/128):ℝ)) ≤ (805409/4194304) :=
  rpow_hi 12 (by norm_num) (85/128) 85 128 (805409/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp158 : (2994255/16777216) ≤ (((13:ℕ)):ℝ)^(-((43/64):ℝ)) :=
  rpow_lo 13 (by norm_num) (43/64) 86 128 (2994255/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp159 : (((13:ℕ)):ℝ)^(-((85/128):ℝ)) ≤ (3054867/16777216) :=
  rpow_hi 13 (by norm_num) (85/128) 85 128 (3054867/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp160 : (1424409/8388608) ≤ (((14:ℕ)):ℝ)^(-((43/64):ℝ)) :=
  rpow_lo 14 (by norm_num) (43/64) 86 128 (1424409/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp161 : (((14:ℕ)):ℝ)^(-((85/128):ℝ)) ≤ (2908169/16777216) :=
  rpow_hi 14 (by norm_num) (85/128) 85 128 (2908169/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt162 : ((-1943485977/2000000000) ≤ Real.cos (3461/1024) ∧ Real.cos (3461/1024) ≤ (-2429357471/2500000000)) ∧ ((-1180207231/5000000000) ≤ Real.sin (3461/1024) ∧ Real.sin (3461/1024) ≤ (-2360414461/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt163 : ((-4619646111/5000000000) ≤ Real.cos (2815/1024) ∧ Real.cos (2815/1024) ≤ (-9239292221/10000000000)) ∧ ((3825634489/10000000000) ≤ Real.sin (2815/1024) ∧ Real.sin (2815/1024) ≤ (382563449/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt164 : ((177715409/200000000) ≤ Real.cos (61/128) ∧ Real.cos (61/128) ≤ (8885770451/10000000000)) ∧ ((2293637041/5000000000) ≤ Real.sin (61/128) ∧ Real.sin (61/128) ≤ (4587274083/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt165 : ((-4512361329/5000000000) ≤ Real.cos (3673/1024) ∧ Real.cos (3673/1024) ≤ (-9024722657/10000000000)) ∧ ((-1076869913/2500000000) ≤ Real.sin (3673/1024) ∧ Real.sin (3673/1024) ≤ (-4307479651/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt166 : ((2470306433/2500000000) ≤ Real.cos (1569/256) ∧ Real.cos (1569/256) ≤ (9881225733/10000000000)) ∧ ((-307335519/2000000000) ≤ Real.sin (1569/256) ∧ Real.sin (1569/256) ≤ (-768338797/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt167 : ((-4112569357/10000000000) ≤ Real.cos (4085/2048) ∧ Real.cos (4085/2048) ≤ (-1028142339/2500000000)) ∧ ((9115194637/10000000000) ≤ Real.sin (4085/2048) ∧ Real.sin (4085/2048) ≤ (4557597319/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt168 : ((-3777549069/5000000000) ≤ Real.cos (7897/2048) ∧ Real.cos (7897/2048) ≤ (-7555098137/10000000000)) ∧ ((-3275686651/5000000000) ≤ Real.sin (7897/2048) ∧ Real.sin (7897/2048) ≤ (-6551373301/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt169 : ((141458083/200000000) ≤ Real.cos (2815/512) ∧ Real.cos (2815/512) ≤ (7072904151/10000000000)) ∧ ((-7069230997/10000000000) ≤ Real.sin (2815/512) ∧ Real.sin (2815/512) ≤ (-1767307749/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt170 : ((3876539887/5000000000) ≤ Real.cos (175/256) ∧ Real.cos (175/256) ≤ (310123191/400000000)) ∧ ((1263166719/2000000000) ≤ Real.sin (175/256) ∧ Real.sin (175/256) ≤ (1578958399/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt171 : ((-4272153781/10000000000) ≤ Real.cos (4121/2048) ∧ Real.cos (4121/2048) ≤ (-213607689/500000000)) ∧ ((2260374721/2500000000) ≤ Real.sin (4121/2048) ∧ Real.sin (4121/2048) ≤ (1808299777/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt172 : ((-79717971/80000000) ≤ Real.cos (3303/1024) ∧ Real.cos (3303/1024) ≤ (-4982373187/5000000000)) ∧ ((-167789117/2000000000) ≤ Real.sin (3303/1024) ∧ Real.sin (3303/1024) ≤ (-52434099/625000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt173 : ((-906556237/2500000000) ≤ Real.cos (8891/2048) ∧ Real.cos (8891/2048) ≤ (-3626224947/10000000000)) ∧ ((-9319361171/10000000000) ≤ Real.sin (8891/2048) ∧ Real.sin (8891/2048) ≤ (-931936117/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt174 : ((6147924161/10000000000) ≤ Real.cos (11007/2048) ∧ Real.cos (11007/2048) ≤ (3073962081/5000000000)) ∧ ((-394344483/500000000) ≤ Real.sin (11007/2048) ∧ Real.sin (11007/2048) ≤ (-7886889659/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt175 : ((199721973/200000000) ≤ Real.cos (27/512) ∧ Real.cos (27/512) ≤ (9986098651/10000000000)) ∧ ((527099367/10000000000) ≤ Real.sin (27/512) ∧ Real.sin (27/512) ≤ (65887421/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt176 : ((289768161/500000000) ≤ Real.cos (1951/2048) ∧ Real.cos (1951/2048) ≤ (5795363221/10000000000)) ∧ ((8149464101/10000000000) ≤ Real.sin (1951/2048) ∧ Real.sin (1951/2048) ≤ (4074732051/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp177 : (1330695/8388608) ≤ (((16:ℕ)):ℝ)^(-((85/128):ℝ)) :=
  rpow_lo 16 (by norm_num) (85/128) 85 128 (1330695/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp178 : (((16:ℕ)):ℝ)^(-((21/32):ℝ)) ≤ (339959/2097152) :=
  rpow_hi 16 (by norm_num) (21/32) 84 128 (339959/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp179 : (84993/524288) ≤ (((15:ℕ)):ℝ)^(-((43/64):ℝ)) :=
  rpow_lo 15 (by norm_num) (43/64) 86 128 (84993/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp180 : (((15:ℕ)):ℝ)^(-((85/128):ℝ)) ≤ (173621/1048576) :=
  rpow_hi 15 (by norm_num) (85/128) 85 128 (173621/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt181 : ((3044926573/5000000000) ≤ Real.cos (469/512) ∧ Real.cos (469/512) ≤ (6089853147/10000000000)) ∧ ((1586362993/2000000000) ≤ Real.sin (469/512) ∧ Real.sin (469/512) ≤ (3965907483/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp182 : (1246973/8388608) ≤ (((16:ℕ)):ℝ)^(-((11/16):ℝ)) :=
  rpow_lo 16 (by norm_num) (11/16) 44 64 (1246973/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp183 : (((16:ℕ)):ℝ)^(-((43/64):ℝ)) ≤ (2604367/16777216) :=
  rpow_hi 16 (by norm_num) (43/64) 43 64 (2604367/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt184 : ((-2942597/15625000) ≤ Real.cos (3605/2048) ∧ Real.cos (3605/2048) ≤ (-1883262079/10000000000)) ∧ ((1964213063/2000000000) ≤ Real.sin (3605/2048) ∧ Real.sin (3605/2048) ≤ (2455266329/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp185 : (299017/2097152) ≤ (((17:ℕ)):ℝ)^(-((11/16):ℝ)) :=
  rpow_lo 17 (by norm_num) (11/16) 44 64 (299017/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp186 : (((17:ℕ)):ℝ)^(-((43/64):ℝ)) ≤ (2500417/16777216) :=
  rpow_hi 17 (by norm_num) (43/64) 43 64 (2500417/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt187 : ((-562773303/2500000000) ≤ Real.cos (1841/1024) ∧ Real.cos (1841/1024) ≤ (-2251093211/10000000000)) ∧ ((2435833781/2500000000) ≤ Real.sin (1841/1024) ∧ Real.sin (1841/1024) ≤ (77946681/80000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt188 : ((-8541583871/10000000000) ≤ Real.cos (2657/1024) ∧ Real.cos (2657/1024) ≤ (-854158387/1000000000)) ∧ ((5200129323/10000000000) ≤ Real.sin (2657/1024) ∧ Real.sin (2657/1024) ≤ (1300032331/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp189 : (574989/4194304) ≤ (((18:ℕ)):ℝ)^(-((11/16):ℝ)) :=
  rpow_lo 18 (by norm_num) (11/16) 44 64 (574989/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp190 : (((18:ℕ)):ℝ)^(-((43/64):ℝ)) ≤ (2406213/16777216) :=
  rpow_hi 18 (by norm_num) (43/64) 43 64 (2406213/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt191 : ((-305857467/312500000) ≤ Real.cos (6857/2048) ∧ Real.cos (6857/2048) ≤ (-9787438943/10000000000)) ∧ ((-2050862971/10000000000) ≤ Real.sin (6857/2048) ∧ Real.sin (6857/2048) ≤ (-205086297/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp192 : (2216033/16777216) ≤ (((19:ℕ)):ℝ)^(-((11/16):ℝ)) :=
  rpow_lo 19 (by norm_num) (11/16) 44 64 (2216033/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp193 : (((19:ℕ)):ℝ)^(-((43/64):ℝ)) ≤ (2320373/16777216) :=
  rpow_hi 19 (by norm_num) (43/64) 43 64 (2320373/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt194 : ((-4850533659/5000000000) ≤ Real.cos (867/256) ∧ Real.cos (867/256) ≤ (-9701067317/10000000000)) ∧ ((-2426786537/10000000000) ≤ Real.sin (867/256) ∧ Real.sin (867/256) ≤ (-303348317/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp195 : (10819925/16777216) ≤ (((2:ℕ)):ℝ)^(-((81/128):ℝ)) :=
  rpow_lo 2 (by norm_num) (81/128) 81 128 (10819925/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp196 : (((2:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (10878681/16777216) :=
  rpow_hi 2 (by norm_num) (5/8) 80 128 (10878681/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt197 : ((-9279854037/10000000000) ≤ Real.cos (1413/512) ∧ Real.cos (1413/512) ≤ (-2319963509/2500000000)) ∧ ((1863082731/5000000000) ≤ Real.sin (1413/512) ∧ Real.sin (1413/512) ≤ (3726165463/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp198 : (1046409/2097152) ≤ (((3:ℕ)):ℝ)^(-((81/128):ℝ)) :=
  rpow_lo 3 (by norm_num) (81/128) 81 128 (1046409/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp199 : (((3:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (2110859/4194304) :=
  rpow_hi 3 (by norm_num) (5/8) 80 128 (2110859/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt200 : ((4411112657/5000000000) ≤ Real.cos (251/512) ∧ Real.cos (251/512) ≤ (1764445063/2000000000)) ∧ ((14713521/31250000) ≤ Real.sin (251/512) ∧ Real.sin (251/512) ≤ (4708326721/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp201 : (6977963/16777216) ≤ (((4:ℕ)):ℝ)^(-((81/128):ℝ)) :=
  rpow_lo 4 (by norm_num) (81/128) 81 128 (6977963/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp202 : (((4:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (7053953/16777216) :=
  rpow_hi 4 (by norm_num) (5/8) 80 128 (7053953/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt203 : ((-2238536619/2500000000) ≤ Real.cos (7379/2048) ∧ Real.cos (7379/2048) ≤ (-358165859/400000000)) ∧ ((-2226166037/5000000000) ≤ Real.sin (7379/2048) ∧ Real.sin (7379/2048) ≤ (-4452332073/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp204 : (6059025/16777216) ≤ (((5:ℕ)):ℝ)^(-((81/128):ℝ)) :=
  rpow_lo 5 (by norm_num) (81/128) 81 128 (6059025/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp205 : (((5:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (383481/1048576) :=
  rpow_hi 5 (by norm_num) (5/8) 80 128 (383481/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt206 : ((9906709689/10000000000) ≤ Real.cos (3147/512) ∧ Real.cos (3147/512) ≤ (990670969/1000000000)) ∧ ((-272551143/2000000000) ≤ Real.sin (3147/512) ∧ Real.sin (3147/512) ≤ (-681377857/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp207 : (5398783/16777216) ≤ (((6:ℕ)):ℝ)^(-((81/128):ℝ)) :=
  rpow_lo 6 (by norm_num) (81/128) 81 128 (5398783/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp208 : (((6:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (1368723/4194304) :=
  rpow_hi 6 (by norm_num) (5/8) 80 128 (1368723/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt209 : ((-535674197/1250000000) ≤ Real.cos (1031/512) ∧ Real.cos (1031/512) ≤ (-171415743/400000000)) ∧ ((2258807787/2500000000) ≤ Real.sin (1031/512) ∧ Real.sin (1031/512) ≤ (9035231149/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp210 : (4897011/16777216) ≤ (((7:ℕ)):ℝ)^(-((81/128):ℝ)) :=
  rpow_lo 7 (by norm_num) (81/128) 81 128 (4897011/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp211 : (((7:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (4972031/16777216) :=
  rpow_hi 7 (by norm_num) (5/8) 80 128 (4972031/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt212 : ((-148383291/200000000) ≤ Real.cos (7939/2048) ∧ Real.cos (7939/2048) ≤ (-7419164549/10000000000)) ∧ ((-6704923369/10000000000) ≤ Real.sin (7939/2048) ∧ Real.sin (7939/2048) ≤ (-838115421/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp213 : (4500213/16777216) ≤ (((8:ℕ)):ℝ)^(-((81/128):ℝ)) :=
  rpow_lo 8 (by norm_num) (81/128) 81 128 (4500213/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp214 : (((8:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (4573923/16777216) :=
  rpow_hi 8 (by norm_num) (5/8) 80 128 (4573923/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt215 : ((112914283/156250000) ≤ Real.cos (11305/2048) ∧ Real.cos (11305/2048) ≤ (7226514113/10000000000)) ∧ ((-276485063/400000000) ≤ Real.sin (11305/2048) ∧ Real.sin (11305/2048) ≤ (-3456063287/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp216 : (2088493/8388608) ≤ (((9:ℕ)):ℝ)^(-((81/128):ℝ)) :=
  rpow_lo 9 (by norm_num) (81/128) 81 128 (2088493/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp217 : (((9:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (132791/524288) :=
  rpow_hi 9 (by norm_num) (5/8) 80 128 (132791/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt218 : ((950763437/1250000000) ≤ Real.cos (1447/2048) ∧ Real.cos (1447/2048) ≤ (7606107497/10000000000)) ∧ ((1623020501/2500000000) ≤ Real.sin (1447/2048) ∧ Real.sin (1447/2048) ≤ (1298416401/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp219 : (3907573/16777216) ≤ (((10:ℕ)):ℝ)^(-((81/128):ℝ)) :=
  rpow_lo 10 (by norm_num) (81/128) 81 128 (3907573/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp220 : (((10:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (3978507/16777216) :=
  rpow_hi 10 (by norm_num) (5/8) 80 128 (3978507/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt221 : ((-4487235343/10000000000) ≤ Real.cos (2085/1024) ∧ Real.cos (2085/1024) ≤ (-2243617671/5000000000)) ∧ ((8936706271/10000000000) ≤ Real.sin (2085/1024) ∧ Real.sin (2085/1024) ≤ (279272071/312500000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp222 : (919715/4194304) ≤ (((11:ℕ)):ℝ)^(-((81/128):ℝ)) :=
  rpow_lo 11 (by norm_num) (81/128) 81 128 (919715/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp223 : (((11:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (3748433/16777216) :=
  rpow_hi 11 (by norm_num) (5/8) 80 128 (3748433/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt224 : ((-9941296761/10000000000) ≤ Real.cos (13/4) ∧ Real.cos (13/4) ≤ (-248532419/250000000)) ∧ ((-540975673/5000000000) ≤ Real.sin (13/4) ∧ Real.sin (13/4) ≤ (-216390269/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp225 : (3481771/16777216) ≤ (((12:ℕ)):ℝ)^(-((81/128):ℝ)) :=
  rpow_lo 12 (by norm_num) (81/128) 81 128 (3481771/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp226 : (((12:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (3550029/16777216) :=
  rpow_hi 12 (by norm_num) (5/8) 80 128 (3550029/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt227 : ((-677691429/2000000000) ≤ Real.cos (8943/2048) ∧ Real.cos (8943/2048) ≤ (-423557143/1250000000)) ∧ ((-9408419537/10000000000) ≤ Real.sin (8943/2048) ∧ Real.sin (8943/2048) ≤ (-588026221/625000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp228 : (827451/4194304) ≤ (((13:ℕ)):ℝ)^(-((81/128):ℝ)) :=
  rpow_lo 13 (by norm_num) (81/128) 81 128 (827451/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp229 : (((13:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (1688401/8388608) :=
  rpow_hi 13 (by norm_num) (5/8) 80 128 (1688401/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt230 : ((3174973443/5000000000) ≤ Real.cos (2765/512) ∧ Real.cos (2765/512) ≤ (6349946887/10000000000)) ∧ ((-3862582509/5000000000) ≤ Real.sin (2765/512) ∧ Real.sin (2765/512) ≤ (-7725165017/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp231 : (3158169/16777216) ≤ (((14:ℕ)):ℝ)^(-((81/128):ℝ)) :=
  rpow_lo 14 (by norm_num) (81/128) 81 128 (3158169/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp232 : (((14:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (805991/4194304) :=
  rpow_hi 14 (by norm_num) (5/8) 80 128 (805991/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt233 : ((9968343999/10000000000) ≤ Real.cos (163/2048) ∧ Real.cos (163/2048) ≤ (1246043/1250000)) ∧ ((198764607/2500000000) ≤ Real.sin (163/2048) ∧ Real.sin (163/2048) ≤ (795058429/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp234 : (755813/4194304) ≤ (((15:ℕ)):ℝ)^(-((81/128):ℝ)) :=
  rpow_lo 15 (by norm_num) (81/128) 81 128 (755813/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp235 : (((15:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (771975/4194304) :=
  rpow_hi 15 (by norm_num) (5/8) 80 128 (771975/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt236 : ((5570387673/10000000000) ≤ Real.cos (2007/2048) ∧ Real.cos (2007/2048) ≤ (2785193837/5000000000)) ∧ ((8304864909/10000000000) ≤ Real.sin (2007/2048) ∧ Real.sin (2007/2048) ≤ (830486491/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp237 : (2902267/16777216) ≤ (((16:ℕ)):ℝ)^(-((81/128):ℝ)) :=
  rpow_lo 16 (by norm_num) (81/128) 81 128 (2902267/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp238 : (((16:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (2965823/16777216) :=
  rpow_hi 16 (by norm_num) (5/8) 80 128 (2965823/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt239 : ((-504272639/2000000000) ≤ Real.cos (3739/2048) ∧ Real.cos (3739/2048) ≤ (-1260681597/5000000000)) ∧ ((9676917259/10000000000) ≤ Real.sin (3739/2048) ∧ Real.sin (3739/2048) ≤ (483845863/500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp240 : (2793033/16777216) ≤ (((17:ℕ)):ℝ)^(-((81/128):ℝ)) :=
  rpow_lo 17 (by norm_num) (81/128) 81 128 (2793033/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp241 : (((17:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (1427775/8388608) :=
  rpow_hi 17 (by norm_num) (5/8) 80 128 (1427775/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile0 (σ t : ℝ) (h1 : (21/32) ≤ σ) (h2 : σ ≤ (43/64)) (h3 : (28483/2048) ≤ t) (h4 : t ≤ (14255/1024)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (28483/2048) ≤ t ∧ t ≤ (14255/1024) := ⟨h3, h4⟩
  have hM : (-11/32) ≤ σ - 1 ∧ σ - 1 ≤ (-21/64) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (10530895/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5322787/8388608) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2r : (9871455571931197881/1024000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (988081305889468867/102400000000000000) := imul_nn (9871455571931197881/1024000000000000000) (988081305889468867/102400000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (3519659/1048576) (3529557/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (1721/512) (4949/1048576) (by norm_num) hx2
  have hc2r : (-4884919553/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1949831011/2000000000) := cos_encl2 _ (1721/512) (isub (-4884919553/5000000000) (-1949831011/2000000000) (imul_py (-1219943929/1250000000) (-9759442729/10000000000) pt0.1 hd2.1 (by norm_num)) (imul_nx (-5143837/5000000000) (5143837/5000000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-556444279/2500000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2133627859/10000000000) := sin_encl2 _ (1721/512) (iadd (-556444279/2500000000) (-2133627859/10000000000) (imul_py (-2179714627/10000000000) (-544922587/2500000000) pt0.2 hd2.1 (by norm_num)) (imul_nx (-46062489/10000000000) (46062489/10000000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-4884919553/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-1949831011/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-556444279/2500000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-2133627859/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-247968543/400000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-1529862407/2500000000) := imul_px (-247968543/400000000) (-1529862407/2500000000) hp2 hc2 (by norm_num)
  have hi2 : (-1412312687/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-167407177/1250000000) := imul_px (-1412312687/10000000000) (-167407177/1250000000) hp2 hs2 (by norm_num)
  have hS2 : (152031457/400000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (970137593/2500000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-1412312687/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-167407177/1250000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (4009811/8388608) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (8158479/16777216) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3r : (15645886909053615487/1024000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (3132143634995316149/204800000000000000) := imul_nn (15645886909053615487/1024000000000000000) (3132143634995316149/204800000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (177787/65536) (178757/65536) hx3r (by norm_num)
  have hd3 := dtrig _ (5571/2048) (485/65536) (by norm_num) hx3
  have hc3r : (-4577766007/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-36378973/40000000) := cos_encl2 _ (5571/2048) (isub (-4577766007/5000000000) (-36378973/40000000) (imul_py (-365010503/400000000) (-9125012689/10000000000) pt3.1 hd3.1 (by norm_num)) (imul_px (-30269439/10000000000) (30269439/10000000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (2011268829/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (1039428227/2500000000) := sin_encl2 _ (5571/2048) (iadd (2011268829/5000000000) (1039428227/2500000000) (imul_nn (25562933/62500000) (2045090643/5000000000) pt3.2 hd3.1 (by norm_num)) (imul_nx (-33765811/5000000000) (33765811/5000000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-4577766007/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-36378973/40000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (2011268829/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (1039428227/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-4452181797/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-869469679/2000000000) := imul_px (-4452181797/10000000000) (-869469679/2000000000) hp3 hc3 (by norm_num)
  have hi3 : (961400017/5000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (505456529/2500000000) := imul_nn (961400017/5000000000) (505456529/2500000000) hp3 hs3 (by norm_num)
  have hS3 : (-162848843/2500000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-466798023/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (510487347/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (6825687/100000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (1652535/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (6754889/16777216) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4r : (19742911143875640357/1024000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (197616261177767189/10240000000000000) := imul_nn (19742911143875640357/1024000000000000000) (197616261177767189/10240000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (225773/524288) (235539/524288) hx4r (by norm_num)
  have hd4 := dtrig _ (901/2048) (4883/524288) (by norm_num) hx4
  have hc4r : (1801541697/2000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9087431481/10000000000) := cos_encl2 _ (901/2048) (isub (1801541697/2000000000) (9087431481/10000000000) (imul_nn (361894951/400000000) (9047766191/10000000000) pt6.1 hd4.1 (by norm_num)) (imul_px (-3966529/1000000000) (3966529/1000000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (4174412677/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4343131641/10000000000) := sin_encl2 _ (901/2048) (iadd (4174412677/10000000000) (4343131641/10000000000) (imul_nn (2129339901/5000000000) (1064716129/2500000000) pt6.2 hd4.1 (by norm_num)) (imul_px (-674137/80000000) (674137/80000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (1801541697/2000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (9087431481/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (4174412677/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (4343131641/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (887248131/2500000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (3658806739/10000000000) := imul_nn (887248131/2500000000) (3658806739/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (1644697917/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (874321823/5000000000) := imul_nn (1644697917/10000000000) (874321823/5000000000) hp4 hs4 (by norm_num)
  have hS4 : (90549911/312500000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (798002179/2500000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (134699079/625000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (1215606173/5000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (5689829/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (5834733/16777216) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5r : (45841620059833895661/2048000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (458850748835215649/20480000000000000) := imul_nn (45841620059833895661/2048000000000000000) (458850748835215649/20480000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3705245/1048576) (3727971/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (7259/2048) (11363/1048576) (by norm_num) hx5
  have hc5r : (-4620996373/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4578243191/5000000000) := cos_encl2 _ (7259/2048) (isub (-4620996373/5000000000) (-4578243191/5000000000) (imul_py (-2299877411/2500000000) (-2299742371/2500000000) pt9.1 hd5.1 (by norm_num)) (imul_nx (-21241551/5000000000) (21241551/5000000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-4020025883/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3820412859/10000000000) := sin_encl2 _ (7259/2048) (iadd (-4020025883/10000000000) (-3820412859/10000000000) (imul_py (-784066893/2000000000) (-3920104277/10000000000) pt9.2 hd5.1 (by norm_num)) (imul_nx (-49845709/5000000000) (49845709/5000000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-4620996373/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-4578243191/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-4020025883/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-3820412859/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-401769281/1250000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-621066591/2000000000) := imul_px (-401769281/1250000000) (-621066591/2000000000) hp5 hc5 (by norm_num)
  have hi5 : (-1398073297/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-32391393/250000000) := imul_px (-1398073297/10000000000) (-32391393/250000000) hp5 hs5 (by norm_num)
  have hS5 : (-39569637/1250000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (86675761/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (757111967/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (567778313/5000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (5033839/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (1294191/4194304) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6r : (51034684961996087443/2048000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (1021661249354344439/40960000000000000) := imul_nn (51034684961996087443/2048000000000000000) (1021661249354344439/40960000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (1591141/262144) (1597339/262144) hx6r (by norm_num)
  have hd6 := dtrig _ (12455/2048) (3099/262144) (by norm_num) hx6
  have hc6r : (9773028691/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9821066177/10000000000) := cos_encl2 _ (12455/2048) (isub (9773028691/10000000000) (9821066177/10000000000) (imul_nn (1224588141/1250000000) (489869487/500000000) pt12.1 hd6.1 (by norm_num)) (imul_nx (-23676437/10000000000) (23676437/10000000000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-1059304447/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-94341221/500000000) := sin_encl2 _ (12455/2048) (iadd (-1059304447/5000000000) (-94341221/500000000) (imul_py (-250348329/1250000000) (-1001323341/5000000000) pt12.2 hd6.1 (by norm_num)) (imul_px (-57911131/5000000000) (57911131/5000000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (9773028691/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (9821066177/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-1059304447/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-94341221/500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (146615067/500000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (75759503/250000000) := imul_nn (146615067/500000000) (75759503/250000000) hp6 hc6 (by norm_num)
  have hi6 : (-326858111/5000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-141530787/2500000000) := imul_px (-326858111/5000000000) (-141530787/2500000000) hp6 hs6 (by norm_num)
  have hS6 : (653936061/2500000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (3117055881/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (20679149/2000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (284716739/5000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (2269287/8388608) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (4678693/16777216) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7r : (55425358775515877057/2048000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (1386947458739809401/51200000000000000) := imul_nn (55425358775515877057/2048000000000000000) (1386947458739809401/51200000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (2024191/1048576) (2051329/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (995/512) (13569/1048576) (by norm_num) hx7
  have hc7r : (-752113007/2000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1759603513/5000000000) := cos_encl2 _ (995/512) (isub (-752113007/2000000000) (-1759603513/5000000000) (imul_py (-227502401/625000000) (-727946729/2000000000) pt15.1 hd7.1 (by norm_num)) (imul_px (-120526619/10000000000) (120526619/10000000000) pt15.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (1853218211/2000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (2340269511/2500000000) := sin_encl2 _ (995/512) (iadd (1853218211/2000000000) (2340269511/2500000000) (imul_nn (9313194633/10000000000) (4656987233/5000000000) pt15.2 hd7.1 (by norm_num)) (imul_nx (-23551789/5000000000) (23551789/5000000000) pt15.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-752113007/2000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-1759603513/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (1853218211/2000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (2340269511/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-104871567/1000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-190403241/2000000000) := imul_px (-104871567/1000000000) (-190403241/2000000000) hp7 hc7 (by norm_num)
  have hi7 : (501332759/2000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (522108201/2000000000) := imul_nn (501332759/2000000000) (522108201/2000000000) hp7 hs7 (by norm_num)
  have hS7 : (783514287/5000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (541259919/2500000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (130502977/500000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (3179974483/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (4149121/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (2143075/8388608) := rpow_mid 8 (by norm_num) rp19 rp20 h1 h2
  have hx8r : (59228733431640137183/2048000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (5928487835331752677/204800000000000000) := imul_nn (59228733431640137183/2048000000000000000) (5928487835331752677/204800000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (3971519/1048576) (4000321/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (7785/2048) (14401/1048576) (by norm_num) hx8
  have hc8r : (-7986072593/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7816988223/10000000000) := cos_encl2 _ (7785/2048) (isub (-7986072593/10000000000) (-7816988223/10000000000) (imul_py (-7901903021/10000000000) (-1580231559/2000000000) pt18.1 hd8.1 (by norm_num)) (imul_nx (-21042393/2500000000) (21042393/2500000000) pt18.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-311856961/500000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-601951391/1000000000) := sin_encl2 _ (7785/2048) (iadd (-311856961/500000000) (-601951391/1000000000) (imul_py (-6128615559/10000000000) (-6128037571/10000000000) pt18.2 hd8.1 (by norm_num)) (imul_nx (-108523661/10000000000) (108523661/10000000000) pt18.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-7986072593/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-7816988223/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-311856961/500000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-601951391/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-204023749/1000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-966597497/5000000000) := imul_px (-204023749/1000000000) (-966597497/5000000000) hp8 hc8 (by norm_num)
  have hi8 : (-1593429701/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-186083403/1250000000) := imul_px (-1593429701/10000000000) (-186083403/1250000000) hp8 hs8 (by norm_num)
  have hS8 : (-118302229/2500000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (115922341/5000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (1016629839/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (1691307259/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (3833433/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (991833/4194304) := rpow_mid 9 (by norm_num) rp22 rp23 h1 h2
  have hx9r : (15645886909060223543/512000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (6264287269988103461/204800000000000000) := imul_nn (15645886909060223543/512000000000000000) (6264287269988103461/204800000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (355551/65536) (357473/65536) hx9r (by norm_num)
  have hd9 := dtrig _ (11141/2048) (961/65536) (by norm_num) hx9
  have hc9r : (102190837/156250000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (270397873/400000000) := cos_encl2 _ (11141/2048) (isub (102190837/156250000) (270397873/400000000) (imul_nn (1329944539/2000000000) (3325218849/5000000000) pt21.1 hd9.1 (by norm_num)) (imul_nx (-109509127/10000000000) (109509127/10000000000) pt21.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-1513112763/2000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7369720911/10000000000) := sin_encl2 _ (11141/2048) (iadd (-1513112763/2000000000) (-7369720911/10000000000) (imul_py (-933505477/1250000000) (-746724091/1000000000) pt21.2 hd9.1 (by norm_num)) (imul_px (-97519999/10000000000) (97519999/10000000000) pt21.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (102190837/156250000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (270397873/400000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-1513112763/2000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-7369720911/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (747188047/5000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (1598534189/10000000000) := imul_nn (747188047/5000000000) (1598534189/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (-894519789/5000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-1683910569/10000000000) := imul_px (-894519789/5000000000) (-1683910569/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (510583589/5000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (1830378871/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-772409739/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (739669/1000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (1785725/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (231393/1048576) := rpow_mid 10 (by norm_num) rp25 rp26 h1 h2
  have hx10r : (6558453120372275213/204800000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (3282335050064284119/102400000000000000) := imul_nn (6558453120372275213/204800000000000000) (3282335050064284119/102400000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (637289/1048576) (669335/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (319/512) (16023/1048576) (by norm_num) hx10
  have hc10r : (8030930373/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1026276037/1250000000) := cos_encl2 _ (319/512) (isub (8030930373/10000000000) (1026276037/1250000000) (imul_nn (8120095267/10000000000) (4060521701/5000000000) pt24.1 hd10.1 (by norm_num)) (imul_px (-44582447/5000000000) (44582447/5000000000) pt24.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (5710345783/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (5959217877/10000000000) := sin_encl2 _ (319/512) (iadd (5710345783/10000000000) (5959217877/10000000000) (imul_nn (5834441203/10000000000) (5835122457/10000000000) pt24.2 hd10.1 (by norm_num)) (imul_px (-6204771/500000000) (6204771/500000000) pt24.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (8030930373/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (1026276037/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (5710345783/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (5959217877/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (427396093/2500000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (1811775903/10000000000) := imul_nn (427396093/2500000000) (1811775903/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (1215589907/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (1315041831/10000000000) := imul_nn (1215589907/10000000000) (1315041831/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (54615031/200000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (1821077387/5000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (55397521/1250000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (1322438521/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (837479/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (3477813/16777216) := rpow_mid 11 (by norm_num) rp28 rp29 h1 h2
  have hx11r : (34149625527544656311/1024000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (6836399422750698813/204800000000000000) := imul_nn (34149625527544656311/1024000000000000000) (6836399422750698813/204800000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (1013613/524288) (1030291/524288) hx11r (by norm_num)
  have hd11 := dtrig _ (499/256) (8339/524288) (by norm_num) hx11
  have hc11r : (-480293777/1250000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3546281831/10000000000) := cos_encl2 _ (499/256) (isub (-480293777/1250000000) (-3546281831/10000000000) (imul_py (-3694549687/10000000000) (-92352059/250000000) pt27.1 hd11.1 (by norm_num)) (imul_px (-147800529/10000000000) (147800529/10000000000) pt27.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (4616273861/5000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (9351249571/10000000000) := sin_encl2 _ (499/256) (iadd (4616273861/5000000000) (9351249571/10000000000) (imul_nn (464565547/500000000) (9292486353/10000000000) pt27.2 hd11.1 (by norm_num)) (imul_nx (-29381609/5000000000) (29381609/5000000000) pt27.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-480293777/1250000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-3546281831/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (4616273861/5000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (9351249571/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-79649541/1000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-141617611/2000000000) := imul_px (-79649541/1000000000) (-141617611/2000000000) hp11 hc11 (by norm_num)
  have hi11 : (1843467911/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (969228069/5000000000) := imul_nn (1843467911/10000000000) (969228069/5000000000) hp11 hs11 (by norm_num)
  have hS11 : (96712807/500000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (2934066719/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (2286648079/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (3260894659/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (3159691/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (3284789/16777216) := rpow_mid 12 (by norm_num) rp31 rp32 h1 h2
  have hx12r : (70777596105884915429/2048000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (7084468858548133943/204800000000000000) := imul_nn (70777596105884915429/2048000000000000000) (7084468858548133943/204800000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (3295803/1048576) (3330501/1048576) hx12r (by norm_num)
  have hd12 := dtrig _ (6471/2048) (17349/1048576) (by norm_num) hx12
  have hc12r : (-625084807/625000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1249250937/1250000000) := cos_encl2 _ (6471/2048) (isub (-625084807/625000000) (-1249250937/1250000000) (imul_py (-499918323/500000000) (-2499249487/2500000000) pt30.1 hd12.1 (by norm_num)) (imul_nx (-747613/2500000000) (747613/2500000000) pt30.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-8654231/250000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-95579/62500000) := sin_encl2 _ (6471/2048) (iadd (-8654231/250000000) (-95579/62500000) (imul_py (-18074331/1000000000) (-18071857/1000000000) pt30.2 hd12.1 (by norm_num)) (imul_nx (-16542593/1000000000) (16542593/1000000000) pt30.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-625084807/625000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-1249250937/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-8654231/250000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-95579/62500000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-489538121/2500000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-941097007/5000000000) := imul_px (-489538121/2500000000) (-941097007/5000000000) hp12 hc12 (by norm_num)
  have hi12 : (-3388801/500000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-2880097/10000000000) := imul_px (-3388801/500000000) (-2880097/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (-2987043/1250000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (210374541/2000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (2218872059/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (1629007281/5000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (2994255/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (3116699/16777216) := rpow_mid 13 (by norm_num) rp34 rp35 h1 h2
  have hx13r : (73057452548550241317/2048000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (731267061812538793/20480000000000000) := imul_nn (73057452548550241317/2048000000000000000) (731267061812538793/20480000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (2231577/524288) (2249447/524288) hx13r (by norm_num)
  have hd13 := dtrig _ (547/128) (8935/524288) (by norm_num) hx13
  have hc13r : (-2202085533/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4095023397/10000000000) := cos_encl2 _ (547/128) (isub (-2202085533/5000000000) (-4095023397/10000000000) (imul_py (-4249905813/10000000000) (-84985773/200000000) pt33.1 hd13.1 (by norm_num)) (imul_nx (-154265253/10000000000) (154265253/10000000000) pt33.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-2281101323/2500000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4489117817/5000000000) := sin_encl2 _ (547/128) (iadd (-2281101323/2500000000) (-4489117817/5000000000) (imul_py (-9051977717/10000000000) (-9050663209/10000000000) pt33.2 hd13.1 (by norm_num)) (imul_nx (-2897103/400000000) (2897103/400000000) pt33.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-2202085533/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-4095023397/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-2281101323/2500000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-4489117817/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-8181617/100000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-730844991/10000000000) := imul_px (-8181617/100000000) (-730844991/10000000000) hp13 hc13 (by norm_num)
  have hi13 : (-169503837/1000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-1602359231/10000000000) := imul_px (-169503837/1000000000) (-1602359231/10000000000) hp13 hs13 (by norm_num)
  have hS13 : (-210514511/2500000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (160513857/5000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (523833689/10000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (1655655331/10000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (1424409/8388608) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (2968751/16777216) := rpow_mid 14 (by norm_num) rp37 rp38 h1 h2
  have hx14r : (939603373992558457/25600000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (940494055841956169/25600000000000000) := imul_nn (939603373992558457/25600000000000000) (940494055841956169/25600000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (5544079/1048576) (5580657/1048576) hx14r (by norm_num)
  have hd14 := dtrig _ (679/128) (18289/1048576) (by norm_num) hx14
  have hc14r : (5437138517/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1145480403/2000000000) := cos_encl2 _ (679/128) (isub (5437138517/10000000000) (1145480403/2000000000) (imul_nn (5581845681/10000000000) (5582694851/10000000000) pt36.1 hd14.1 (by norm_num)) (imul_nx (-36176791/2500000000) (36176791/2500000000) pt36.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-8393968751/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2049490711/2500000000) := sin_encl2 _ (679/128) (iadd (-8393968751/10000000000) (-2049490711/2500000000) (imul_py (-1659319357/2000000000) (-829533481/1000000000) pt36.2 hd14.1 (by norm_num)) (imul_px (-48685983/5000000000) (48685983/5000000000) pt36.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (5437138517/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (1145480403/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-8393968751/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-2049490711/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (461620631/5000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (126683939/1250000000) := imul_nn (461620631/5000000000) (126683939/1250000000) hp14 hc14 (by norm_num)
  have hi14 : (-1485324093/10000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-1392036921/10000000000) := imul_px (-1485324093/10000000000) (-1392036921/10000000000) hp14 hs14 (by norm_num)
  have hS14 : (40591609/5000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (667249613/5000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-240372601/2500000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (26361841/1000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (84993/524288) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (1418667/8388608) := rpow_mid 15 (by norm_num) rp40 rp41 h1 h2
  have hx15r : (77133393877967501893/2048000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (30158793450566209/800000000000000) := imul_nn (77133393877967501893/2048000000000000000) (30158793450566209/800000000000000) hT hL15 (by norm_num)
  have hx15 := ared 5 (6550165/1048576) (6587755/1048576) hx15r (by norm_num)
  have hd15 := dtrig _ (6415/1024) (18795/1048576) (by norm_num) hx15
  have hc15r : (4996676713/5000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (2500401097/2500000000) := cos_encl2 _ (6415/1024) (isub (4996676713/5000000000) (2500401097/2500000000) (imul_nn (4998337921/5000000000) (2499570493/2500000000) pt39.1 hd15.1 (by norm_num)) (imul_nx (-207651/625000000) (207651/625000000) pt39.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (-45571297/1250000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-611601/1000000000) := sin_encl2 _ (6415/1024) (iadd (-45571297/1250000000) (-611601/1000000000) (imul_py (-92679041/5000000000) (-11583019/625000000) pt39.2 hd15.1 (by norm_num)) (imul_px (-89606147/5000000000) (89606147/5000000000) pt39.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (4996676713/5000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (2500401097/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (-45571297/1250000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (-611601/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (810017669/5000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (211431773/1250000000) := imul_nn (810017669/5000000000) (211431773/1250000000) hp15 hc15 (by norm_num)
  have hi15 : (-61655517/10000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (-495737/5000000000) := imul_px (-61655517/10000000000) (-495737/5000000000) hp15 hs15 (by norm_num)
  have hS15 : (425304639/2500000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (302595341/1000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-1023145921/10000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (32828367/1250000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (1302181/8388608) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (339959/2097152) := rpow_mid 16 (by norm_num) rp43 rp44 h1 h2
  have hx16r : (39485822287764468343/1024000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (1976162611777041819/51200000000000000) := imul_nn (39485822287764468343/1024000000000000000) (1976162611777041819/51200000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (902789/1048576) (941435/1048576) hx16r (by norm_num)
  have hd16 := dtrig _ (1801/2048) (19323/1048576) (by norm_num) hx16
  have hc16r : (6233134747/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (6518136337/10000000000) := cos_encl2 _ (1801/2048) (isub (6233134747/10000000000) (6518136337/10000000000) (imul_nn (6375094227/10000000000) (6376176857/10000000000) pt42.1 hd16.1 (by norm_num)) (imul_px (-3548987/250000000) (3548987/250000000) pt42.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (7584722397/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (156420577/200000000) := sin_encl2 _ (1801/2048) (iadd (7584722397/10000000000) (156420577/200000000) (imul_nn (7702221621/10000000000) (3851764813/5000000000) pt42.2 hd16.1 (by norm_num)) (imul_px (-14687403/1250000000) (14687403/1250000000) pt42.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (6233134747/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (6518136337/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (7584722397/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (156420577/200000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (967582421/10000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (211324607/2000000000) := imul_nn (967582421/10000000000) (211324607/2000000000) hp16 hc16 (by norm_num)
  have hi16 : (294348043/2500000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (253565707/2000000000) := imul_nn (294348043/2500000000) (253565707/2000000000) hp16 hs16 (by norm_num)
  have hS16 : (2668800977/10000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (816515289/2000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (154246251/10000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (1530455471/10000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (625103/4194304) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (1306797/8388608) := rpow_mid 17 (by norm_num) rp46 rp47 h1 h2
  have hx17r : (20174603919681606577/512000000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (8077491243906823461/204800000000000000) := imul_nn (20174603919681606577/512000000000000000) (8077491243906823461/204800000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (27925/16384) (28539/16384) hx17r (by norm_num)
  have hd17 := dtrig _ (3529/2048) (307/16384) (by norm_num) hx17
  have hc17r : (-425700791/2500000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1332121517/10000000000) := cos_encl2 _ (3529/2048) (isub (-425700791/2500000000) (-1332121517/10000000000) (imul_py (-30351911/200000000) (-1517329131/10000000000) pt45.1 hd17.1 (by norm_num)) (imul_px (-92603807/5000000000) (92603807/5000000000) pt45.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (394160113/400000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (9912610801/10000000000) := sin_encl2 _ (3529/2048) (iadd (394160113/400000000) (9912610801/10000000000) (imul_nn (9882439217/10000000000) (9884174409/10000000000) pt45.2 hd17.1 (by norm_num)) (imul_nx (-3554549/1250000000) (3554549/1250000000) pt45.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (-425700791/2500000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-1332121517/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (394160113/400000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (9912610801/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (-53053333/2000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-198534287/10000000000) := imul_px (-53053333/2000000000) (-198534287/10000000000) hp17 hc17 (by norm_num)
  have hi17 : (146860283/1000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (772104863/5000000000) := imul_nn (146860283/1000000000) (772104863/5000000000) hp17 hs17 (by norm_num)
  have hS17 : (300441789/1250000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (1942021079/5000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (1622849081/10000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (3074665197/10000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (37597/262144) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (1258687/8388608) := rpow_mid 18 (by norm_num) rp49 rp50 h1 h2
  have hx18r : (10290807347516208149/256000000000000000) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (412022494088225903/10240000000000000) := imul_nn (10290807347516208149/256000000000000000) (412022494088225903/10240000000000000) hT hL18 (by norm_num)
  have hx18 := ared 6 (1310379/524288) (1330517/524288) hx18r (by norm_num)
  have hd18 := dtrig _ (2579/1024) (10069/524288) (by norm_num) hx18
  have hc18r : (-8233158069/10000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8007535027/10000000000) := cos_encl2 _ (2579/1024) (isub (-8233158069/10000000000) (-8007535027/10000000000) (imul_py (-4060547693/5000000000) (-811959771/1000000000) pt48.1 hd18.1 (by norm_num)) (imul_px (-112062683/10000000000) (112062683/10000000000) pt48.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18r : (2839003811/5000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (5991016503/10000000000) := sin_encl2 _ (2579/1024) (iadd (2839003811/5000000000) (5991016503/10000000000) (imul_nn (2916987009/5000000000) (5835050107/10000000000) pt48.2 hd18.1 (by norm_num)) (imul_nx (-38991599/2500000000) (38991599/2500000000) pt48.1 hd18.2 (by norm_num)) (by norm_num))
  have hc18 : (-8233158069/10000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-8007535027/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc18r; exact hc18r
  have hs18 : (2839003811/5000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (5991016503/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs18r; exact hs18r
  have hr18 : (-9651267/78125000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-1148450067/10000000000) := imul_px (-9651267/78125000) (-1148450067/10000000000) hp18 hc18 (by norm_num)
  have hi18 : (814346513/10000000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (17978703/200000000) := imul_nn (814346513/10000000000) (17978703/200000000) hp18 hs18 (by norm_num)
  have hS18 : (146021517/1250000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (2735592091/10000000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (1218597797/5000000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (3973600347/10000000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (145023/1048576) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (607405/4194304) := rpow_mid 19 (by norm_num) rp52 rp53 h1 h2
  have hx19r : (83866455443570908017/2048000000000000000) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (1049324441200759367/25600000000000000) := imul_nn (83866455443570908017/2048000000000000000) (1049324441200759367/25600000000000000) hT hL19 (by norm_num)
  have hx19 := ared 6 (1704399/524288) (1724977/524288) hx19r (by norm_num)
  have hd19 := dtrig _ (3349/1024) (10289/524288) (by norm_num) hx19
  have hc19r : (-9942248637/10000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2472470137/2500000000) := cos_encl2 _ (3349/1024) (isub (-9942248637/10000000000) (-2472470137/2500000000) (imul_py (-9917019427/10000000000) (-4957554879/5000000000) pt51.1 hd19.1 (by norm_num)) (imul_nx (-2522921/1000000000) (2522921/1000000000) pt51.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19r : (-1480202427/10000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-272679401/2500000000) := sin_encl2 _ (3349/1024) (iadd (-1480202427/10000000000) (-272679401/2500000000) (imul_py (-257116759/2000000000) (-321334059/2500000000) pt51.2 hd19.1 (by norm_num)) (imul_nx (-24327329/1250000000) (24327329/1250000000) pt51.1 hd19.2 (by norm_num)) (by norm_num))
  have hc19 : (-9942248637/10000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-2472470137/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc19r; exact hc19r
  have hs19 : (-1480202427/10000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-272679401/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs19r; exact hs19r
  have hr19 : (-1439803013/10000000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-170977133/1250000000) := imul_px (-1439803013/10000000000) (-170977133/1250000000) hp19 hc19 (by norm_num)
  have hi19 : (-107178969/5000000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-75425691/5000000000) := imul_px (-107178969/5000000000) (-75425691/5000000000) hp19 hs19 (by norm_num)
  have hS19 : (-271630877/10000000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (1367775027/10000000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (277854707/1250000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (764549793/2000000000) := SI_step 18 hI18 hi19 (by norm_num)
  have e1 := imul_nx (-235086333/5000000000) (46686557/5000000000) hM hS19 (by norm_num)
  have e2 := imul_nn (30914592263/10000000000) (26608050047/5000000000) hT hI19 (by norm_num)
  have e3 := icmul (-27356257247/10000000000) (-3248565527/1250000000) (((19:ℕ)):ℝ) (by positivity) hr19 (by norm_num)
  have hPR : (61763247/200000000) ≤ PRe 19 σ t ∧ PRe 19 σ t ≤ (106722457/39062500) := iadd (61763247/200000000) (106722457/39062500) (iadd (30444419597/10000000000) (6663684151/1250000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-945336463/2500000000) (19040657237/10000000000) hT hS19 (by norm_num)
  have f2 := imul_py (-1314069957/10000000000) (-145873721/2000000000) hM hI19 (by norm_num)
  have f3 := icmul (-2036400411/5000000000) (-1433088129/5000000000) (((19:ℕ)):ℝ) (by positivity) hi19 (by norm_num)
  have hPI : (-185800989/10000000000) ≤ PIm 19 σ t ∧ PIm 19 σ t ≤ (1526720501/625000000) := isub (-185800989/10000000000) (1526720501/625000000) (isub (-3051977247/10000000000) (10177363597/5000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (21/32) ≤ σ ∧ σ ≤ (43/64) := ⟨h1, h2⟩
  have h2s : (5/16) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (11/32) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (224407487/5000000000) (247466143/5000000000) hM hr19 (by norm_num)
  have u2 := imul_px (-596811017/2000000000) (-524499501/2500000000) hT hi19 (by norm_num)
  have hY := iadd (-2535240111/10000000000) (-801532859/5000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-10021675757/5000000000) (-4755802421/2500000000) hT hr19 (by norm_num)
  have v2 := imul_nx (49498109/10000000000) (36842771/5000000000) hM hi19 (by norm_num)
  have hYI := isub (-19645544/9765625) (-19072707793/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-2309570313/10000000000) (-269165039/1250000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-388044740677/2000000000) (-968199321031/5000000000) hm hsq (by norm_num)
  have hwi := imul_nn (21730804443/5000000000) (47853088379/10000000000) hT h2s (by norm_num)
  have g1 := imul_nx (264863910531/10000000000) (279353993403/10000000000) hw hr19 (by norm_num)
  have g2 := imul_px (-128221117/1250000000) (-81953047/1250000000) hwi hi19 (by norm_num)
  have hZ := iadd (52767628319/2000000000) (278698369027/10000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-6889902083/10000000000) (-2972376513/5000000000) hwi hr19 (by norm_num)
  have g4 := imul_nx (233686729/80000000) (1299694851/312500000) hw hi19 (by norm_num)
  have hZI := isub (-9696027463/2000000000) (-35155594151/10000000000) g3 g4 (by norm_num)
  have hPR2 : (126172001/250000000) ≤ PRe2 19 σ t ∧ PRe2 19 σ t ≤ (7452732579/2500000000) := PRe2_encl 19 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (365516829/400000000) ≤ PIm2 19 σ t ∧ PIm2 19 σ t ≤ (17165927671/5000000000) := PIm2_encl 19 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (126172001/250000000)^2 ≤ PRe2 19 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (365516829/400000000)^2 ≤ PIm2 19 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 19 σ t (21/32) (43/64) (14255/1024) (607405/4194304) (126172001/250000000) (365516829/400000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp19.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile1 (σ t : ℝ) (h1 : (43/64) ≤ σ) (h2 : σ ≤ (11/16)) (h3 : (3557/256) ≤ t) (h4 : t ≤ (28483/2048)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (3557/256) ≤ t ∧ t ≤ (28483/2048) := ⟨h3, h4⟩
  have hM : (-21/64) ≤ σ - 1 ∧ σ - 1 ≤ (-5/16) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (651091/1048576) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (2632725/4194304) := rpow_mid 2 (by norm_num) rp55 rp56 h1 h2
  have hx2r : (1232762260624206399/128000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (9871455571957117411/1024000000000000000) := imul_nn (1232762260624206399/128000000000000000) (9871455571957117411/1024000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (1755195/524288) (1760197/524288) hx2r (by norm_num)
  have hd2 := dtrig _ (3433/1024) (2501/524288) (by norm_num) hx2
  have hc2r : (-4894160077/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9768232359/10000000000) := cos_encl2 _ (3433/1024) (isub (-4894160077/5000000000) (-9768232359/10000000000) (imul_py (-1955666377/2000000000) (-2444555157/2500000000) pt54.1 hd2.1 (by norm_num)) (imul_nx (-9988269/10000000000) (9988269/10000000000) pt54.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-2140499607/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-25589813/125000000) := sin_encl2 _ (3433/1024) (iadd (-2140499607/10000000000) (-25589813/125000000) (imul_py (-523463559/2500000000) (-2093830411/10000000000) pt54.2 hd2.1 (by norm_num)) (imul_nx (-46645371/10000000000) (46645371/10000000000) pt54.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-4894160077/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-9768232359/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-2140499607/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-25589813/125000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-6144036097/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-94771507/156250000) := imul_px (-6144036097/10000000000) (-94771507/156250000) hp2 hc2 (by norm_num)
  have hi2 : (-167946423/1250000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-1271156077/10000000000) := imul_px (-167946423/1250000000) (-1271156077/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (3855963903/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (61478493/156250000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-167946423/1250000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-1271156077/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (3941567/8388608) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (8019627/16777216) := rpow_mid 3 (by norm_num) rp58 rp59 h1 h2
  have hx3r : (1953881955394576073/128000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (31291773818159098517/2048000000000000000) := imul_nn (1953881955394576073/128000000000000000) (31291773818159098517/2048000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (2829387/1048576) (2844597/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (5541/2048) (7605/1048576) (by norm_num) hx3
  have hc3r : (-9095002023/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9033501447/10000000000) := cos_encl2 _ (5541/2048) (isub (-9095002023/10000000000) (-9033501447/10000000000) (imul_py (-1133046367/1250000000) (-4532066267/5000000000) pt57.1 hd3.1 (by norm_num)) (imul_px (-30631087/10000000000) (30631087/10000000000) pt57.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (4157556341/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (34313197/80000000) := sin_encl2 _ (5541/2048) (iadd (4157556341/10000000000) (34313197/80000000) (imul_nn (4223297443/10000000000) (4223408523/10000000000) pt57.2 hd3.1 (by norm_num)) (imul_nx (-32870551/5000000000) (32870551/5000000000) pt57.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-9095002023/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-9033501447/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (4157556341/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (34313197/80000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-4347474801/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-4244583987/10000000000) := imul_px (-4347474801/10000000000) (-4244583987/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (78140673/400000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (16401949/80000000) := imul_nn (78140673/400000000) (16401949/80000000) hp3 hs3 (by norm_num)
  have hS3 : (-245755449/5000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-61992087/2000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (609945441/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (194771887/2500000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (6468499/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (6610145/16777216) := rpow_mid 4 (by norm_num) rp61 rp62 h1 h2
  have hx4r : (2465524521250066803/128000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1974291114390158837/102400000000000000) := imul_nn (2465524521250066803/128000000000000000) (1974291114390158837/102400000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (216079/524288) (225777/524288) hx4r (by norm_num)
  have hd4 := dtrig _ (863/2048) (4849/524288) (by norm_num) hx4
  have hc4r : (9087006103/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (2290763971/2500000000) := cos_encl2 _ (863/2048) (isub (9087006103/10000000000) (2290763971/2500000000) (imul_nn (2281208963/2500000000) (1825045227/2000000000) pt60.1 hd4.1 (by norm_num)) (imul_px (-37829749/10000000000) (37829749/10000000000) pt60.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (4005690857/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4174659367/10000000000) := sin_encl2 _ (863/2048) (iadd (4005690857/10000000000) (4174659367/10000000000) (imul_nn (2045043821/5000000000) (2045131291/5000000000) pt60.2 hd4.1 (by norm_num)) (imul_px (-16879357/2000000000) (16879357/2000000000) pt60.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (9087006103/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (2290763971/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (4005690857/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (4174659367/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (1751759347/5000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (3610201361/10000000000) := imul_nn (1751759347/5000000000) (3610201361/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (308880893/2000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (1644796357/10000000000) := imul_nn (308880893/2000000000) (1644796357/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (753001949/2500000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (1650120463/5000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (1077174953/5000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (484776781/2000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (5548529/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (2844917/8388608) := rpow_mid 5 (by norm_num) rp64 rp65 h1 h2
  have hx5r : (5724770654524775019/256000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (4584162005988582017/204800000000000000) := imul_nn (5724770654524775019/256000000000000000) (4584162005988582017/204800000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (1841731/524288) (1852861/524288) hx5r (by norm_num)
  have hd5 := dtrig _ (451/128) (5565/524288) (by norm_num) hx5
  have hc5r : (-1164917549/1250000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9239712139/10000000000) := cos_encl2 _ (451/128) (isub (-1164917549/1250000000) (-9239712139/10000000000) (imul_py (-2319946911/2500000000) (-9279264887/10000000000) pt63.1 hd5.1 (by norm_num)) (imul_nx (-9888187/2500000000) (9888187/2500000000) pt63.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-1912415071/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-90690539/250000000) := sin_encl2 _ (451/128) (iadd (-1912415071/5000000000) (-90690539/250000000) (imul_py (-3726330809/10000000000) (-3726120893/10000000000) pt63.2 hd5.1 (by norm_num)) (imul_nx (-98499333/10000000000) (98499333/10000000000) pt63.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-1164917549/1250000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-9239712139/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-1912415071/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-90690539/250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-3160566081/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-3055740043/10000000000) := imul_px (-3160566081/10000000000) (-3055740043/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (-1297154939/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-119972011/1000000000) := imul_px (-1297154939/10000000000) (-119972011/1000000000) hp5 hs5 (by norm_num)
  have hS5 : (-29711657/2000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (244500883/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (857194967/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (244832759/2000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (4894865/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (1258461/4194304) := rpow_mid 6 (by norm_num) rp67 rp68 h1 h2
  have hx6r : (6373288432040869397/256000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (10206936992409608087/409600000000000000) := imul_nn (6373288432040869397/256000000000000000) (10206936992409608087/409600000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (6339795/1048576) (6364973/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (12407/2048) (12589/1048576) (by norm_num) hx6
  have hc6r : (1944053067/2000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9774557977/10000000000) := cos_encl2 _ (12407/2048) (isub (1944053067/2000000000) (9774557977/10000000000) (imul_nn (2436765099/2500000000) (2436940729/2500000000) pt66.1 hd6.1 (by norm_num)) (imul_nx (-26795061/10000000000) (26795061/10000000000) pt66.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-1174435813/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1057325637/5000000000) := sin_encl2 _ (12407/2048) (iadd (-1174435813/5000000000) (-1057325637/5000000000) (imul_py (-3570947/16000000) (-89267241/400000000) pt66.2 hd6.1 (by norm_num)) (imul_px (-117029751/10000000000) (117029751/10000000000) pt66.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (1944053067/2000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (9774557977/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-1174435813/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-1057325637/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (567190487/2000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (1466381551/5000000000) := imul_nn (567190487/2000000000) (1466381551/5000000000) hp6 hc6 (by norm_num)
  have hi6 : (-704756579/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-123392731/2000000000) := imul_px (-704756579/10000000000) (-123392731/2000000000) hp6 hs6 (by norm_num)
  have hS6 : (53747883/200000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (635452797/2000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (38109597/2500000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (30360007/500000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (137583/524288) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (4538579/16777216) := rpow_mid 7 (by norm_num) rp70 rp71 h1 h2
  have hx7r : (6921602400186426103/256000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (13856339693891964633/512000000000000000) := imul_nn (6921602400186426103/256000000000000000) (13856339693891964633/512000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (249631/131072) (253025/131072) hx7r (by norm_num)
  have hd7 := dtrig _ (3927/2048) (1697/131072) (by norm_num) hx7
  have hc7r : (-879894729/2500000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-818939583/2500000000) := cos_encl2 _ (3927/2048) (isub (-879894729/2500000000) (-818939583/2500000000) (imul_py (-424726377/1250000000) (-424690779/1250000000) pt69.1 hd7.1 (by norm_num)) (imul_px (-1217679/100000000) (1217679/100000000) pt69.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (468013273/500000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (9449037211/10000000000) := sin_encl2 _ (3927/2048) (iadd (468013273/500000000) (9449037211/10000000000) (imul_nn (23510643/25000000) (9405045471/10000000000) pt69.2 hd7.1 (by norm_num)) (imul_nx (-2199587/500000000) (2199587/500000000) pt69.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-879894729/2500000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-818939583/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (468013273/500000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (9449037211/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-476058929/5000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-214905099/2500000000) := imul_px (-476058929/5000000000) (-214905099/2500000000) hp7 hc7 (by norm_num)
  have hi7 : (2456309133/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (2556157223/10000000000) := imul_nn (2456309133/10000000000) (2556157223/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (433819073/2500000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (2317643589/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (2608747521/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (3163357363/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (4016477/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (2074563/8388608) := rpow_mid 8 (by norm_num) rp73 rp74 h1 h2
  have hx8r : (7396573563751850857/256000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (59228733431692147141/2048000000000000000) := imul_nn (7396573563751850857/256000000000000000) (59228733431692147141/2048000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (3942773/1048576) (3971723/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (7729/2048) (14475/1048576) (by norm_num) hx8
  have hc8r : (-4074047869/5000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3992075441/5000000000) := cos_encl2 _ (7729/2048) (isub (-4074047869/5000000000) (-3992075441/5000000000) (imul_py (-2016626901/2500000000) (-1008217377/1250000000) pt72.1 hd8.1 (by norm_num)) (imul_nx (-40794067/5000000000) (40794067/5000000000) pt72.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-6021637427/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2899183557/5000000000) := sin_encl2 _ (7729/2048) (iadd (-6021637427/10000000000) (-2899183557/5000000000) (imul_py (-5910283841/10000000000) (-59097207/100000000) pt72.2 hd8.1 (by norm_num)) (imul_nx (-55676793/5000000000) (55676793/5000000000) pt72.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-4074047869/5000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-3992075441/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-6021637427/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-2899183557/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-2015082591/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-477852797/2500000000) := imul_px (-2015082591/10000000000) (-477852797/2500000000) hp8 hc8 (by norm_num)
  have hi8 : (-74459709/500000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-694066529/5000000000) := imul_px (-74459709/500000000) (-694066529/5000000000) hp8 hs8 (by norm_num)
  have hS8 : (-279806299/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (406232401/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (1119553341/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (355044861/2000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (3704059/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (1916719/8388608) := rpow_mid 9 (by norm_num) rp76 rp77 h1 h2
  have hx9r : (1953881955395401297/64000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (62583547636292932613/2048000000000000000) := imul_nn (1953881955395401297/64000000000000000) (62583547636292932613/2048000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (5658775/1048576) (5689193/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (5541/1024) (15209/1048576) (by norm_num) hx9
  have hc9r : (6320834143/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (6543617401/10000000000) := cos_encl2 _ (5541/1024) (isub (6320834143/10000000000) (6543617401/10000000000) (imul_nn (6431887453/10000000000) (6432564091/10000000000) pt75.1 hd9.1 (by norm_num)) (imul_nx (-11105331/1000000000) (11105331/1000000000) pt75.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-1549961797/2000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1512480443/2000000000) := sin_encl2 _ (5541/1024) (iadd (-1549961797/2000000000) (-1512480443/2000000000) (imul_py (-1914127073/2500000000) (-1913925727/2500000000) pt75.2 hd9.1 (by norm_num)) (imul_px (-93300693/10000000000) (93300693/10000000000) pt75.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (6320834143/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (6543617401/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-1549961797/2000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-1512480443/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (279101641/2000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (373788947/2500000000) := imul_nn (279101641/2000000000) (373788947/2500000000) hp9 hc9 (by norm_num)
  have hi9 : (-5533623/31250000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-1669620513/10000000000) := imul_px (-5533623/31250000) (-1669620513/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (557850953/5000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (1901388189/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-651206019/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (6600237/625000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (3445241/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (3571455/16777216) := rpow_mid 10 (by norm_num) rp79 rp80 h1 h2
  have hx10r : (819029517577649227/25600000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (32792265601887409527/1024000000000000000) := imul_nn (819029517577649227/25600000000000000) (32792265601887409527/1024000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (302729/524288) (318839/524288) hx10r (by norm_num)
  have hd10 := dtrig _ (607/1024) (8055/524288) (by norm_num) hx10
  have hc10r : (2051783581/2500000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (4189887933/5000000000) := cos_encl2 _ (607/1024) (isub (2051783581/2500000000) (4189887933/5000000000) (imul_nn (4146482831/5000000000) (518371533/625000000) pt78.1 hd10.1 (by norm_num)) (imul_px (-42915669/5000000000) (42915669/5000000000) pt78.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (2729274729/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (5714060043/10000000000) := sin_encl2 _ (607/1024) (iadd (2729274729/5000000000) (5714060043/10000000000) (imul_nn (2792987539/5000000000) (5586634423/10000000000) pt78.2 hd10.1 (by norm_num)) (imul_px (-6371281/500000000) (6371281/500000000) pt78.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (2051783581/2500000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (4189887933/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (2729274729/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (5714060043/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (1685354451/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (1783847357/10000000000) := imul_nn (1685354451/10000000000) (1783847357/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (224185209/2000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (304095571/2500000000) := imul_nn (224185209/2000000000) (304095571/2500000000) hp10 hs10 (by norm_num)
  have hS10 : (2801056357/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (1842617773/5000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (234860013/5000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (330496519/2500000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1613363/8388608) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (3349921/16777216) := rpow_mid 11 (by norm_num) rp81 rp82 h1 h2
  have hx11r : (4264656742670236369/128000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (68299251055141408029/2048000000000000000) := imul_nn (4264656742670236369/128000000000000000) (68299251055141408029/2048000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (1994011/1048576) (2027237/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (3927/2048) (16613/1048576) (by norm_num) hx11
  have hc11r : (-3546818833/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-12993507/40000000) := cos_encl2 _ (3927/2048) (isub (-3546818833/10000000000) (-12993507/40000000) (imul_py (-424726377/1250000000) (-3397384567/10000000000) pt69.1 hd11.1 (by norm_num)) (imul_px (-149007817/10000000000) (149007817/10000000000) pt69.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (374001289/400000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (9458878321/10000000000) := sin_encl2 _ (3927/2048) (iadd (374001289/400000000) (9458878321/10000000000) (imul_nn (376154603/400000000) (9405045471/10000000000) pt69.2 hd11.1 (by norm_num)) (imul_nx (-1076657/200000000) (1076657/200000000) pt69.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-3546818833/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-12993507/40000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (374001289/400000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (9458878321/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-44262271/625000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-624753339/10000000000) := imul_px (-44262271/625000000) (-624753339/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (89913583/500000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (1888662287/10000000000) := imul_nn (89913583/500000000) (1888662287/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (2092860021/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (3060482207/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (1133995843/5000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (3210648363/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (1519681/8388608) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (197481/1048576) := rpow_mid 12 (by norm_num) rp84 rp85 h1 h2
  have hx12r : (8838812953292583091/256000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (70777596105937039319/2048000000000000000) := imul_nn (8838812953292583091/256000000000000000) (70777596105937039319/2048000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (1630773/524288) (1648075/524288) hx12r (by norm_num)
  have hd12 := dtrig _ (1601/512) (8651/524288) (by norm_num) hx12
  have hc12r : (-10001343947/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9995151751/10000000000) := cos_encl2 _ (1601/512) (isub (-10001343947/10000000000) (-9995151751/10000000000) (imul_py (-9998928441/10000000000) (-9997567257/10000000000) pt83.1 hd12.1 (by norm_num)) (imul_px (-1207753/5000000000) (1207753/5000000000) pt83.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-9308461/5000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (155688553/5000000000) := sin_encl2 _ (1601/512) (iadd (-9308461/5000000000) (155688553/5000000000) (imul_nn (146370127/10000000000) (146390057/10000000000) pt83.2 hd12.1 (by norm_num)) (imul_nx (-164987049/10000000000) (164987049/10000000000) pt83.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-10001343947/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-9995151751/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-9308461/5000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (155688553/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-941789343/5000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-905361307/5000000000) := imul_px (-941789343/5000000000) (-905361307/5000000000) hp12 hc12 (by norm_num)
  have hi12 : (-3506173/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (58642447/10000000000) := imul_px (-3506173/10000000000) (58642447/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (41856267/2000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (1249759593/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (2264485513/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (326929081/1000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (1438313/8388608) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (748565/4194304) := rpow_mid 13 (by norm_num) rp87 rp88 h1 h2
  have hx13r : (9123524864487350643/256000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (7305745254860239369/204800000000000000) := imul_nn (9123524864487350643/256000000000000000) (7305745254860239369/204800000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (1106989/262144) (1115859/262144) hx13r (by norm_num)
  have hd13 := dtrig _ (8683/2048) (4435/262144) (by norm_num) hx13
  have hc13r : (-2351522137/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1100281129/2500000000) := cos_encl2 _ (8683/2048) (isub (-2351522137/5000000000) (-1100281129/2500000000) (imul_py (-4552410149/10000000000) (-4551758641/10000000000) pt86.1 hd13.1 (by norm_num)) (imul_nx (-1205073/80000000) (1205073/80000000) pt86.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-4490350497/5000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8825389753/10000000000) := sin_encl2 _ (8683/2048) (iadd (-4490350497/5000000000) (-8825389753/10000000000) (imul_py (-1112960311/1250000000) (-8902408259/10000000000) pt86.2 hd13.1 (by norm_num)) (imul_nx (-38509253/5000000000) (38509253/5000000000) pt86.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-2351522137/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-1100281129/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-4490350497/5000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-8825389753/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-167872159/2000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-754618001/10000000000) := imul_px (-167872159/2000000000) (-754618001/10000000000) hp13 hc13 (by norm_num)
  have hi13 : (-320560381/2000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-1513203717/10000000000) := imul_px (-320560381/2000000000) (-1513203717/10000000000) hp13 hs13 (by norm_num)
  have hS13 : (-31503973/500000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (61892699/1250000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (82710451/1250000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (1756087093/10000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (2733735/16777216) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (2848823/16777216) := rpow_mid 14 (by norm_num) rp90 rp91 h1 h2
  have hx14r : (117339086517976703/3200000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (9396033739932107177/256000000000000000) := imul_nn (117339086517976703/3200000000000000) (9396033739932107177/256000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (5507681/1048576) (5544351/1048576) hx14r (by norm_num)
  have hd14 := dtrig _ (10793/2048) (18335/1048576) (by norm_num) hx14
  have hc14r : (321412211/625000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (5440139267/10000000000) := cos_encl2 _ (10793/2048) (isub (321412211/625000000) (5440139267/10000000000) (imul_nn (1058192567/2000000000) (165367869/312500000) pt89.1 hd14.1 (by norm_num)) (imul_nx (-148367459/10000000000) (148367459/10000000000) pt89.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-4288821703/5000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-524455403/625000000) := sin_encl2 _ (10793/2048) (iadd (-4288821703/5000000000) (-524455403/625000000) (imul_py (-4242556751/5000000000) (-265119261/312500000) pt89.2 hd14.1 (by norm_num)) (imul_px (-5783119/625000000) (5783119/625000000) pt89.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (321412211/625000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (5440139267/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-4288821703/5000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-524455403/625000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (837951479/10000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (46187621/500000000) := imul_nn (837951479/10000000000) (46187621/500000000) hp14 hc14 (by norm_num)
  have hi14 : (-291302059/2000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-273460787/2000000000) := imul_px (-291302059/2000000000) (-273460787/2000000000) hp14 hs14 (by norm_num)
  have hS14 : (207872019/10000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (354723503/2500000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-794826687/10000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (194391579/5000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have e1 := imul_py (-232787299/5000000000) (-12992001/2000000000) hM hS14 (by norm_num)
  have e2 := imul_px (-11054222913/10000000000) (2703542649/5000000000) hT hI14 (by norm_num)
  have e3 := icmul (5865660353/5000000000) (323313347/250000000) (((14:ℕ)):ℝ) (by positivity) hr14 (by norm_num)
  have hPR : (42304639/2000000000) ≤ PRe 14 σ t ∧ PRe 14 σ t ≤ (18274659173/10000000000) := iadd (42304639/2000000000) (18274659173/10000000000) (iadd (-11519797511/10000000000) (5342125293/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (2888284263/10000000000) (19733573313/10000000000) hT hS14 (by norm_num)
  have f2 := imul_nx (-63784737/5000000000) (260802507/10000000000) hM hI14 (by norm_num)
  have f3 := icmul (-2039114413/1000000000) (-1914225509/1000000000) (((14:ℕ)):ℝ) (by positivity) hi14 (by norm_num)
  have hPI : (10884868423/5000000000) ≤ PIm 14 σ t ∧ PIm 14 σ t ≤ (40252286917/10000000000) := isub (10884868423/5000000000) (40252286917/10000000000) (isub (656870439/2500000000) (19861142787/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (43/64) ≤ σ ∧ σ ≤ (11/16) := ⟨h1, h2⟩
  have h2s : (11/32) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (3/8) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-303106263/10000000000) (-261859837/10000000000) hM hr14 (by norm_num)
  have u2 := imul_px (-405134597/200000000) (-18998047253/10000000000) hT hi14 (by norm_num)
  have hY := iadd (-20559836113/10000000000) (-1925990709/1000000000) u1 u2 (by norm_num)
  have v1 := imul_nn (1164294301/1000000000) (3211821311/2500000000) hT hr14 (by norm_num)
  have v2 := imul_nx (427282479/10000000000) (477917441/10000000000) hM hi14 (by norm_num)
  have hYI := isub (11165025569/10000000000) (2484000553/2000000000) v1 v2 (by norm_num)
  have hm := imul_py (-231/1024) (-215/1024) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-968250590563/5000000000) (-1932679595947/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (47762451171/10000000000) (10430786133/2000000000) hT h2s (by norm_num)
  have g1 := imul_py (-4472119131/250000000) (-32389834517/2000000000) hw hr14 (by norm_num)
  have g2 := imul_px (-3798136847/5000000000) (-6530578743/10000000000) hwi hi14 (by norm_num)
  have hZ := iadd (-93240519467/5000000000) (-5264992229/312500000) g1 g2 (by norm_num)
  have g3 := imul_nn (4002261659/10000000000) (4817731967/10000000000) hwi hr14 (by norm_num)
  have g4 := imul_nx (264256041663/10000000000) (282053390659/10000000000) hw hi14 (by norm_num)
  have hZI := isub (-278051129/10000000) (-4053723589/156250000) g3 g4 (by norm_num)
  have hPR2 : (1746294111/2000000000) ≤ PRe2 14 σ t ∧ PRe2 14 σ t ≤ (860991299/312500000) := PRe2_encl 14 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (6952334609/5000000000) ≤ PIm2 14 σ t ∧ PIm2 14 σ t ≤ (33125498481/10000000000) := PIm2_encl 14 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (1746294111/2000000000)^2 ≤ PRe2 14 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (6952334609/5000000000)^2 ≤ PIm2 14 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 14 σ t (43/64) (11/16) (28483/2048) (2848823/16777216) (1746294111/2000000000) (6952334609/5000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp14.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile2 (σ t : ℝ) (h1 : (43/64) ≤ σ) (h2 : σ ≤ (11/16)) (h3 : (28483/2048) ≤ t) (h4 : t ≤ (14255/1024)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (28483/2048) ≤ t ∧ t ≤ (14255/1024) := ⟨h3, h4⟩
  have hM : (-21/64) ≤ σ - 1 ∧ σ - 1 ≤ (-5/16) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (651091/1048576) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (2632725/4194304) := rpow_mid 2 (by norm_num) rp55 rp56 h1 h2
  have hx2r : (9871455571931197881/1024000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (988081305889468867/102400000000000000) := imul_nn (9871455571931197881/1024000000000000000) (988081305889468867/102400000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (3519659/1048576) (3529557/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (1721/512) (4949/1048576) (by norm_num) hx2
  have hc2r : (-4884919553/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1949831011/2000000000) := cos_encl2 _ (1721/512) (isub (-4884919553/5000000000) (-1949831011/2000000000) (imul_py (-1219943929/1250000000) (-9759442729/10000000000) pt0.1 hd2.1 (by norm_num)) (imul_nx (-5143837/5000000000) (5143837/5000000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-556444279/2500000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2133627859/10000000000) := sin_encl2 _ (1721/512) (iadd (-556444279/2500000000) (-2133627859/10000000000) (imul_py (-2179714627/10000000000) (-544922587/2500000000) pt0.2 hd2.1 (by norm_num)) (imul_nx (-46062489/10000000000) (46062489/10000000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-4884919553/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-1949831011/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-556444279/2500000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-2133627859/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-3066217859/5000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-6053530801/10000000000) := imul_px (-3066217859/5000000000) (-6053530801/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (-1397099271/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-132483091/1000000000) := imul_px (-1397099271/10000000000) (-132483091/1000000000) hp2 hs2 (by norm_num)
  have hS2 : (1933782141/5000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (3946469199/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-1397099271/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-132483091/1000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (3941567/8388608) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (8019627/16777216) := rpow_mid 3 (by norm_num) rp58 rp59 h1 h2
  have hx3r : (15645886909053615487/1024000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (3132143634995316149/204800000000000000) := imul_nn (15645886909053615487/1024000000000000000) (3132143634995316149/204800000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (177787/65536) (178757/65536) hx3r (by norm_num)
  have hd3 := dtrig _ (5571/2048) (485/65536) (by norm_num) hx3
  have hc3r : (-4577766007/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-36378973/40000000) := cos_encl2 _ (5571/2048) (isub (-4577766007/5000000000) (-36378973/40000000) (imul_py (-365010503/400000000) (-9125012689/10000000000) pt3.1 hd3.1 (by norm_num)) (imul_px (-30269439/10000000000) (30269439/10000000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (2011268829/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (1039428227/2500000000) := sin_encl2 _ (5571/2048) (iadd (2011268829/5000000000) (1039428227/2500000000) (imul_nn (25562933/62500000) (2045090643/5000000000) pt3.2 hd3.1 (by norm_num)) (imul_nx (-33765811/5000000000) (33765811/5000000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-4577766007/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-36378973/40000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (2011268829/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (1039428227/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-2188204281/5000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-4273359759/10000000000) := imul_px (-2188204281/5000000000) (-4273359759/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (118129713/625000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (124213497/625000000) := imul_nn (118129713/625000000) (124213497/625000000) hp3 hs3 (by norm_num)
  have hS3 : (-12721107/250000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-1021533/31250000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (492976137/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (331292521/5000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (6468499/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (6610145/16777216) := rpow_mid 4 (by norm_num) rp61 rp62 h1 h2
  have hx4r : (19742911143875640357/1024000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (197616261177767189/10240000000000000) := imul_nn (19742911143875640357/1024000000000000000) (197616261177767189/10240000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (225773/524288) (235539/524288) hx4r (by norm_num)
  have hd4 := dtrig _ (901/2048) (4883/524288) (by norm_num) hx4
  have hc4r : (1801541697/2000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9087431481/10000000000) := cos_encl2 _ (901/2048) (isub (1801541697/2000000000) (9087431481/10000000000) (imul_nn (361894951/400000000) (9047766191/10000000000) pt6.1 hd4.1 (by norm_num)) (imul_px (-3966529/1000000000) (3966529/1000000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (4174412677/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4343131641/10000000000) := sin_encl2 _ (901/2048) (iadd (4174412677/10000000000) (4343131641/10000000000) (imul_nn (2129339901/5000000000) (1064716129/2500000000) pt6.2 hd4.1 (by norm_num)) (imul_px (-674137/80000000) (674137/80000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (1801541697/2000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (9087431481/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (4174412677/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (4343131641/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (868236323/2500000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (3580405699/10000000000) := imul_nn (868236323/2500000000) (3580405699/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (804727799/5000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (106948353/625000000) := imul_nn (804727799/5000000000) (106948353/625000000) hp4 hs4 (by norm_num)
  have hS4 : (741025253/2500000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (3253515139/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (420486347/2000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (237375869/1000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (5548529/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (2844917/8388608) := rpow_mid 5 (by norm_num) rp64 rp65 h1 h2
  have hx5r : (45841620059833895661/2048000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (458850748835215649/20480000000000000) := imul_nn (45841620059833895661/2048000000000000000) (458850748835215649/20480000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3705245/1048576) (3727971/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (7259/2048) (11363/1048576) (by norm_num) hx5
  have hc5r : (-4620996373/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4578243191/5000000000) := cos_encl2 _ (7259/2048) (isub (-4620996373/5000000000) (-4578243191/5000000000) (imul_py (-2299877411/2500000000) (-2299742371/2500000000) pt9.1 hd5.1 (by norm_num)) (imul_nx (-21241551/5000000000) (21241551/5000000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-4020025883/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3820412859/10000000000) := sin_encl2 _ (7259/2048) (iadd (-4020025883/10000000000) (-3820412859/10000000000) (imul_py (-784066893/2000000000) (-3920104277/10000000000) pt9.2 hd5.1 (by norm_num)) (imul_nx (-49845709/5000000000) (49845709/5000000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-4620996373/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-4578243191/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-4020025883/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-3820412859/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-3134334359/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-3028215779/10000000000) := imul_px (-3134334359/10000000000) (-3028215779/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (-1363353727/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-631739841/5000000000) := imul_px (-1363353727/10000000000) (-631739841/5000000000) hp5 hs5 (by norm_num)
  have hS5 : (-170233347/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (1408121/62500000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (92384751/1250000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (34696219/312500000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (4894865/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (1258461/4194304) := rpow_mid 6 (by norm_num) rp67 rp68 h1 h2
  have hx6r : (51034684961996087443/2048000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (1021661249354344439/40960000000000000) := imul_nn (51034684961996087443/2048000000000000000) (1021661249354344439/40960000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (1591141/262144) (1597339/262144) hx6r (by norm_num)
  have hd6 := dtrig _ (12455/2048) (3099/262144) (by norm_num) hx6
  have hc6r : (9773028691/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9821066177/10000000000) := cos_encl2 _ (12455/2048) (isub (9773028691/10000000000) (9821066177/10000000000) (imul_nn (1224588141/1250000000) (489869487/500000000) pt12.1 hd6.1 (by norm_num)) (imul_nx (-23676437/10000000000) (23676437/10000000000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-1059304447/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-94341221/500000000) := sin_encl2 _ (12455/2048) (iadd (-1059304447/5000000000) (-94341221/500000000) (imul_py (-250348329/1250000000) (-1001323341/5000000000) pt12.2 hd6.1 (by norm_num)) (imul_px (-57911131/5000000000) (57911131/5000000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (9773028691/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (9821066177/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-1059304447/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-94341221/500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (2851346497/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (736679361/2500000000) := imul_nn (2851346497/10000000000) (736679361/2500000000) hp6 hc6 (by norm_num)
  have hi6 : (-635668437/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-275246823/5000000000) := imul_px (-635668437/10000000000) (-275246823/5000000000) hp6 hs6 (by norm_num)
  have hS6 : (53622263/200000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (793004201/2500000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (103409571/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (279892681/5000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (137583/524288) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (4538579/16777216) := rpow_mid 7 (by norm_num) rp70 rp71 h1 h2
  have hx7r : (55425358775515877057/2048000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (1386947458739809401/51200000000000000) := imul_nn (55425358775515877057/2048000000000000000) (1386947458739809401/51200000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (2024191/1048576) (2051329/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (995/512) (13569/1048576) (by norm_num) hx7
  have hc7r : (-752113007/2000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1759603513/5000000000) := cos_encl2 _ (995/512) (isub (-752113007/2000000000) (-1759603513/5000000000) (imul_py (-227502401/625000000) (-727946729/2000000000) pt15.1 hd7.1 (by norm_num)) (imul_px (-120526619/10000000000) (120526619/10000000000) pt15.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (1853218211/2000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (2340269511/2500000000) := sin_encl2 _ (995/512) (iadd (1853218211/2000000000) (2340269511/2500000000) (imul_nn (9313194633/10000000000) (4656987233/5000000000) pt15.2 hd7.1 (by norm_num)) (imul_nx (-23551789/5000000000) (23551789/5000000000) pt15.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-752113007/2000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-1759603513/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (1853218211/2000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (2340269511/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-1017309517/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-461752949/5000000000) := imul_px (-1017309517/10000000000) (-461752949/5000000000) hp7 hc7 (by norm_num)
  have hi7 : (2431596003/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (101294499/400000000) := imul_nn (2431596003/10000000000) (101294499/400000000) hp7 hs7 (by norm_num)
  have hS7 : (1663803633/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (1124255453/5000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (1267502787/5000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (3092147837/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (4016477/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (2074563/8388608) := rpow_mid 8 (by norm_num) rp73 rp74 h1 h2
  have hx8r : (59228733431640137183/2048000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (5928487835331752677/204800000000000000) := imul_nn (59228733431640137183/2048000000000000000) (5928487835331752677/204800000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (3971519/1048576) (4000321/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (7785/2048) (14401/1048576) (by norm_num) hx8
  have hc8r : (-7986072593/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7816988223/10000000000) := cos_encl2 _ (7785/2048) (isub (-7986072593/10000000000) (-7816988223/10000000000) (imul_py (-7901903021/10000000000) (-1580231559/2000000000) pt18.1 hd8.1 (by norm_num)) (imul_nx (-21042393/2500000000) (21042393/2500000000) pt18.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-311856961/500000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-601951391/1000000000) := sin_encl2 _ (7785/2048) (iadd (-311856961/500000000) (-601951391/1000000000) (imul_py (-6128615559/10000000000) (-6128037571/10000000000) pt18.2 hd8.1 (by norm_num)) (imul_nx (-108523661/10000000000) (108523661/10000000000) pt18.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-7986072593/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-7816988223/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-311856961/500000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-601951391/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-123438319/625000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-1871392333/10000000000) := imul_px (-123438319/625000000) (-1871392333/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (-1542489321/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-180134469/1250000000) := imul_px (-1542489321/10000000000) (-180134469/1250000000) hp8 hs8 (by norm_num)
  have hS8 : (-311209471/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (377118573/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (992516253/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (330214417/2000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (3704059/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (1916719/8388608) := rpow_mid 9 (by norm_num) rp76 rp77 h1 h2
  have hx9r : (15645886909060223543/512000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (6264287269988103461/204800000000000000) := imul_nn (15645886909060223543/512000000000000000) (6264287269988103461/204800000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (355551/65536) (357473/65536) hx9r (by norm_num)
  have hd9 := dtrig _ (11141/2048) (961/65536) (by norm_num) hx9
  have hc9r : (102190837/156250000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (270397873/400000000) := cos_encl2 _ (11141/2048) (isub (102190837/156250000) (270397873/400000000) (imul_nn (1329944539/2000000000) (3325218849/5000000000) pt21.1 hd9.1 (by norm_num)) (imul_nx (-109509127/10000000000) (109509127/10000000000) pt21.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-1513112763/2000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7369720911/10000000000) := sin_encl2 _ (11141/2048) (iadd (-1513112763/2000000000) (-7369720911/10000000000) (imul_py (-933505477/1250000000) (-746724091/1000000000) pt21.2 hd9.1 (by norm_num)) (imul_px (-97519999/10000000000) (97519999/10000000000) pt21.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (102190837/156250000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (270397873/400000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-1513112763/2000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-7369720911/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (721971301/5000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (386146263/2500000000) := imul_nn (721971301/5000000000) (386146263/2500000000) hp9 hc9 (by norm_num)
  have hi9 : (-34573221/200000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-203385063/1250000000) := imul_px (-34573221/200000000) (-203385063/1250000000) hp9 hs9 (by norm_num)
  have hS9 : (1132733131/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (15373629/80000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-736144797/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (23991581/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (3445241/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (3571455/16777216) := rpow_mid 10 (by norm_num) rp79 rp80 h1 h2
  have hx10r : (6558453120372275213/204800000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (3282335050064284119/102400000000000000) := imul_nn (6558453120372275213/204800000000000000) (3282335050064284119/102400000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (637289/1048576) (669335/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (319/512) (16023/1048576) (by norm_num) hx10
  have hc10r : (8030930373/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1026276037/1250000000) := cos_encl2 _ (319/512) (isub (8030930373/10000000000) (1026276037/1250000000) (imul_nn (8120095267/10000000000) (4060521701/5000000000) pt24.1 hd10.1 (by norm_num)) (imul_px (-44582447/5000000000) (44582447/5000000000) pt24.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (5710345783/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (5959217877/10000000000) := sin_encl2 _ (319/512) (iadd (5710345783/10000000000) (5959217877/10000000000) (imul_nn (5834441203/10000000000) (5835122457/10000000000) pt24.2 hd10.1 (by norm_num)) (imul_px (-6204771/500000000) (6204771/500000000) pt24.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (8030930373/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (1026276037/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (5710345783/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (5959217877/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (1649170553/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (1747750609/10000000000) := imul_nn (1649170553/10000000000) (1747750609/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (1172633017/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (1268570333/10000000000) := imul_nn (1172633017/10000000000) (1268570333/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (695475921/2500000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (1834727117/5000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (21824411/500000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (646280957/5000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1613363/8388608) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (3349921/16777216) := rpow_mid 11 (by norm_num) rp81 rp82 h1 h2
  have hx11r : (34149625527544656311/1024000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (6836399422750698813/204800000000000000) := imul_nn (34149625527544656311/1024000000000000000) (6836399422750698813/204800000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (1013613/524288) (1030291/524288) hx11r (by norm_num)
  have hd11 := dtrig _ (499/256) (8339/524288) (by norm_num) hx11
  have hc11r : (-480293777/1250000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3546281831/10000000000) := cos_encl2 _ (499/256) (isub (-480293777/1250000000) (-3546281831/10000000000) (imul_py (-3694549687/10000000000) (-92352059/250000000) pt27.1 hd11.1 (by norm_num)) (imul_px (-147800529/10000000000) (147800529/10000000000) pt27.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (4616273861/5000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (9351249571/10000000000) := sin_encl2 _ (499/256) (iadd (4616273861/5000000000) (9351249571/10000000000) (imul_nn (464565547/500000000) (9292486353/10000000000) pt27.2 hd11.1 (by norm_num)) (imul_nx (-29381609/5000000000) (29381609/5000000000) pt27.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-480293777/1250000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-3546281831/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (4616273861/5000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (9351249571/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-767205339/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-42628049/625000000) := imul_px (-767205339/10000000000) (-42628049/625000000) hp11 hc11 (by norm_num)
  have hi11 : (887838059/5000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (933585981/5000000000) := imul_nn (887838059/5000000000) (933585981/5000000000) hp11 hs11 (by norm_num)
  have hS11 : (402939669/2000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (59748109/200000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (1106082169/5000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (789933469/2500000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (1519681/8388608) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (197481/1048576) := rpow_mid 12 (by norm_num) rp84 rp85 h1 h2
  have hx12r : (70777596105884915429/2048000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (7084468858548133943/204800000000000000) := imul_nn (70777596105884915429/2048000000000000000) (7084468858548133943/204800000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (3295803/1048576) (3330501/1048576) hx12r (by norm_num)
  have hd12 := dtrig _ (6471/2048) (17349/1048576) (by norm_num) hx12
  have hc12r : (-625084807/625000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1249250937/1250000000) := cos_encl2 _ (6471/2048) (isub (-625084807/625000000) (-1249250937/1250000000) (imul_py (-499918323/500000000) (-2499249487/2500000000) pt30.1 hd12.1 (by norm_num)) (imul_nx (-747613/2500000000) (747613/2500000000) pt30.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-8654231/250000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-95579/62500000) := sin_encl2 _ (6471/2048) (iadd (-8654231/250000000) (-95579/62500000) (imul_py (-18074331/1000000000) (-18071857/1000000000) pt30.2 hd12.1 (by norm_num)) (imul_nx (-16542593/1000000000) (16542593/1000000000) pt30.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-625084807/625000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-1249250937/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-8654231/250000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-95579/62500000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-235447641/1250000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-45262883/250000000) := imul_px (-235447641/1250000000) (-45262883/250000000) hp12 hc12 (by norm_num)
  have hi12 : (-65194939/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-173151/625000000) := imul_px (-65194939/10000000000) (-173151/625000000) hp12 hs12 (by norm_num)
  have hS12 : (131117217/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (117689013/1000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (2146969399/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (157848173/500000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (1438313/8388608) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (748565/4194304) := rpow_mid 13 (by norm_num) rp87 rp88 h1 h2
  have hx13r : (73057452548550241317/2048000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (731267061812538793/20480000000000000) := imul_nn (73057452548550241317/2048000000000000000) (731267061812538793/20480000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (2231577/524288) (2249447/524288) hx13r (by norm_num)
  have hd13 := dtrig _ (547/128) (8935/524288) (by norm_num) hx13
  have hc13r : (-2202085533/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4095023397/10000000000) := cos_encl2 _ (547/128) (isub (-2202085533/5000000000) (-4095023397/10000000000) (imul_py (-4249905813/10000000000) (-84985773/200000000) pt33.1 hd13.1 (by norm_num)) (imul_nx (-154265253/10000000000) (154265253/10000000000) pt33.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-2281101323/2500000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4489117817/5000000000) := sin_encl2 _ (547/128) (iadd (-2281101323/2500000000) (-4489117817/5000000000) (imul_py (-9051977717/10000000000) (-9050663209/10000000000) pt33.2 hd13.1 (by norm_num)) (imul_nx (-2897103/400000000) (2897103/400000000) pt33.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-2202085533/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-4095023397/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-2281101323/2500000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-4489117817/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-393010177/5000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-35106691/500000000) := imul_px (-393010177/5000000000) (-35106691/500000000) hp13 hc13 (by norm_num)
  have hi13 : (-162844907/1000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-1539410713/10000000000) := imul_px (-162844907/1000000000) (-1539410713/10000000000) hp13 hs13 (by norm_num)
  have hS13 : (-654903137/10000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (47475631/1000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (518520329/10000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (1617552747/10000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (2733735/16777216) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (2848823/16777216) := rpow_mid 14 (by norm_num) rp90 rp91 h1 h2
  have hx14r : (939603373992558457/25600000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (940494055841956169/25600000000000000) := imul_nn (939603373992558457/25600000000000000) (940494055841956169/25600000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (5544079/1048576) (5580657/1048576) hx14r (by norm_num)
  have hd14 := dtrig _ (679/128) (18289/1048576) (by norm_num) hx14
  have hc14r : (5437138517/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1145480403/2000000000) := cos_encl2 _ (679/128) (isub (5437138517/10000000000) (1145480403/2000000000) (imul_nn (5581845681/10000000000) (5582694851/10000000000) pt36.1 hd14.1 (by norm_num)) (imul_nx (-36176791/2500000000) (36176791/2500000000) pt36.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-8393968751/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2049490711/2500000000) := sin_encl2 _ (679/128) (iadd (-8393968751/10000000000) (-2049490711/2500000000) (imul_py (-1659319357/2000000000) (-829533481/1000000000) pt36.2 hd14.1 (by norm_num)) (imul_px (-48685983/5000000000) (48685983/5000000000) pt36.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (5437138517/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (1145480403/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-8393968751/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-2049490711/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (27685791/312500000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (24313263/250000000) := imul_nn (27685791/312500000) (24313263/250000000) hp14 hc14 (by norm_num)
  have hi14 : (-1425321773/10000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-333950787/2500000000) := imul_px (-1425321773/10000000000) (-333950787/2500000000) hp14 hs14 (by norm_num)
  have hS14 : (9241687/400000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (144728683/1000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-226700361/2500000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (281749599/10000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (1303547/8388608) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (2719781/16777216) := rpow_mid 15 (by norm_num) rp92 rp93 h1 h2
  have hx15r : (77133393877967501893/2048000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (30158793450566209/800000000000000) := imul_nn (77133393877967501893/2048000000000000000) (30158793450566209/800000000000000) hT hL15 (by norm_num)
  have hx15 := ared 5 (6550165/1048576) (6587755/1048576) hx15r (by norm_num)
  have hd15 := dtrig _ (6415/1024) (18795/1048576) (by norm_num) hx15
  have hc15r : (4996676713/5000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (2500401097/2500000000) := cos_encl2 _ (6415/1024) (isub (4996676713/5000000000) (2500401097/2500000000) (imul_nn (4998337921/5000000000) (2499570493/2500000000) pt39.1 hd15.1 (by norm_num)) (imul_nx (-207651/625000000) (207651/625000000) pt39.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (-45571297/1250000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-611601/1000000000) := sin_encl2 _ (6415/1024) (iadd (-45571297/1250000000) (-611601/1000000000) (imul_py (-92679041/5000000000) (-11583019/625000000) pt39.2 hd15.1 (by norm_num)) (imul_px (-89606147/5000000000) (89606147/5000000000) pt39.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (4996676713/5000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (2500401097/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (-45571297/1250000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (-611601/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (1552916273/10000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (810687947/5000000000) := imul_nn (1552916273/10000000000) (810687947/5000000000) hp15 hc15 (by norm_num)
  have hi15 : (-1477527/250000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (-237599/2500000000) := imul_px (-1477527/250000000) (-237599/2500000000) hp15 hs15 (by norm_num)
  have hS15 : (111497403/625000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (767165681/2500000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-241475631/2500000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (280799203/10000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have e1 := imul_py (-1006904957/10000000000) (-111497403/2000000000) hM hS15 (by norm_num)
  have e2 := imul_px (-6723115469/5000000000) (3908977187/10000000000) hT hI15 (by norm_num)
  have e3 := icmul (4658748819/2000000000) (2432063841/1000000000) (((15:ℕ)):ℝ) (by positivity) hr15 (by norm_num)
  have hPR : (44203041/50000000) ≤ PRe 15 σ t ∧ PRe 15 σ t ≤ (13836064291/5000000000) := iadd (44203041/50000000) (13836064291/5000000000) (iadd (-2890627179/2000000000) (837872543/2500000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (24810785387/10000000000) (1067963553/250000000) hT hS15 (by norm_num)
  have f2 := imul_nx (-92137239/10000000000) (158468383/5000000000) hM hI15 (by norm_num)
  have f3 := icmul (-4432581/50000000) (-712797/500000000) (((15:ℕ)):ℝ) (by positivity) hi15 (by norm_num)
  have hPI : (24508104561/10000000000) ≤ PIm 15 σ t ∧ PIm 15 σ t ≤ (43697195559/10000000000) := isub (24508104561/10000000000) (43697195559/10000000000) (isub (24493848621/10000000000) (42810679359/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (43/64) ≤ σ ∧ σ ≤ (11/16) := ⟨h1, h2⟩
  have h2s : (11/32) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (3/8) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-266006983/5000000000) (-97057267/2000000000) hM hr15 (by norm_num)
  have u2 := imul_px (-822740133/10000000000) (-3304459/2500000000) hT hi15 (by norm_num)
  have hY := iadd (-1354754099/10000000000) (-498504171/10000000000) u1 u2 (by norm_num)
  have v1 := imul_nn (21597516701/10000000000) (451420183/200000000) hT hr15 (by norm_num)
  have v2 := imul_nx (148499/5000000000) (9696271/5000000000) hM hi15 (by norm_num)
  have hYI := isub (21578124159/10000000000) (2821339019/1250000000) v1 v2 (by norm_num)
  have hm := imul_py (-231/1024) (-215/1024) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-1940169992447/10000000000) (-15490759449/80000000) hm hsq (by norm_num)
  have hwi := imul_nn (1912310791/400000000) (52203369141/10000000000) hT h2s (by norm_num)
  have g1 := imul_py (-157287242801/5000000000) (-37587269421/1250000000) hw hr15 (by norm_num)
  have g2 := imul_px (-6170551/200000000) (-4543631/10000000000) hwi hi15 (by norm_num)
  have hZ := iadd (-9840094161/312500000) (-300702698999/10000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (1484829273/2000000000) (529008027/625000000) hwi hr15 (by norm_num)
  have g4 := imul_nx (184029447/10000000000) (5733307097/5000000000) hw hi15 (by norm_num)
  have hZI := isub (-4042467829/10000000000) (1656019797/2000000000) g3 g4 (by norm_num)
  have hPR2 : (7340510211/10000000000) ≤ PRe2 15 σ t ∧ PRe2 15 σ t ≤ (26678935083/10000000000) := PRe2_encl 15 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (1320029033/1000000000) ≤ PIm2 15 σ t ∧ PIm2 15 σ t ≤ (3295413403/1000000000) := PIm2_encl 15 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (7340510211/10000000000)^2 ≤ PRe2 15 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (1320029033/1000000000)^2 ≤ PIm2 15 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 15 σ t (43/64) (11/16) (14255/1024) (2719781/16777216) (7340510211/10000000000) (1320029033/1000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp15.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile3 (σ t : ℝ) (h1 : (21/32) ≤ σ) (h2 : σ ≤ (85/128)) (h3 : (14255/1024) ≤ t) (h4 : t ≤ (28537/2048)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (14255/1024) ≤ t ∧ t ≤ (28537/2048) := ⟨h3, h4⟩
  have hM : (-11/32) ≤ σ - 1 ∧ σ - 1 ≤ (-43/128) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2647019/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5322787/8388608) := rpow_mid 2 (by norm_num) rp95 rp96 h1 h2
  have hx2r : (988081305886874457/102400000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (9890170545832259929/1024000000000000000) := imul_nn (988081305886874457/102400000000000000) (9890170545832259929/1024000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (3529533/1048576) (3539139/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (6903/2048) (4803/1048576) (by norm_num) hx2
  have hc2r : (-9749308239/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2432102281/2500000000) := cos_encl2 _ (6903/2048) (isub (-9749308239/10000000000) (-2432102281/2500000000) (imul_py (-1947781953/2000000000) (-4869403799/5000000000) pt94.1 hd2.1 (by norm_num)) (imul_nx (-5199237/5000000000) (5199237/5000000000) pt94.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-462954259/2000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-278191171/1250000000) := sin_encl2 _ (6903/2048) (iadd (-462954259/2000000000) (-278191171/1250000000) (imul_py (-7094257/31250000) (-2270138423/10000000000) pt94.2 hd2.1 (by norm_num)) (imul_nx (-8921811/2000000000) (8921811/2000000000) pt94.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-9749308239/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-2432102281/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-462954259/2000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-278191171/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-6186186213/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-6139584491/10000000000) := imul_px (-6186186213/10000000000) (-6139584491/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (-1468781777/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-280905653/2000000000) := imul_px (-1468781777/10000000000) (-280905653/2000000000) hp2 hs2 (by norm_num)
  have hS2 : (3813813787/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (3860415509/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-1468781777/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-280905653/2000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (4044375/8388608) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (8158479/16777216) := rpow_mid 3 (by norm_num) rp98 rp99 h1 h2
  have hx3r : (1566071817495062239/102400000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (31351098881747224463/2048000000000000000) := imul_nn (1566071817495062239/102400000000000000) (31351098881747224463/2048000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (2859429/1048576) (2874971/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (175/64) (7771/1048576) (by norm_num) hx3
  have hc3r : (-9211615133/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9152659521/10000000000) := cos_encl2 _ (175/64) (isub (-9211615133/10000000000) (-9152659521/10000000000) (imul_py (-9182263407/10000000000) (-9182011247/10000000000) pt97.1 hd3.1 (by norm_num)) (imul_px (-14675863/5000000000) (14675863/5000000000) pt97.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (3892401859/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (4028610189/10000000000) := sin_encl2 _ (175/64) (iadd (3892401859/10000000000) (4028610189/10000000000) (imul_nn (1980225821/5000000000) (1980280203/5000000000) pt97.2 hd3.1 (by norm_num)) (imul_nx (-68049783/10000000000) (68049783/10000000000) pt97.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-9211615133/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-9152659521/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (3892401859/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (4028610189/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-2239727039/5000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-4412744921/10000000000) := imul_px (-2239727039/5000000000) (-4412744921/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (375326461/2000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (1959045627/10000000000) := imul_nn (375326461/2000000000) (1959045627/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (-665640291/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-138082353/2500000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (12745329/312500000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (277258681/5000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (835265/2097152) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (6754889/16777216) := rpow_mid 4 (by norm_num) rp101 rp102 h1 h2
  have hx4r : (1976162611775074629/102400000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1978034109165184943/102400000000000000) := imul_nn (1976162611775074629/102400000000000000) (1978034109165184943/102400000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (235315/524288) (244941/524288) hx4r (by norm_num)
  have hd4 := dtrig _ (469/1024) (4813/524288) (by norm_num) hx4
  have hc4r : (8928382737/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (1801988451/2000000000) := cos_encl2 _ (469/1024) (isub (8928382737/10000000000) (1801988451/2000000000) (imul_nn (358758941/400000000) (8969351467/10000000000) pt100.1 hd4.1 (by norm_num)) (imul_px (-10147697/2500000000) (10147697/2500000000) pt100.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (867819129/2000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (1125990123/2500000000) := sin_encl2 _ (469/1024) (iadd (867819129/2000000000) (1125990123/2500000000) (imul_nn (4421434911/10000000000) (2210810613/5000000000) pt100.2 hd4.1 (by norm_num)) (imul_px (-41169633/5000000000) (41169633/5000000000) pt100.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (8928382737/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (1801988451/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (867819129/2000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (1125990123/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (3556044391/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (3627607813/10000000000) := imul_nn (3556044391/10000000000) (3627607813/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (432049599/2500000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (906698501/5000000000) := imul_nn (432049599/2500000000) (906698501/5000000000) hp4 hs4 (by norm_num)
  have hS4 : (28904041/100000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (3075278401/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (534012231/2500000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (591978591/2500000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (5761823/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (5834733/16777216) := rpow_mid 5 (by norm_num) rp104 rp105 h1 h2
  have hx5r : (4588507488346959117/204800000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (4592852970715730963/204800000000000000) := imul_nn (4588507488346959117/204800000000000000) (4592852970715730963/204800000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (931991/262144) (937577/262144) hx5r (by norm_num)
  have hd5 := dtrig _ (7303/2048) (2793/262144) (by norm_num) hx5
  have hc5r : (-9157032133/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4534392429/5000000000) := cos_encl2 _ (7303/2048) (isub (-9157032133/10000000000) (-4534392429/5000000000) (imul_py (-4556583561/5000000000) (-9112649869/10000000000) pt103.1 hd5.1 (by norm_num)) (imul_nx (-43865011/10000000000) (43865011/10000000000) pt103.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-4214156019/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4019730781/10000000000) := sin_encl2 _ (7303/2048) (iadd (-4214156019/10000000000) (-4019730781/10000000000) (imul_py (-51463253/125000000) (-12865083/31250000) pt103.2 hd5.1 (by norm_num)) (imul_nx (-97095779/10000000000) (97095779/10000000000) pt103.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-9157032133/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-4534392429/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-4214156019/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-4019730781/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-636921377/2000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-3114505599/10000000000) := imul_px (-636921377/2000000000) (-3114505599/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (-146558733/1000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-690250911/5000000000) := imul_px (-146558733/1000000000) (-690250911/5000000000) hp5 hs5 (by norm_num)
  have hS5 : (-58840557/2000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-19613599/5000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (335230797/5000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (493706271/5000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (5104799/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (1294191/4194304) := rpow_mid 6 (by norm_num) rp107 rp108 h1 h2
  have hx6r : (5108306246766521971/204800000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (10226287994677280693/409600000000000000) := imul_nn (5108306246766521971/204800000000000000) (10226287994677280693/409600000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (3194481/524288) (3207055/524288) hx6r (by norm_num)
  have hd6 := dtrig _ (12503/2048) (6287/524288) (by norm_num) hx6
  have hc6r : (4909835419/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4931445727/5000000000) := cos_encl2 _ (12503/2048) (isub (4909835419/5000000000) (4931445727/5000000000) (imul_nn (2460231837/2500000000) (76887773/78125000) pt106.1 hd6.1 (by norm_num)) (imul_nx (-2125651/1000000000) (2125651/1000000000) pt106.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-7562589/40000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-413621963/2500000000) := sin_encl2 _ (12503/2048) (iadd (-7562589/40000000) (-413621963/2500000000) (imul_py (-443157819/2500000000) (-886251913/5000000000) pt106.2 hd6.1 (by norm_num)) (imul_px (-59007987/5000000000) (59007987/5000000000) pt106.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (4909835419/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (4931445727/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-7562589/40000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-413621963/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (746957151/2500000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (3043285693/10000000000) := imul_nn (746957151/2500000000) (3043285693/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (-145844141/2500000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-503410573/10000000000) := imul_px (-145844141/2500000000) (-503410573/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (2693625819/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (600811699/2000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (8708503/1000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (484001969/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (2304049/8388608) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (4678693/16777216) := rpow_mid 7 (by norm_num) rp110 rp111 h1 h2
  have hx7r : (5547789834954034529/204800000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (13882609480904223387/512000000000000000) := imul_nn (5547789834954034529/204800000000000000) (13882609480904223387/512000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (2050767/1048576) (2078001/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (63/32) (13617/1048576) (by norm_num) hx7
  have hc7r : (-3995041267/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-938821673/2500000000) := cos_encl2 _ (63/32) (isub (-3995041267/10000000000) (-938821673/2500000000) (imul_py (-775065473/2000000000) (-1937500297/5000000000) pt109.1 hd7.1 (by norm_num)) (imul_px (-59856951/5000000000) (59856951/5000000000) pt109.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (2291864099/2500000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (9268885133/10000000000) := sin_encl2 _ (63/32) (iadd (2291864099/2500000000) (9268885133/10000000000) (imul_nn (9217782107/10000000000) (4609279711/5000000000) pt109.2 hd7.1 (by norm_num)) (imul_nx (-50325711/10000000000) (50325711/10000000000) pt109.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-3995041267/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-938821673/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (2291864099/2500000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (9268885133/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-1114104487/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-103144223/1000000000) := imul_px (-1114104487/10000000000) (-103144223/1000000000) hp7 hc7 (by norm_num)
  have hi7 : (50359413/200000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (2584830999/10000000000) := imul_nn (50359413/200000000) (2584830999/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (394880333/2500000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (394523253/2000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (8140799/31250000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (383604121/1250000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (1054269/4194304) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (2143075/8388608) := rpow_mid 8 (by norm_num) rp113 rp114 h1 h2
  have hx8r : (5928487835326546751/204800000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (59341023274942906399/2048000000000000000) := imul_nn (5928487835326546751/204800000000000000) (59341023274942906399/2048000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (4000163/1048576) (4029021/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (7841/2048) (14429/1048576) (by norm_num) hx8
  have hc8r : (-7818665247/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-382169209/500000000) := cos_encl2 _ (7841/2048) (isub (-7818665247/10000000000) (-382169209/500000000) (imul_py (-1546278141/2000000000) (-3865329361/5000000000) pt112.1 hd8.1 (by norm_num)) (imul_nx (-43637271/5000000000) (43637271/5000000000) pt112.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-6448753633/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3117688261/5000000000) := sin_encl2 _ (7841/2048) (iadd (-6448753633/10000000000) (-3117688261/5000000000) (imul_py (-1268473063/2000000000) (-158544121/250000000) pt112.2 hd8.1 (by norm_num)) (imul_nx (-53194159/5000000000) (53194159/5000000000) pt112.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-7818665247/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-382169209/500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-6448753633/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-3117688261/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-199746919/1000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-96061027/500000000) := imul_px (-199746919/1000000000) (-96061027/500000000) hp8 hc8 (by norm_num)
  have hi8 : (-25742059/156250000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-195913439/1250000000) := imul_px (-25742059/156250000) (-195913439/1250000000) hp8 hs8 (by norm_num)
  have hS8 : (-208973929/5000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (2055829/400000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (935121/9765625) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (93845341/625000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (1949903/8388608) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (991833/4194304) := rpow_mid 9 (by norm_num) rp116 rp117 h1 h2
  have hx9r : (1566071817495723671/51200000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (62702197763469136607/2048000000000000000) := imul_nn (1566071817495723671/51200000000000000) (62702197763469136607/2048000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (2859779/524288) (2875133/524288) hx9r (by norm_num)
  have hd9 := dtrig _ (11201/2048) (7677/524288) (by norm_num) hx9
  have hc9r : (422447113/625000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (6972795873/10000000000) := cos_encl2 _ (11201/2048) (isub (422447113/625000000) (6972795873/10000000000) (imul_nn (1716401697/2500000000) (6866342893/10000000000) pt115.1 hd9.1 (by norm_num)) (imul_nx (-5322649/500000000) (5322649/500000000) pt115.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-7370571843/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7168708649/10000000000) := sin_encl2 _ (11201/2048) (iadd (-7370571843/10000000000) (-7168708649/10000000000) (imul_py (-7270029937/10000000000) (-1453850111/2000000000) pt115.2 hd9.1 (by norm_num)) (imul_px (-50270953/5000000000) (50270953/5000000000) pt115.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (422447113/625000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (6972795873/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-7370571843/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-7168708649/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (196392749/1250000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (206108363/1250000000) := imul_nn (196392749/1250000000) (206108363/1250000000) hp9 hc9 (by norm_num)
  have hi9 : (-34858591/200000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-833170801/5000000000) := imul_px (-34858591/200000000) (-833170801/5000000000) hp9 hs9 (by norm_num)
  have hS9 : (576597067/5000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (1700262629/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-392682823/5000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-82408073/5000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (1818139/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (231393/1048576) := rpow_mid 10 (by norm_num) rp119 rp120 h1 h2
  have hx10r : (656467010012335661/20480000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (32854435399398272853/1024000000000000000) := imul_nn (656467010012335661/20480000000000000) (32854435399398272853/1024000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (10455/16384) (10953/16384) hx10r (by norm_num)
  have hd10 := dtrig _ (669/1024) (249/16384) (by norm_num) hx10
  have hc10r : (7847407073/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (8033076009/10000000000) := cos_encl2 _ (669/1024) (isub (7847407073/10000000000) (8033076009/10000000000) (imul_nn (7939783021/10000000000) (7940700061/10000000000) pt118.1 hd10.1 (by norm_num)) (imul_px (-23093987/2500000000) (23093987/2500000000) pt118.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (5956880359/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (3099471963/5000000000) := sin_encl2 _ (669/1024) (iadd (5956880359/10000000000) (3099471963/5000000000) (imul_nn (1215512233/2000000000) (75978289/125000000) pt118.2 hd10.1 (by norm_num)) (imul_px (-60340403/5000000000) (60340403/5000000000) pt118.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (7847407073/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (8033076009/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (5956880359/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (3099471963/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (85041981/500000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (177268749/1000000000) := imul_nn (85041981/500000000) (177268749/1000000000) hp10 hc10 (by norm_num)
  have hi10 : (1008663/7812500) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (170992879/1250000000) := imul_nn (1008663/7812500) (170992879/1250000000) hp10 hs10 (by norm_num)
  have hS10 : (1427016877/5000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (3472950119/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (252861497/5000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (601563443/5000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (3413263/16777216) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (3477813/16777216) := rpow_mid 11 (by norm_num) rp122 rp123 h1 h2
  have hx11r : (3418199711372742167/102400000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (68428737399872568231/2048000000000000000) := imul_nn (3418199711372742167/102400000000000000) (68428737399872568231/2048000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (1030187/524288) (1046997/524288) hx11r (by norm_num)
  have hd11 := dtrig _ (4057/2048) (8405/524288) (by norm_num) hx11
  have hc11r : (-1033645721/2500000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-30720311/80000000) := cos_encl2 _ (4057/2048) (isub (-1033645721/2500000000) (-30720311/80000000) (imul_py (-3987567083/10000000000) (-996763669/2500000000) pt121.1 hd11.1 (by norm_num)) (imul_px (-147015801/10000000000) (147015801/10000000000) pt121.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (1821092671/2000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (9234493273/10000000000) := sin_encl2 _ (4057/2048) (iadd (1821092671/2000000000) (9234493273/10000000000) (imul_nn (9169389101/10000000000) (9170567527/10000000000) pt121.2 hd11.1 (by norm_num)) (imul_nx (-31962873/5000000000) (31962873/5000000000) pt121.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-1033645721/2500000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-30720311/80000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (1821092671/2000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (9234493273/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-857073433/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-78124181/1000000000) := imul_px (-857073433/10000000000) (-78124181/1000000000) hp11 hc11 (by norm_num)
  have hi11 : (185247309/1000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (11964083/62500000) := imul_nn (185247309/1000000000) (11964083/62500000) hp11 hs11 (by norm_num)
  have hS11 : (1996960321/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (2691708309/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (589549021/2500000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (1558690083/5000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (3221631/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (3284789/16777216) := rpow_mid 12 (by norm_num) rp125 rp126 h1 h2
  have hx12r : (7084468858542916613/204800000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (70911781065025639541/2048000000000000000) := imul_nn (7084468858542916613/204800000000000000) (70911781065025639541/2048000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (3330059/1048576) (3364853/1048576) hx12r (by norm_num)
  have hd12 := dtrig _ (3269/1024) (17397/1048576) (by norm_num) hx12
  have hc12r : (-4997763791/5000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9977307017/10000000000) := cos_encl2 _ (3269/1024) (isub (-4997763791/5000000000) (-9977307017/10000000000) (imul_py (-2496776143/2500000000) (-9985730027/10000000000) pt124.1 hd12.1 (by norm_num)) (imul_nx (-842301/1000000000) (842301/1000000000) pt124.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-673380023/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-85479151/2500000000) := sin_encl2 _ (3269/1024) (iadd (-673380023/10000000000) (-85479151/2500000000) (imul_py (-507683251/10000000000) (-7931459/156250000) pt124.2 hd12.1 (by norm_num)) (imul_nx (-41424193/2500000000) (41424193/2500000000) pt124.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-4997763791/5000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-9977307017/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-673380023/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-85479151/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-1957011167/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-119742757/625000000) := imul_px (-1957011167/10000000000) (-119742757/625000000) hp12 hc12 (by norm_num)
  have hi12 : (-131840187/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-16414063/2500000000) := imul_px (-131840187/10000000000) (-16414063/2500000000) hp12 hs12 (by norm_num)
  have hS12 : (19974577/5000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (775824197/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (2226355897/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (1525861957/5000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (1527431/8388608) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (3116699/16777216) := rpow_mid 13 (by norm_num) rp128 rp129 h1 h2
  have hx13r : (7312670618120167749/204800000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (7319595981390536491/204800000000000000) := imul_nn (7312670618120167749/204800000000000000) (7319595981390536491/204800000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (4498883/1048576) (4534845/1048576) hx13r (by norm_num)
  have hd13 := dtrig _ (4411/1024) (17981/1048576) (by norm_num) hx13
  have hc13r : (-511964163/1250000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1889943889/5000000000) := cos_encl2 _ (4411/1024) (isub (-511964163/1250000000) (-1889943889/5000000000) (imul_py (-787618009/2000000000) (-3937511037/10000000000) pt127.1 hd13.1 (by norm_num)) (imul_nx (-157623259/10000000000) (157623259/10000000000) pt127.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-9259453351/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-570190063/625000000) := sin_encl2 _ (4411/1024) (iadd (-9259453351/10000000000) (-570190063/625000000) (imul_py (-287247591/312500000) (-9190571447/10000000000) pt127.2 hd13.1 (by norm_num)) (imul_nx (-67530439/10000000000) (67530439/10000000000) pt127.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-511964163/1250000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-1889943889/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-9259453351/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-570190063/625000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-760859583/10000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-688256951/10000000000) := imul_px (-760859583/10000000000) (-688256951/10000000000) hp13 hc13 (by norm_num)
  have hi13 : (-430031553/2500000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-1661159473/10000000000) := imul_px (-430031553/2500000000) (-1661159473/10000000000) hp13 hs13 (by norm_num)
  have hS13 : (-720910429/10000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (43783623/5000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (101245937/2000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (1390564441/10000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (727041/4194304) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (2968751/16777216) := rpow_mid 14 (by norm_num) rp131 rp132 h1 h2
  have hx14r : (94049405584130329/2560000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (9413847376907016203/256000000000000000) := imul_nn (94049405584130329/2560000000000000) (9413847376907016203/256000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (1395075/262144) (1404285/262144) hx14r (by norm_num)
  have hd14 := dtrig _ (10935/2048) (4605/262144) (by norm_num) hx14
  have hc14r : (2861873381/5000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (6009165811/10000000000) := cos_encl2 _ (10935/2048) (isub (2861873381/5000000000) (6009165811/10000000000) (imul_nn (5866003671/10000000000) (2933454451/5000000000) pt130.1 hd14.1 (by norm_num)) (imul_nx (-142256909/10000000000) (142256909/10000000000) pt130.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-820117177/1000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1998449511/2500000000) := sin_encl2 _ (10935/2048) (iadd (-820117177/1000000000) (-1998449511/2500000000) (imul_py (-8098109653/10000000000) (-8096860161/10000000000) pt130.2 hd14.1 (by norm_num)) (imul_px (-103062117/10000000000) (103062117/10000000000) pt130.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (2861873381/5000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (6009165811/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-820117177/1000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-1998449511/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (496077367/5000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (265832499/2500000000) := imul_nn (496077367/5000000000) (265832499/2500000000) hp14 hc14 (by norm_num)
  have hi14 : (-1451208407/10000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-1385645609/10000000000) := imul_px (-1451208407/10000000000) (-1385645609/10000000000) hp14 hs14 (by norm_num)
  have hS14 : (54248861/2000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (575448621/5000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-472489361/5000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (307427/625000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (2777931/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (1418667/8388608) := rpow_mid 15 (by norm_num) rp134 rp135 h1 h2
  have hx15r : (7720651123339723621/204800000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (301873549175309683/8000000000000000) := imul_nn (7720651123339723621/204800000000000000) (301873549175309683/8000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 5 (6587481/1048576) (6625191/1048576) hx15r (by norm_num)
  have hd15 := dtrig _ (12903/2048) (18855/1048576) (by norm_num) hx15
  have hc15r : (2498461041/2500000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (5000806373/5000000000) := cos_encl2 _ (12903/2048) (isub (2498461041/2500000000) (5000806373/5000000000) (imul_nn (4998460117/5000000000) (2499634169/2500000000) pt133.1 hd15.1 (by norm_num)) (imul_px (-307607/1000000000) (307607/1000000000) pt133.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (-8748367/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (350857251/10000000000) := sin_encl2 _ (12903/2048) (iadd (-8748367/10000000000) (350857251/10000000000) (imul_nn (171040613/10000000000) (171068271/10000000000) pt133.2 hd15.1 (by norm_num)) (imul_px (-8989449/500000000) (8989449/500000000) pt133.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (2498461041/2500000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (5000806373/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (-8748367/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (350857251/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (413689159/2500000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (1691455597/10000000000) := imul_nn (413689159/2500000000) (1691455597/10000000000) hp15 hc15 (by norm_num)
  have hi15 : (-1479509/10000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (59336377/10000000000) := imul_px (-1479509/10000000000) (59336377/10000000000) hp15 hs15 (by norm_num)
  have hS15 : (1926000941/10000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (2842352839/10000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-946458231/10000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (64255209/10000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have e1 := imul_py (-977058789/10000000000) (-647015941/10000000000) hM hS15 (by norm_num)
  have e2 := imul_px (-1318802663/1000000000) (447668677/5000000000) hT hI15 (by norm_num)
  have e3 := icmul (1241067477/500000000) (5074366791/2000000000) (((15:ℕ)):ℝ) (by positivity) hr15 (by norm_num)
  have hPR : (10656264121/10000000000) ≤ PRe 15 σ t ∧ PRe 15 σ t ≤ (3202519421/1250000000) := iadd (10656264121/10000000000) (3202519421/1250000000) (iadd (-14165085419/10000000000) (248321413/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (2681166349/1000000000) (39605577621/10000000000) hT hS15 (by norm_num)
  have f2 := imul_nx (-22087729/10000000000) (325345017/10000000000) hM hI15 (by norm_num)
  have f3 := icmul (-4438527/2000000000) (178009131/2000000000) (((15:ℕ)):ℝ) (by positivity) hi15 (by norm_num)
  have hPI : (12798136409/5000000000) ≤ PIm 15 σ t ∧ PIm 15 σ t ≤ (7929971597/2000000000) := isub (12798136409/5000000000) (7929971597/2000000000) (isub (26486318473/10000000000) (792553307/200000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (21/32) ≤ σ ∧ σ ≤ (85/128) := ⟨h1, h2⟩
  have h2s : (5/16) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (21/64) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-290718931/5000000000) (-555894807/10000000000) hM hr15 (by norm_num)
  have u2 := imul_px (-51539/25000000) (165359589/2000000000) hT hi15 (by norm_num)
  have hY := iadd (-301026731/5000000000) (135451569/5000000000) u1 u2 (by norm_num)
  have v1 := imul_nn (5758924767/2500000000) (23568881041/10000000000) hT hr15 (by norm_num)
  have v2 := imul_nx (-254961/125000000) (254291/5000000000) hM hi15 (by norm_num)
  have hYI := isub (11517595243/5000000000) (23589277921/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-570678711/2500000000) (-2204589843/10000000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-1943869135381/10000000000) (-970059361457/5000000000) hm hsq (by norm_num)
  have hwi := imul_nn (43502807617/10000000000) (22860603333/5000000000) hT h2s (by norm_num)
  have g1 := imul_py (-41099604111/1250000000) (-20065152071/625000000) hw hr15 (by norm_num)
  have g2 := imul_px (-3382247/5000000000) (67823269/2500000000) hwi hi15 (by norm_num)
  have hZ := iadd (-164401798691/5000000000) (-16038557003/500000000) g1 g2 (by norm_num)
  have g3 := imul_nn (3599327979/5000000000) (1933384773/2500000000) hwi hr15 (by norm_num)
  have g4 := imul_nx (-5767107593/5000000000) (287597189/10000000000) hw hi15 (by norm_num)
  have hZI := isub (6911058769/10000000000) (9633877139/5000000000) g3 g4 (by norm_num)
  have hPR2 : (8694125899/10000000000) ≤ PRe2 15 σ t ∧ PRe2 15 σ t ≤ (2413912021/1000000000) := PRe2_encl 15 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (13840028627/10000000000) ≤ PIm2 15 σ t ∧ PIm2 15 σ t ≤ (14119652911/5000000000) := PIm2_encl 15 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (8694125899/10000000000)^2 ≤ PRe2 15 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (13840028627/10000000000)^2 ≤ PIm2 15 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 15 σ t (21/32) (85/128) (28537/2048) (1418667/8388608) (8694125899/10000000000) (13840028627/10000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp15.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile4 (σ t : ℝ) (h1 : (85/128) ≤ σ) (h2 : σ ≤ (43/64)) (h3 : (14255/1024) ≤ t) (h4 : t ≤ (28537/2048)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (14255/1024) ≤ t ∧ t ≤ (28537/2048) := ⟨h3, h4⟩
  have hM : (-43/128) ≤ σ - 1 ∧ σ - 1 ≤ (-21/64) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (10530895/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (10588081/16777216) := rpow_mid 2 (by norm_num) rp136 rp137 h1 h2
  have hx2r : (988081305886874457/102400000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (9890170545832259929/1024000000000000000) := imul_nn (988081305886874457/102400000000000000) (9890170545832259929/1024000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (3529533/1048576) (3539139/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (6903/2048) (4803/1048576) (by norm_num) hx2
  have hc2r : (-9749308239/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2432102281/2500000000) := cos_encl2 _ (6903/2048) (isub (-9749308239/10000000000) (-2432102281/2500000000) (imul_py (-1947781953/2000000000) (-4869403799/5000000000) pt94.1 hd2.1 (by norm_num)) (imul_nx (-5199237/5000000000) (5199237/5000000000) pt94.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-462954259/2000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-278191171/1250000000) := sin_encl2 _ (6903/2048) (iadd (-462954259/2000000000) (-278191171/1250000000) (imul_py (-7094257/31250000) (-2270138423/10000000000) pt94.2 hd2.1 (by norm_num)) (imul_nx (-8921811/2000000000) (8921811/2000000000) pt94.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-9749308239/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-2432102281/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-462954259/2000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-278191171/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-3076388399/5000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-610642761/1000000000) := imul_px (-3076388399/5000000000) (-610642761/1000000000) hp2 hc2 (by norm_num)
  have hi2 : (-1460849403/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-1396943097/10000000000) := imul_px (-1460849403/10000000000) (-1396943097/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (1923611601/5000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (389357239/1000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-1460849403/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-1396943097/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (4009811/8388608) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (8088755/16777216) := rpow_mid 3 (by norm_num) rp138 rp139 h1 h2
  have hx3r : (1566071817495062239/102400000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (31351098881747224463/2048000000000000000) := imul_nn (1566071817495062239/102400000000000000) (31351098881747224463/2048000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (2859429/1048576) (2874971/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (175/64) (7771/1048576) (by norm_num) hx3
  have hc3r : (-9211615133/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9152659521/10000000000) := cos_encl2 _ (175/64) (isub (-9211615133/10000000000) (-9152659521/10000000000) (imul_py (-9182263407/10000000000) (-9182011247/10000000000) pt97.1 hd3.1 (by norm_num)) (imul_px (-14675863/5000000000) (14675863/5000000000) pt97.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (3892401859/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (4028610189/10000000000) := sin_encl2 _ (175/64) (iadd (3892401859/10000000000) (4028610189/10000000000) (imul_nn (1980225821/5000000000) (1980280203/5000000000) pt97.2 hd3.1 (by norm_num)) (imul_nx (-68049783/10000000000) (68049783/10000000000) pt97.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-9211615133/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-9152659521/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (3892401859/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (4028610189/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-1110292941/2500000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-4375032761/10000000000) := imul_px (-1110292941/2500000000) (-4375032761/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (1860594247/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (1942303229/10000000000) := imul_nn (1860594247/10000000000) (1942303229/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (-296974281/5000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-481460371/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (99936211/2500000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (136340033/2500000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (1652535/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (6682125/16777216) := rpow_mid 4 (by norm_num) rp140 rp141 h1 h2
  have hx4r : (1976162611775074629/102400000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1978034109165184943/102400000000000000) := imul_nn (1976162611775074629/102400000000000000) (1978034109165184943/102400000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (235315/524288) (244941/524288) hx4r (by norm_num)
  have hd4 := dtrig _ (469/1024) (4813/524288) (by norm_num) hx4
  have hc4r : (8928382737/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (1801988451/2000000000) := cos_encl2 _ (469/1024) (isub (8928382737/10000000000) (1801988451/2000000000) (imul_nn (358758941/400000000) (8969351467/10000000000) pt100.1 hd4.1 (by norm_num)) (imul_px (-10147697/2500000000) (10147697/2500000000) pt100.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (867819129/2000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (1125990123/2500000000) := sin_encl2 _ (469/1024) (iadd (867819129/2000000000) (1125990123/2500000000) (imul_nn (4421434911/10000000000) (2210810613/5000000000) pt100.2 hd4.1 (by norm_num)) (imul_px (-41169633/5000000000) (41169633/5000000000) pt100.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (8928382737/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (1801988451/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (867819129/2000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (1125990123/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (879434643/2500000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (3588531041/10000000000) := imul_nn (879434643/2500000000) (3588531041/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (170958219/1000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (1793862999/10000000000) := imul_nn (170958219/1000000000) (1793862999/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (292379001/1000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (310707067/1000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (1054663517/5000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (2339223131/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (5689829/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (1440457/4194304) := rpow_mid 5 (by norm_num) rp142 rp143 h1 h2
  have hx5r : (4588507488346959117/204800000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (4592852970715730963/204800000000000000) := imul_nn (4588507488346959117/204800000000000000) (4592852970715730963/204800000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (931991/262144) (937577/262144) hx5r (by norm_num)
  have hd5 := dtrig _ (7303/2048) (2793/262144) (by norm_num) hx5
  have hc5r : (-9157032133/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4534392429/5000000000) := cos_encl2 _ (7303/2048) (isub (-9157032133/10000000000) (-4534392429/5000000000) (imul_py (-4556583561/5000000000) (-9112649869/10000000000) pt103.1 hd5.1 (by norm_num)) (imul_nx (-43865011/10000000000) (43865011/10000000000) pt103.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-4214156019/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4019730781/10000000000) := sin_encl2 _ (7303/2048) (iadd (-4214156019/10000000000) (-4019730781/10000000000) (imul_py (-51463253/125000000) (-12865083/31250000) pt103.2 hd5.1 (by norm_num)) (imul_nx (-97095779/10000000000) (97095779/10000000000) pt103.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-9157032133/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-4534392429/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-4214156019/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-4019730781/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-628963043/2000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-38444873/125000000) := imul_px (-628963043/2000000000) (-38444873/125000000) hp5 hc5 (by norm_num)
  have hi5 : (-1447274813/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-1363252447/10000000000) := imul_px (-1447274813/10000000000) (-1363252447/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (-44205041/2000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (3148083/1000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (662052221/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (243992671/2500000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (5033839/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (1276201/4194304) := rpow_mid 6 (by norm_num) rp144 rp145 h1 h2
  have hx6r : (5108306246766521971/204800000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (10226287994677280693/409600000000000000) := imul_nn (5108306246766521971/204800000000000000) (10226287994677280693/409600000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (3194481/524288) (3207055/524288) hx6r (by norm_num)
  have hd6 := dtrig _ (12503/2048) (6287/524288) (by norm_num) hx6
  have hc6r : (4909835419/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4931445727/5000000000) := cos_encl2 _ (12503/2048) (isub (4909835419/5000000000) (4931445727/5000000000) (imul_nn (2460231837/2500000000) (76887773/78125000) pt106.1 hd6.1 (by norm_num)) (imul_nx (-2125651/1000000000) (2125651/1000000000) pt106.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-7562589/40000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-413621963/2500000000) := sin_encl2 _ (12503/2048) (iadd (-7562589/40000000) (-413621963/2500000000) (imul_py (-443157819/2500000000) (-886251913/5000000000) pt106.2 hd6.1 (by norm_num)) (imul_px (-59007987/5000000000) (59007987/5000000000) pt106.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (4909835419/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (4931445727/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-7562589/40000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-413621963/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (2946295859/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (300098227/1000000000) := imul_nn (2946295859/10000000000) (300098227/1000000000) hp6 hc6 (by norm_num)
  have hi6 : (-287633647/5000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-496412841/10000000000) := imul_px (-287633647/5000000000) (-496412841/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (1362635327/5000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (30324631/100000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (86784927/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (479557843/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (2269287/8388608) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (4608103/16777216) := rpow_mid 7 (by norm_num) rp146 rp147 h1 h2
  have hx7r : (5547789834954034529/204800000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (13882609480904223387/512000000000000000) := imul_nn (5547789834954034529/204800000000000000) (13882609480904223387/512000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (2050767/1048576) (2078001/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (63/32) (13617/1048576) (by norm_num) hx7
  have hc7r : (-3995041267/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-938821673/2500000000) := cos_encl2 _ (63/32) (isub (-3995041267/10000000000) (-938821673/2500000000) (imul_py (-775065473/2000000000) (-1937500297/5000000000) pt109.1 hd7.1 (by norm_num)) (imul_px (-59856951/5000000000) (59856951/5000000000) pt109.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (2291864099/2500000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (9268885133/10000000000) := sin_encl2 _ (63/32) (iadd (2291864099/2500000000) (9268885133/10000000000) (imul_nn (9217782107/10000000000) (4609279711/5000000000) pt109.2 hd7.1 (by norm_num)) (imul_nx (-50325711/10000000000) (50325711/10000000000) pt109.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-3995041267/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-938821673/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (2291864099/2500000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (9268885133/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-1097295383/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-1015880497/10000000000) := imul_px (-1097295383/10000000000) (-1015880497/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (2479981139/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (31822903/125000000) := imul_nn (2479981139/10000000000) (31822903/125000000) hp7 hs7 (by norm_num)
  have hS7 : (1627975271/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (2016582603/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (1283383033/5000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (3025390083/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (4149121/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (4217081/16777216) := rpow_mid 8 (by norm_num) rp148 rp149 h1 h2
  have hx8r : (5928487835326546751/204800000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (59341023274942906399/2048000000000000000) := imul_nn (5928487835326546751/204800000000000000) (59341023274942906399/2048000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (4000163/1048576) (4029021/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (7841/2048) (14429/1048576) (by norm_num) hx8
  have hc8r : (-7818665247/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-382169209/500000000) := cos_encl2 _ (7841/2048) (isub (-7818665247/10000000000) (-382169209/500000000) (imul_py (-1546278141/2000000000) (-3865329361/5000000000) pt112.1 hd8.1 (by norm_num)) (imul_nx (-43637271/5000000000) (43637271/5000000000) pt112.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-6448753633/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3117688261/5000000000) := sin_encl2 _ (7841/2048) (iadd (-6448753633/10000000000) (-3117688261/5000000000) (imul_py (-1268473063/2000000000) (-158544121/250000000) pt112.2 hd8.1 (by norm_num)) (imul_nx (-53194159/5000000000) (53194159/5000000000) pt112.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-7818665247/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-382169209/500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-6448753633/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-3117688261/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-1965281049/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-1890261519/10000000000) := imul_px (-1965281049/10000000000) (-1890261519/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (-1620943333/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-771025767/5000000000) := imul_px (-1620943333/10000000000) (-771025767/5000000000) hp8 hs8 (by norm_num)
  have hS8 : (-168652889/5000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (31580271/2500000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (945822733/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (1483338549/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (3833433/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (3899811/16777216) := rpow_mid 9 (by norm_num) rp150 rp151 h1 h2
  have hx9r : (1566071817495723671/51200000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (62702197763469136607/2048000000000000000) := imul_nn (1566071817495723671/51200000000000000) (62702197763469136607/2048000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (2859779/524288) (2875133/524288) hx9r (by norm_num)
  have hd9 := dtrig _ (11201/2048) (7677/524288) (by norm_num) hx9
  have hc9r : (422447113/625000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (6972795873/10000000000) := cos_encl2 _ (11201/2048) (isub (422447113/625000000) (6972795873/10000000000) (imul_nn (1716401697/2500000000) (6866342893/10000000000) pt115.1 hd9.1 (by norm_num)) (imul_nx (-5322649/500000000) (5322649/500000000) pt115.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-7370571843/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7168708649/10000000000) := sin_encl2 _ (11201/2048) (iadd (-7370571843/10000000000) (-7168708649/10000000000) (imul_py (-7270029937/10000000000) (-1453850111/2000000000) pt115.2 hd9.1 (by norm_num)) (imul_px (-50270953/5000000000) (50270953/5000000000) pt115.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (422447113/625000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (6972795873/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-7370571843/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-7168708649/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (1544401839/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (101300277/625000000) := imul_nn (1544401839/10000000000) (101300277/625000000) hp9 hc9 (by norm_num)
  have hi9 : (-1713266203/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-818990597/5000000000) := imul_px (-1713266203/10000000000) (-818990597/5000000000) hp9 hs9 (by norm_num)
  have hS9 : (1207096061/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (436781379/2500000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-76744347/1000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-30928529/2000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (1785725/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (3636283/16777216) := rpow_mid 10 (by norm_num) rp152 rp153 h1 h2
  have hx10r : (656467010012335661/20480000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (32854435399398272853/1024000000000000000) := imul_nn (656467010012335661/20480000000000000) (32854435399398272853/1024000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (10455/16384) (10953/16384) hx10r (by norm_num)
  have hd10 := dtrig _ (669/1024) (249/16384) (by norm_num) hx10
  have hc10r : (7847407073/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (8033076009/10000000000) := cos_encl2 _ (669/1024) (isub (7847407073/10000000000) (8033076009/10000000000) (imul_nn (7939783021/10000000000) (7940700061/10000000000) pt118.1 hd10.1 (by norm_num)) (imul_px (-23093987/2500000000) (23093987/2500000000) pt118.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (5956880359/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (3099471963/5000000000) := sin_encl2 _ (669/1024) (iadd (5956880359/10000000000) (3099471963/5000000000) (imul_nn (1215512233/2000000000) (75978289/125000000) pt118.2 hd10.1 (by norm_num)) (imul_px (-60340403/5000000000) (60340403/5000000000) pt118.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (7847407073/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (8033076009/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (5956880359/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (3099471963/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (104407303/625000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (870541863/5000000000) := imul_nn (104407303/625000000) (870541863/5000000000) hp10 hc10 (by norm_num)
  have hi10 : (1268070957/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (671777559/5000000000) := imul_nn (1268070957/10000000000) (671777559/5000000000) hp10 hs10 (by norm_num)
  have hS10 : (2877612909/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (1744104621/5000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (500627487/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (1188912473/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (837479/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (853317/4194304) := rpow_mid 11 (by norm_num) rp154 rp155 h1 h2
  have hx11r : (3418199711372742167/102400000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (68428737399872568231/2048000000000000000) := imul_nn (3418199711372742167/102400000000000000) (68428737399872568231/2048000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (1030187/524288) (1046997/524288) hx11r (by norm_num)
  have hd11 := dtrig _ (4057/2048) (8405/524288) (by norm_num) hx11
  have hc11r : (-1033645721/2500000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-30720311/80000000) := cos_encl2 _ (4057/2048) (isub (-1033645721/2500000000) (-30720311/80000000) (imul_py (-3987567083/10000000000) (-996763669/2500000000) pt121.1 hd11.1 (by norm_num)) (imul_px (-147015801/10000000000) (147015801/10000000000) pt121.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (1821092671/2000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (9234493273/10000000000) := sin_encl2 _ (4057/2048) (iadd (1821092671/2000000000) (9234493273/10000000000) (imul_nn (9169389101/10000000000) (9170567527/10000000000) pt121.2 hd11.1 (by norm_num)) (imul_nx (-31962873/5000000000) (31962873/5000000000) pt121.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-1033645721/2500000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-30720311/80000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (1821092671/2000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (9234493273/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-841166941/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-383371343/5000000000) := imul_px (-841166941/10000000000) (-383371343/5000000000) hp11 hc11 (by norm_num)
  have hi11 : (363618581/2000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (939363253/5000000000) := imul_nn (363618581/2000000000) (939363253/5000000000) hp11 hs11 (by norm_num)
  have hS11 : (127277873/625000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (680366639/2500000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (289840049/1250000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (3067638979/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (3159691/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (805409/4194304) := rpow_mid 12 (by norm_num) rp156 rp157 h1 h2
  have hx12r : (7084468858542916613/204800000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (70911781065025639541/2048000000000000000) := imul_nn (7084468858542916613/204800000000000000) (70911781065025639541/2048000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (3330059/1048576) (3364853/1048576) hx12r (by norm_num)
  have hd12 := dtrig _ (3269/1024) (17397/1048576) (by norm_num) hx12
  have hc12r : (-4997763791/5000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9977307017/10000000000) := cos_encl2 _ (3269/1024) (isub (-4997763791/5000000000) (-9977307017/10000000000) (imul_py (-2496776143/2500000000) (-9985730027/10000000000) pt124.1 hd12.1 (by norm_num)) (imul_nx (-842301/1000000000) (842301/1000000000) pt124.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-673380023/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-85479151/2500000000) := sin_encl2 _ (3269/1024) (iadd (-673380023/10000000000) (-85479151/2500000000) (imul_py (-507683251/10000000000) (-7931459/156250000) pt124.2 hd12.1 (by norm_num)) (imul_nx (-41424193/2500000000) (41424193/2500000000) pt124.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-4997763791/5000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-9977307017/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-673380023/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-85479151/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-1919385881/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-75161951/400000000) := imul_px (-1919385881/10000000000) (-75161951/400000000) hp12 hc12 (by norm_num)
  have hi12 : (-64652721/5000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-32196963/5000000000) := imul_px (-64652721/5000000000) (-32196963/5000000000) hp12 hs12 (by norm_num)
  have hS12 : (117060087/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (842417781/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (43788299/200000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (3003245053/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (2994255/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (3054867/16777216) := rpow_mid 13 (by norm_num) rp158 rp159 h1 h2
  have hx13r : (7312670618120167749/204800000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (7319595981390536491/204800000000000000) := imul_nn (7312670618120167749/204800000000000000) (7319595981390536491/204800000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (4498883/1048576) (4534845/1048576) hx13r (by norm_num)
  have hd13 := dtrig _ (4411/1024) (17981/1048576) (by norm_num) hx13
  have hc13r : (-511964163/1250000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1889943889/5000000000) := cos_encl2 _ (4411/1024) (isub (-511964163/1250000000) (-1889943889/5000000000) (imul_py (-787618009/2000000000) (-3937511037/10000000000) pt127.1 hd13.1 (by norm_num)) (imul_nx (-157623259/10000000000) (157623259/10000000000) pt127.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-9259453351/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-570190063/625000000) := sin_encl2 _ (4411/1024) (iadd (-9259453351/10000000000) (-570190063/625000000) (imul_py (-287247591/312500000) (-9190571447/10000000000) pt127.2 hd13.1 (by norm_num)) (imul_nx (-67530439/10000000000) (67530439/10000000000) pt127.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-511964163/1250000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-1889943889/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-9259453351/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-570190063/625000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-93220617/1250000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-337301131/5000000000) := imul_px (-93220617/1250000000) (-337301131/5000000000) hp13 hc13 (by norm_num)
  have hi13 : (-843000367/5000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-101762679/625000000) := imul_px (-843000367/5000000000) (-101762679/625000000) hp13 hs13 (by norm_num)
  have hS13 : (-628704849/10000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (167815519/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (62926777/1250000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (1375042189/10000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (1424409/8388608) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (2908169/16777216) := rpow_mid 14 (by norm_num) rp160 rp161 h1 h2
  have hx14r : (94049405584130329/2560000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (9413847376907016203/256000000000000000) := imul_nn (94049405584130329/2560000000000000) (9413847376907016203/256000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (1395075/262144) (1404285/262144) hx14r (by norm_num)
  have hd14 := dtrig _ (10935/2048) (4605/262144) (by norm_num) hx14
  have hc14r : (2861873381/5000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (6009165811/10000000000) := cos_encl2 _ (10935/2048) (isub (2861873381/5000000000) (6009165811/10000000000) (imul_nn (5866003671/10000000000) (2933454451/5000000000) pt130.1 hd14.1 (by norm_num)) (imul_nx (-142256909/10000000000) (142256909/10000000000) pt130.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-820117177/1000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1998449511/2500000000) := sin_encl2 _ (10935/2048) (iadd (-820117177/1000000000) (-1998449511/2500000000) (imul_py (-8098109653/10000000000) (-8096860161/10000000000) pt130.2 hd14.1 (by norm_num)) (imul_px (-103062117/10000000000) (103062117/10000000000) pt130.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (2861873381/5000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (6009165811/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-820117177/1000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-1998449511/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (48595407/500000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (1041631087/10000000000) := imul_nn (48595407/500000000) (1041631087/10000000000) hp14 hc14 (by norm_num)
  have hi14 : (-1421594233/10000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-1357369169/10000000000) := imul_px (-1421594233/10000000000) (-1357369169/10000000000) hp14 hs14 (by norm_num)
  have hS14 : (343203291/10000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (604723303/5000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-918180017/10000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (883651/500000000) := SI_step 13 hI13 hi14 (by norm_num)
  have e1 := imul_py (-40629847/1000000000) (-112613579/10000000000) hM hS14 (by norm_num)
  have e2 := imul_px (-12793995677/10000000000) (246257311/10000000000) hT hI14 (by norm_num)
  have e3 := icmul (340167849/250000000) (7291417609/5000000000) (((14:ℕ)):ℝ) (by positivity) hr14 (by norm_num)
  have hPR : (406419813/10000000000) ≤ PRe 14 σ t ∧ PRe 14 σ t ≤ (294329579/200000000) := iadd (406419813/10000000000) (294329579/200000000) (iadd (-13200294147/10000000000) (33410933/2500000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (4777698157/10000000000) (16852528221/10000000000) hT hS14 (by norm_num)
  have f2 := imul_nx (-5937031/10000000000) (3084511/100000000) hM hI14 (by norm_num)
  have f3 := icmul (-9951159631/5000000000) (-9501584183/5000000000) (((14:ℕ)):ℝ) (by positivity) hi14 (by norm_num)
  have hPI : (23472415423/10000000000) ≤ PIm 14 σ t ∧ PIm 14 σ t ≤ (18380392257/5000000000) := isub (23472415423/10000000000) (18380392257/5000000000) (isub (4469247057/10000000000) (4214616313/2500000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (85/128) ≤ σ ∧ σ ≤ (43/64) := ⟨h1, h2⟩
  have h2s : (21/64) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (11/32) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-2733773/78125000) (-159453679/5000000000) hM hr14 (by norm_num)
  have u2 := imul_px (-9904305329/5000000000) (-18895798343/10000000000) hT hi14 (by norm_num)
  have hY := iadd (-10079266801/5000000000) (-19214705701/10000000000) u1 u2 (by norm_num)
  have v1 := imul_nn (13529834507/10000000000) (14514173013/10000000000) hT hr14 (by norm_num)
  have v2 := imul_nx (222693379/5000000000) (477566813/10000000000) hM hi14 (by norm_num)
  have hYI := isub (6526133847/5000000000) (2813757251/2000000000) v1 v2 (by norm_num)
  have hm := imul_py (-2257080079/10000000000) (-1089477539/5000000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-242980437577/1250000000) (-1940093088149/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (22838973999/5000000000) (47898406983/10000000000) hT h2s (by norm_num)
  have g1 := imul_py (-202476781851/10000000000) (-23569903309/1250000000) hw hr14 (by norm_num)
  have g2 := imul_px (-3404604957/5000000000) (-6200183831/10000000000) hwi hi14 (by norm_num)
  have hZ := iadd (-41857198353/2000000000) (-194759410303/10000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (4439476947/10000000000) (2494623487/5000000000) hwi hr14 (by norm_num)
  have g4 := imul_nx (65835563571/2500000000) (138167835517/5000000000) hw hi14 (by norm_num)
  have hZI := isub (-271896194087/10000000000) (-25835300731/1000000000) g3 g4 (by norm_num)
  have hPR2 : (1096002839/1250000000) ≤ PRe2 14 σ t ∧ PRe2 14 σ t ≤ (23636463547/10000000000) := PRe2_encl 14 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (1852449071/1250000000) ≤ PIm2 14 σ t ∧ PIm2 14 σ t ≤ (7174208787/2500000000) := PIm2_encl 14 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (1096002839/1250000000)^2 ≤ PRe2 14 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (1852449071/1250000000)^2 ≤ PIm2 14 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 14 σ t (85/128) (43/64) (28537/2048) (2908169/16777216) (1096002839/1250000000) (1852449071/1250000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp14.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile5 (σ t : ℝ) (h1 : (21/32) ≤ σ) (h2 : σ ≤ (85/128)) (h3 : (28537/2048) ≤ t) (h4 : t ≤ (7141/512)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (28537/2048) ≤ t ∧ t ≤ (7141/512) := ⟨h3, h4⟩
  have hM : (-11/32) ≤ σ - 1 ∧ σ - 1 ≤ (-43/128) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2647019/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5322787/8388608) := rpow_mid 2 (by norm_num) rp95 rp96 h1 h2
  have hx2r : (9890170545806291259/1024000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (2474882008192457797/256000000000000000) := imul_nn (9890170545806291259/1024000000000000000) (2474882008192457797/256000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (55299/16384) (55453/16384) hx2r (by norm_num)
  have hd2 := dtrig _ (3461/1024) (77/16384) (by norm_num) hx2
  have hc2r : (-4864261571/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9706229311/10000000000) := cos_encl2 _ (3461/1024) (isub (-4864261571/5000000000) (-9706229311/10000000000) (imul_py (-1943485977/2000000000) (-1214665321/1250000000) pt162.1 hd2.1 (by norm_num)) (imul_nx (-11093257/10000000000) (11093257/10000000000) pt162.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-150380221/625000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2314719319/10000000000) := sin_encl2 _ (3461/1024) (iadd (-150380221/625000000) (-2314719319/10000000000) (imul_py (-1180207231/5000000000) (-2360388393/10000000000) pt162.2 hd2.1 (by norm_num)) (imul_nx (-22834537/5000000000) (22834537/5000000000) pt162.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-4864261571/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-9706229311/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-150380221/625000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-2314719319/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-192906173/312500000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-1531396711/2500000000) := imul_px (-192906173/312500000) (-1531396711/2500000000) hp2 hc2 (by norm_num)
  have hi2 : (-190840217/1250000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-146081591/1000000000) := imul_px (-190840217/1250000000) (-146081591/1000000000) hp2 hs2 (by norm_num)
  have hS2 : (119593827/312500000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (968603289/2500000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-190840217/1250000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-146081591/1000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (4044375/8388608) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (8158479/16777216) := rpow_mid 3 (by norm_num) rp98 rp99 h1 h2
  have hx3r : (15675549440847629293/1024000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (7845190353385321859/512000000000000000) := imul_nn (15675549440847629293/1024000000000000000) (7845190353385321859/512000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (1437481/524288) (1445079/524288) hx3r (by norm_num)
  have hd3 := dtrig _ (2815/1024) (3799/524288) (by norm_num) hx3
  have hc3r : (-9267012837/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2302832263/2500000000) := cos_encl2 _ (2815/1024) (isub (-9267012837/10000000000) (-2302832263/2500000000) (imul_py (-4619646111/5000000000) (-9239049667/10000000000) pt163.1 hd3.1 (by norm_num)) (imul_px (-5544123/2000000000) (5544123/2000000000) pt163.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (3758585983/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (3892582563/10000000000) := sin_encl2 _ (2815/1024) (iadd (3758585983/10000000000) (3892582563/10000000000) (imul_nn (478191757/1250000000) (382563449/1000000000) pt163.2 hd3.1 (by norm_num)) (imul_nx (-66948073/10000000000) (66948073/10000000000) pt163.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-9267012837/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-2302832263/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (3758585983/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (3892582563/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-4506393053/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-444103109/1000000000) := imul_px (-4506393053/10000000000) (-444103109/1000000000) hp3 hc3 (by norm_num)
  have hi3 : (113257253/625000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (236612209/1250000000) := imul_nn (113257253/625000000) (236612209/1250000000) hp3 hs3 (by norm_num)
  have hS3 : (-679390589/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-283308967/5000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (35674289/1250000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (216040881/5000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (835265/2097152) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (6754889/16777216) := rpow_mid 4 (by norm_num) rp101 rp102 h1 h2
  have hx4r : (19780341091625852223/1024000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (494976401638174499/25600000000000000) := imul_nn (19780341091625852223/1024000000000000000) (494976401638174499/25600000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (489875/1048576) (509549/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (61/128) (9837/1048576) (by norm_num) hx4
  have hc4r : (8842344869/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (8928805019/10000000000) := cos_encl2 _ (61/128) (isub (8842344869/10000000000) (8928805019/10000000000) (imul_nn (8885379437/10000000000) (8885770451/10000000000) pt164.1 hd4.1 (by norm_num)) (imul_px (-5379321/1250000000) (5379321/1250000000) pt164.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (2251856097/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4670634111/10000000000) := sin_encl2 _ (61/128) (iadd (2251856097/5000000000) (4670634111/10000000000) (imul_nn (2293536111/5000000000) (4587274083/10000000000) pt164.2 hd4.1 (by norm_num)) (imul_px (-20840007/2500000000) (20840007/2500000000) pt164.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (8842344869/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (8928805019/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (2251856097/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (4670634111/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (704355353/2000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (718988023/2000000000) := imul_nn (704355353/2000000000) (718988023/2000000000) hp4 hc4 (by norm_num)
  have hi4 : (896881381/5000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (940251797/5000000000) := imul_nn (896881381/5000000000) (940251797/5000000000) hp4 hs4 (by norm_num)
  have hS4 : (11103071/39062500) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (3028322181/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (1039578537/5000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (578146339/2500000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (5761823/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (5834733/16777216) := rpow_mid 5 (by norm_num) rp104 rp105 h1 h2
  have hx5r : (45928529707105286679/2048000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1149299613269826359/51200000000000000) := imul_nn (45928529707105286679/2048000000000000000) (1149299613269826359/51200000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3749835/1048576) (3772469/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (3673/1024) (11317/1048576) (by norm_num) hx5
  have hc5r : (-9071212133/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-561106723/625000000) := cos_encl2 _ (3673/1024) (isub (-9071212133/10000000000) (-561106723/625000000) (imul_py (-4512361329/5000000000) (-9024197043/10000000000) pt165.1 hd5.1 (by norm_num)) (imul_nx (-1859579/400000000) (1859579/400000000) pt165.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-1101220267/2500000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-26311421/62500000) := sin_encl2 _ (3673/1024) (iadd (-1101220267/2500000000) (-26311421/62500000) (imul_py (-1076869913/2500000000) (-538403597/1250000000) pt165.2 hd5.1 (by norm_num)) (imul_nx (-12175177/1250000000) (12175177/1250000000) pt165.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-9071212133/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-561106723/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-1101220267/2500000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-26311421/62500000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-1577380323/5000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-3083226797/10000000000) := imul_px (-1577380323/5000000000) (-3083226797/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (-1531917151/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-1445786959/10000000000) := imul_px (-1531917151/10000000000) (-1445786959/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (-31237447/1000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-6863077/1250000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (547239923/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (866798397/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (5104799/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (1294191/4194304) := rpow_mid 6 (by norm_num) rp107 rp108 h1 h2
  have hx6r : (51131439973334351977/2048000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (2558990873952779249/102400000000000000) := imul_nn (51131439973334351977/2048000000000000000) (2558990873952779249/102400000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (6414103/1048576) (6439145/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (1569/256) (12521/1048576) (by norm_num) hx6
  have hc6r : (9862171867/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9899575133/10000000000) := cos_encl2 _ (1569/256) (isub (9862171867/10000000000) (9899575133/10000000000) (imul_nn (9880521267/10000000000) (9881225733/10000000000) pt166.1 hd6.1 (by norm_num)) (imul_nx (-91747/50000000) (91747/50000000) pt166.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-827334439/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-354644189/2500000000) := sin_encl2 _ (1569/256) (iadd (-827334439/5000000000) (-354644189/2500000000) (imul_py (-307335519/2000000000) (-1536568039/10000000000) pt166.2 hd6.1 (by norm_num)) (imul_px (-117991283/10000000000) (117991283/10000000000) pt166.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (9862171867/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (9899575133/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-827334439/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-354644189/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (3000760381/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (3054604779/10000000000) := imul_nn (3000760381/10000000000) (3054604779/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (-63820409/1250000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-26976873/625000000) := imul_px (-63820409/1250000000) (-26976873/625000000) hp6 hs6 (by norm_num)
  have hS6 : (2688385911/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (2999700163/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (36676651/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (435168429/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (2304049/8388608) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (4678693/16777216) := rpow_mid 7 (by norm_num) rp110 rp111 h1 h2
  have hx7r : (55530437923564813523/2048000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (3473936093602588191/128000000000000000) := imul_nn (55530437923564813523/2048000000000000000) (3473936093602588191/128000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (259749/131072) (263131/131072) hx7r (by norm_num)
  have hd7 := dtrig _ (4085/2048) (1691/131072) (by norm_num) hx7
  have hc7r : (-2115083637/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3994629183/10000000000) := cos_encl2 _ (4085/2048) (isub (-2115083637/5000000000) (-3994629183/10000000000) (imul_py (-4112569357/10000000000) (-41122271/100000000) pt167.1 hd7.1 (by norm_num)) (imul_px (-117597917/10000000000) (117597917/10000000000) pt167.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (1132672317/1250000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (1833650431/2000000000) := sin_encl2 _ (4085/2048) (iadd (1132672317/1250000000) (1833650431/2000000000) (imul_nn (9114436053/10000000000) (4557597319/5000000000) pt167.2 hd7.1 (by norm_num)) (imul_nx (-53057517/10000000000) (53057517/10000000000) pt167.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-2115083637/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-3994629183/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (1132672317/1250000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (1833650431/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-294918627/2500000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-1097181007/10000000000) := imul_px (-294918627/2500000000) (-1097181007/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (622208719/2500000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (39949489/156250000) := imul_nn (622208719/2500000000) (39949489/156250000) hp7 hs7 (by norm_num)
  have hS7 : (1508711403/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (475629789/2500000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (2525511527/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (119677429/400000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (1054269/4194304) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (2143075/8388608) := rpow_mid 8 (by norm_num) rp113 rp114 h1 h2
  have hx8r : (59341023274890797837/2048000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (14849292049142071507/512000000000000000) := imul_nn (59341023274890797837/2048000000000000000) (14849292049142071507/512000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (4028761/1048576) (4057767/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (7897/2048) (14503/1048576) (by norm_num) hx8
  have hc8r : (-7645711091/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7463762537/10000000000) := cos_encl2 _ (7897/2048) (isub (-7645711091/10000000000) (-7463762537/10000000000) (imul_py (-3777549069/5000000000) (-755437549/1000000000) pt168.1 hd8.1 (by norm_num)) (imul_nx (-90612953/10000000000) (90612953/10000000000) pt168.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-415991807/625000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-128925021/200000000) := sin_encl2 _ (7897/2048) (iadd (-415991807/625000000) (-128925021/200000000) (imul_py (-3275686651/5000000000) (-327537333/500000000) pt168.2 hd8.1 (by norm_num)) (imul_nx (-10449561/1000000000) (10449561/1000000000) pt168.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-7645711091/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-7463762537/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-415991807/625000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-128925021/200000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-1953283823/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-75042853/400000000) := imul_px (-1953283823/10000000000) (-75042853/400000000) hp8 hc8 (by norm_num)
  have hi8 : (-850202219/5000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-101269523/625000000) := imul_px (-850202219/5000000000) (-101269523/625000000) hp8 hs8 (by norm_num)
  have hS8 : (-22228621/500000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (26447831/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (825107089/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (1371623357/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (1949903/8388608) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (991833/4194304) := rpow_mid 9 (by norm_num) rp116 rp117 h1 h2
  have hx9r : (15675549440854249877/512000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (15690380706764309651/512000000000000000) := imul_nn (15675549440854249877/512000000000000000) (15690380706764309651/512000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (1437481/262144) (1445079/262144) hx9r (by norm_num)
  have hd9 := dtrig _ (2815/512) (3799/262144) (by norm_num) hx9
  have hc9r : (1742428471/2500000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (3587675847/5000000000) := cos_encl2 _ (2815/512) (isub (1742428471/2500000000) (3587675847/5000000000) (imul_nn (7072161427/10000000000) (7072904151/10000000000) pt169.1 hd9.1 (by norm_num)) (imul_nx (-102447543/10000000000) (102447543/10000000000) pt169.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-7171731771/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1393197577/2000000000) := sin_encl2 _ (2815/512) (iadd (-7171731771/10000000000) (-1393197577/2000000000) (imul_py (-7069230997/10000000000) (-7068488659/10000000000) pt169.2 hd9.1 (by norm_num)) (imul_px (-51250387/5000000000) (51250387/5000000000) pt169.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (1742428471/2500000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (3587675847/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-7171731771/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-1393197577/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (405021489/2500000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (848382783/5000000000) := imul_nn (405021489/2500000000) (848382783/5000000000) hp9 hc9 (by norm_num)
  have hi9 : (-1695909557/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-80960993/500000000) := imul_px (-1695909557/10000000000) (-80960993/500000000) hp9 hs9 (by norm_num)
  have hS9 : (18367399/156250000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (1723213397/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-217700617/2500000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-247596503/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (1818139/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (231393/1048576) := rpow_mid 10 (by norm_num) rp119 rp120 h1 h2
  have hx10r : (6570887079874438007/204800000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (8221380074538426129/256000000000000000) := imul_nn (6570887079874438007/204800000000000000) (8221380074538426129/256000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (350403/524288) (366397/524288) hx10r (by norm_num)
  have hd10 := dtrig _ (175/256) (7997/524288) (by norm_num) hx10
  have hc10r : (7655842039/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (7849415609/10000000000) := cos_encl2 _ (175/256) (isub (7655842039/10000000000) (7849415609/10000000000) (imul_nn (7752177873/10000000000) (310123191/400000000) pt170.1 hd10.1 (by norm_num)) (imul_px (-48167917/5000000000) (48167917/5000000000) pt170.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (19365127/31250000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (3217045921/5000000000) := sin_encl2 _ (175/256) (iadd (19365127/31250000) (3217045921/5000000000) (imul_nn (3157549443/5000000000) (1578958399/2500000000) pt170.2 hd10.1 (by norm_num)) (imul_px (-59129123/5000000000) (59129123/5000000000) pt170.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (7655842039/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (7849415609/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (19365127/31250000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (3217045921/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (331863999/2000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (346431699/2000000000) := imul_nn (331863999/2000000000) (346431699/2000000000) hp10 hc10 (by norm_num)
  have hi10 : (268619481/2000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (35495849/250000000) := imul_nn (268619481/2000000000) (35495849/250000000) hp10 hs10 (by norm_num)
  have hS10 : (2834833531/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (863842973/2500000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (472294937/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (1172237457/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (3413263/16777216) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (3477813/16777216) := rpow_mid 11 (by norm_num) rp122 rp123 h1 h2
  have hx11r : (34214368699910187029/1024000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (17123370143059537083/512000000000000000) := imul_nn (34214368699910187029/1024000000000000000) (17123370143059537083/512000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (2093221/1048576) (2126683/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (4121/2048) (16731/1048576) (by norm_num) hx11
  have hc11r : (-4416419259/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2063672237/5000000000) := cos_encl2 _ (4121/2048) (isub (-4416419259/10000000000) (-2063672237/5000000000) (imul_py (-4272153781/10000000000) (-133487811/312500000) pt171.1 hd11.1 (by norm_num)) (imul_px (-72132739/5000000000) (72132739/5000000000) pt171.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (8972181773/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (9109665051/10000000000) := sin_encl2 _ (4121/2048) (iadd (8972181773/10000000000) (9109665051/10000000000) (imul_nn (9040347939/10000000000) (1808299777/2000000000) pt171.2 hd11.1 (by norm_num)) (imul_nx (-34083083/5000000000) (34083083/5000000000) pt171.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-4416419259/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-2063672237/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (8972181773/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (9109665051/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-57218523/625000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-20992327/250000000) := imul_px (-57218523/625000000) (-20992327/250000000) hp11 hc11 (by norm_num)
  have hi11 : (1825357441/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (1888377163/10000000000) := imul_nn (1825357441/10000000000) (1888377163/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (1919337163/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (653919703/2500000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (1148826189/5000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (153030731/500000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (3221631/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (3284789/16777216) := rpow_mid 12 (by norm_num) rp125 rp126 h1 h2
  have hx12r : (70911781064973416831/2048000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (17744718386142484913/512000000000000000) := imul_nn (70911781064973416831/2048000000000000000) (17744718386142484913/512000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (3364841/1048576) (3399703/1048576) hx12r (by norm_num)
  have hd12 := dtrig _ (3303/1024) (17431/1048576) (by norm_num) hx12
  have hc12r : (-1995738517/2000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9949423331/10000000000) := cos_encl2 _ (3303/1024) (isub (-1995738517/2000000000) (-9949423331/10000000000) (imul_py (-79717971/80000000) (-9963369541/10000000000) pt172.1 hd12.1 (by norm_num)) (imul_nx (-1394621/1000000000) (1394621/1000000000) pt172.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-1004594517/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-336590367/5000000000) := sin_encl2 _ (3303/1024) (iadd (-1004594517/10000000000) (-336590367/5000000000) (imul_py (-167789117/2000000000) (-419414833/5000000000) pt172.2 hd12.1 (by norm_num)) (imul_nx (-41412233/2500000000) (41412233/2500000000) pt172.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-1995738517/2000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-9949423331/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-1004594517/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-336590367/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-390743013/2000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-191052977/1000000000) := imul_px (-390743013/2000000000) (-191052977/1000000000) hp12 hc12 (by norm_num)
  have hi12 : (-49172059/2500000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-32316743/2500000000) := imul_px (-49172059/2500000000) (-32316743/2500000000) hp12 hs12 (by norm_num)
  have hS12 : (-17188951/5000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (352574521/5000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (1050482071/5000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (45802307/156250000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (1527431/8388608) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (3116699/16777216) := rpow_mid 13 (by norm_num) rp128 rp129 h1 h2
  have hx13r : (73195959813853113663/2048000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (1831630336163921263/51200000000000000) := imul_nn (73195959813853113663/2048000000000000000) (1831630336163921263/51200000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (4534341/1048576) (4570043/1048576) hx13r (by norm_num)
  have hd13 := dtrig _ (8891/2048) (17851/1048576) (by norm_num) hx13
  have hc13r : (-236554883/625000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1733523147/5000000000) := cos_encl2 _ (8891/2048) (isub (-236554883/625000000) (-1733523147/5000000000) (imul_py (-906556237/2500000000) (-1812849737/5000000000) pt173.1 hd13.1 (by norm_num)) (imul_nx (-7932659/500000000) (7932659/500000000) pt173.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-9381094171/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-925627771/1000000000) := sin_encl2 _ (8891/2048) (iadd (-9381094171/10000000000) (-925627771/1000000000) (imul_py (-9319361171/10000000000) (-931801071/1000000000) pt173.2 hd13.1 (by norm_num)) (imul_nx (-61733/10000000) (61733/10000000) pt173.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-236554883/625000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-1733523147/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-9381094171/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-925627771/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-351557907/5000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-631293533/10000000000) := imul_px (-351557907/5000000000) (-631293533/10000000000) hp13 hc13 (by norm_num)
  have hi13 : (-348544679/2000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-84270987/500000000) := imul_px (-348544679/2000000000) (-84270987/500000000) hp13 hs13 (by norm_num)
  have hS13 : (-184373429/2500000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (73855509/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (358240747/10000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (311481977/2500000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (727041/4194304) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (2968751/16777216) := rpow_mid 14 (by norm_num) rp131 rp132 h1 h2
  have hx14r : (941384737690048123/25600000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (2355688548848617679/64000000000000000) := imul_nn (941384737690048123/25600000000000000) (2355688548848617679/64000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (702141/131072) (706755/131072) hx14r (by norm_num)
  have hd14 := dtrig _ (11007/2048) (2307/131072) (by norm_num) hx14
  have hc14r : (6008154611/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (6286741411/10000000000) := cos_encl2 _ (11007/2048) (isub (6008154611/10000000000) (6286741411/10000000000) (imul_nn (307348593/500000000) (3073962081/5000000000) pt174.1 hd14.1 (by norm_num)) (imul_nx (-138817249/10000000000) (138817249/10000000000) pt174.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-1599019871/2000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7777458301/10000000000) := sin_encl2 _ (11007/2048) (iadd (-1599019871/2000000000) (-7777458301/10000000000) (imul_py (-394344483/500000000) (-1971416999/2500000000) pt174.2 hd14.1 (by norm_num)) (imul_px (-21641939/2000000000) (21641939/2000000000) pt174.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (6008154611/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (6286741411/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-1599019871/2000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-7777458301/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (1041454013/10000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (1112447373/10000000000) := imul_nn (1041454013/10000000000) (1112447373/10000000000) hp14 hc14 (by norm_num)
  have hi14 : (-282948723/2000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-67407263/500000000) := imul_px (-282948723/2000000000) (-67407263/500000000) hp14 hs14 (by norm_num)
  have hS14 : (303960297/10000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (593151441/5000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-264125717/2500000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (-12777169/1250000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (2777931/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (1418667/8388608) := rpow_mid 15 (by norm_num) rp134 rp135 h1 h2
  have hx15r : (77279628588826970527/2048000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (75539790961239319/2000000000000000) := imul_nn (77279628588826970527/2048000000000000000) (75539790961239319/2000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 6 (36361/1048576) (74231/1048576) hx15r (by norm_num)
  have hd15 := dtrig _ (27/512) (18935/1048576) (by norm_num) hx15
  have hc15r : (9974952223/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (9995616919/10000000000) := cos_encl2 _ (27/512) (isub (9974952223/10000000000) (9995616919/10000000000) (imul_nn (9984470491/10000000000) (9986098651/10000000000) pt175.1 hd15.1 (by norm_num)) (imul_px (-2379567/2500000000) (2379567/2500000000) pt175.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (346686223/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (176856643/2500000000) := sin_encl2 _ (27/512) (iadd (346686223/10000000000) (176856643/2500000000) (imul_nn (527013427/10000000000) (65887421/1250000000) pt175.2 hd15.1 (by norm_num)) (imul_px (-45081801/2500000000) (45081801/2500000000) pt175.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (9974952223/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (9995616919/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (346686223/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (176856643/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (825814277/5000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (1690441593/10000000000) := imul_nn (825814277/5000000000) (1690441593/10000000000) hp15 hc15 (by norm_num)
  have hi15 : (57403469/10000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (119638769/10000000000) := imul_nn (57403469/10000000000) (119638769/10000000000) hp15 hs15 (by norm_num)
  have hS15 : (1955588851/10000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (115069779/400000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-999099399/10000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (17421417/10000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (1330695/8388608) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (339959/2097152) := rpow_mid 16 (by norm_num) rp177 rp178 h1 h2
  have hx16r : (39560682183264917077/1024000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (4949764016380166829/128000000000000000) := imul_nn (39560682183264917077/1024000000000000000) (4949764016380166829/128000000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (244933/262144) (254523/262144) hx16r (by norm_num)
  have hd16 := dtrig _ (1951/2048) (4795/262144) (by norm_num) hx16
  have hc16r : (5645328013/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (5944428927/10000000000) := cos_encl2 _ (1951/2048) (isub (5645328013/10000000000) (5944428927/10000000000) (imul_nn (5794393719/10000000000) (5795363221/10000000000) pt176.1 hd16.1 (by norm_num)) (imul_px (-74532853/5000000000) (74532853/5000000000) pt176.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (2010523763/2500000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1651093967/2000000000) := sin_encl2 _ (1951/2048) (iadd (2010523763/2500000000) (1651093967/2000000000) (imul_nn (1629620157/2000000000) (4074732051/5000000000) pt176.2 hd16.1 (by norm_num)) (imul_px (-106005733/10000000000) (106005733/10000000000) pt176.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (5645328013/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (5944428927/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (2010523763/2500000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (1651093967/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (223881297/2500000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (240905537/2500000000) := imul_nn (223881297/2500000000) (240905537/2500000000) hp16 hc16 (by norm_num)
  have hi16 : (1275727233/10000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (1338253627/10000000000) := imul_nn (1275727233/10000000000) (1338253627/10000000000) hp16 hs16 (by norm_num)
  have hS16 : (2851114039/10000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (3840366623/10000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (138313917/5000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (338918761/2500000000) := SI_step 15 hI15 hi16 (by norm_num)
  have e1 := imul_py (-1320126027/10000000000) (-478898061/5000000000) hM hS16 (by norm_num)
  have e2 := imul_nn (3854554931/10000000000) (945397997/500000000) hT hI16 (by norm_num)
  have e3 := icmul (223881297/156250000) (240905537/156250000) (((16:ℕ)):ℝ) (by positivity) hr16 (by norm_num)
  have hPR : (2107853989/1250000000) ≤ PRe 16 σ t ∧ PRe 16 σ t ≤ (16684059093/5000000000) := iadd (2107853989/1250000000) (16684059093/5000000000) (iadd (316803613/1250000000) (8975081909/5000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (39727656899/10000000000) (53562613389/10000000000) hT hS16 (by norm_num)
  have f2 := imul_py (-466013297/10000000000) (-46464831/5000000000) hM hI16 (by norm_num)
  have f3 := icmul (1275727233/625000000) (1338253627/625000000) (((16:ℕ)):ℝ) (by positivity) hi16 (by norm_num)
  have hPI : (18408528529/10000000000) ≤ PIm 16 σ t ∧ PIm 16 σ t ≤ (16808495479/5000000000) := isub (18408528529/10000000000) (16808495479/5000000000) (isub (39820586561/10000000000) (27014313343/5000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (21/32) ≤ σ ∧ σ ≤ (85/128) := ⟨h1, h2⟩
  have h2s : (5/16) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (21/64) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-165622557/5000000000) (-75210123/2500000000) hM hr16 (by norm_num)
  have u2 := imul_nn (8888043957/5000000000) (1866497881/1000000000) hT hi16 (by norm_num)
  have hY := iadd (43612107/25000000) (9182069159/5000000000) u1 u2 (by norm_num)
  have v1 := imul_nn (1247832143/1000000000) (13439894061/10000000000) hT hr16 (by norm_num)
  have v2 := imul_py (-92004937/2000000000) (-428564617/10000000000) hM hi16 (by norm_num)
  have hYI := isub (12906886047/10000000000) (6949959373/5000000000) v1 v2 (by norm_num)
  have hm := imul_py (-570678711/2500000000) (-2204589843/10000000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-486886224747/2500000000) (-1943791010379/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (43544006347/10000000000) (45764465333/10000000000) hT h2s (by norm_num)
  have g1 := imul_py (-187669739889/10000000000) (-174071381/10000000) hw hr16 (by norm_num)
  have g2 := imul_nn (5555027473/10000000000) (1531111543/2500000000) hwi hi16 (by norm_num)
  have hZ := iadd (-5691084763/312500000) (-41986733707/2500000000) g1 g2 (by norm_num)
  have g3 := imul_nn (3899475447/10000000000) (4409965239/10000000000) hwi hr16 (by norm_num)
  have g4 := imul_py (-130315451241/5000000000) (-3099683909/125000000) hw hi16 (by norm_num)
  have hZI := isub (251874188167/10000000000) (265040867721/10000000000) g3 g4 (by norm_num)
  have hPR2 : (53857989/80000000) ≤ PRe2 16 σ t ∧ PRe2 16 σ t ≤ (1485685823/625000000) := PRe2_encl 16 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (6385206943/5000000000) ≤ PIm2 16 σ t ∧ PIm2 16 σ t ≤ (14271984561/5000000000) := PIm2_encl 16 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (53857989/80000000)^2 ≤ PRe2 16 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (6385206943/5000000000)^2 ≤ PIm2 16 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 16 σ t (21/32) (85/128) (7141/512) (339959/2097152) (53857989/80000000) (6385206943/5000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp16.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile6 (σ t : ℝ) (h1 : (85/128) ≤ σ) (h2 : σ ≤ (43/64)) (h3 : (28537/2048) ≤ t) (h4 : t ≤ (7141/512)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (28537/2048) ≤ t ∧ t ≤ (7141/512) := ⟨h3, h4⟩
  have hM : (-43/128) ≤ σ - 1 ∧ σ - 1 ≤ (-21/64) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (10530895/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (10588081/16777216) := rpow_mid 2 (by norm_num) rp136 rp137 h1 h2
  have hx2r : (9890170545806291259/1024000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (2474882008192457797/256000000000000000) := imul_nn (9890170545806291259/1024000000000000000) (2474882008192457797/256000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (55299/16384) (55453/16384) hx2r (by norm_num)
  have hd2 := dtrig _ (3461/1024) (77/16384) (by norm_num) hx2
  have hc2r : (-4864261571/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9706229311/10000000000) := cos_encl2 _ (3461/1024) (isub (-4864261571/5000000000) (-9706229311/10000000000) (imul_py (-1943485977/2000000000) (-1214665321/1250000000) pt162.1 hd2.1 (by norm_num)) (imul_nx (-11093257/10000000000) (11093257/10000000000) pt162.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-150380221/625000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2314719319/10000000000) := sin_encl2 _ (3461/1024) (iadd (-150380221/625000000) (-2314719319/10000000000) (imul_py (-1180207231/5000000000) (-2360388393/10000000000) pt162.2 hd2.1 (by norm_num)) (imul_nx (-22834537/5000000000) (22834537/5000000000) pt162.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-4864261571/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-9706229311/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-150380221/625000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-2314719319/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-1534914837/2500000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-6092505557/10000000000) := imul_px (-1534914837/2500000000) (-6092505557/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (-1518476449/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-1452926761/10000000000) := imul_px (-1518476449/10000000000) (-1452926761/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (965085163/2500000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (3907494443/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-1518476449/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-1452926761/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (4009811/8388608) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (8088755/16777216) := rpow_mid 3 (by norm_num) rp138 rp139 h1 h2
  have hx3r : (15675549440847629293/1024000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (7845190353385321859/512000000000000000) := imul_nn (15675549440847629293/1024000000000000000) (7845190353385321859/512000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (1437481/524288) (1445079/524288) hx3r (by norm_num)
  have hd3 := dtrig _ (2815/1024) (3799/524288) (by norm_num) hx3
  have hc3r : (-9267012837/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2302832263/2500000000) := cos_encl2 _ (2815/1024) (isub (-9267012837/10000000000) (-2302832263/2500000000) (imul_py (-4619646111/5000000000) (-9239049667/10000000000) pt163.1 hd3.1 (by norm_num)) (imul_px (-5544123/2000000000) (5544123/2000000000) pt163.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (3758585983/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (3892582563/10000000000) := sin_encl2 _ (2815/1024) (iadd (3758585983/10000000000) (3892582563/10000000000) (imul_nn (478191757/1250000000) (382563449/1000000000) pt163.2 hd3.1 (by norm_num)) (imul_nx (-66948073/10000000000) (66948073/10000000000) pt163.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-9267012837/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-2302832263/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (3758585983/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (3892582563/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-4467880513/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-4403077191/10000000000) := imul_px (-4467880513/10000000000) (-4403077191/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (1796629359/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (469180147/2500000000) := imul_nn (1796629359/10000000000) (469180147/2500000000) hp3 hs3 (by norm_num)
  have hS3 : (-607539861/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-123895687/2500000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (27815291/1000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (423793827/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (1652535/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (6682125/16777216) := rpow_mid 4 (by norm_num) rp140 rp141 h1 h2
  have hx4r : (19780341091625852223/1024000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (494976401638174499/25600000000000000) := imul_nn (19780341091625852223/1024000000000000000) (494976401638174499/25600000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (489875/1048576) (509549/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (61/128) (9837/1048576) (by norm_num) hx4
  have hc4r : (8842344869/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (8928805019/10000000000) := cos_encl2 _ (61/128) (isub (8842344869/10000000000) (8928805019/10000000000) (imul_nn (8885379437/10000000000) (8885770451/10000000000) pt164.1 hd4.1 (by norm_num)) (imul_px (-5379321/1250000000) (5379321/1250000000) pt164.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (2251856097/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4670634111/10000000000) := sin_encl2 _ (61/128) (iadd (2251856097/5000000000) (4670634111/10000000000) (imul_nn (2293536111/5000000000) (4587274083/10000000000) pt164.2 hd4.1 (by norm_num)) (imul_px (-20840007/2500000000) (20840007/2500000000) pt164.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (8842344869/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (8928805019/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (2251856097/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (4670634111/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (1741920039/5000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (3556215241/10000000000) := imul_nn (1741920039/5000000000) (3556215241/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (354888059/2000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (465061679/2500000000) := imul_nn (354888059/2000000000) (465061679/2500000000) hp4 hs4 (by norm_num)
  have hS4 : (2876300217/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (3060632493/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (410518641/2000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (2284040543/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (5689829/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (1440457/4194304) := rpow_mid 5 (by norm_num) rp142 rp143 h1 h2
  have hx5r : (45928529707105286679/2048000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1149299613269826359/51200000000000000) := imul_nn (45928529707105286679/2048000000000000000) (1149299613269826359/51200000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3749835/1048576) (3772469/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (3673/1024) (11317/1048576) (by norm_num) hx5
  have hc5r : (-9071212133/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-561106723/625000000) := cos_encl2 _ (3673/1024) (isub (-9071212133/10000000000) (-561106723/625000000) (imul_py (-4512361329/5000000000) (-9024197043/10000000000) pt165.1 hd5.1 (by norm_num)) (imul_nx (-1859579/400000000) (1859579/400000000) pt165.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-1101220267/2500000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-26311421/62500000) := sin_encl2 _ (3673/1024) (iadd (-1101220267/2500000000) (-26311421/62500000) (imul_py (-1076869913/2500000000) (-538403597/1250000000) pt165.2 hd5.1 (by norm_num)) (imul_nx (-12175177/1250000000) (12175177/1250000000) pt165.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-9071212133/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-561106723/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-1101220267/2500000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-26311421/62500000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-1557670953/5000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-1522350933/5000000000) := imul_px (-1557670953/5000000000) (-1522350933/5000000000) hp5 hc5 (by norm_num)
  have hi5 : (-1512775843/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-285544369/2000000000) := imul_px (-1512775843/10000000000) (-285544369/2000000000) hp5 hs5 (by norm_num)
  have hS5 : (-239041689/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (15930627/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (269908681/5000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (428159349/5000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (5033839/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (1276201/4194304) := rpow_mid 6 (by norm_num) rp144 rp145 h1 h2
  have hx6r : (51131439973334351977/2048000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (2558990873952779249/102400000000000000) := imul_nn (51131439973334351977/2048000000000000000) (2558990873952779249/102400000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (6414103/1048576) (6439145/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (1569/256) (12521/1048576) (by norm_num) hx6
  have hc6r : (9862171867/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9899575133/10000000000) := cos_encl2 _ (1569/256) (isub (9862171867/10000000000) (9899575133/10000000000) (imul_nn (9880521267/10000000000) (9881225733/10000000000) pt166.1 hd6.1 (by norm_num)) (imul_nx (-91747/50000000) (91747/50000000) pt166.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-827334439/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-354644189/2500000000) := sin_encl2 _ (1569/256) (iadd (-827334439/5000000000) (-354644189/2500000000) (imul_py (-307335519/2000000000) (-1536568039/10000000000) pt166.2 hd6.1 (by norm_num)) (imul_px (-117991283/10000000000) (117991283/10000000000) pt166.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (9862171867/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (9899575133/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-827334439/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-354644189/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (23672383/80000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (1506072007/5000000000) := imul_nn (23672383/80000000) (1506072007/5000000000) hp6 hc6 (by norm_num)
  have hi6 : (-125866537/2500000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-26601877/625000000) := imul_px (-125866537/2500000000) (-26601877/625000000) hp6 hs6 (by norm_num)
  have hS6 : (1360003093/5000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (3028074641/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (18175607/5000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (215344333/5000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (2269287/8388608) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (4608103/16777216) := rpow_mid 7 (by norm_num) rp146 rp147 h1 h2
  have hx7r : (55530437923564813523/2048000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (3473936093602588191/128000000000000000) := imul_nn (55530437923564813523/2048000000000000000) (3473936093602588191/128000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (259749/131072) (263131/131072) hx7r (by norm_num)
  have hd7 := dtrig _ (4085/2048) (1691/131072) (by norm_num) hx7
  have hc7r : (-2115083637/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3994629183/10000000000) := cos_encl2 _ (4085/2048) (isub (-2115083637/5000000000) (-3994629183/10000000000) (imul_py (-4112569357/10000000000) (-41122271/100000000) pt167.1 hd7.1 (by norm_num)) (imul_px (-117597917/10000000000) (117597917/10000000000) pt167.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (1132672317/1250000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (1833650431/2000000000) := sin_encl2 _ (4085/2048) (iadd (1132672317/1250000000) (1833650431/2000000000) (imul_nn (9114436053/10000000000) (4557597319/5000000000) pt167.2 hd7.1 (by norm_num)) (imul_nx (-53057517/10000000000) (53057517/10000000000) pt167.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-2115083637/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-3994629183/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (1132672317/1250000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (1833650431/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-1161876113/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-21612549/200000000) := imul_px (-1161876113/10000000000) (-21612549/200000000) hp7 hc7 (by norm_num)
  have hi7 : (1225642473/5000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (50363839/200000000) := imul_nn (1225642473/5000000000) (50363839/200000000) hp7 hs7 (by norm_num)
  have hS7 : (1558130073/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (1947447191/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (7773863/31250000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (368610077/1250000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (4149121/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (4217081/16777216) := rpow_mid 8 (by norm_num) rp148 rp149 h1 h2
  have hx8r : (59341023274890797837/2048000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (14849292049142071507/512000000000000000) := imul_nn (59341023274890797837/2048000000000000000) (14849292049142071507/512000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (4028761/1048576) (4057767/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (7897/2048) (14503/1048576) (by norm_num) hx8
  have hc8r : (-7645711091/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7463762537/10000000000) := cos_encl2 _ (7897/2048) (isub (-7645711091/10000000000) (-7463762537/10000000000) (imul_py (-3777549069/5000000000) (-755437549/1000000000) pt168.1 hd8.1 (by norm_num)) (imul_nx (-90612953/10000000000) (90612953/10000000000) pt168.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-415991807/625000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-128925021/200000000) := sin_encl2 _ (7897/2048) (iadd (-415991807/625000000) (-128925021/200000000) (imul_py (-3275686651/5000000000) (-327537333/500000000) pt168.2 hd8.1 (by norm_num)) (imul_nx (-10449561/1000000000) (10449561/1000000000) pt168.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-7645711091/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-7463762537/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-415991807/625000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-128925021/200000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-384361541/2000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-36916797/200000000) := imul_px (-384361541/2000000000) (-36916797/200000000) hp8 hc8 (by norm_num)
  have hi8 : (-209125417/1250000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-99637641/625000000) := imul_px (-209125417/1250000000) (-99637641/625000000) hp8 hs8 (by norm_num)
  have hS8 : (-5682463/156250000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (101607341/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (101829103/1250000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (33866959/250000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (3833433/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (3899811/16777216) := rpow_mid 9 (by norm_num) rp150 rp151 h1 h2
  have hx9r : (15675549440854249877/512000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (15690380706764309651/512000000000000000) := imul_nn (15675549440854249877/512000000000000000) (15690380706764309651/512000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (1437481/262144) (1445079/262144) hx9r (by norm_num)
  have hd9 := dtrig _ (2815/512) (3799/262144) (by norm_num) hx9
  have hc9r : (1742428471/2500000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (3587675847/5000000000) := cos_encl2 _ (2815/512) (isub (1742428471/2500000000) (3587675847/5000000000) (imul_nn (7072161427/10000000000) (7072904151/10000000000) pt169.1 hd9.1 (by norm_num)) (imul_nx (-102447543/10000000000) (102447543/10000000000) pt169.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-7171731771/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1393197577/2000000000) := sin_encl2 _ (2815/512) (iadd (-7171731771/10000000000) (-1393197577/2000000000) (imul_py (-7069230997/10000000000) (-7068488659/10000000000) pt169.2 hd9.1 (by norm_num)) (imul_px (-51250387/5000000000) (51250387/5000000000) pt169.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (1742428471/2500000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (3587675847/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-7171731771/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-1393197577/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (796256399/5000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (333577579/2000000000) := imul_nn (796256399/5000000000) (333577579/2000000000) hp9 hc9 (by norm_num)
  have hi9 : (-333409291/2000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-1591661443/10000000000) := imul_px (-333409291/2000000000) (-1591661443/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (614417583/5000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (442373809/2500000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-852413631/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-236983083/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (1785725/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (3636283/16777216) := rpow_mid 10 (by norm_num) rp152 rp153 h1 h2
  have hx10r : (6570887079874438007/204800000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (8221380074538426129/256000000000000000) := imul_nn (6570887079874438007/204800000000000000) (8221380074538426129/256000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (350403/524288) (366397/524288) hx10r (by norm_num)
  have hd10 := dtrig _ (175/256) (7997/524288) (by norm_num) hx10
  have hc10r : (7655842039/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (7849415609/10000000000) := cos_encl2 _ (175/256) (isub (7655842039/10000000000) (7849415609/10000000000) (imul_nn (7752177873/10000000000) (310123191/400000000) pt170.1 hd10.1 (by norm_num)) (imul_px (-48167917/5000000000) (48167917/5000000000) pt170.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (19365127/31250000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (3217045921/5000000000) := sin_encl2 _ (175/256) (iadd (19365127/31250000) (3217045921/5000000000) (imul_nn (3157549443/5000000000) (1578958399/2500000000) pt170.2 hd10.1 (by norm_num)) (imul_px (-59129123/5000000000) (59129123/5000000000) pt170.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (7655842039/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (7849415609/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (19365127/31250000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (3217045921/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (1629737439/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (1701277289/10000000000) := imul_nn (1629737439/10000000000) (1701277289/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (164894063/1250000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (697260463/5000000000) := imul_nn (164894063/1250000000) (697260463/5000000000) hp10 hs10 (by norm_num)
  have hS10 : (571714521/2000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (138830901/400000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (466738873/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (1157537843/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (837479/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (853317/4194304) := rpow_mid 11 (by norm_num) rp154 rp155 h1 h2
  have hx11r : (34214368699910187029/1024000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (17123370143059537083/512000000000000000) := imul_nn (34214368699910187029/1024000000000000000) (17123370143059537083/512000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (2093221/1048576) (2126683/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (4121/2048) (16731/1048576) (by norm_num) hx11
  have hc11r : (-4416419259/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2063672237/5000000000) := cos_encl2 _ (4121/2048) (isub (-4416419259/10000000000) (-2063672237/5000000000) (imul_py (-4272153781/10000000000) (-133487811/312500000) pt171.1 hd11.1 (by norm_num)) (imul_px (-72132739/5000000000) (72132739/5000000000) pt171.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (8972181773/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (9109665051/10000000000) := sin_encl2 _ (4121/2048) (iadd (8972181773/10000000000) (9109665051/10000000000) (imul_nn (9040347939/10000000000) (1808299777/2000000000) pt171.2 hd11.1 (by norm_num)) (imul_nx (-34083083/5000000000) (34083083/5000000000) pt171.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-4416419259/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-2063672237/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (8972181773/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (9109665051/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-898505601/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-412054577/5000000000) := imul_px (-898505601/10000000000) (-412054577/5000000000) hp11 hc11 (by norm_num)
  have hi11 : (895740249/5000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (2965329/16000000) := imul_nn (895740249/5000000000) (2965329/16000000) hp11 hs11 (by norm_num)
  have hS11 : (490016751/2500000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (2646663371/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (2258219371/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (752717117/2500000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (3159691/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (805409/4194304) := rpow_mid 12 (by norm_num) rp156 rp157 h1 h2
  have hx12r : (70911781064973416831/2048000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (17744718386142484913/512000000000000000) := imul_nn (70911781064973416831/2048000000000000000) (17744718386142484913/512000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (3364841/1048576) (3399703/1048576) hx12r (by norm_num)
  have hd12 := dtrig _ (3303/1024) (17431/1048576) (by norm_num) hx12
  have hc12r : (-1995738517/2000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9949423331/10000000000) := cos_encl2 _ (3303/1024) (isub (-1995738517/2000000000) (-9949423331/10000000000) (imul_py (-79717971/80000000) (-9963369541/10000000000) pt172.1 hd12.1 (by norm_num)) (imul_nx (-1394621/1000000000) (1394621/1000000000) pt172.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-1004594517/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-336590367/5000000000) := sin_encl2 _ (3303/1024) (iadd (-1004594517/10000000000) (-336590367/5000000000) (imul_py (-167789117/2000000000) (-419414833/5000000000) pt172.2 hd12.1 (by norm_num)) (imul_nx (-41412233/2500000000) (41412233/2500000000) pt172.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-1995738517/2000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-9949423331/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-1004594517/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-336590367/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-1916153149/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-936898689/5000000000) := imul_px (-1916153149/10000000000) (-936898689/5000000000) hp12 hc12 (by norm_num)
  have hi12 : (-19290673/1000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-7923853/625000000) := imul_px (-19290673/1000000000) (-7923853/625000000) hp12 hs12 (by norm_num)
  have hS12 : (8782771/2000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (772865993/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (2065312641/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (144204341/500000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (2994255/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (3054867/16777216) := rpow_mid 13 (by norm_num) rp158 rp159 h1 h2
  have hx13r : (73195959813853113663/2048000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (1831630336163921263/51200000000000000) := imul_nn (73195959813853113663/2048000000000000000) (1831630336163921263/51200000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (4534341/1048576) (4570043/1048576) hx13r (by norm_num)
  have hd13 := dtrig _ (8891/2048) (17851/1048576) (by norm_num) hx13
  have hc13r : (-236554883/625000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1733523147/5000000000) := cos_encl2 _ (8891/2048) (isub (-236554883/625000000) (-1733523147/5000000000) (imul_py (-906556237/2500000000) (-1812849737/5000000000) pt173.1 hd13.1 (by norm_num)) (imul_nx (-7932659/500000000) (7932659/500000000) pt173.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-9381094171/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-925627771/1000000000) := sin_encl2 _ (8891/2048) (iadd (-9381094171/10000000000) (-925627771/1000000000) (imul_py (-9319361171/10000000000) (-931801071/1000000000) pt173.2 hd13.1 (by norm_num)) (imul_nx (-61733/10000000) (61733/10000000) pt173.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-236554883/625000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-1733523147/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-9381094171/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-925627771/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-689166743/10000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-154692243/2500000000) := imul_px (-689166743/10000000000) (-154692243/2500000000) hp13 hc13 (by norm_num)
  have hi13 : (-1708149613/10000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-1651981819/10000000000) := imul_px (-1708149613/10000000000) (-1651981819/10000000000) hp13 hs13 (by norm_num)
  have hS13 : (-80656611/1250000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (154097021/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (89290757/2500000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (1232105001/10000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (1424409/8388608) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (2908169/16777216) := rpow_mid 14 (by norm_num) rp160 rp161 h1 h2
  have hx14r : (941384737690048123/25600000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (2355688548848617679/64000000000000000) := imul_nn (941384737690048123/25600000000000000) (2355688548848617679/64000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (702141/131072) (706755/131072) hx14r (by norm_num)
  have hd14 := dtrig _ (11007/2048) (2307/131072) (by norm_num) hx14
  have hc14r : (6008154611/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (6286741411/10000000000) := cos_encl2 _ (11007/2048) (isub (6008154611/10000000000) (6286741411/10000000000) (imul_nn (307348593/500000000) (3073962081/5000000000) pt174.1 hd14.1 (by norm_num)) (imul_nx (-138817249/10000000000) (138817249/10000000000) pt174.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-1599019871/2000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7777458301/10000000000) := sin_encl2 _ (11007/2048) (iadd (-1599019871/2000000000) (-7777458301/10000000000) (imul_py (-394344483/500000000) (-1971416999/2500000000) pt174.2 hd14.1 (by norm_num)) (imul_px (-21641939/2000000000) (21641939/2000000000) pt174.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (6008154611/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (6286741411/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-1599019871/2000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-7777458301/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (204040277/2000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (1089746147/10000000000) := imul_nn (204040277/2000000000) (1089746147/10000000000) hp14 hc14 (by norm_num)
  have hi14 : (-692936781/5000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-1320634079/10000000000) := imul_px (-692936781/5000000000) (-1320634079/10000000000) hp14 hs14 (by norm_num)
  have hS14 : (374948497/10000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (38870099/312500000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-514355267/5000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (-44264539/5000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (84993/524288) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (173621/1048576) := rpow_mid 15 (by norm_num) rp179 rp180 h1 h2
  have hx15r : (77279628588826970527/2048000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (75539790961239319/2000000000000000) := imul_nn (77279628588826970527/2048000000000000000) (75539790961239319/2000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 6 (36361/1048576) (74231/1048576) hx15r (by norm_num)
  have hd15 := dtrig _ (27/512) (18935/1048576) (by norm_num) hx15
  have hc15r : (9974952223/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (9995616919/10000000000) := cos_encl2 _ (27/512) (isub (9974952223/10000000000) (9995616919/10000000000) (imul_nn (9984470491/10000000000) (9986098651/10000000000) pt175.1 hd15.1 (by norm_num)) (imul_px (-2379567/2500000000) (2379567/2500000000) pt175.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (346686223/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (176856643/2500000000) := sin_encl2 _ (27/512) (iadd (346686223/10000000000) (176856643/2500000000) (imul_nn (527013427/10000000000) (65887421/1250000000) pt175.2 hd15.1 (by norm_num)) (imul_px (-45081801/2500000000) (45081801/2500000000) pt175.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (9974952223/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (9995616919/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (346686223/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (176856643/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (202131537/1250000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (206881643/1250000000) := imul_nn (202131537/1250000000) (206881643/1250000000) hp15 hc15 (by norm_num)
  have hi15 : (14050437/2500000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (117134199/10000000000) := imul_nn (14050437/2500000000) (117134199/10000000000) hp15 hs15 (by norm_num)
  have hS15 : (1992000793/10000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (362362039/1250000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-486254393/5000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (28605121/10000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have e1 := imul_py (-48692399/500000000) (-32681263/500000000) hM hS15 (by norm_num)
  have e2 := imul_px (-13563838361/10000000000) (398963221/10000000000) hT hI15 (by norm_num)
  have e3 := icmul (606394611/250000000) (620644929/250000000) (((15:ℕ)):ℝ) (by positivity) hr15 (by norm_num)
  have hPR : (9718098099/10000000000) ≤ PRe 15 σ t ∧ PRe 15 σ t ≤ (24571135121/10000000000) := iadd (9718098099/10000000000) (24571135121/10000000000) (iadd (-14537686341/10000000000) (-254662039/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (5551340491/2000000000) (40431676883/10000000000) hT hS15 (by norm_num)
  have f2 := imul_nx (-9609533/10000000000) (326702171/10000000000) hM hI15 (by norm_num)
  have f3 := icmul (42151311/500000000) (351402597/2000000000) (((15:ℕ)):ℝ) (by positivity) hi15 (by norm_num)
  have hPI : (25672987299/10000000000) ≤ PIm 15 σ t ∧ PIm 15 σ t ≤ (9899565049/2500000000) := isub (25672987299/10000000000) (9899565049/2500000000) (isub (6857500071/2500000000) (2527580401/625000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (85/128) ≤ σ ∧ σ ≤ (43/64) := ⟨h1, h2⟩
  have h2s : (21/64) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (11/32) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-34749651/625000000) (-132648821/2500000000) hM hr15 (by norm_num)
  have u2 := imul_nn (391559883/5000000000) (408425447/2500000000) hT hi15 (by norm_num)
  have hY := iadd (4542507/200000000) (137888313/1250000000) u1 u2 (by norm_num)
  have v1 := imul_nn (22532139341/10000000000) (23083465823/10000000000) hT hr15 (by norm_num)
  have v2 := imul_py (-3934977/1000000000) (-9220599/5000000000) hM hi15 (by norm_num)
  have hYI := isub (22550580539/10000000000) (23122815593/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-2257080079/10000000000) (-1089477539/5000000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-1947519264223/10000000000) (-971882687807/5000000000) hm hsq (by norm_num)
  have hwi := imul_nn (9144241333/2000000000) (23971862793/5000000000) hT h2s (by norm_num)
  have g1 := imul_py (-161162394063/5000000000) (-19644814147/625000000) hw hr15 (by norm_num)
  have g2 := imul_nn (256961173/10000000000) (56158499/1000000000) hwi hi15 (by norm_num)
  have hZ := iadd (-322067826953/10000000000) (-156877720681/5000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (7393358221/10000000000) (7934941377/10000000000) hwi hr15 (by norm_num)
  have g4 := imul_py (-11406055453/5000000000) (-10924301181/10000000000) hw hi15 (by norm_num)
  have hZI := isub (9158829701/5000000000) (30747052283/10000000000) g3 g4 (by norm_num)
  have hPR2 : (7377279141/10000000000) ≤ PRe2 15 σ t ∧ PRe2 15 σ t ≤ (22714486661/10000000000) := PRe2_encl 15 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (3553336069/2500000000) ≤ PIm2 15 σ t ∧ PIm2 15 σ t ≤ (5698757377/2000000000) := PIm2_encl 15 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (7377279141/10000000000)^2 ≤ PRe2 15 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (3553336069/2500000000)^2 ≤ PIm2 15 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 15 σ t (85/128) (43/64) (7141/512) (173621/1048576) (7377279141/10000000000) (3553336069/2500000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp15.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile7 (σ t : ℝ) (h1 : (43/64) ≤ σ) (h2 : σ ≤ (11/16)) (h3 : (14255/1024) ≤ t) (h4 : t ≤ (28537/2048)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (14255/1024) ≤ t ∧ t ≤ (28537/2048) := ⟨h3, h4⟩
  have hM : (-21/64) ≤ σ - 1 ∧ σ - 1 ≤ (-5/16) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (651091/1048576) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (2632725/4194304) := rpow_mid 2 (by norm_num) rp55 rp56 h1 h2
  have hx2r : (988081305886874457/102400000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (9890170545832259929/1024000000000000000) := imul_nn (988081305886874457/102400000000000000) (9890170545832259929/1024000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (3529533/1048576) (3539139/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (6903/2048) (4803/1048576) (by norm_num) hx2
  have hc2r : (-9749308239/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2432102281/2500000000) := cos_encl2 _ (6903/2048) (isub (-9749308239/10000000000) (-2432102281/2500000000) (imul_py (-1947781953/2000000000) (-4869403799/5000000000) pt94.1 hd2.1 (by norm_num)) (imul_nx (-5199237/5000000000) (5199237/5000000000) pt94.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-462954259/2000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-278191171/1250000000) := sin_encl2 _ (6903/2048) (iadd (-462954259/2000000000) (-278191171/1250000000) (imul_py (-7094257/31250000) (-2270138423/10000000000) pt94.2 hd2.1 (by norm_num)) (imul_nx (-8921811/2000000000) (8921811/2000000000) pt94.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-9749308239/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-2432102281/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-462954259/2000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-278191171/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-6119548687/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-188770283/312500000) := imul_px (-6119548687/10000000000) (-188770283/312500000) hp2 hc2 (by norm_num)
  have hi2 : (-363240019/2500000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-1727369/12500000) := imul_px (-363240019/2500000000) (-1727369/12500000) hp2 hs2 (by norm_num)
  have hS2 : (3880451313/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (123729717/312500000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-363240019/2500000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-1727369/12500000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (3941567/8388608) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (8019627/16777216) := rpow_mid 3 (by norm_num) rp58 rp59 h1 h2
  have hx3r : (1566071817495062239/102400000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (31351098881747224463/2048000000000000000) := imul_nn (1566071817495062239/102400000000000000) (31351098881747224463/2048000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (2859429/1048576) (2874971/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (175/64) (7771/1048576) (by norm_num) hx3
  have hc3r : (-9211615133/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9152659521/10000000000) := cos_encl2 _ (175/64) (isub (-9211615133/10000000000) (-9152659521/10000000000) (imul_py (-9182263407/10000000000) (-9182011247/10000000000) pt97.1 hd3.1 (by norm_num)) (imul_px (-14675863/5000000000) (14675863/5000000000) pt97.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (3892401859/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (4028610189/10000000000) := sin_encl2 _ (175/64) (iadd (3892401859/10000000000) (4028610189/10000000000) (imul_nn (1980225821/5000000000) (1980280203/5000000000) pt97.2 hd3.1 (by norm_num)) (imul_nx (-68049783/10000000000) (68049783/10000000000) pt97.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-9211615133/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-9152659521/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (3892401859/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (4028610189/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-2201608343/5000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-4300572959/10000000000) := imul_px (-2201608343/5000000000) (-4300572959/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (1828928317/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (962851973/5000000000) := imul_nn (1828928317/10000000000) (962851973/5000000000) hp3 hs3 (by norm_num)
  have hS3 : (-522765373/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-68244403/2000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (375968241/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (271904373/5000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (6468499/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (6610145/16777216) := rpow_mid 4 (by norm_num) rp61 rp62 h1 h2
  have hx4r : (1976162611775074629/102400000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1978034109165184943/102400000000000000) := imul_nn (1976162611775074629/102400000000000000) (1978034109165184943/102400000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (235315/524288) (244941/524288) hx4r (by norm_num)
  have hd4 := dtrig _ (469/1024) (4813/524288) (by norm_num) hx4
  have hc4r : (8928382737/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (1801988451/2000000000) := cos_encl2 _ (469/1024) (isub (8928382737/10000000000) (1801988451/2000000000) (imul_nn (358758941/400000000) (8969351467/10000000000) pt100.1 hd4.1 (by norm_num)) (imul_px (-10147697/2500000000) (10147697/2500000000) pt100.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (867819129/2000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (1125990123/2500000000) := sin_encl2 _ (469/1024) (iadd (867819129/2000000000) (1125990123/2500000000) (imul_nn (4421434911/10000000000) (2210810613/5000000000) pt100.2 hd4.1 (by norm_num)) (imul_px (-41169633/5000000000) (41169633/5000000000) pt100.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (8928382737/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (1801988451/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (867819129/2000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (1125990123/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (688472209/2000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (443734413/1250000000) := imul_nn (688472209/2000000000) (443734413/1250000000) hp4 hc4 (by norm_num)
  have hi4 : (1672949543/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (1774539467/10000000000) := imul_nn (1672949543/10000000000) (1774539467/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (364949459/1250000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (3208653289/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (256114723/1250000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (2318348213/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (5548529/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (2844917/8388608) := rpow_mid 5 (by norm_num) rp64 rp65 h1 h2
  have hx5r : (4588507488346959117/204800000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (4592852970715730963/204800000000000000) := imul_nn (4588507488346959117/204800000000000000) (4592852970715730963/204800000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (931991/262144) (937577/262144) hx5r (by norm_num)
  have hd5 := dtrig _ (7303/2048) (2793/262144) (by norm_num) hx5
  have hc5r : (-9157032133/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4534392429/5000000000) := cos_encl2 _ (7303/2048) (isub (-9157032133/10000000000) (-4534392429/5000000000) (imul_py (-4556583561/5000000000) (-9112649869/10000000000) pt103.1 hd5.1 (by norm_num)) (imul_nx (-43865011/10000000000) (43865011/10000000000) pt103.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-4214156019/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4019730781/10000000000) := sin_encl2 _ (7303/2048) (iadd (-4214156019/10000000000) (-4019730781/10000000000) (imul_py (-51463253/125000000) (-12865083/31250000) pt103.2 hd5.1 (by norm_num)) (imul_nx (-97095779/10000000000) (97095779/10000000000) pt103.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-9157032133/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-4534392429/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-4214156019/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-4019730781/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-776380193/2500000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-1499605649/5000000000) := imul_px (-776380193/2500000000) (-1499605649/5000000000) hp5 hc5 (by norm_num)
  have hi5 : (-11433529/80000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-664698863/5000000000) := imul_px (-11433529/80000000) (-664698863/5000000000) hp5 hs5 (by norm_num)
  have hS5 : (-1859251/100000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (209441991/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (619726659/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (988950487/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (4894865/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (1258461/4194304) := rpow_mid 6 (by norm_num) rp67 rp68 h1 h2
  have hx6r : (5108306246766521971/204800000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (10226287994677280693/409600000000000000) := imul_nn (5108306246766521971/204800000000000000) (10226287994677280693/409600000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (3194481/524288) (3207055/524288) hx6r (by norm_num)
  have hd6 := dtrig _ (12503/2048) (6287/524288) (by norm_num) hx6
  have hc6r : (4909835419/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4931445727/5000000000) := cos_encl2 _ (12503/2048) (isub (4909835419/5000000000) (4931445727/5000000000) (imul_nn (2460231837/2500000000) (76887773/78125000) pt106.1 hd6.1 (by norm_num)) (imul_nx (-2125651/1000000000) (2125651/1000000000) pt106.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-7562589/40000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-413621963/2500000000) := sin_encl2 _ (12503/2048) (iadd (-7562589/40000000) (-413621963/2500000000) (imul_py (-443157819/2500000000) (-886251913/5000000000) pt106.2 hd6.1 (by norm_num)) (imul_px (-59007987/5000000000) (59007987/5000000000) pt106.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (4909835419/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (4931445727/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-7562589/40000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-413621963/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (89529833/312500000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (2959266721/10000000000) := imul_nn (89529833/312500000) (2959266721/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (-113454143/2000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-241353949/5000000000) := imul_px (-113454143/2000000000) (-241353949/5000000000) hp6 hs6 (by norm_num)
  have hS6 : (669757389/2500000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (396088589/1250000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (6556993/1250000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (506242589/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (137583/524288) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (4538579/16777216) := rpow_mid 7 (by norm_num) rp70 rp71 h1 h2
  have hx7r : (5547789834954034529/204800000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (13882609480904223387/512000000000000000) := imul_nn (5547789834954034529/204800000000000000) (13882609480904223387/512000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (2050767/1048576) (2078001/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (63/32) (13617/1048576) (by norm_num) hx7
  have hc7r : (-3995041267/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-938821673/2500000000) := cos_encl2 _ (63/32) (isub (-3995041267/10000000000) (-938821673/2500000000) (imul_py (-775065473/2000000000) (-1937500297/5000000000) pt109.1 hd7.1 (by norm_num)) (imul_px (-59856951/5000000000) (59856951/5000000000) pt109.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (2291864099/2500000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (9268885133/10000000000) := sin_encl2 _ (63/32) (iadd (2291864099/2500000000) (9268885133/10000000000) (imul_nn (9217782107/10000000000) (4609279711/5000000000) pt109.2 hd7.1 (by norm_num)) (imul_nx (-50325711/10000000000) (50325711/10000000000) pt109.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-3995041267/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-938821673/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (2291864099/2500000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (9268885133/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-540370059/5000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-246364407/2500000000) := imul_px (-540370059/5000000000) (-246364407/2500000000) hp7 hc7 (by norm_num)
  have hi7 : (120285621/500000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (2507422413/10000000000) := imul_nn (120285621/500000000) (2507422413/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (799144719/5000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (545812771/2500000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (614542091/2500000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (1506832501/5000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (4016477/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (2074563/8388608) := rpow_mid 8 (by norm_num) rp73 rp74 h1 h2
  have hx8r : (5928487835326546751/204800000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (59341023274942906399/2048000000000000000) := imul_nn (5928487835326546751/204800000000000000) (59341023274942906399/2048000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (4000163/1048576) (4029021/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (7841/2048) (14429/1048576) (by norm_num) hx8
  have hc8r : (-7818665247/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-382169209/500000000) := cos_encl2 _ (7841/2048) (isub (-7818665247/10000000000) (-382169209/500000000) (imul_py (-1546278141/2000000000) (-3865329361/5000000000) pt112.1 hd8.1 (by norm_num)) (imul_nx (-43637271/5000000000) (43637271/5000000000) pt112.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-6448753633/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3117688261/5000000000) := sin_encl2 _ (7841/2048) (iadd (-6448753633/10000000000) (-3117688261/5000000000) (imul_py (-1268473063/2000000000) (-158544121/250000000) pt112.2 hd8.1 (by norm_num)) (imul_nx (-53194159/5000000000) (53194159/5000000000) pt112.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-7818665247/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-382169209/500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-6448753633/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-3117688261/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-386722413/2000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-1829831407/10000000000) := imul_px (-386722413/2000000000) (-1829831407/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (-318964617/2000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-1492753409/10000000000) := imul_px (-318964617/2000000000) (-1492753409/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (-335322627/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (353419677/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (863345279/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (1520911593/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (3704059/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (1916719/8388608) := rpow_mid 9 (by norm_num) rp76 rp77 h1 h2
  have hx9r : (1566071817495723671/51200000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (62702197763469136607/2048000000000000000) := imul_nn (1566071817495723671/51200000000000000) (62702197763469136607/2048000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (2859779/524288) (2875133/524288) hx9r (by norm_num)
  have hd9 := dtrig _ (11201/2048) (7677/524288) (by norm_num) hx9
  have hc9r : (422447113/625000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (6972795873/10000000000) := cos_encl2 _ (11201/2048) (isub (422447113/625000000) (6972795873/10000000000) (imul_nn (1716401697/2500000000) (6866342893/10000000000) pt115.1 hd9.1 (by norm_num)) (imul_nx (-5322649/500000000) (5322649/500000000) pt115.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-7370571843/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7168708649/10000000000) := sin_encl2 _ (11201/2048) (iadd (-7370571843/10000000000) (-7168708649/10000000000) (imul_py (-7270029937/10000000000) (-1453850111/2000000000) pt115.2 hd9.1 (by norm_num)) (imul_px (-50270953/5000000000) (50270953/5000000000) pt115.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (422447113/625000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (6972795873/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-7370571843/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-7168708649/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (298456007/2000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (796609541/5000000000) := imul_nn (298456007/2000000000) (796609541/5000000000) hp9 hc9 (by norm_num)
  have hi9 : (-421026799/2500000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-1582701193/10000000000) := imul_px (-421026799/2500000000) (-1582701193/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (36154919/312500000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (1946638759/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-820761917/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-77237/12500000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (3445241/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (3571455/16777216) := rpow_mid 10 (by norm_num) rp79 rp80 h1 h2
  have hx10r : (656467010012335661/20480000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (32854435399398272853/1024000000000000000) := imul_nn (656467010012335661/20480000000000000) (32854435399398272853/1024000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (10455/16384) (10953/16384) hx10r (by norm_num)
  have hd10 := dtrig _ (669/1024) (249/16384) (by norm_num) hx10
  have hc10r : (7847407073/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (8033076009/10000000000) := cos_encl2 _ (669/1024) (isub (7847407073/10000000000) (8033076009/10000000000) (imul_nn (7939783021/10000000000) (7940700061/10000000000) pt118.1 hd10.1 (by norm_num)) (imul_px (-23093987/2500000000) (23093987/2500000000) pt118.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (5956880359/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (3099471963/5000000000) := sin_encl2 _ (669/1024) (iadd (5956880359/10000000000) (3099471963/5000000000) (imul_nn (1215512233/2000000000) (75978289/125000000) pt118.2 hd10.1 (by norm_num)) (imul_px (-60340403/5000000000) (60340403/5000000000) pt118.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (7847407073/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (8033076009/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (5956880359/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (3099471963/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (1611483609/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (1710043519/10000000000) := imul_nn (1611483609/10000000000) (1710043519/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (48930379/400000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (1319602089/10000000000) := imul_nn (48930379/400000000) (1319602089/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (2768441017/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (1828341139/5000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (201248779/5000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (1257812489/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1613363/8388608) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (3349921/16777216) := rpow_mid 11 (by norm_num) rp81 rp82 h1 h2
  have hx11r : (3418199711372742167/102400000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (68428737399872568231/2048000000000000000) := imul_nn (3418199711372742167/102400000000000000) (68428737399872568231/2048000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (1030187/524288) (1046997/524288) hx11r (by norm_num)
  have hd11 := dtrig _ (4057/2048) (8405/524288) (by norm_num) hx11
  have hc11r : (-1033645721/2500000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-30720311/80000000) := cos_encl2 _ (4057/2048) (isub (-1033645721/2500000000) (-30720311/80000000) (imul_py (-3987567083/10000000000) (-996763669/2500000000) pt121.1 hd11.1 (by norm_num)) (imul_px (-147015801/10000000000) (147015801/10000000000) pt121.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (1821092671/2000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (9234493273/10000000000) := sin_encl2 _ (4057/2048) (iadd (1821092671/2000000000) (9234493273/10000000000) (imul_nn (9169389101/10000000000) (9170567527/10000000000) pt121.2 hd11.1 (by norm_num)) (imul_nx (-31962873/5000000000) (31962873/5000000000) pt121.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-1033645721/2500000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-30720311/80000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (1821092671/2000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (9234493273/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-206388921/2500000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-738546447/10000000000) := imul_px (-206388921/2500000000) (-738546447/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (875617127/5000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (1843859133/10000000000) := imul_nn (875617127/5000000000) (1843859133/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (1942885333/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (2918135831/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (538432953/2500000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (1550835811/5000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (1519681/8388608) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (197481/1048576) := rpow_mid 12 (by norm_num) rp84 rp85 h1 h2
  have hx12r : (7084468858542916613/204800000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (70911781065025639541/2048000000000000000) := imul_nn (7084468858542916613/204800000000000000) (70911781065025639541/2048000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (3330059/1048576) (3364853/1048576) hx12r (by norm_num)
  have hd12 := dtrig _ (3269/1024) (17397/1048576) (by norm_num) hx12
  have hc12r : (-4997763791/5000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9977307017/10000000000) := cos_encl2 _ (3269/1024) (isub (-4997763791/5000000000) (-9977307017/10000000000) (imul_py (-2496776143/2500000000) (-9985730027/10000000000) pt124.1 hd12.1 (by norm_num)) (imul_nx (-842301/1000000000) (842301/1000000000) pt124.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-673380023/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-85479151/2500000000) := sin_encl2 _ (3269/1024) (iadd (-673380023/10000000000) (-85479151/2500000000) (imul_py (-507683251/10000000000) (-7931459/156250000) pt124.2 hd12.1 (by norm_num)) (imul_nx (-41424193/2500000000) (41424193/2500000000) pt124.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-4997763791/5000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-9977307017/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-673380023/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-85479151/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-75299331/400000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-90374493/500000000) := imul_px (-75299331/400000000) (-90374493/500000000) hp12 hc12 (by norm_num)
  have hi12 : (-126819383/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-61941643/10000000000) := imul_px (-126819383/10000000000) (-61941643/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (30201029/5000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (1110645971/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (2026912429/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (3039729979/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (1438313/8388608) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (748565/4194304) := rpow_mid 13 (by norm_num) rp87 rp88 h1 h2
  have hx13r : (7312670618120167749/204800000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (7319595981390536491/204800000000000000) := imul_nn (7312670618120167749/204800000000000000) (7319595981390536491/204800000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (4498883/1048576) (4534845/1048576) hx13r (by norm_num)
  have hd13 := dtrig _ (4411/1024) (17981/1048576) (by norm_num) hx13
  have hc13r : (-511964163/1250000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1889943889/5000000000) := cos_encl2 _ (4411/1024) (isub (-511964163/1250000000) (-1889943889/5000000000) (imul_py (-787618009/2000000000) (-3937511037/10000000000) pt127.1 hd13.1 (by norm_num)) (imul_nx (-157623259/10000000000) (157623259/10000000000) pt127.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-9259453351/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-570190063/625000000) := sin_encl2 _ (4411/1024) (iadd (-9259453351/10000000000) (-570190063/625000000) (imul_py (-287247591/312500000) (-9190571447/10000000000) pt127.2 hd13.1 (by norm_num)) (imul_nx (-67530439/10000000000) (67530439/10000000000) pt127.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-511964163/1250000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-1889943889/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-9259453351/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-570190063/625000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-730969341/10000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-324050291/5000000000) := imul_px (-730969341/10000000000) (-324050291/5000000000) hp13 hc13 (by norm_num)
  have hi13 : (-1652551341/10000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-782119541/5000000000) := imul_px (-1652551341/10000000000) (-782119541/5000000000) hp13 hs13 (by norm_num)
  have hS13 : (-670567283/10000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (462545389/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (365587/9765625) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (1475490897/10000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (2733735/16777216) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (2848823/16777216) := rpow_mid 14 (by norm_num) rp90 rp91 h1 h2
  have hx14r : (94049405584130329/2560000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (9413847376907016203/256000000000000000) := imul_nn (94049405584130329/2560000000000000) (9413847376907016203/256000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (1395075/262144) (1404285/262144) hx14r (by norm_num)
  have hd14 := dtrig _ (10935/2048) (4605/262144) (by norm_num) hx14
  have hc14r : (2861873381/5000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (6009165811/10000000000) := cos_encl2 _ (10935/2048) (isub (2861873381/5000000000) (6009165811/10000000000) (imul_nn (5866003671/10000000000) (2933454451/5000000000) pt130.1 hd14.1 (by norm_num)) (imul_nx (-142256909/10000000000) (142256909/10000000000) pt130.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-820117177/1000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1998449511/2500000000) := sin_encl2 _ (10935/2048) (iadd (-820117177/1000000000) (-1998449511/2500000000) (imul_py (-8098109653/10000000000) (-8096860161/10000000000) pt130.2 hd14.1 (by norm_num)) (imul_px (-103062117/10000000000) (103062117/10000000000) pt130.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (2861873381/5000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (6009165811/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-820117177/1000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-1998449511/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (466323103/5000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (1020374881/10000000000) := imul_nn (466323103/5000000000) (1020374881/10000000000) hp14 hc14 (by norm_num)
  have hi14 : (-1392584251/10000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-1302535861/10000000000) := imul_px (-1392584251/10000000000) (-1302535861/10000000000) hp14 hs14 (by norm_num)
  have hS14 : (262078923/10000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (148292027/1000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-1018223163/10000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (43238759/2500000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (1303547/8388608) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (2719781/16777216) := rpow_mid 15 (by norm_num) rp92 rp93 h1 h2
  have hx15r : (7720651123339723621/204800000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (301873549175309683/8000000000000000) := imul_nn (7720651123339723621/204800000000000000) (301873549175309683/8000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 5 (6587481/1048576) (6625191/1048576) hx15r (by norm_num)
  have hd15 := dtrig _ (12903/2048) (18855/1048576) (by norm_num) hx15
  have hc15r : (2498461041/2500000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (5000806373/5000000000) := cos_encl2 _ (12903/2048) (isub (2498461041/2500000000) (5000806373/5000000000) (imul_nn (4998460117/5000000000) (2499634169/2500000000) pt133.1 hd15.1 (by norm_num)) (imul_px (-307607/1000000000) (307607/1000000000) pt133.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (-8748367/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (350857251/10000000000) := sin_encl2 _ (12903/2048) (iadd (-8748367/10000000000) (350857251/10000000000) (imul_nn (171040613/10000000000) (171068271/10000000000) pt133.2 hd15.1 (by norm_num)) (imul_px (-8989449/500000000) (8989449/500000000) pt133.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (2498461041/2500000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (5000806373/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (-8748367/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (350857251/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (388248133/2500000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (1621377249/10000000000) := imul_nn (388248133/2500000000) (1621377249/10000000000) hp15 hc15 (by norm_num)
  have hi15 : (-354553/2500000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (7109753/1250000000) := imul_px (-354553/2500000000) (7109753/1250000000) hp15 hs15 (by norm_num)
  have hS15 : (363014291/2000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (3104297519/10000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-8157131/80000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (11491653/500000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (1246973/8388608) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (2604367/16777216) := rpow_mid 16 (by norm_num) rp182 rp183 h1 h2
  have hx16r : (3952325223551469271/102400000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (19780341091645542753/512000000000000000) := imul_nn (3952325223551469271/102400000000000000) (19780341091645542753/512000000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (941261/1048576) (979763/1048576) hx16r (by norm_num)
  have hd16 := dtrig _ (469/512) (19251/1048576) (by norm_num) hx16
  have hc16r : (5943205171/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (15588687/25000000) := cos_encl2 _ (469/512) (isub (5943205171/10000000000) (15588687/25000000) (imul_nn (761103353/1250000000) (6089853147/10000000000) pt181.1 hd16.1 (by norm_num)) (imul_px (-145621653/10000000000) (145621653/10000000000) pt181.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (195466837/250000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (8043619703/10000000000) := sin_encl2 _ (469/512) (iadd (195466837/250000000) (8043619703/10000000000) (imul_nn (7930478217/10000000000) (3965907483/5000000000) pt181.2 hd16.1 (by norm_num)) (imul_px (-111804737/10000000000) (111804737/10000000000) pt181.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (5943205171/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (15588687/25000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (195466837/250000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (8043619703/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (883461997/10000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (967947531/10000000000) := imul_nn (883461997/10000000000) (967947531/10000000000) hp16 hc16 (by norm_num)
  have hi16 : (1162251797/10000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (24972603/200000000) := imul_nn (1162251797/10000000000) (24972603/200000000) hp16 hs16 (by norm_num)
  have hS16 : (674633363/2500000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (81444901/200000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (71305211/5000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (147846321/1000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (299017/2097152) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (2500417/16777216) := rpow_mid 17 (by norm_num) rp185 rp186 h1 h2
  have hx17r : (2019372810975397969/51200000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (80851409199357776607/2048000000000000000) := imul_nn (2019372810975397969/51200000000000000) (80851409199357776607/2048000000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (912987/524288) (932773/524288) hx17r (by norm_num)
  have hd17 := dtrig _ (3605/2048) (9893/524288) (by norm_num) hx17
  have hc17r : (-2068579691/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-424402299/2500000000) := cos_encl2 _ (3605/2048) (isub (-2068579691/10000000000) (-424402299/2500000000) (imul_py (-2942597/15625000) (-1882926807/10000000000) pt184.1 hd17.1 (by norm_num)) (imul_px (-185317611/10000000000) (185317611/10000000000) pt184.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (1222972609/1250000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (4928300671/5000000000) := sin_encl2 _ (3605/2048) (iadd (1222972609/1250000000) (4928300671/5000000000) (imul_nn (4909658449/5000000000) (2455266329/2500000000) pt184.2 hd17.1 (by norm_num)) (imul_nx (-17768013/5000000000) (17768013/5000000000) pt184.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (-2068579691/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-424402299/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (1222972609/1250000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (4928300671/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (-30829381/1000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-242049221/10000000000) := imul_px (-30829381/1000000000) (-242049221/10000000000) hp17 hc17 (by norm_num)
  have hi17 : (1394995119/10000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (734496521/5000000000) := imul_nn (1394995119/10000000000) (734496521/5000000000) hp17 hs17 (by norm_num)
  have hS17 : (1195119821/5000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (3830195829/10000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (1537605541/10000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (736864063/2500000000) := SI_step 16 hI16 hi17 (by norm_num)
  have e1 := imul_py (-1256783007/10000000000) (-2917773/39062500) hM hS17 (by norm_num)
  have e2 := imul_nn (21404850573/10000000000) (41070097199/10000000000) hT hI17 (by norm_num)
  have e3 := icmul (-524099477/1000000000) (-4114836757/10000000000) (((17:ℕ)):ℝ) (by positivity) hr17 (by norm_num)
  have hPR : (3726768199/2500000000) ≤ PRe 17 σ t ∧ PRe 17 σ t ≤ (18104155277/5000000000) := iadd (3726768199/2500000000) (18104155277/5000000000) (iadd (10074033783/5000000000) (40323147311/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (33274283297/10000000000) (26685131439/5000000000) hT hS17 (by norm_num)
  have f2 := imul_py (-967134083/10000000000) (-480501731/10000000000) hM hI17 (by norm_num)
  have f3 := icmul (23714917023/10000000000) (12486440857/5000000000) (((17:ℕ)):ℝ) (by positivity) hi17 (by norm_num)
  have hPI : (4390951657/5000000000) ≤ PIm 17 σ t ∧ PIm 17 σ t ≤ (15311239969/5000000000) := isub (4390951657/5000000000) (15311239969/5000000000) (isub (8438696257/2500000000) (54337396961/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (43/64) ≤ σ ∧ σ ≤ (11/16) := ⟨h1, h2⟩
  have h2s : (11/32) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (3/8) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (75640381/10000000000) (101158907/10000000000) hM hr17 (by norm_num)
  have u2 := imul_nn (4854896343/2500000000) (20469069551/10000000000) hT hi17 (by norm_num)
  have hY := iadd (19495225753/10000000000) (10285114229/5000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-4295791239/10000000000) (-1684771311/5000000000) hT hr17 (by norm_num)
  have v2 := imul_py (-241006671/5000000000) (-217967987/5000000000) hM hi17 (by norm_num)
  have hYI := isub (-771971053/2000000000) (-9023529/31250000) v1 v2 (by norm_num)
  have hm := imul_py (-231/1024) (-215/1024) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-242980284989/1250000000) (-970006871223/5000000000) hm hsq (by norm_num)
  have hwi := imul_nn (23926544189/5000000000) (26126403809/5000000000) hT h2s (by norm_num)
  have g1 := imul_nx (11739470377/2500000000) (14981863563/2500000000) hw hr17 (by norm_num)
  have g2 := imul_nn (6675482471/10000000000) (3837950541/5000000000) hwi hi17 (by norm_num)
  have hZ := iadd (53633363979/10000000000) (33801677667/5000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-322184343/2000000000) (-289570069/2500000000) hwi hr17 (by norm_num)
  have g4 := imul_py (-142774539197/5000000000) (-5412619403/200000000) hw hi17 (by norm_num)
  have hZI := isub (53804009687/2000000000) (142195399059/5000000000) g3 g4 (by norm_num)
  have hPR2 : (4884867213/10000000000) ≤ PRe2 17 σ t ∧ PRe2 17 σ t ≤ (1071683467/400000000) := PRe2_encl 17 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (11544393681/10000000000) ≤ PIm2 17 σ t ∧ PIm2 17 σ t ≤ (33946480111/10000000000) := PIm2_encl 17 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (4884867213/10000000000)^2 ≤ PRe2 17 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (11544393681/10000000000)^2 ≤ PIm2 17 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 17 σ t (43/64) (11/16) (28537/2048) (2500417/16777216) (4884867213/10000000000) (11544393681/10000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp17.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile8 (σ t : ℝ) (h1 : (43/64) ≤ σ) (h2 : σ ≤ (11/16)) (h3 : (28537/2048) ≤ t) (h4 : t ≤ (7141/512)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (28537/2048) ≤ t ∧ t ≤ (7141/512) := ⟨h3, h4⟩
  have hM : (-21/64) ≤ σ - 1 ∧ σ - 1 ≤ (-5/16) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (651091/1048576) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (2632725/4194304) := rpow_mid 2 (by norm_num) rp55 rp56 h1 h2
  have hx2r : (9890170545806291259/1024000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (2474882008192457797/256000000000000000) := imul_nn (9890170545806291259/1024000000000000000) (2474882008192457797/256000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (55299/16384) (55453/16384) hx2r (by norm_num)
  have hd2 := dtrig _ (3461/1024) (77/16384) (by norm_num) hx2
  have hc2r : (-4864261571/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9706229311/10000000000) := cos_encl2 _ (3461/1024) (isub (-4864261571/5000000000) (-9706229311/10000000000) (imul_py (-1943485977/2000000000) (-1214665321/1250000000) pt162.1 hd2.1 (by norm_num)) (imul_nx (-11093257/10000000000) (11093257/10000000000) pt162.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-150380221/625000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2314719319/10000000000) := sin_encl2 _ (3461/1024) (iadd (-150380221/625000000) (-2314719319/10000000000) (imul_py (-1180207231/5000000000) (-2360388393/10000000000) pt162.2 hd2.1 (by norm_num)) (imul_nx (-22834537/5000000000) (22834537/5000000000) pt162.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-4864261571/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-9706229311/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-150380221/625000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-2314719319/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-3053251039/5000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-1506719243/2500000000) := imul_px (-3053251039/5000000000) (-1506719243/2500000000) hp2 hc2 (by norm_num)
  have hi2 : (-1510275907/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-718637903/5000000000) := imul_px (-1510275907/10000000000) (-718637903/5000000000) hp2 hs2 (by norm_num)
  have hS2 : (1946748961/5000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (993280757/2500000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-1510275907/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-718637903/5000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (3941567/8388608) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (8019627/16777216) := rpow_mid 3 (by norm_num) rp58 rp59 h1 h2
  have hx3r : (15675549440847629293/1024000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (7845190353385321859/512000000000000000) := imul_nn (15675549440847629293/1024000000000000000) (7845190353385321859/512000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (1437481/524288) (1445079/524288) hx3r (by norm_num)
  have hd3 := dtrig _ (2815/1024) (3799/524288) (by norm_num) hx3
  have hc3r : (-9267012837/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2302832263/2500000000) := cos_encl2 _ (2815/1024) (isub (-9267012837/10000000000) (-2302832263/2500000000) (imul_py (-4619646111/5000000000) (-9239049667/10000000000) pt163.1 hd3.1 (by norm_num)) (imul_px (-5544123/2000000000) (5544123/2000000000) pt163.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (3758585983/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (3892582563/10000000000) := sin_encl2 _ (2815/1024) (iadd (3758585983/10000000000) (3892582563/10000000000) (imul_nn (478191757/1250000000) (382563449/1000000000) pt163.2 hd3.1 (by norm_num)) (imul_nx (-66948073/10000000000) (66948073/10000000000) pt163.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-9267012837/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-2302832263/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (3758585983/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (3892582563/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-2214848589/5000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-4328140093/10000000000) := imul_px (-2214848589/5000000000) (-4328140093/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (55189127/312500000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (930340893/5000000000) := imul_nn (55189127/312500000) (930340893/5000000000) hp3 hs3 (by norm_num)
  have hS3 : (-67024907/1250000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-71003413/2000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (255776157/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (21170299/500000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (6468499/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (6610145/16777216) := rpow_mid 4 (by norm_num) rp61 rp62 h1 h2
  have hx4r : (19780341091625852223/1024000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (494976401638174499/25600000000000000) := imul_nn (19780341091625852223/1024000000000000000) (494976401638174499/25600000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (489875/1048576) (509549/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (61/128) (9837/1048576) (by norm_num) hx4
  have hc4r : (8842344869/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (8928805019/10000000000) := cos_encl2 _ (61/128) (isub (8842344869/10000000000) (8928805019/10000000000) (imul_nn (8885379437/10000000000) (8885770451/10000000000) pt164.1 hd4.1 (by norm_num)) (imul_px (-5379321/1250000000) (5379321/1250000000) pt164.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (2251856097/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4670634111/10000000000) := sin_encl2 _ (61/128) (iadd (2251856097/5000000000) (4670634111/10000000000) (imul_nn (2293536111/5000000000) (4587274083/10000000000) pt164.2 hd4.1 (by norm_num)) (imul_px (-20840007/2500000000) (20840007/2500000000) pt164.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (8842344869/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (8928805019/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (2251856097/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (4670634111/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (1704594461/5000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (3517907611/10000000000) := imul_nn (1704594461/5000000000) (3517907611/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (1736417879/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (1840208097/10000000000) := imul_nn (1736417879/10000000000) (1840208097/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (1436494833/5000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (1581445273/5000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (498048509/2500000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (2263614077/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (5548529/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (2844917/8388608) := rpow_mid 5 (by norm_num) rp64 rp65 h1 h2
  have hx5r : (45928529707105286679/2048000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1149299613269826359/51200000000000000) := imul_nn (45928529707105286679/2048000000000000000) (1149299613269826359/51200000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3749835/1048576) (3772469/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (3673/1024) (11317/1048576) (by norm_num) hx5
  have hc5r : (-9071212133/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-561106723/625000000) := cos_encl2 _ (3673/1024) (isub (-9071212133/10000000000) (-561106723/625000000) (imul_py (-4512361329/5000000000) (-9024197043/10000000000) pt165.1 hd5.1 (by norm_num)) (imul_nx (-1859579/400000000) (1859579/400000000) pt165.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-1101220267/2500000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-26311421/62500000) := sin_encl2 _ (3673/1024) (iadd (-1101220267/2500000000) (-26311421/62500000) (imul_py (-1076869913/2500000000) (-538403597/1250000000) pt165.2 hd5.1 (by norm_num)) (imul_nx (-12175177/1250000000) (12175177/1250000000) pt165.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-9071212133/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-561106723/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-1101220267/2500000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-26311421/62500000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-3076415731/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-2969090389/10000000000) := imul_px (-3076415731/10000000000) (-2969090389/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (-37346843/250000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-696133053/5000000000) := imul_px (-37346843/250000000) (-696133053/5000000000) hp5 hs5 (by norm_num)
  have hS5 : (-40685213/2000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (193800157/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (124580079/2500000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (871347971/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (4894865/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (1258461/4194304) := rpow_mid 6 (by norm_num) rp67 rp68 h1 h2
  have hx6r : (51131439973334351977/2048000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (2558990873952779249/102400000000000000) := imul_nn (51131439973334351977/2048000000000000000) (2558990873952779249/102400000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (6414103/1048576) (6439145/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (1569/256) (12521/1048576) (by norm_num) hx6
  have hc6r : (9862171867/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9899575133/10000000000) := cos_encl2 _ (1569/256) (isub (9862171867/10000000000) (9899575133/10000000000) (imul_nn (9880521267/10000000000) (9881225733/10000000000) pt166.1 hd6.1 (by norm_num)) (imul_nx (-91747/50000000) (91747/50000000) pt166.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-827334439/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-354644189/2500000000) := sin_encl2 _ (1569/256) (iadd (-827334439/5000000000) (-354644189/2500000000) (imul_py (-307335519/2000000000) (-1536568039/10000000000) pt166.2 hd6.1 (by norm_num)) (imul_px (-117991283/10000000000) (117991283/10000000000) pt166.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (9862171867/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (9899575133/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-827334439/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-354644189/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (575470923/2000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (297027331/1000000000) := imul_nn (575470923/2000000000) (297027331/1000000000) hp6 hc6 (by norm_num)
  have hi6 : (-496467651/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-206939629/5000000000) := imul_px (-496467651/10000000000) (-206939629/5000000000) hp6 hs6 (by norm_num)
  have hS6 : (53478571/200000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (3164073467/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (370533/2000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (457468713/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (137583/524288) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (4538579/16777216) := rpow_mid 7 (by norm_num) rp70 rp71 h1 h2
  have hx7r : (55530437923564813523/2048000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (3473936093602588191/128000000000000000) := imul_nn (55530437923564813523/2048000000000000000) (3473936093602588191/128000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (259749/131072) (263131/131072) hx7r (by norm_num)
  have hd7 := dtrig _ (4085/2048) (1691/131072) (by norm_num) hx7
  have hc7r : (-2115083637/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3994629183/10000000000) := cos_encl2 _ (4085/2048) (isub (-2115083637/5000000000) (-3994629183/10000000000) (imul_py (-4112569357/10000000000) (-41122271/100000000) pt167.1 hd7.1 (by norm_num)) (imul_px (-117597917/10000000000) (117597917/10000000000) pt167.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (1132672317/1250000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (1833650431/2000000000) := sin_encl2 _ (4085/2048) (iadd (1132672317/1250000000) (1833650431/2000000000) (imul_nn (9114436053/10000000000) (4557597319/5000000000) pt167.2 hd7.1 (by norm_num)) (imul_nx (-53057517/10000000000) (53057517/10000000000) pt167.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-2115083637/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-3994629183/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (1132672317/1250000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (1833650431/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-1144346497/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-65516599/625000000) := imul_px (-1144346497/10000000000) (-65516599/625000000) hp7 hc7 (by norm_num)
  have hi7 : (2377875601/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (2480199141/10000000000) := imul_nn (2377875601/10000000000) (2480199141/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (1529582053/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (2115807883/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (1189864133/5000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (1468833927/5000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (4016477/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (2074563/8388608) := rpow_mid 8 (by norm_num) rp73 rp74 h1 h2
  have hx8r : (59341023274890797837/2048000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (14849292049142071507/512000000000000000) := imul_nn (59341023274890797837/2048000000000000000) (14849292049142071507/512000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (4028761/1048576) (4057767/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (7897/2048) (14503/1048576) (by norm_num) hx8
  have hc8r : (-7645711091/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7463762537/10000000000) := cos_encl2 _ (7897/2048) (isub (-7645711091/10000000000) (-7463762537/10000000000) (imul_py (-3777549069/5000000000) (-755437549/1000000000) pt168.1 hd8.1 (by norm_num)) (imul_nx (-90612953/10000000000) (90612953/10000000000) pt168.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-415991807/625000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-128925021/200000000) := sin_encl2 _ (7897/2048) (iadd (-415991807/625000000) (-128925021/200000000) (imul_py (-3275686651/5000000000) (-327537333/500000000) pt168.2 hd8.1 (by norm_num)) (imul_nx (-10449561/1000000000) (10449561/1000000000) pt168.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-7645711091/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-7463762537/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-415991807/625000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-128925021/200000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-94541963/500000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-893414931/5000000000) := imul_px (-94541963/500000000) (-893414931/5000000000) hp8 hc8 (by norm_num)
  have hi8 : (-1646044181/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-308647383/2000000000) := imul_px (-1646044181/10000000000) (-308647383/2000000000) hp8 hs8 (by norm_num)
  have hS8 : (-361257207/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (328978021/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (146736817/2000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (1394430939/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (3704059/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (1916719/8388608) := rpow_mid 9 (by norm_num) rp76 rp77 h1 h2
  have hx9r : (15675549440854249877/512000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (15690380706764309651/512000000000000000) := imul_nn (15675549440854249877/512000000000000000) (15690380706764309651/512000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (1437481/262144) (1445079/262144) hx9r (by norm_num)
  have hd9 := dtrig _ (2815/512) (3799/262144) (by norm_num) hx9
  have hc9r : (1742428471/2500000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (3587675847/5000000000) := cos_encl2 _ (2815/512) (isub (1742428471/2500000000) (3587675847/5000000000) (imul_nn (7072161427/10000000000) (7072904151/10000000000) pt169.1 hd9.1 (by norm_num)) (imul_nx (-102447543/10000000000) (102447543/10000000000) pt169.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-7171731771/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1393197577/2000000000) := sin_encl2 _ (2815/512) (iadd (-7171731771/10000000000) (-1393197577/2000000000) (imul_py (-7069230997/10000000000) (-7068488659/10000000000) pt169.2 hd9.1 (by norm_num)) (imul_px (-51250387/5000000000) (51250387/5000000000) pt169.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (1742428471/2500000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (3587675847/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-7171731771/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-1393197577/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (192345913/1250000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (327900241/2000000000) := imul_nn (192345913/1250000000) (327900241/2000000000) hp9 hc9 (by norm_num)
  have hi9 : (-1638674087/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-1537944681/10000000000) := imul_px (-1638674087/10000000000) (-1537944681/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (1177510097/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (984239613/5000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-452495001/5000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-71756871/5000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (3445241/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (3571455/16777216) := rpow_mid 10 (by norm_num) rp79 rp80 h1 h2
  have hx10r : (6570887079874438007/204800000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (8221380074538426129/256000000000000000) := imul_nn (6570887079874438007/204800000000000000) (8221380074538426129/256000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (350403/524288) (366397/524288) hx10r (by norm_num)
  have hd10 := dtrig _ (175/256) (7997/524288) (by norm_num) hx10
  have hc10r : (7655842039/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (7849415609/10000000000) := cos_encl2 _ (175/256) (isub (7655842039/10000000000) (7849415609/10000000000) (imul_nn (7752177873/10000000000) (310123191/400000000) pt170.1 hd10.1 (by norm_num)) (imul_px (-48167917/5000000000) (48167917/5000000000) pt170.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (19365127/31250000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (3217045921/5000000000) := sin_encl2 _ (175/256) (iadd (19365127/31250000) (3217045921/5000000000) (imul_nn (3157549443/5000000000) (1578958399/2500000000) pt170.2 hd10.1 (by norm_num)) (imul_px (-59129123/5000000000) (59129123/5000000000) pt170.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (7655842039/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (7849415609/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (19365127/31250000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (3217045921/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (393036319/2500000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (334189351/2000000000) := imul_nn (393036319/2500000000) (334189351/2000000000) hp10 hc10 (by norm_num)
  have hi10 : (636267943/5000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (684829637/5000000000) := imul_nn (636267943/5000000000) (684829637/5000000000) hp10 hs10 (by norm_num)
  have hS10 : (2749655373/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (3639425981/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (91886471/2500000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (306536383/2500000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1613363/8388608) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (3349921/16777216) := rpow_mid 11 (by norm_num) rp81 rp82 h1 h2
  have hx11r : (34214368699910187029/1024000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (17123370143059537083/512000000000000000) := imul_nn (34214368699910187029/1024000000000000000) (17123370143059537083/512000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (2093221/1048576) (2126683/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (4121/2048) (16731/1048576) (by norm_num) hx11
  have hc11r : (-4416419259/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2063672237/5000000000) := cos_encl2 _ (4121/2048) (isub (-4416419259/10000000000) (-2063672237/5000000000) (imul_py (-4272153781/10000000000) (-133487811/312500000) pt171.1 hd11.1 (by norm_num)) (imul_px (-72132739/5000000000) (72132739/5000000000) pt171.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (8972181773/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (9109665051/10000000000) := sin_encl2 _ (4121/2048) (iadd (8972181773/10000000000) (9109665051/10000000000) (imul_nn (9040347939/10000000000) (1808299777/2000000000) pt171.2 hd11.1 (by norm_num)) (imul_nx (-34083083/5000000000) (34083083/5000000000) pt171.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-4416419259/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-2063672237/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (8972181773/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (9109665051/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-881830193/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-793803317/10000000000) := imul_px (-881830193/10000000000) (-793803317/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (1725600493/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (113683411/625000000) := imul_nn (1725600493/10000000000) (113683411/625000000) hp11 hs11 (by norm_num)
  have hS11 : (93391259/500000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (355702833/1250000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (2093146377/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (761270027/2500000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (1519681/8388608) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (197481/1048576) := rpow_mid 12 (by norm_num) rp84 rp85 h1 h2
  have hx12r : (70911781064973416831/2048000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (17744718386142484913/512000000000000000) := imul_nn (70911781064973416831/2048000000000000000) (17744718386142484913/512000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (3364841/1048576) (3399703/1048576) hx12r (by norm_num)
  have hd12 := dtrig _ (3303/1024) (17431/1048576) (by norm_num) hx12
  have hc12r : (-1995738517/2000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9949423331/10000000000) := cos_encl2 _ (3303/1024) (isub (-1995738517/2000000000) (-9949423331/10000000000) (imul_py (-79717971/80000000) (-9963369541/10000000000) pt172.1 hd12.1 (by norm_num)) (imul_nx (-1394621/1000000000) (1394621/1000000000) pt172.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-1004594517/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-336590367/5000000000) := sin_encl2 _ (3303/1024) (iadd (-1004594517/10000000000) (-336590367/5000000000) (imul_py (-167789117/2000000000) (-419414833/5000000000) pt172.2 hd12.1 (by norm_num)) (imul_nx (-41412233/2500000000) (41412233/2500000000) pt172.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-1995738517/2000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-9949423331/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-1004594517/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-336590367/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-1879312697/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-1802438449/10000000000) := imul_px (-1879312697/10000000000) (-1802438449/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (-37839571/2000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-121953483/10000000000) := imul_px (-37839571/2000000000) (-121953483/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (-11487517/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (208636843/2000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (951974261/5000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (23385013/80000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (1438313/8388608) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (748565/4194304) := rpow_mid 13 (by norm_num) rp87 rp88 h1 h2
  have hx13r : (73195959813853113663/2048000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (1831630336163921263/51200000000000000) := imul_nn (73195959813853113663/2048000000000000000) (1831630336163921263/51200000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (4534341/1048576) (4570043/1048576) hx13r (by norm_num)
  have hd13 := dtrig _ (8891/2048) (17851/1048576) (by norm_num) hx13
  have hc13r : (-236554883/625000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1733523147/5000000000) := cos_encl2 _ (8891/2048) (isub (-236554883/625000000) (-1733523147/5000000000) (imul_py (-906556237/2500000000) (-1812849737/5000000000) pt173.1 hd13.1 (by norm_num)) (imul_nx (-7932659/500000000) (7932659/500000000) pt173.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-9381094171/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-925627771/1000000000) := sin_encl2 _ (8891/2048) (iadd (-9381094171/10000000000) (-925627771/1000000000) (imul_py (-9319361171/10000000000) (-931801071/1000000000) pt173.2 hd13.1 (by norm_num)) (imul_nx (-61733/10000000) (61733/10000000) pt173.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-236554883/625000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-1733523147/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-9381094171/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-925627771/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-675494027/10000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-74307587/1250000000) := imul_px (-675494027/10000000000) (-74307587/1250000000) hp13 hc13 (by norm_num)
  have hi13 : (-837130399/5000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-1587083883/10000000000) := imul_px (-837130399/5000000000) (-1587083883/10000000000) hp13 hs13 (by norm_num)
  have hS13 : (-85872693/1250000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (448723519/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (57421931/2500000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (668021371/5000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (2733735/16777216) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (2848823/16777216) := rpow_mid 14 (by norm_num) rp90 rp91 h1 h2
  have hx14r : (941384737690048123/25600000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (2355688548848617679/64000000000000000) := imul_nn (941384737690048123/25600000000000000) (2355688548848617679/64000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (702141/131072) (706755/131072) hx14r (by norm_num)
  have hd14 := dtrig _ (11007/2048) (2307/131072) (by norm_num) hx14
  have hc14r : (6008154611/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (6286741411/10000000000) := cos_encl2 _ (11007/2048) (isub (6008154611/10000000000) (6286741411/10000000000) (imul_nn (307348593/500000000) (3073962081/5000000000) pt174.1 hd14.1 (by norm_num)) (imul_nx (-138817249/10000000000) (138817249/10000000000) pt174.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-1599019871/2000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7777458301/10000000000) := sin_encl2 _ (11007/2048) (iadd (-1599019871/2000000000) (-7777458301/10000000000) (imul_py (-394344483/500000000) (-1971416999/2500000000) pt174.2 hd14.1 (by norm_num)) (imul_px (-21641939/2000000000) (21641939/2000000000) pt174.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (6008154611/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (6286741411/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-1599019871/2000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-7777458301/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (12237357/125000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (533754037/5000000000) := imul_nn (12237357/125000000) (533754037/5000000000) hp14 hc14 (by norm_num)
  have hi14 : (-1357592519/10000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-1267284749/10000000000) := imul_px (-1357592519/10000000000) (-1267284749/10000000000) hp14 hs14 (by norm_num)
  have hS14 : (36500877/1250000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (1516231593/10000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-225580959/2000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (68757993/10000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (1303547/8388608) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (2719781/16777216) := rpow_mid 15 (by norm_num) rp92 rp93 h1 h2
  have hx15r : (77279628588826970527/2048000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (75539790961239319/2000000000000000) := imul_nn (77279628588826970527/2048000000000000000) (75539790961239319/2000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 6 (36361/1048576) (74231/1048576) hx15r (by norm_num)
  have hd15 := dtrig _ (27/512) (18935/1048576) (by norm_num) hx15
  have hc15r : (9974952223/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (9995616919/10000000000) := cos_encl2 _ (27/512) (isub (9974952223/10000000000) (9995616919/10000000000) (imul_nn (9984470491/10000000000) (9986098651/10000000000) pt175.1 hd15.1 (by norm_num)) (imul_px (-2379567/2500000000) (2379567/2500000000) pt175.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (346686223/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (176856643/2500000000) := sin_encl2 _ (27/512) (iadd (346686223/10000000000) (176856643/2500000000) (imul_nn (527013427/10000000000) (65887421/1250000000) pt175.2 hd15.1 (by norm_num)) (imul_px (-45081801/2500000000) (45081801/2500000000) pt175.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (9974952223/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (9995616919/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (346686223/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (176856643/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (77502841/500000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (202550657/1250000000) := imul_nn (77502841/500000000) (202550657/1250000000) hp15 hc15 (by norm_num)
  have hi15 : (2154931/400000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (2867051/250000000) := imul_nn (2154931/400000000) (2867051/250000000) hp15 hs15 (by norm_num)
  have hS15 : (460515959/2500000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (3136636849/10000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-6712697/62500000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (183440033/10000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (1246973/8388608) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (2604367/16777216) := rpow_mid 16 (by norm_num) rp182 rp183 h1 h2
  have hx16r : (39560682183264917077/1024000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (4949764016380166829/128000000000000000) := imul_nn (39560682183264917077/1024000000000000000) (4949764016380166829/128000000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (244933/262144) (254523/262144) hx16r (by norm_num)
  have hd16 := dtrig _ (1951/2048) (4795/262144) (by norm_num) hx16
  have hc16r : (5645328013/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (5944428927/10000000000) := cos_encl2 _ (1951/2048) (isub (5645328013/10000000000) (5944428927/10000000000) (imul_nn (5794393719/10000000000) (5795363221/10000000000) pt176.1 hd16.1 (by norm_num)) (imul_px (-74532853/5000000000) (74532853/5000000000) pt176.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (2010523763/2500000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1651093967/2000000000) := sin_encl2 _ (1951/2048) (iadd (2010523763/2500000000) (1651093967/2000000000) (imul_nn (1629620157/2000000000) (4074732051/5000000000) pt176.2 hd16.1 (by norm_num)) (imul_px (-106005733/10000000000) (106005733/10000000000) pt176.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (5645328013/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (5944428927/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (2010523763/2500000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (1651093967/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (83918233/1000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (922767791/10000000000) := imul_nn (83918233/1000000000) (922767791/10000000000) hp16 hc16 (by norm_num)
  have hi16 : (239092717/2000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (320379037/2500000000) := imul_nn (239092717/2000000000) (320379037/2500000000) hp16 hs16 (by norm_num)
  have hS16 : (1340623083/5000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (25371279/62500000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (24286413/2000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (1464956181/10000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (299017/2097152) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (2500417/16777216) := rpow_mid 17 (by norm_num) rp185 rp186 h1 h2
  have hx17r : (20212852299826352803/512000000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (20231976489911829651/512000000000000000) := imul_nn (20212852299826352803/512000000000000000) (20231976489911829651/512000000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (1865533/1048576) (1904835/1048576) hx17r (by norm_num)
  have hd17 := dtrig _ (1841/1024) (19651/1048576) (by norm_num) hx17
  have hc17r : (-486737937/2000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-258512679/1250000000) := cos_encl2 _ (1841/1024) (isub (-486737937/2000000000) (-258512679/1250000000) (imul_py (-562773303/2500000000) (-450139581/2000000000) pt187.1 hd17.1 (by norm_num)) (imul_px (-182596473/10000000000) (182596473/10000000000) pt187.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (1212429647/1250000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (2446380521/2500000000) := sin_encl2 _ (1841/1024) (iadd (1212429647/1250000000) (2446380521/2500000000) (imul_nn (1948324827/2000000000) (77946681/80000000) pt187.2 hd17.1 (by norm_num)) (imul_nx (-42186959/10000000000) (42186959/10000000000) pt187.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (-486737937/2000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-258512679/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (1212429647/1250000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (2446380521/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (-362708513/10000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-294874899/10000000000) := imul_px (-362708513/10000000000) (-294874899/10000000000) hp17 hc17 (by norm_num)
  have hi17 : (1382969191/10000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (36459991/250000000) := imul_nn (1382969191/10000000000) (36459991/250000000) hp17 hs17 (by norm_num)
  have hS17 : (2318537653/10000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (3764529741/10000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (188050157/1250000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (2923355821/10000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (574989/4194304) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (2406213/16777216) := rpow_mid 18 (by norm_num) rp189 rp190 h1 h2
  have hx18r : (10310317356882000911/256000000000000000) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (1032007236157145273/25600000000000000) := imul_nn (10310317356882000911/256000000000000000) (1032007236157145273/25600000000000000) hT hL18 (by norm_num)
  have hx18 := ared 6 (2700671/1048576) (2740865/1048576) hx18r (by norm_num)
  have hd18 := dtrig _ (2657/1024) (20097/1048576) (by norm_num) hx18
  have hc18r : (-1080156189/1250000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1055043677/1250000000) := cos_encl2 _ (2657/1024) (isub (-1080156189/1250000000) (-1055043677/1250000000) (imul_py (-8541583871/10000000000) (-8540015057/10000000000) pt188.1 hd18.1 (by norm_num)) (imul_px (-99665641/10000000000) (99665641/10000000000) pt188.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18r : (1258866573/2500000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (5363837259/10000000000) := sin_encl2 _ (2657/1024) (iadd (1258866573/2500000000) (5363837259/10000000000) (imul_nn (5199174227/10000000000) (1300032331/2500000000) pt188.2 hd18.1 (by norm_num)) (imul_nx (-32741587/2000000000) (32741587/2000000000) pt188.1 hd18.2 (by norm_num)) (by norm_num))
  have hc18 : (-1080156189/1250000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-1055043677/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc18r; exact hc18r
  have hs18 : (1258866573/2500000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (5363837259/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs18r; exact hs18r
  have hr18 : (-619670359/5000000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-115707113/1000000000) := imul_px (-619670359/5000000000) (-115707113/1000000000) hp18 hc18 (by norm_num)
  have hi18 : (690302307/10000000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (769289431/10000000000) := imul_nn (690302307/10000000000) (769289431/10000000000) hp18 hs18 (by norm_num)
  have hS18 : (215839387/2000000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (2607458611/10000000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (2194703563/10000000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (923161313/2500000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (2216033/16777216) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (2320373/16777216) := rpow_mid 19 (by norm_num) rp192 rp193 h1 h2
  have hx19r : (84025455148445844963/2048000000000000000) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (2628279843779243297/64000000000000000) := imul_nn (84025455148445844963/2048000000000000000) (2628279843779243297/64000000000000000) hT hL19 (by norm_num)
  have hx19 := ared 6 (1745103/524288) (1765681/524288) hx19r (by norm_num)
  have hd19 := dtrig _ (6857/2048) (10289/524288) (by norm_num) hx19
  have hc19r : (-1228460817/1250000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2436326659/2500000000) := cos_encl2 _ (6857/2048) (isub (-1228460817/1250000000) (-2436326659/2500000000) (imul_py (-305857467/312500000) (-2446388557/2500000000) pt191.1 hd19.1 (by norm_num)) (imul_nx (-5030949/1250000000) (5030949/1250000000) pt191.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19r : (-2242938623/10000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-929196197/5000000000) := sin_encl2 _ (6857/2048) (iadd (-2242938623/10000000000) (-929196197/5000000000) (imul_py (-2050862971/10000000000) (-1025234023/5000000000) pt191.2 hd19.1 (by norm_num)) (imul_nx (-48018913/2500000000) (48018913/2500000000) pt191.1 hd19.2 (by norm_num)) (by norm_num))
  have hc19 : (-1228460817/1250000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-2436326659/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc19r; exact hc19r
  have hs19 : (-2242938623/10000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-929196197/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs19r; exact hs19r
  have hr19 : (-135921827/1000000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-257443441/2000000000) := imul_px (-135921827/1000000000) (-257443441/2000000000) hp19 hc19 (by norm_num)
  have hi19 : (-155104823/5000000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-245467357/10000000000) := imul_px (-155104823/5000000000) (-245467357/10000000000) hp19 hs19 (by norm_num)
  have hS19 : (-56004267/2000000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (660120703/5000000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (1884493917/10000000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (689435579/2000000000) := SI_step 18 hI18 hi19 (by norm_num)
  have e1 := imul_nx (-108301053/2500000000) (91882001/10000000000) hM hS19 (by norm_num)
  have e2 := imul_nn (13129346413/5000000000) (48078705759/10000000000) hT hI19 (by norm_num)
  have e3 := icmul (-2582514713/1000000000) (-4891425379/2000000000) (((19:ℕ)):ℝ) (by positivity) hr19 (by norm_num)
  have hPR : (85371/2500000000) ≤ PRe 19 σ t ∧ PRe 19 σ t ≤ (4742692173/2000000000) := iadd (85371/2500000000) (4742692173/2000000000) (iadd (12912744307/5000000000) (602132347/125000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-195276597/500000000) (18413757579/10000000000) hT hS19 (by norm_num)
  have f2 := imul_py (-1131105247/10000000000) (-588904349/10000000000) hM hI19 (by norm_num)
  have f3 := icmul (-2946991637/5000000000) (-4663879783/10000000000) (((19:ℕ)):ℝ) (by positivity) hi19 (by norm_num)
  have hPI : (42101631/312500000) ≤ PIm 19 σ t ∧ PIm 19 σ t ≤ (254388461/100000000) := isub (42101631/312500000) (254388461/100000000) (isub (-3316627591/10000000000) (9772431413/5000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (43/64) ≤ σ ∧ σ ≤ (11/16) := ⟨h1, h2⟩
  have h2s : (11/32) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (3/8) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (25140961/625000000) (89198699/2000000000) hM hr19 (by norm_num)
  have u2 := imul_px (-4326576333/10000000000) (-213772643/625000000) hT hi19 (by norm_num)
  have hY := iadd (-3924320957/10000000000) (-2974368793/10000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-3791475651/2000000000) (-8968095063/5000000000) hT hr19 (by norm_num)
  have v2 := imul_nx (76708549/10000000000) (101787541/10000000000) hM hi19 (by norm_num)
  have hYI := isub (-4764791449/2500000000) (-720515947/400000000) v1 v2 (by norm_num)
  have hm := imul_py (-231/1024) (-215/1024) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-1947518043519/10000000000) (-1943686029911/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (23949203491/5000000000) (26151123047/5000000000) hT h2s (by norm_num)
  have g1 := imul_nx (250194609881/10000000000) (264710210591/10000000000) hw hr19 (by norm_num)
  have g2 := imul_px (-12979729/80000000) (-36742173/312500000) hwi hi19 (by norm_num)
  have hZ := iadd (62143035939/2500000000) (52706892211/2000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-3554508423/5000000000) (-1233113071/2000000000) hwi hr19 (by norm_num)
  have g4 := imul_nx (2385557363/500000000) (30206944143/5000000000) hw hi19 (by norm_num)
  have hZI := isub (-16880726283/2500000000) (-10775342523/2000000000) g3 g4 (by norm_num)
  have hPR2 : (128887729/500000000) ≤ PRe2 19 σ t ∧ PRe2 19 σ t ≤ (6707868561/2500000000) := PRe2_encl 19 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (2514387109/2500000000) ≤ PIm2 19 σ t ∧ PIm2 19 σ t ≤ (34732127627/10000000000) := PIm2_encl 19 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (128887729/500000000)^2 ≤ PRe2 19 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (2514387109/2500000000)^2 ≤ PIm2 19 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 19 σ t (43/64) (11/16) (7141/512) (2320373/16777216) (128887729/500000000) (2514387109/2500000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp19.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile9 (σ t : ℝ) (h1 : (5/8) ≤ σ) (h2 : σ ≤ (81/128)) (h3 : (7141/512) ≤ t) (h4 : t ≤ (57155/4096)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (7141/512) ≤ t ∧ t ≤ (57155/4096) := ⟨h3, h4⟩
  have hM : (-3/8) ≤ σ - 1 ∧ σ - 1 ≤ (-47/128) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (10819925/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (10878681/16777216) := rpow_mid 2 (by norm_num) rp195 rp196 h1 h2
  have hx2r : (2474882008185959487/256000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (3961682710495446727/409600000000000000) := imul_nn (2474882008185959487/256000000000000000) (3961682710495446727/409600000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (1774359/524288) (1776873/524288) hx2r (by norm_num)
  have hd2 := dtrig _ (867/256) (1257/524288) (by norm_num) hx2
  have hc2r : (-970688563/1000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9695221123/10000000000) := cos_encl2 _ (867/256) (isub (-970688563/1000000000) (-9695221123/10000000000) (imul_py (-4850533659/5000000000) (-1940207887/2000000000) pt194.1 hd2.1 (by norm_num)) (imul_nx (-727289/1250000000) (727289/1250000000) pt194.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-306255651/1250000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-240352089/1000000000) := sin_encl2 _ (867/256) (iadd (-306255651/1250000000) (-240352089/1000000000) (imul_py (-2426786537/10000000000) (-2426779561/10000000000) pt194.2 hd2.1 (by norm_num)) (imul_nx (-23258671/10000000000) (23258671/10000000000) pt194.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-970688563/1000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-9695221123/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-306255651/1250000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-240352089/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-6294137971/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-3126310271/5000000000) := imul_px (-6294137971/10000000000) (-3126310271/5000000000) hp2 hc2 (by norm_num)
  have hi2 : (-158865811/1000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-1550073371/10000000000) := imul_px (-158865811/1000000000) (-1550073371/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (3705862029/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (1873689729/5000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-158865811/1000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-1550073371/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (1046409/2097152) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (2110859/4194304) := rpow_mid 3 (by norm_num) rp198 rp199 h1 h2
  have hx3r : (3922595176686159049/256000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (12558237071775327569/819200000000000000) := imul_nn (3922595176686159049/256000000000000000) (12558237071775327569/819200000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (361237/131072) (362219/131072) hx3r (by norm_num)
  have hd3 := dtrig _ (1413/512) (491/131072) (by norm_num) hx3
  have hc3r : (-74350499/80000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9265830587/10000000000) := cos_encl2 _ (1413/512) (isub (-74350499/80000000) (-9265830587/10000000000) (imul_py (-9279854037/10000000000) (-371191557/400000000) pt197.1 hd3.1 (by norm_num)) (imul_px (-6979169/5000000000) (6979169/5000000000) pt197.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (92284417/250000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (37609281/100000000) := sin_encl2 _ (1413/512) (iadd (92284417/250000000) (37609281/100000000) (imul_nn (3726139317/10000000000) (3726165463/10000000000) pt197.2 hd3.1 (by norm_num)) (imul_nx (-34762637/10000000000) (34762637/10000000000) pt197.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-74350499/80000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-9265830587/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (92284417/250000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (37609281/100000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-4677278399/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-2311670427/5000000000) := imul_px (-4677278399/10000000000) (-2311670427/5000000000) hp3 hc3 (by norm_num)
  have hi3 : (1841874017/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (1892754777/10000000000) := imul_nn (1841874017/10000000000) (1892754777/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (-97141637/1000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-218990349/2500000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (253215907/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (171340703/5000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (6977963/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (7053953/16777216) := rpow_mid 4 (by norm_num) rp201 rp202 h1 h2
  have hx4r : (4949764016375239539/256000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (792336542098581809/40960000000000000) := imul_nn (4949764016375239539/256000000000000000) (792336542098581809/40960000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (509039/1048576) (519057/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (251/512) (5009/1048576) (by norm_num) hx4
  have hc4r : (8799633191/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (8844716779/10000000000) := cos_encl2 _ (251/512) (isub (8799633191/10000000000) (8844716779/10000000000) (imul_nn (1764424931/2000000000) (1764445063/2000000000) pt200.1 hd4.1 (by norm_num)) (imul_px (-2811433/1250000000) (2811433/1250000000) pt200.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (1166532407/2500000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (1187617523/2500000000) := sin_encl2 _ (251/512) (iadd (1166532407/2500000000) (1187617523/2500000000) (imul_nn (4708272999/10000000000) (4708326721/10000000000) pt200.2 hd4.1 (by norm_num)) (imul_px (-42143371/10000000000) (42143371/10000000000) pt200.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (8799633191/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (8844716779/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (1166532407/2500000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (1187617523/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (114372959/312500000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (371874669/1000000000) := imul_nn (114372959/312500000) (371874669/1000000000) hp4 hc4 (by norm_num)
  have hi4 : (485182999/2500000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (1997327373/10000000000) := imul_nn (485182999/2500000000) (1997327373/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (1344259159/5000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (1421392647/5000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (2193947903/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (2340008779/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (6059025/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (383481/1048576) := rpow_mid 5 (by norm_num) rp204 rp205 h1 h2
  have hx5r : (11492996132685245547/512000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1839748477704437069/81920000000000000) := imul_nn (11492996132685245547/512000000000000000) (1839748477704437069/81920000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3772461/1048576) (3783635/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (7379/2048) (5587/1048576) (by norm_num) hx5
  have hc5r : (-561116831/625000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8930296553/10000000000) := cos_encl2 _ (7379/2048) (isub (-561116831/625000000) (-8930296553/10000000000) (imul_py (-2238536619/2500000000) (-8954019373/10000000000) pt203.1 hd5.1 (by norm_num)) (imul_nx (-1186141/500000000) (1186141/500000000) pt203.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-1125010341/2500000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4404559583/10000000000) := sin_encl2 _ (7379/2048) (iadd (-1125010341/2500000000) (-4404559583/10000000000) (imul_py (-2226166037/5000000000) (-4452268873/10000000000) pt203.2 hd5.1 (by norm_num)) (imul_nx (-4770929/1000000000) (4770929/1000000000) pt203.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-561116831/625000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-8930296553/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-1125010341/2500000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-4404559583/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-3283350273/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-3225141171/10000000000) := imul_px (-3283350273/10000000000) (-3225141171/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (-20571713/125000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-1590689219/10000000000) := imul_px (-20571713/125000000) (-1590689219/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (-118966391/2000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-382355877/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (548210863/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (18732989/250000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (5398783/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (1368723/4194304) := rpow_mid 6 (by norm_num) rp207 rp208 h1 h2
  have hx6r : (12794954369750871061/512000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (4096320498551214059/163840000000000000) := imul_nn (12794954369750871061/512000000000000000) (4096320498551214059/163840000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (100607/16384) (100801/16384) hx6r (by norm_num)
  have hd6 := dtrig _ (3147/512) (97/16384) (by norm_num) hx6
  have hc6r : (4949233997/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9914777763/10000000000) := cos_encl2 _ (3147/512) (isub (4949233997/5000000000) (9914777763/10000000000) (imul_nn (9906536067/10000000000) (990670969/1000000000) pt206.1 hd6.1 (by norm_num)) (imul_nx (-8068073/10000000000) (8068073/10000000000) pt206.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-568563/4000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-260816009/2000000000) := sin_encl2 _ (3147/512) (iadd (-568563/4000000) (-260816009/2000000000) (imul_py (-272551143/2000000000) (-136273183/1000000000) pt206.2 hd6.1 (by norm_num)) (imul_px (-11730357/2000000000) (11730357/2000000000) pt206.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (4949233997/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (9914777763/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-568563/4000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-260816009/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (1592626593/5000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (1617739721/5000000000) := imul_nn (1592626593/5000000000) (1617739721/5000000000) hp6 hc6 (by norm_num)
  have hi6 : (-231923239/5000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-419643233/10000000000) := imul_px (-231923239/5000000000) (-419643233/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (2590421231/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (570624713/2000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (16872877/2000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (329676327/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (4897011/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (4972031/16777216) := rpow_mid 7 (by norm_num) rp210 rp211 h1 h2
  have hx7r : (13895744374397320439/512000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (5560924728465366981/204800000000000000) := imul_nn (13895744374397320439/512000000000000000) (5560924728465366981/204800000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (2104625/1048576) (2118351/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (1031/512) (6863/1048576) (by norm_num) hx7
  have hc7r : (-543066221/1250000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2113082797/5000000000) := cos_encl2 _ (1031/512) (isub (-543066221/1250000000) (-2113082797/5000000000) (imul_py (-535674197/1250000000) (-2142650893/5000000000) pt209.1 hd7.1 (by norm_num)) (imul_px (-924003/156250000) (924003/156250000) pt209.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (4503494717/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (9063279337/10000000000) := sin_encl2 _ (1031/512) (iadd (4503494717/5000000000) (9063279337/10000000000) (imul_nn (4517518811/5000000000) (9035231149/10000000000) pt209.2 hd7.1 (by norm_num)) (imul_nx (-7012047/2500000000) (7012047/2500000000) pt209.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-543066221/1250000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-2113082797/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (4503494717/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (9063279337/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-1287528079/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-616776329/5000000000) := imul_px (-1287528079/10000000000) (-616776329/5000000000) hp7 hc7 (by norm_num)
  have hi7 : (1314500759/5000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (537191699/2000000000) := imul_nn (1314500759/5000000000) (537191699/2000000000) hp7 hs7 (by norm_num)
  have hS7 : (40715411/312500000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (1619570907/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (2713365903/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (1507817411/5000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (4500213/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (4573923/16777216) := rpow_mid 8 (by norm_num) rp213 rp214 h1 h2
  have hx8r : (14849292049129032041/512000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (23770096262952390337/819200000000000000) := imul_nn (14849292049129032041/512000000000000000) (23770096262952390337/819200000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (1014349/262144) (1018035/262144) hx8r (by norm_num)
  have hd8 := dtrig _ (7939/2048) (1843/262144) (by norm_num) hx8
  have hc8r : (-7466303427/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1474368463/2000000000) := cos_encl2 _ (7939/2048) (isub (-7466303427/10000000000) (-1474368463/2000000000) (imul_py (-148383291/200000000) (-927372649/1250000000) pt212.1 hd8.1 (by norm_num)) (imul_nx (-47138877/10000000000) (47138877/10000000000) pt212.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-675708371/1000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3326298661/5000000000) := sin_encl2 _ (7939/2048) (iadd (-675708371/1000000000) (-3326298661/5000000000) (imul_py (-6704923369/10000000000) (-6704757663/10000000000) pt212.2 hd8.1 (by norm_num)) (imul_nx (-52160341/10000000000) (52160341/10000000000) pt212.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-7466303427/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-1474368463/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-675708371/1000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-3326298661/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-12721977/62500000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-988687891/5000000000) := imul_px (-12721977/62500000) (-988687891/5000000000) hp8 hc8 (by norm_num)
  have hi8 : (-1842163837/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-178445011/1000000000) := imul_px (-1842163837/10000000000) (-178445011/1000000000) hp8 hs8 (by norm_num)
  have hS8 : (-11447237/156250000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-2862439/80000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (435601033/5000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (153898089/1250000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (2088493/8388608) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (132791/524288) := rpow_mid 9 (by norm_num) rp216 rp217 h1 h2
  have hx9r : (3922595176687815761/128000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (25116474143540515841/819200000000000000) := imul_nn (3922595176687815761/128000000000000000) (25116474143540515841/819200000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (5780307/1048576) (5796013/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (11305/2048) (7853/1048576) (by norm_num) hx9
  have hc9r : (7174545121/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (3639140221/5000000000) := cos_encl2 _ (11305/2048) (isub (7174545121/10000000000) (3639140221/5000000000) (imul_nn (144526229/200000000) (7226514113/10000000000) pt215.1 hd9.1 (by norm_num)) (imul_nx (-51766329/10000000000) (51766329/10000000000) pt215.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-6966247417/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6857811887/10000000000) := sin_encl2 _ (11305/2048) (iadd (-6966247417/10000000000) (-6857811887/10000000000) (imul_py (-276485063/400000000) (-6911932729/10000000000) pt215.2 hd9.1 (by norm_num)) (imul_px (-27060421/5000000000) (27060421/5000000000) pt215.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (7174545121/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (3639140221/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-6966247417/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-6857811887/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (446557619/2500000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (460858411/2500000000) := imul_nn (446557619/2500000000) (460858411/2500000000) hp9 hc9 (by norm_num)
  have hi9 : (-352880463/2000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-170737411/1000000000) := imul_px (-352880463/2000000000) (-170737411/1000000000) hp9 hs9 (by norm_num)
  have hS9 : (263401827/2500000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (1485628769/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-893200249/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-238094699/5000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (3907573/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (3978507/16777216) := rpow_mid 10 (by norm_num) rp219 rp220 h1 h2
  have hx10r : (1644276014906379851/51200000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (13160425099012568139/409600000000000000) := imul_nn (1644276014906379851/51200000000000000) (13160425099012568139/409600000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (366391/524288) (374473/524288) hx10r (by norm_num)
  have hd10 := dtrig _ (1447/2048) (4041/524288) (by norm_num) hx10
  have hc10r : (3777921611/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (3828072921/5000000000) := cos_encl2 _ (1447/2048) (isub (3777921611/5000000000) (3828072921/5000000000) (imul_nn (7605881567/10000000000) (7606107497/10000000000) pt218.1 hd10.1 (by norm_num)) (imul_px (-10007669/2000000000) (10007669/2000000000) pt218.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (6433264363/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (818838351/1250000000) := sin_encl2 _ (1447/2048) (iadd (6433264363/10000000000) (818838351/1250000000) (imul_nn (3245944583/5000000000) (1298416401/2000000000) pt218.2 hd10.1 (by norm_num)) (imul_px (-58624803/10000000000) (58624803/10000000000) pt218.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (3777921611/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (3828072921/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (6433264363/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (818838351/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (1759827671/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (907779629/5000000000) := imul_nn (1759827671/10000000000) (907779629/5000000000) hp10 hc10 (by norm_num)
  have hi10 : (149836839/1000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (1553418213/10000000000) := imul_nn (149836839/1000000000) (1553418213/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (2813434979/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (3301188027/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (605168141/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (215445763/2000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (919715/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (3748433/16777216) := rpow_mid 11 (by norm_num) rp222 rp223 h1 h2
  have hx11r : (8561685071523238097/256000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (27410340863368375353/819200000000000000) := imul_nn (8561685071523238097/256000000000000000) (27410340863368375353/819200000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (2126671/1048576) (2143409/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (2085/1024) (8369/1048576) (by norm_num) hx11
  have hc11r : (-113964047/250000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4415765883/10000000000) := cos_encl2 _ (2085/1024) (isub (-113964047/250000000) (-4415765883/10000000000) (imul_py (-4487235343/10000000000) (-224354621/500000000) pt221.1 hd11.1 (by norm_num)) (imul_px (-71326537/10000000000) (71326537/10000000000) pt221.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (8900607657/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (4486260123/5000000000) := sin_encl2 _ (2085/1024) (iadd (8900607657/10000000000) (4486260123/5000000000) (imul_nn (8936421631/10000000000) (279272071/312500000) pt221.2 hd11.1 (by norm_num)) (imul_nx (-17906987/5000000000) (17906987/5000000000) pt221.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-113964047/250000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-4415765883/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (8900607657/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (4486260123/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-1018492209/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-968276529/10000000000) := imul_px (-1018492209/10000000000) (-968276529/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (975849911/5000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (50116913/250000000) := imul_nn (975849911/5000000000) (50116913/250000000) hp11 hs11 (by norm_num)
  have hS11 : (179494277/1000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (1166455749/5000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (2556867963/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (616381067/2000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (3481771/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (3550029/16777216) := rpow_mid 12 (by norm_num) rp225 rp226 h1 h2
  have hx12r : (17744718386129416883/512000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (28404967913736835883/819200000000000000) := imul_nn (17744718386129416883/512000000000000000) (28404967913736835883/819200000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (3399193/1048576) (3416551/1048576) hx12r (by norm_num)
  have hd12 := dtrig _ (13/4) (8679/1048576) (by norm_num) hx12
  have hc12r : (-9950252007/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4966000493/5000000000) := cos_encl2 _ (13/4) (isub (-9950252007/10000000000) (-4966000493/5000000000) (imul_py (-9941296761/10000000000) (-1242619529/1250000000) pt224.1 hd12.1 (by norm_num)) (imul_nx (-4477623/5000000000) (4477623/5000000000) pt224.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-1164234857/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-249907693/2500000000) := sin_encl2 _ (13/4) (iadd (-1164234857/10000000000) (-249907693/2500000000) (imul_py (-540975673/5000000000) (-1081914283/10000000000) pt224.2 hd12.1 (by norm_num)) (imul_nx (-82283511/10000000000) (82283511/10000000000) pt224.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-9950252007/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-4966000493/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-1164234857/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-249907693/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-2105455589/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-2061185419/10000000000) := imul_px (-2105455589/10000000000) (-2061185419/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (-246350021/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-207453097/10000000000) := imul_px (-246350021/10000000000) (-207453097/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (-310512819/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (271726079/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (1155258971/5000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (1437226119/5000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (827451/4194304) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (1688401/8388608) := rpow_mid 13 (by norm_num) rp228 rp229 h1 h2
  have hx13r : (18316303361626137459/512000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (2931993610515303733/81920000000000000) := imul_nn (18316303361626137459/512000000000000000) (2931993610515303733/81920000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (4569799/1048576) (4587833/1048576) hx13r (by norm_num)
  have hd13 := dtrig _ (8943/2048) (9017/1048576) (by norm_num) hx13
  have hc13r : (-433670349/1250000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-826856553/2500000000) := cos_encl2 _ (8943/2048) (isub (-433670349/1250000000) (-826856553/2500000000) (imul_py (-677691429/2000000000) (-3388331859/10000000000) pt227.1 hd13.1 (by norm_num)) (imul_nx (-80905647/10000000000) (80905647/10000000000) pt227.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-4718778917/5000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9378933373/10000000000) := sin_encl2 _ (8943/2048) (iadd (-4718778917/5000000000) (-9378933373/10000000000) (imul_py (-9408419537/10000000000) (-940807167/1000000000) pt227.2 hd13.1 (by norm_num)) (imul_nx (-29138297/10000000000) (29138297/10000000000) pt227.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-433670349/1250000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-826856553/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-4718778917/5000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-9378933373/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-174572337/2500000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-652488023/10000000000) := imul_px (-174572337/2500000000) (-652488023/10000000000) hp13 hc13 (by norm_num)
  have hi13 : (-59360199/312500000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-462568271/2500000000) := imul_px (-59360199/312500000) (-462568271/2500000000) hp13 hs13 (by norm_num)
  have hS13 : (-1008802167/10000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-47595243/1250000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (205495787/5000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (512089577/5000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (3158169/16777216) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (805991/4194304) := rpow_mid 14 (by norm_num) rp231 rp232 h1 h2
  have hx14r : (235568854884698239/6400000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (3770883041855279189/102400000000000000) := imul_nn (235568854884698239/6400000000000000) (3770883041855279189/102400000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (5653577/1048576) (5671863/1048576) hx14r (by norm_num)
  have hd14 := dtrig _ (2765/512) (9143/1048576) (by norm_num) hx14
  have hc14r : (125646927/200000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (6417306033/10000000000) := cos_encl2 _ (2765/512) (isub (125646927/200000000) (6417306033/10000000000) (imul_nn (793713187/1250000000) (6349946887/10000000000) pt230.1 hd14.1 (by norm_num)) (imul_nx (-33679573/5000000000) (33679573/5000000000) pt230.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-7780533027/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-383475167/500000000) := sin_encl2 _ (2765/512) (iadd (-7780533027/10000000000) (-383475167/500000000) (imul_py (-3862582509/5000000000) (-7724871349/10000000000) pt230.2 hd14.1 (by norm_num)) (imul_px (-55368009/10000000000) (55368009/10000000000) pt230.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (125646927/200000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (6417306033/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-7780533027/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-383475167/500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (7391241/62500000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (1233170249/10000000000) := imul_nn (7391241/62500000) (1233170249/10000000000) hp14 hc14 (by norm_num)
  have hi14 : (-29902647/200000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-144371913/1000000000) := imul_px (-29902647/200000000) (-144371913/1000000000) hp14 hs14 (by norm_num)
  have hS14 : (173796393/10000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (170481661/2000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-135517597/1250000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (-52442497/1250000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (755813/4194304) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (771975/4194304) := rpow_mid 15 (by norm_num) rp234 rp235 h1 h2
  have hx15r : (19338186486064176211/512000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (120920788471912429/3200000000000000) := imul_nn (19338186486064176211/512000000000000000) (120920788471912429/3200000000000000) hT hL15 (by norm_num)
  have hx15 := ared 6 (73963/1048576) (92949/1048576) hx15r (by norm_num)
  have hd15 := dtrig _ (163/2048) (9493/1048576) (by norm_num) hx15
  have hc15r : (9960737643/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1246942731/1250000000) := cos_encl2 _ (163/2048) (isub (9960737643/10000000000) (1246942731/1250000000) (imul_nn (9967935491/10000000000) (1246043/1250000) pt233.1 hd15.1 (by norm_num)) (imul_px (-899731/1250000000) (899731/1250000000) pt233.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (176195033/2500000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (885304143/10000000000) := sin_encl2 _ (163/2048) (iadd (176195033/2500000000) (885304143/10000000000) (imul_nn (397512923/5000000000) (795058429/10000000000) pt233.2 hd15.1 (by norm_num)) (imul_px (-45122857/5000000000) (45122857/5000000000) pt233.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (9960737643/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (1246942731/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (176195033/2500000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (885304143/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (1794923543/10000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (918015113/5000000000) := imul_nn (1794923543/10000000000) (918015113/5000000000) hp15 hc15 (by norm_num)
  have hi15 : (63500641/5000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (81471523/5000000000) := imul_nn (63500641/5000000000) (81471523/5000000000) hp15 hs15 (by norm_num)
  have hS15 : (30761249/156250000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (2688438531/10000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-478569747/5000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-25659693/1000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (2902267/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (2965823/16777216) := rpow_mid 16 (by norm_num) rp237 rp238 h1 h2
  have hx16r : (9899528032753785361/256000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (7923365420983291839/204800000000000000) := imul_nn (9899528032753785361/256000000000000000) (7923365420983291839/204800000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (127239/131072) (129657/131072) hx16r (by norm_num)
  have hd16 := dtrig _ (2007/2048) (1209/131072) (by norm_num) hx16
  have hc16r : (2746773573/5000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (5646991233/10000000000) := cos_encl2 _ (2007/2048) (isub (2746773573/5000000000) (5646991233/10000000000) (imul_nn (1114030141/2000000000) (2785193837/5000000000) pt236.1 hd16.1 (by norm_num)) (imul_px (-76603559/10000000000) (76603559/10000000000) pt236.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (515820669/625000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (8356245821/10000000000) := sin_encl2 _ (2007/2048) (iadd (515820669/625000000) (8356245821/10000000000) (imul_nn (1660902323/2000000000) (830486491/1000000000) pt236.2 hd16.1 (by norm_num)) (imul_px (-51380911/10000000000) (51380911/10000000000) pt236.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (2746773573/5000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (5646991233/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (515820669/625000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (8356245821/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (475160497/5000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (998257189/10000000000) := imul_nn (475160497/5000000000) (998257189/10000000000) hp16 hc16 (by norm_num)
  have hi16 : (1427697473/10000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (1477190617/10000000000) := imul_nn (1427697473/10000000000) (1477190617/10000000000) hp16 hs16 (by norm_num)
  have hS16 : (291904093/1000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (92167393/250000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (470557979/10000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (1220593687/10000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (2793033/16777216) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (1427775/8388608) := rpow_mid 17 (by norm_num) rp240 rp241 h1 h2
  have hx17r : (5057994122474681479/128000000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (32386461735916835841/819200000000000000) := imul_nn (5057994122474681479/128000000000000000) (32386461735916835841/819200000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (238055/131072) (240537/131072) hx17r (by norm_num)
  have hd17 := dtrig _ (3739/2048) (1241/131072) (by norm_num) hx17
  have hc17r : (-2612985009/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1214814183/5000000000) := cos_encl2 _ (3739/2048) (isub (-2612985009/10000000000) (-1214814183/5000000000) (imul_py (-504272639/2000000000) (-126062509/500000000) pt239.1 hd17.1 (by norm_num)) (imul_px (-45810907/5000000000) (45810907/5000000000) pt239.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (2413152763/2500000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (388031589/400000000) := sin_encl2 _ (3739/2048) (iadd (2413152763/2500000000) (388031589/400000000) (imul_nn (9676483517/10000000000) (483845863/500000000) pt239.2 hd17.1 (by norm_num)) (imul_nx (-4774493/2000000000) (4774493/2000000000) pt239.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (-2612985009/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-1214814183/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (2413152763/2500000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (388031589/400000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (-222370307/5000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-202239519/5000000000) := imul_px (-222370307/5000000000) (-202239519/5000000000) hp17 hc17 (by norm_num)
  have hi17 : (1606944871/10000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (412778409/2500000000) := imul_nn (1606944871/10000000000) (412778409/2500000000) hp17 hs17 (by norm_num)
  have hS17 : (618575079/2500000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (1641108341/5000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (41550057/200000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (2871707323/10000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have e1 := imul_py (-153853907/1250000000) (-908532147/10000000000) hM hS17 (by norm_num)
  have e2 := imul_nn (5795096817/2000000000) (40071394543/10000000000) hT hI17 (by norm_num)
  have e3 := icmul (-3780295219/5000000000) (-3438071823/5000000000) (((17:ℕ)):ℝ) (by positivity) hr17 (by norm_num)
  have hPR : (20184062391/10000000000) ≤ PRe 17 σ t ∧ PRe 17 σ t ≤ (41327/12800) := iadd (20184062391/10000000000) (41327/12800) (iadd (27744652829/10000000000) (9790715599/2500000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (34509723743/10000000000) (45799583609/10000000000) hT hS17 (by norm_num)
  have f2 := imul_py (-1076890247/10000000000) (-762833077/10000000000) hM hI17 (by norm_num)
  have f3 := icmul (27318062807/10000000000) (7017232953/2500000000) (((17:ℕ)):ℝ) (by positivity) hi17 (by norm_num)
  have hPI : (450226563/625000000) ≤ PIm 17 σ t ∧ PIm 17 σ t ≤ (19558411049/10000000000) := isub (450226563/625000000) (19558411049/10000000000) (isub (1763627841/500000000) (91555613/19531250) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (5/8) ≤ σ ∧ σ ≤ (81/128) := ⟨h1, h2⟩
  have h2s : (1/4) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (17/64) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (74259823/5000000000) (166777731/10000000000) hM hr17 (by norm_num)
  have u2 := imul_nn (280156087/125000000) (4607880853/2000000000) hT hi17 (by norm_num)
  have hY := iadd (11280503303/5000000000) (5801545499/2500000000) u1 u2 (by norm_num)
  have v1 := imul_px (-3102923559/5000000000) (-2820688291/5000000000) hT hr17 (by norm_num)
  have v2 := imul_py (-309583807/5000000000) (-590050069/10000000000) hM hi17 (by norm_num)
  have hYI := isub (-5615797049/10000000000) (-627776121/1250000000) v1 v2 (by norm_num)
  have hm := imul_py (-243/1024) (-235/1024) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-243684302047/1250000000) (-973778553009/5000000000) hm hsq (by norm_num)
  have hwi := imul_nn (17434082031/5000000000) (37064933777/10000000000) hT h2s (by norm_num)
  have g1 := imul_nx (78774602469/10000000000) (21675261223/2500000000) hw hr17 (by norm_num)
  have g2 := imul_nn (280156087/500000000) (3059920879/5000000000) hwi hi17 (by norm_num)
  have hZ := iadd (84377724209/10000000000) (1856417733/200000000) g1 g2 (by norm_num)
  have g3 := imul_px (-1648428141/10000000000) (-282068829/2000000000) hwi hr17 (by norm_num)
  have g4 := imul_py (-40235047399/1250000000) (-312961690249/10000000000) hw hi17 (by norm_num)
  have hZI := isub (77828315527/2500000000) (320470035047/10000000000) g3 g4 (by norm_num)
  have hPR2 : (1124323461/1250000000) ≤ PRe2 17 σ t ∧ PRe2 17 σ t ≤ (10730609897/5000000000) := PRe2_encl 17 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (5620387447/5000000000) ≤ PIm2 17 σ t ∧ PIm2 17 σ t ≤ (23937241119/10000000000) := PIm2_encl 17 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (1124323461/1250000000)^2 ≤ PRe2 17 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (5620387447/5000000000)^2 ≤ PIm2 17 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 17 σ t (5/8) (81/128) (57155/4096) (1427775/8388608) (1124323461/1250000000) (5620387447/5000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp17.2 hdR hdI (by norm_num)

end RB2_H_c98
end EM

#print axioms EM.RB2_H_c98.tile0
#print axioms EM.RB2_H_c98.tile1
#print axioms EM.RB2_H_c98.tile2
#print axioms EM.RB2_H_c98.tile3
#print axioms EM.RB2_H_c98.tile4
#print axioms EM.RB2_H_c98.tile5
#print axioms EM.RB2_H_c98.tile6
#print axioms EM.RB2_H_c98.tile7
#print axioms EM.RB2_H_c98.tile8
#print axioms EM.RB2_H_c98.tile9
