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

/-! ## DMSL rh_boxes: generic N-term Euler–Maclaurin box machinery (oracle/dmsl/rh_boxes.py) -/

noncomputable def rr (n : ℕ) (σ t : ℝ) : ℝ := (n:ℝ)^(-σ) * Real.cos (t * Real.log n)
noncomputable def ii (n : ℕ) (σ t : ℝ) : ℝ := (n:ℝ)^(-σ) * Real.sin (t * Real.log n)
noncomputable def SR (N : ℕ) (σ t : ℝ) : ℝ := ∑ k ∈ Finset.range N, rr (k+1) σ t
noncomputable def SI (N : ℕ) (σ t : ℝ) : ℝ := ∑ k ∈ Finset.range N, ii (k+1) σ t
noncomputable def PRe (N : ℕ) (σ t : ℝ) : ℝ := (σ-1) * SR N σ t + t * SI N σ t + (N:ℝ) * rr N σ t
noncomputable def PIm (N : ℕ) (σ t : ℝ) : ℝ := t * SR N σ t - (σ-1) * SI N σ t - (N:ℝ) * ii N σ t
def critN (N : ℕ) (σ t : ℝ) : Prop :=
  (σ^2+t^2)*((σ-1)^2+t^2)*((N:ℝ)^(-σ))^2 < σ^2*(PRe N σ t^2 + PIm N σ t^2)
def ZC (σ t : ℝ) : Prop := ∃ N : ℕ, 1 ≤ N ∧ critN N σ t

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

theorem zeta_ne_zero_crit (N : ℕ) (hN : 1 ≤ N) (s : ℂ) (h0 : 0 < s.re) (h1 : s ≠ 1)
    (hC : critN N s.re s.im) : riemannZeta s ≠ 0 := by
  apply zeta_ne_zero_of_main_gt N hN s h0 h1
  have hu : s - 1 ≠ 0 := sub_ne_zero.2 h1
  have hN0 : 0 < N := by omega
  have hNe : (N:ℂ) ≠ 0 := by exact_mod_cast hN0.ne'
  set S : ℂ := ∑ n ∈ Finset.range N, 1 / ((n : ℂ) + 1) ^ s with hS
  set P : ℂ := (s-1) * S + (N:ℂ) * (N:ℂ)^(-s) with hP
  have hX : S + (N : ℂ) ^ (1 - s) / (s - 1) = P / (s-1) := by
    rw [hP, Complex.cpow_sub _ _ hNe, Complex.cpow_one, Complex.cpow_neg]
    field_simp
  have hSre : S.re = SR N s.re s.im := by
    rw [hS, Complex.re_sum]; unfold SR; exact Finset.sum_congr rfl (fun k _ => term_re k s)
  have hSim : S.im = -SI N s.re s.im := by
    rw [hS, Complex.im_sum]; unfold SI; rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl (fun k _ => term_im k s)
  have hw := ncpow_eq N hN0 s
  have hPre : P.re = PRe N s.re s.im := by
    rw [hP, hw]
    simp only [Complex.add_re, Complex.mul_re, Complex.sub_re, Complex.sub_im, Complex.one_re,
      Complex.one_im, Complex.natCast_re, Complex.natCast_im, hSre, hSim]
    unfold PRe; ring
  have hPim : P.im = PIm N s.re s.im := by
    rw [hP, hw]
    simp only [Complex.add_im, Complex.mul_im, Complex.sub_re, Complex.sub_im, Complex.one_re,
      Complex.one_im, Complex.natCast_re, Complex.natCast_im, hSre, hSim]
    unfold PIm; ring
  rw [hX, norm_div]
  have hun : 0 < ‖s - 1‖ := norm_pos_iff.2 hu
  rw [div_lt_div_iff₀ h0 hun]
  apply lt_of_pow_lt_pow_left₀ 2 (by positivity)
  have hQ : ‖P‖^2 = PRe N s.re s.im ^2 + PIm N s.re s.im ^2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, hPre, hPim]; ring
  have hs2 : ‖s‖^2 = s.re^2 + s.im^2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  have hu2 : ‖s - 1‖^2 = (s.re-1)^2 + s.im^2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; simp; ring
  have : (‖s‖ * (N:ℝ) ^ (-s.re) * ‖s - 1‖)^2
      = (s.re^2 + s.im^2) * ((s.re-1)^2 + s.im^2) * ((N:ℝ)^(-s.re))^2 := by
    rw [mul_pow, mul_pow, hs2, hu2]; ring
  rw [this, mul_pow, hQ]
  unfold critN at hC
  linarith

theorem rr_neg (n : ℕ) (σ t : ℝ) : rr n σ (-t) = rr n σ t := by
  unfold rr; rw [neg_mul, Real.cos_neg]
theorem ii_neg (n : ℕ) (σ t : ℝ) : ii n σ (-t) = -ii n σ t := by
  unfold ii; rw [neg_mul, Real.sin_neg]; ring
theorem SR_neg (N : ℕ) (σ t : ℝ) : SR N σ (-t) = SR N σ t := by
  unfold SR; exact Finset.sum_congr rfl (fun k _ => rr_neg _ _ _)
theorem SI_neg (N : ℕ) (σ t : ℝ) : SI N σ (-t) = -SI N σ t := by
  unfold SI; rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl (fun k _ => ii_neg _ _ _)
theorem crit_neg {N : ℕ} {σ t : ℝ} (h : critN N σ t) : critN N σ (-t) := by
  unfold critN PRe PIm at *
  rw [SR_neg, SI_neg, rr_neg, ii_neg]
  exact lt_of_eq_of_lt (by ring) (lt_of_lt_of_eq h (by ring))

theorem zeta_of_ZC (s : ℂ) (h0 : 0 < s.re) (h1 : s.re < 1) (h : ZC s.re |s.im|) :
    riemannZeta s ≠ 0 := by
  obtain ⟨N, hN, hC⟩ := h
  have hs1 : s ≠ 1 := by rintro rfl; simp at h1
  apply zeta_ne_zero_crit N hN s h0 hs1
  rcases abs_cases s.im with ⟨he, _⟩ | ⟨he, _⟩
  · rw [he] at hC; exact hC
  · rw [he] at hC; have := crit_neg hC; rwa [neg_neg] at this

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

theorem crit_of_bounds (N : ℕ) (σ t a b t1 r1 dR dI : ℝ) (ha : 0 < a) (h1 : a ≤ σ) (h2 : σ ≤ b)
    (hb : b ≤ 1) (ht : 0 ≤ t) (ht1 : t ≤ t1) (hr : (N:ℝ)^(-σ) ≤ r1)
    (hR : dR^2 ≤ PRe N σ t ^ 2) (hI : dI^2 ≤ PIm N σ t ^ 2)
    (hnum : r1^2*((b^2+t1^2)*((1-a)^2+t1^2)) < a^2*(dR^2+dI^2)) : critN N σ t := by
  unfold critN
  have hr0 : 0 ≤ (N:ℝ)^(-σ) := by positivity
  have hrr : ((N:ℝ)^(-σ))^2 ≤ r1^2 := pow_le_pow_left₀ hr0 hr 2
  have hσ2 : σ^2 ≤ b^2 := pow_le_pow_left₀ (by linarith) h2 2
  have hτ2 : t^2 ≤ t1^2 := pow_le_pow_left₀ ht ht1 2
  have hs3 : (σ-1)^2 ≤ (1-a)^2 := by
    nlinarith [mul_nonneg (sub_nonneg.2 h1) (show (0:ℝ) ≤ 2 - a - σ by linarith)]
  have hA : (σ^2+t^2)*((σ-1)^2+t^2) ≤ (b^2+t1^2)*((1-a)^2+t1^2) :=
    mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
  have hL : (σ^2+t^2)*((σ-1)^2+t^2)*((N:ℝ)^(-σ))^2 ≤ r1^2*((b^2+t1^2)*((1-a)^2+t1^2)) := by
    calc _ ≤ ((b^2+t1^2)*((1-a)^2+t1^2)) * r1^2 := mul_le_mul hA hrr (by positivity) (by positivity)
      _ = _ := by ring
  have hσa : a^2 ≤ σ^2 := pow_le_pow_left₀ ha.le h1 2
  have hR2 : a^2*(dR^2+dI^2) ≤ σ^2*(PRe N σ t^2 + PIm N σ t^2) :=
    mul_le_mul hσa (by linarith) (by positivity) (by positivity)
  linarith

theorem logb1 : (0:ℝ) ≤ Real.log ((1:ℕ):ℝ) ∧ Real.log ((1:ℕ):ℝ) ≤ 0 := by simp

theorem Cp_eq (p : ℝ) : Cp p = 0 + p^0/1 - p^2/2 + p^4/24 - p^6/720 + p^8/40320 - p^10/3628800 + p^12/479001600 - p^14/87178291200 + p^16/20922789888000 - p^18/6402373705728000 + p^20/2432902008176640000 - p^22/1124000727777607680000 + p^24/620448401733239439360000 - p^26/403291461126605635584000000 + p^28/304888344611713860501504000000 - p^30/265252859812191058636308480000000 + p^32/263130836933693530167218012160000000 - p^34/295232799039604140847618609643520000000 + p^36/371993326789901217467999448150835200000000 - p^38/523022617466601111760007224100074291200000000 := by
  simp only [Cp, Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num [Nat.factorial]
  ring

theorem Sp_eq (p : ℝ) : Sp p = 0 + p^1/1 - p^3/6 + p^5/120 - p^7/5040 + p^9/362880 - p^11/39916800 + p^13/6227020800 - p^15/1307674368000 + p^17/355687428096000 - p^19/121645100408832000 + p^21/51090942171709440000 - p^23/25852016738884976640000 + p^25/15511210043330985984000000 - p^27/10888869450418352160768000000 + p^29/8841761993739701954543616000000 - p^31/8222838654177922817725562880000000 + p^33/8683317618811886495518194401280000000 - p^35/10333147966386144929666651337523200000000 + p^37/13763753091226345046315979581580902400000000 - p^39/20397882081197443358640281739902897356800000000 := by
  simp only [Sp, Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num [Nat.factorial]
  ring


namespace RB_T060
open EM

theorem logb2 : (346573590279507/500000000000000) ≤ Real.log (((2:ℕ)):ℝ) ∧ Real.log (((2:ℕ)):ℝ) ≤ (346573590280417/500000000000000) :=
  log_next 1 (by norm_num) 40 (0) (0) (346573590279507/500000000000000) (346573590280417/500000000000000) logb1.1 logb1.2
    (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])

theorem logb3 : (549306144333589/500000000000000) ≤ Real.log (((3:ℕ)):ℝ) ∧ Real.log (((3:ℕ)):ℝ) ≤ (1098612288668999/1000000000000000) :=
  log_next 2 (by norm_num) 40 (346573590279507/500000000000000) (346573590280417/500000000000000) (549306144333589/500000000000000) (1098612288668999/1000000000000000) logb2.1 logb2.2
    (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])

theorem logb4 : (693147180559479/500000000000000) ≤ Real.log (((4:ℕ)):ℝ) ∧ Real.log (((4:ℕ)):ℝ) ≤ (69314718056039/50000000000000) :=
  log_next 3 (by norm_num) 40 (549306144333589/500000000000000) (1098612288668999/1000000000000000) (693147180559479/500000000000000) (69314718056039/50000000000000) logb3.1 logb3.2
    (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])

theorem pt0 : ((9996651597/10000000000) ≤ Real.cos (53/2048) ∧ Real.cos (53/2048) ≤ (4998325799/5000000000)) ∧ ((258760177/10000000000) ≤ Real.sin (53/2048) ∧ Real.sin (53/2048) ≤ (129380089/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp1 : (2840079/4194304) ≤ (((2:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 2 (by norm_num) (9/16) 9 16 (2840079/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp2 : (((2:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (5931643/8388608) :=
  rpow_hi 2 (by norm_num) (1/2) 8 16 (5931643/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp3 : (2719669/4194304) ≤ (((2:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 2 (by norm_num) (5/8) 10 16 (2719669/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp4 : (((2:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (11360321/16777216) :=
  rpow_hi 2 (by norm_num) (9/16) 9 16 (11360321/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt5 : ((498474897/500000000) ≤ Real.cos (5/64) ∧ Real.cos (5/64) ≤ (9969497941/10000000000)) ∧ ((780455513/10000000000) ≤ Real.sin (5/64) ∧ Real.sin (5/64) ≤ (390227757/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt6 : ((4993304317/5000000000) ≤ Real.cos (53/1024) ∧ Real.cos (53/1024) ≤ (1997321727/2000000000)) ∧ ((129336767/2500000000) ≤ Real.sin (53/1024) ∧ Real.sin (53/1024) ≤ (517347069/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp7 : (4987895/8388608) ≤ (((2:ℕ)):ℝ)^(-((3/4):ℝ)) :=
  rpow_lo 2 (by norm_num) (3/4) 6 8 (4987895/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp8 : (((2:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (10878681/16777216) :=
  rpow_hi 2 (by norm_num) (5/8) 5 8 (10878681/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt9 : ((309867837/312500000) ≤ Real.cos (133/1024) ∧ Real.cos (133/1024) ≤ (1983154157/2000000000)) ∧ ((129517943/1000000000) ≤ Real.sin (133/1024) ∧ Real.sin (133/1024) ≤ (1295179431/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt10 : ((9834603263/10000000000) ≤ Real.cos (373/2048) ∧ Real.cos (373/2048) ≤ (38416419/39062500)) ∧ ((1811236771/10000000000) ≤ Real.sin (373/2048) ∧ Real.sin (373/2048) ≤ (452809193/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt11 : ((9586506067/10000000000) ≤ Real.cos (591/2048) ∧ Real.cos (591/2048) ≤ (2396626517/2500000000)) ∧ ((2845856887/10000000000) ≤ Real.sin (591/2048) ∧ Real.sin (591/2048) ≤ (355732111/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp12 : (9043553/16777216) ≤ (((3:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 3 (by norm_num) (9/16) 9 16 (9043553/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp13 : (((3:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (9686333/16777216) :=
  rpow_hi 3 (by norm_num) (1/2) 8 16 (9686333/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt14 : ((9878936499/10000000000) ≤ Real.cos (319/2048) ∧ Real.cos (319/2048) ≤ (19757873/20000000)) ∧ ((1551326413/10000000000) ≤ Real.sin (319/2048) ∧ Real.sin (319/2048) ≤ (775663207/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt15 : ((9945964671/10000000000) ≤ Real.cos (213/2048) ∧ Real.cos (213/2048) ≤ (77702849/78125000)) ∧ ((1038165091/10000000000) ≤ Real.sin (213/2048) ∧ Real.sin (213/2048) ≤ (259541273/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp16 : (4194303/8388608) ≤ (((2:ℕ)):ℝ)^(-((1):ℝ)) :=
  rpow_lo 2 (by norm_num) (1) 4 4 (4194303/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp17 : (((2:ℕ)):ℝ)^(-((3/4):ℝ)) ≤ (9975795/16777216) :=
  rpow_hi 2 (by norm_num) (3/4) 3 4 (9975795/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt18 : ((4878718827/5000000000) ≤ Real.cos (113/512) ∧ Real.cos (113/512) ≤ (1951487531/2000000000)) ∧ ((2189157469/10000000000) ≤ Real.sin (113/512) ∧ Real.sin (113/512) ≤ (218915747/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt19 : ((2424082697/2500000000) ≤ Real.cos (253/1024) ∧ Real.cos (253/1024) ≤ (9696330789/10000000000)) ∧ ((2445642909/10000000000) ≤ Real.sin (253/1024) ∧ Real.sin (253/1024) ≤ (244564291/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt20 : ((1155373723/1250000000) ≤ Real.cos (401/1024) ∧ Real.cos (401/1024) ≤ (1848597957/2000000000)) ∧ ((763338453/2000000000) ≤ Real.sin (401/1024) ∧ Real.sin (401/1024) ≤ (1908346133/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt21 : ((9727729583/10000000000) ≤ Real.cos (479/2048) ∧ Real.cos (479/2048) ≤ (607983099/625000000)) ∧ ((1158800797/5000000000) ≤ Real.sin (479/2048) ∧ Real.sin (479/2048) ≤ (463520319/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt22 : ((9629800567/10000000000) ≤ Real.cos (559/2048) ∧ Real.cos (559/2048) ≤ (1203725071/1250000000)) ∧ ((2695726437/10000000000) ≤ Real.sin (559/2048) ∧ Real.sin (559/2048) ≤ (1347863219/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt23 : ((1134839511/1250000000) ≤ Real.cos (443/1024) ∧ Real.cos (443/1024) ≤ (9078716089/10000000000)) ∧ ((4192483057/10000000000) ≤ Real.sin (443/1024) ∧ Real.sin (443/1024) ≤ (2096241529/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt24 : ((4778410729/5000000000) ≤ Real.cos (153/512) ∧ Real.cos (153/512) ≤ (9556821459/10000000000)) ∧ ((294400469/1000000000) ≤ Real.sin (153/512) ∧ Real.sin (153/512) ≤ (2944004691/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp25 : (11609075/16777216) ≤ (((2:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 2 (by norm_num) (17/32) 17 32 (11609075/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp26 : (((2:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (5931643/8388608) :=
  rpow_hi 2 (by norm_num) (1/2) 16 32 (5931643/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt27 : ((8899171577/10000000000) ≤ Real.cos (485/1024) ∧ Real.cos (485/1024) ≤ (4449585789/5000000000)) ∧ ((2280610951/5000000000) ≤ Real.sin (485/1024) ∧ Real.sin (485/1024) ≤ (4561221903/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp28 : (146241/262144) ≤ (((3:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 3 (by norm_num) (17/32) 17 32 (146241/262144) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp29 : (((3:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (9686333/16777216) :=
  rpow_hi 3 (by norm_num) (1/2) 16 32 (9686333/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp30 : (2840079/4194304) ≤ (((2:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 2 (by norm_num) (9/16) 18 32 (2840079/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp31 : (((2:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (1451135/2097152) :=
  rpow_hi 2 (by norm_num) (17/32) 17 32 (1451135/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt32 : ((9593425383/10000000000) ≤ Real.cos (293/1024) ∧ Real.cos (293/1024) ≤ (1199178173/1250000000)) ∧ ((2822443873/10000000000) ≤ Real.sin (293/1024) ∧ Real.sin (293/1024) ≤ (1411221937/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt33 : ((302015689/312500000) ≤ Real.cos (133/512) ∧ Real.cos (133/512) ≤ (9664502049/10000000000)) ∧ ((2568540471/10000000000) ≤ Real.sin (133/512) ∧ Real.sin (133/512) ≤ (321067559/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt34 : ((2369360583/2500000000) ≤ Real.cos (665/2048) ∧ Real.cos (665/2048) ≤ (9477442333/10000000000)) ∧ ((3190311401/10000000000) ≤ Real.sin (665/2048) ∧ Real.sin (665/2048) ≤ (1595155701/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt35 : ((4351126877/5000000000) ≤ Real.cos (1055/2048) ∧ Real.cos (1055/2048) ≤ (1740450751/2000000000)) ∧ ((4926538297/10000000000) ≤ Real.sin (1055/2048) ∧ Real.sin (1055/2048) ≤ (2463269149/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt36 : ((2347509559/2500000000) ≤ Real.cos (719/2048) ∧ Real.cos (719/2048) ≤ (9390038237/10000000000)) ∧ ((859766753/2500000000) ≤ Real.sin (719/2048) ∧ Real.sin (719/2048) ≤ (3439067013/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt37 : ((4246463281/5000000000) ≤ Real.cos (1139/2048) ∧ Real.cos (1139/2048) ≤ (8492926563/10000000000)) ∧ ((211168931/400000000) ≤ Real.sin (1139/2048) ∧ Real.sin (1139/2048) ≤ (1319805819/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt38 : ((9434560169/10000000000) ≤ Real.cos (173/512) ∧ Real.cos (173/512) ≤ (943456017/1000000000)) ∧ ((662995457/2000000000) ≤ Real.sin (173/512) ∧ Real.sin (173/512) ≤ (1657488643/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt39 : ((8599398421/10000000000) ≤ Real.cos (1097/2048) ∧ Real.cos (1097/2048) ≤ (4299699211/5000000000)) ∧ ((1020790807/2000000000) ≤ Real.sin (1097/2048) ∧ Real.sin (1097/2048) ≤ (1275988509/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp40 : (8443431/16777216) ≤ (((3:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 3 (by norm_num) (5/8) 10 16 (8443431/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp41 : (((3:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (4521779/8388608) :=
  rpow_hi 3 (by norm_num) (9/16) 9 16 (4521779/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt42 : ((1859580943/2000000000) ≤ Real.cos (193/512) ∧ Real.cos (193/512) ≤ (2324476179/2500000000)) ∧ ((368089227/1000000000) ≤ Real.sin (193/512) ∧ Real.sin (193/512) ≤ (3680892271/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt43 : ((8269313881/10000000000) ≤ Real.cos (1223/2048) ∧ Real.cos (1223/2048) ≤ (4134656941/5000000000)) ∧ ((5623028359/10000000000) ≤ Real.sin (1223/2048) ∧ Real.sin (1223/2048) ≤ (140575709/250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp44 : (9043553/16777216) ≤ (((3:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 3 (by norm_num) (9/16) 18 32 (9043553/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp45 : (((3:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (9359429/16777216) :=
  rpow_hi 3 (by norm_num) (17/32) 17 32 (9359429/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt46 : ((9199544569/10000000000) ≤ Real.cos (825/2048) ∧ Real.cos (825/2048) ≤ (919954457/1000000000)) ∧ ((1960126253/5000000000) ≤ Real.sin (825/2048) ∧ Real.sin (825/2048) ≤ (3920252507/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt47 : ((2007220501/2500000000) ≤ Real.cos (327/512) ∧ Real.cos (327/512) ≤ (1605776401/2000000000)) ∧ ((1192259263/2000000000) ≤ Real.sin (327/512) ∧ Real.sin (327/512) ≤ (1490324079/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt48 : ((865790507/1250000000) ≤ Real.cos (825/1024) ∧ Real.cos (825/1024) ≤ (6926324057/10000000000)) ∧ ((1803226883/2500000000) ≤ Real.sin (825/1024) ∧ Real.sin (825/1024) ≤ (7212907533/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp49 : (2008239/4194304) ≤ (((4:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 4 (by norm_num) (17/32) 17 32 (2008239/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp50 : (((4:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (4194305/8388608) :=
  rpow_hi 4 (by norm_num) (1/2) 16 32 (4194305/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt51 : ((9248570723/10000000000) ≤ Real.cos (799/2048) ∧ Real.cos (799/2048) ≤ (2312142681/2500000000)) ∧ ((3803148639/10000000000) ≤ Real.sin (799/2048) ∧ Real.sin (799/2048) ≤ (23769679/62500000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp52 : (651091/1048576) ≤ (((2:ℕ)):ℝ)^(-((11/16):ℝ)) :=
  rpow_lo 2 (by norm_num) (11/16) 11 16 (651091/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp53 : (((2:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (10878681/16777216) :=
  rpow_hi 2 (by norm_num) (5/8) 10 16 (10878681/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp54 : (4987895/8388608) ≤ (((2:ℕ)):ℝ)^(-((3/4):ℝ)) :=
  rpow_lo 2 (by norm_num) (3/4) 12 16 (4987895/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp55 : (((2:ℕ)):ℝ)^(-((11/16):ℝ)) ≤ (10417461/16777216) :=
  rpow_hi 2 (by norm_num) (11/16) 11 16 (10417461/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt56 : ((292050709/312500000) ≤ Real.cos (745/2048) ∧ Real.cos (745/2048) ≤ (9345622689/10000000000)) ∧ ((222374759/625000000) ≤ Real.sin (745/2048) ∧ Real.sin (745/2048) ≤ (711599229/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

set_option maxHeartbeats 4000000 in
theorem bx0 (σ t : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (9/16)) (h3 : (0) ≤ t) (h4 : t ≤ (3/40)) : ZC σ t := by
  refine ⟨2, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (0) ≤ t ∧ t ≤ (3/40) := ⟨h3, h4⟩
  have hM : (-1/2) ≤ σ - 1 ∧ σ - 1 ≤ (-7/16) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2840079/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5931643/8388608) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2 : (-15/65536) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (3407/65536) := imul_nn (-15/65536) (3407/65536) hT hL2 (by norm_num)
  have hd2 := dtrig _ (53/2048) (1711/65536) (by norm_num) hx2
  have hc2 : (9986488999/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (5001703627/5000000000) := cos_encl2 _ (53/2048) (isub (9986488999/10000000000) (5001703627/5000000000) (imul_nn (1998648931/2000000000) (4998325799/5000000000) pt0.1 hd2.1 (by norm_num)) (imul_px (-844457/1250000000) (844457/1250000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (-2318473/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (6496883/125000000) := sin_encl2 _ (53/2048) (iadd (-2318473/10000000000) (6496883/125000000) (imul_nn (258671989/10000000000) (129380089/5000000000) pt0.2 hd2.1 (by norm_num)) (imul_px (-130495231/5000000000) (130495231/5000000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (270485093/400000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (1768369693/2500000000) := imul_nn (270485093/400000000) (1768369693/2500000000) hp2 hc2 (by norm_num)
  have hi2 : (-1639409/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (367519289/10000000000) := imul_px (-1639409/10000000000) (367519289/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (670485093/400000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (4268369693/2500000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-1639409/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (367519289/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have e1 := imul_py (-4268369693/5000000000) (-458339419/625000000) hM hS2 (by norm_num)
  have e2 := imul_px (-30739/2500000000) (27563947/10000000000) hT hI2 (by norm_num)
  have e3 := icmul (270485093/200000000) (1768369693/1250000000) (((2:ℕ)):ℝ) (by positivity) hr2 (by norm_num)
  have hPR : (1246848077/2500000000) ≤ PRe 2 σ t ∧ PRe 2 σ t ≤ (6841090787/10000000000) := iadd (1246848077/2500000000) (6841090787/10000000000) (iadd (-4268431171/5000000000) (-7305866757/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (0) (320127727/2500000000) hT hS2 (by norm_num)
  have f2 := imul_nx (-36751929/2000000000) (163941/2000000000) hM hI2 (by norm_num)
  have f3 := icmul (-1639409/5000000000) (367519289/5000000000) (((2:ℕ)):ℝ) (by positivity) hi2 (by norm_num)
  have hPI : (-735858283/10000000000) ≤ PIm 2 σ t ∧ PIm 2 σ t ≤ (1467549371/10000000000) := isub (-735858283/10000000000) (1467549371/10000000000) (isub (-163941/2000000000) (1464270553/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (1246848077/2500000000)^2 ≤ PRe 2 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (0)^2 ≤ PIm 2 σ t ^ 2 := sq_lo_zero
  exact crit_of_bounds 2 σ t (1/2) (9/16) (3/40) (5931643/8388608) (1246848077/2500000000) (0) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp2.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx1 (σ t : ℝ) (h1 : (9/16) ≤ σ) (h2 : σ ≤ (5/8)) (h3 : (0) ≤ t) (h4 : t ≤ (3/40)) : ZC σ t := by
  refine ⟨2, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (0) ≤ t ∧ t ≤ (3/40) := ⟨h3, h4⟩
  have hM : (-7/16) ≤ σ - 1 ∧ σ - 1 ≤ (-3/8) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2719669/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11360321/16777216) := rpow_mid 2 (by norm_num) rp3 rp4 h1 h2
  have hx2 : (-15/65536) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (3407/65536) := imul_nn (-15/65536) (3407/65536) hT hL2 (by norm_num)
  have hd2 := dtrig _ (53/2048) (1711/65536) (by norm_num) hx2
  have hc2 : (9986488999/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (5001703627/5000000000) := cos_encl2 _ (53/2048) (isub (9986488999/10000000000) (5001703627/5000000000) (imul_nn (1998648931/2000000000) (4998325799/5000000000) pt0.1 hd2.1 (by norm_num)) (imul_px (-844457/1250000000) (844457/1250000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (-2318473/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (6496883/125000000) := sin_encl2 _ (53/2048) (iadd (-2318473/10000000000) (6496883/125000000) (imul_nn (258671989/10000000000) (129380089/5000000000) pt0.2 hd2.1 (by norm_num)) (imul_px (-130495231/5000000000) (130495231/5000000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (6475435387/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (54188689/80000000) := imul_nn (6475435387/10000000000) (54188689/80000000) hp2 hc2 (by norm_num)
  have hi2 : (-1569903/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (351937659/10000000000) := imul_px (-1569903/10000000000) (351937659/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (16475435387/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (134188689/80000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-1569903/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (351937659/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have e1 := imul_py (-733844393/1000000000) (-617828827/1000000000) hM hS2 (by norm_num)
  have e2 := imul_px (-117743/10000000000) (1055813/400000000) hT hI2 (by norm_num)
  have e3 := icmul (6475435387/5000000000) (54188689/40000000) (((2:ℕ)):ℝ) (by positivity) hr2 (by norm_num)
  have hPR : (5612309101/10000000000) ≤ PRe 2 σ t ∧ PRe 2 σ t ≤ (1479055861/2000000000) := iadd (5612309101/10000000000) (1479055861/2000000000) (iadd (-7338561673/10000000000) (-1230378589/2000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (0) (15725237/125000000) hT hS2 (by norm_num)
  have f2 := imul_nx (-76986363/5000000000) (686833/10000000000) hM hI2 (by norm_num)
  have f3 := icmul (-1569903/5000000000) (351937659/5000000000) (((2:ℕ)):ℝ) (by positivity) hi2 (by norm_num)
  have hPI : (-704562151/10000000000) ≤ PIm 2 σ t ∧ PIm 2 σ t ≤ (353782873/2500000000) := isub (-704562151/10000000000) (353782873/2500000000) (isub (-686833/10000000000) (705995843/5000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (5612309101/10000000000)^2 ≤ PRe 2 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (0)^2 ≤ PIm 2 σ t ^ 2 := sq_lo_zero
  exact crit_of_bounds 2 σ t (9/16) (5/8) (3/40) (11360321/16777216) (5612309101/10000000000) (0) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp2.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx2 (σ t : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (9/16)) (h3 : (3/40) ≤ t) (h4 : t ≤ (3/20)) : ZC σ t := by
  refine ⟨2, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (3/40) ≤ t ∧ t ≤ (3/20) := ⟨h3, h4⟩
  have hM : (-1/2) ≤ σ - 1 ∧ σ - 1 ≤ (-7/16) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2840079/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5931643/8388608) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2 : (54511/1048576) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (109329/1048576) := imul_nn (54511/1048576) (109329/1048576) hT hL2 (by norm_num)
  have hd2 := dtrig _ (5/64) (27409/1048576) (by norm_num) hx2
  have hc2 : (4972845763/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (9989898471/10000000000) := cos_encl2 _ (5/64) (isub (4972845763/5000000000) (9989898471/10000000000) (imul_nn (1245761507/1250000000) (9969497941/10000000000) pt5.1 hd2.1 (by norm_num)) (imul_px (-2040053/1000000000) (2040053/1000000000) pt5.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (64949199/1250000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (1041050807/10000000000) := sin_encl2 _ (5/64) (iadd (64949199/1250000000) (1041050807/10000000000) (imul_nn (156037777/2000000000) (390227757/5000000000) pt5.2 hd2.1 (by norm_num)) (imul_px (-260595293/10000000000) (260595293/10000000000) pt5.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (673450223/1000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (3531963309/5000000000) := imul_nn (673450223/1000000000) (3531963309/5000000000) hp2 hc2 (by norm_num)
  have hi2 : (351831161/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (736134259/10000000000) := imul_nn (351831161/10000000000) (736134259/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (1673450223/1000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (8531963309/5000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (351831161/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (736134259/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have e1 := imul_py (-8531963309/10000000000) (-292853789/400000000) hM hS2 (by norm_num)
  have e2 := imul_nn (26387337/10000000000) (110420139/10000000000) hT hI2 (by norm_num)
  have e3 := icmul (673450223/500000000) (3531963309/2500000000) (((2:ℕ)):ℝ) (by positivity) hr2 (by norm_num)
  have hPR : (620428561/1250000000) ≤ PRe 2 σ t ∧ PRe 2 σ t ≤ (138338573/200000000) := iadd (620428561/1250000000) (138338573/200000000) (iadd (-2126393993/2500000000) (-3605462293/5000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (1255087667/10000000000) (2559588993/10000000000) hT hS2 (by norm_num)
  have f2 := imul_py (-36806713/1000000000) (-38481533/2500000000) hM hI2 (by norm_num)
  have f3 := icmul (351831161/5000000000) (736134259/5000000000) (((2:ℕ)):ℝ) (by positivity) hi2 (by norm_num)
  have hPI : (-63254719/10000000000) ≤ PIm 2 σ t ∧ PIm 2 σ t ≤ (2223993801/10000000000) := isub (-63254719/10000000000) (2223993801/10000000000) (isub (1409013799/10000000000) (2927656123/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (620428561/1250000000)^2 ≤ PRe 2 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (0)^2 ≤ PIm 2 σ t ^ 2 := sq_lo_zero
  exact crit_of_bounds 2 σ t (1/2) (9/16) (3/20) (5931643/8388608) (620428561/1250000000) (0) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp2.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx3 (σ t : ℝ) (h1 : (9/16) ≤ σ) (h2 : σ ≤ (5/8)) (h3 : (3/40) ≤ t) (h4 : t ≤ (3/20)) : ZC σ t := by
  refine ⟨2, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (3/40) ≤ t ∧ t ≤ (3/20) := ⟨h3, h4⟩
  have hM : (-7/16) ≤ σ - 1 ∧ σ - 1 ≤ (-3/8) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2719669/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11360321/16777216) := rpow_mid 2 (by norm_num) rp3 rp4 h1 h2
  have hx2 : (54511/1048576) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (109329/1048576) := imul_nn (54511/1048576) (109329/1048576) hT hL2 (by norm_num)
  have hd2 := dtrig _ (5/64) (27409/1048576) (by norm_num) hx2
  have hc2 : (4972845763/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (9989898471/10000000000) := cos_encl2 _ (5/64) (isub (4972845763/5000000000) (9989898471/10000000000) (imul_nn (1245761507/1250000000) (9969497941/10000000000) pt5.1 hd2.1 (by norm_num)) (imul_px (-2040053/1000000000) (2040053/1000000000) pt5.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (64949199/1250000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (1041050807/10000000000) := sin_encl2 _ (5/64) (iadd (64949199/1250000000) (1041050807/10000000000) (imul_nn (156037777/2000000000) (390227757/5000000000) pt5.2 hd2.1 (by norm_num)) (imul_px (-260595293/10000000000) (260595293/10000000000) pt5.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (3224490753/5000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (6764438951/10000000000) := imul_nn (3224490753/5000000000) (6764438951/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (168457339/5000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (140984909/2000000000) := imul_nn (168457339/5000000000) (140984909/2000000000) hp2 hs2 (by norm_num)
  have hS2 : (8224490753/5000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (16764438951/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (168457339/5000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (140984909/2000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have e1 := imul_py (-3667221021/5000000000) (-96380751/156250000) hM hS2 (by norm_num)
  have e2 := imul_nn (126343/50000000) (52869341/5000000000) hT hI2 (by norm_num)
  have e3 := icmul (3224490753/2500000000) (6764438951/5000000000) (((2:ℕ)):ℝ) (by positivity) hr2 (by norm_num)
  have hPR : (558878957/1000000000) ≤ PRe 2 σ t ∧ PRe 2 σ t ≤ (186656213/250000000) := iadd (558878957/1000000000) (186656213/250000000) (iadd (-3654586721/5000000000) (-3031314691/5000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (308418403/2500000000) (2514665843/10000000000) hT hS2 (by norm_num)
  have f2 := imul_py (-308404489/10000000000) (-31585751/2500000000) hM hI2 (by norm_num)
  have f3 := icmul (168457339/2500000000) (140984909/1000000000) (((2:ℕ)):ℝ) (by positivity) hi2 (by norm_num)
  have hPI : (-24916237/5000000000) ≤ PIm 2 σ t ∧ PIm 2 σ t ≤ (134327561/625000000) := isub (-24916237/5000000000) (134327561/625000000) (isub (170002077/1250000000) (705767583/2500000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (558878957/1000000000)^2 ≤ PRe 2 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (0)^2 ≤ PIm 2 σ t ^ 2 := sq_lo_zero
  exact crit_of_bounds 2 σ t (9/16) (5/8) (3/20) (11360321/16777216) (558878957/1000000000) (0) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp2.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx4 (σ t : ℝ) (h1 : (5/8) ≤ σ) (h2 : σ ≤ (3/4)) (h3 : (0) ≤ t) (h4 : t ≤ (3/20)) : ZC σ t := by
  refine ⟨2, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (0) ≤ t ∧ t ≤ (3/20) := ⟨h3, h4⟩
  have hM : (-3/8) ≤ σ - 1 ∧ σ - 1 ≤ (-1/4) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (4987895/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (10878681/16777216) := rpow_mid 2 (by norm_num) rp7 rp8 h1 h2
  have hx2 : (-479/1048576) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (109023/1048576) := imul_nn (-479/1048576) (109023/1048576) hT hL2 (by norm_num)
  have hd2 := dtrig _ (53/1024) (54751/1048576) (by norm_num) hx2
  have hc2 : (2486495493/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (10013621717/10000000000) := cos_encl2 _ (53/1024) (isub (2486495493/2500000000) (10013621717/10000000000) (imul_nn (4986497527/5000000000) (1997321727/2000000000) pt6.1 hd2.1 (by norm_num)) (imul_px (-13506541/5000000000) (13506541/5000000000) pt6.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (-4805171/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (1038794069/10000000000) := sin_encl2 _ (53/1024) (iadd (-4805171/10000000000) (1038794069/10000000000) (imul_nn (516641829/10000000000) (517347069/10000000000) pt6.2 hd2.1 (by norm_num)) (imul_px (-521447/10000000) (521447/10000000) pt6.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (739239361/1250000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (6493031759/10000000000) := imul_nn (739239361/1250000000) (6493031759/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (-3115769/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (168393691/2500000000) := imul_px (-3115769/10000000000) (168393691/2500000000) hp2 hs2 (by norm_num)
  have hS2 : (1989239361/1250000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (16493031759/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-3115769/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (168393691/2500000000) := SI_step 1 hI1 hi2 (by norm_num)
  have e1 := imul_py (-618488691/1000000000) (-1989239361/5000000000) hM hS2 (by norm_num)
  have e2 := imul_px (-233683/5000000000) (20207243/2000000000) hT hI2 (by norm_num)
  have e3 := icmul (739239361/625000000) (6493031759/5000000000) (((2:ℕ)):ℝ) (by positivity) hr2 (by norm_num)
  have hPR : (11284951/20000000) ≤ PRe 2 σ t ∧ PRe 2 σ t ≤ (9108621011/10000000000) := iadd (11284951/20000000) (9108621011/10000000000) (iadd (-1546338569/2500000000) (-3877442507/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (0) (618488691/2500000000) hT hS2 (by norm_num)
  have f2 := imul_nx (-252590537/10000000000) (584207/5000000000) hM hI2 (by norm_num)
  have f3 := icmul (-3115769/5000000000) (168393691/1250000000) (((2:ℕ)):ℝ) (by positivity) hi2 (by norm_num)
  have hPI : (-674158971/5000000000) ≤ PIm 2 σ t ∧ PIm 2 σ t ≤ (2732776839/10000000000) := isub (-674158971/5000000000) (2732776839/10000000000) (isub (-584207/5000000000) (2726545301/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (11284951/20000000)^2 ≤ PRe 2 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (0)^2 ≤ PIm 2 σ t ^ 2 := sq_lo_zero
  exact crit_of_bounds 2 σ t (5/8) (3/4) (3/20) (10878681/16777216) (11284951/20000000) (0) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp2.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx5 (σ t : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (9/16)) (h3 : (3/20) ≤ t) (h4 : t ≤ (9/40)) : ZC σ t := by
  refine ⟨2, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (3/20) ≤ t ∧ t ≤ (9/40) := ⟨h3, h4⟩
  have hM : (-1/2) ≤ σ - 1 ∧ σ - 1 ≤ (-7/16) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2840079/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5931643/8388608) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2 : (54425/524288) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (81767/524288) := imul_nn (54425/524288) (81767/524288) hT hL2 (by norm_num)
  have hd2 := dtrig _ (133/1024) (13671/524288) (by norm_num) hx2
  have hc2 : (30870711/31250000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (497477153/500000000) := cos_encl2 _ (133/1024) (isub (30870711/31250000) (497477153/500000000) (imul_nn (1982479959/2000000000) (1983154157/2000000000) pt9.1 hd2.1 (by norm_num)) (imul_px (-1350891/400000000) (1350891/400000000) pt9.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (32380681/312500000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (388434189/2500000000) := sin_encl2 _ (133/1024) (iadd (32380681/312500000) (388434189/2500000000) (imul_nn (1294739117/10000000000) (1295179431/10000000000) pt9.2 hd2.1 (by norm_num)) (imul_px (-10342293/400000000) (10342293/400000000) pt9.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (6689091341/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (7035391027/10000000000) := imul_nn (6689091341/10000000000) (7035391027/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (701627289/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (137332257/1250000000) := imul_nn (701627289/10000000000) (137332257/1250000000) hp2 hs2 (by norm_num)
  have hS2 : (16689091341/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (17035391027/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (701627289/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (137332257/1250000000) := SI_step 1 hI1 hi2 (by norm_num)
  have e1 := imul_py (-4258847757/5000000000) (-7301477461/10000000000) hM hS2 (by norm_num)
  have e2 := imul_nn (105244093/10000000000) (247198063/10000000000) hT hI2 (by norm_num)
  have e3 := icmul (6689091341/5000000000) (7035391027/5000000000) (((2:ℕ)):ℝ) (by positivity) hr2 (by norm_num)
  have hPR : (4965731261/10000000000) ≤ PRe 2 σ t ∧ PRe 2 σ t ≤ (54816427/78125000) := iadd (4965731261/10000000000) (54816427/78125000) (iadd (-8412451421/10000000000) (-3527139699/5000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (2503363701/10000000000) (1916481491/5000000000) hT hS2 (by norm_num)
  have f2 := imul_py (-137332257/2500000000) (-153480969/5000000000) hM hI2 (by norm_num)
  have f3 := icmul (701627289/5000000000) (137332257/625000000) (((2:ℕ)):ℝ) (by positivity) hi2 (by norm_num)
  have hPI : (613009527/10000000000) ≤ PIm 2 σ t ∧ PIm 2 σ t ≤ (372379679/1250000000) := isub (613009527/10000000000) (372379679/1250000000) (isub (2810325639/10000000000) (438229201/1000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (4965731261/10000000000)^2 ≤ PRe 2 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (613009527/10000000000)^2 ≤ PIm 2 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 2 σ t (1/2) (9/16) (9/40) (5931643/8388608) (4965731261/10000000000) (613009527/10000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp2.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx6 (σ t : ℝ) (h1 : (9/16) ≤ σ) (h2 : σ ≤ (5/8)) (h3 : (3/20) ≤ t) (h4 : t ≤ (9/40)) : ZC σ t := by
  refine ⟨2, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (3/20) ≤ t ∧ t ≤ (9/40) := ⟨h3, h4⟩
  have hM : (-7/16) ≤ σ - 1 ∧ σ - 1 ≤ (-3/8) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2719669/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11360321/16777216) := rpow_mid 2 (by norm_num) rp3 rp4 h1 h2
  have hx2 : (54425/524288) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (81767/524288) := imul_nn (54425/524288) (81767/524288) hT hL2 (by norm_num)
  have hd2 := dtrig _ (133/1024) (13671/524288) (by norm_num) hx2
  have hc2 : (30870711/31250000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (497477153/500000000) := cos_encl2 _ (133/1024) (isub (30870711/31250000) (497477153/500000000) (imul_nn (1982479959/2000000000) (1983154157/2000000000) pt9.1 hd2.1 (by norm_num)) (imul_px (-1350891/400000000) (1350891/400000000) pt9.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (32380681/312500000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (388434189/2500000000) := sin_encl2 _ (133/1024) (iadd (32380681/312500000) (388434189/2500000000) (imul_nn (1294739117/10000000000) (1295179431/10000000000) pt9.2 hd2.1 (by norm_num)) (imul_px (-10342293/400000000) (10342293/400000000) pt9.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (400343493/625000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (842139147/1250000000) := imul_nn (400343493/625000000) (842139147/1250000000) hp2 hc2 (by norm_num)
  have hi2 : (335940301/5000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (131509813/1250000000) := imul_nn (335940301/5000000000) (131509813/1250000000) hp2 hs2 (by norm_num)
  have hS2 : (1025343493/625000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (2092139147/1250000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (335940301/5000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (131509813/1250000000) := SI_step 1 hI1 hi2 (by norm_num)
  have e1 := imul_py (-1464497403/2000000000) (-3076030479/5000000000) hM hS2 (by norm_num)
  have e2 := imul_nn (10078209/1000000000) (7397427/312500000) hT hI2 (by norm_num)
  have e3 := icmul (400343493/312500000) (842139147/625000000) (((2:ℕ)):ℝ) (by positivity) hr2 (by norm_num)
  have hPR : (5589286851/10000000000) ≤ PRe 2 σ t ∧ PRe 2 σ t ≤ (3779441529/5000000000) := iadd (5589286851/10000000000) (3779441529/5000000000) (iadd (-288868197/400000000) (-2957671647/5000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (2460824383/10000000000) (753170093/2000000000) hT hS2 (by norm_num)
  have f2 := imul_py (-230142173/5000000000) (-10078209/400000000) hM hI2 (by norm_num)
  have f3 := icmul (335940301/2500000000) (131509813/625000000) (((2:ℕ)):ℝ) (by positivity) hi2 (by norm_num)
  have hPI : (3043113/50000000) ≤ PIm 2 σ t ∧ PIm 2 σ t ≤ (2882373607/10000000000) := isub (3043113/50000000) (2882373607/10000000000) (isub (339097451/1250000000) (4226134811/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (5589286851/10000000000)^2 ≤ PRe 2 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (3043113/50000000)^2 ≤ PIm 2 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 2 σ t (9/16) (5/8) (9/40) (11360321/16777216) (5589286851/10000000000) (3043113/50000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp2.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx7 (σ t : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (9/16)) (h3 : (9/40) ≤ t) (h4 : t ≤ (3/10)) : ZC σ t := by
  refine ⟨3, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (9/40) ≤ t ∧ t ≤ (3/10) := ⟨h3, h4⟩
  have hM : (-1/2) ≤ σ - 1 ∧ σ - 1 ≤ (-7/16) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2840079/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5931643/8388608) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2 : (163533/1048576) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (218419/1048576) := imul_nn (163533/1048576) (218419/1048576) hT hL2 (by norm_num)
  have hd2 := dtrig _ (373/2048) (27443/1048576) (by norm_num) hx2
  have hc2 : (1956766401/2000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (9882006381/10000000000) := cos_encl2 _ (373/2048) (isub (1956766401/2000000000) (9882006381/10000000000) (imul_nn (4915617561/5000000000) (38416419/39062500) pt10.1 hd2.1 (by norm_num)) (imul_px (-47403117/10000000000) (47403117/10000000000) pt10.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (1553228329/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (258578113/1250000000) := sin_encl2 _ (373/2048) (iadd (1553228329/10000000000) (258578113/1250000000) (imul_nn (1810616461/10000000000) (452809193/2500000000) pt10.2 hd2.1 (by norm_num)) (imul_px (-64347033/2500000000) (64347033/2500000000) pt10.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (6624902681/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (1746908843/2500000000) := imul_nn (6624902681/10000000000) (1746908843/2500000000) hp2 hc2 (by norm_num)
  have hi2 : (105173377/1000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (1462739043/10000000000) := imul_nn (105173377/1000000000) (1462739043/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (16624902681/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (4246908843/2500000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (105173377/1000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (1462739043/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9043553/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9686333/16777216) := rpow_mid 3 (by norm_num) rp12 rp13 h1 h2
  have hx3 : (259195/1048576) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (345989/1048576) := imul_nn (259195/1048576) (345989/1048576) hT hL3 (by norm_num)
  have hd3 := dtrig _ (591/2048) (43397/1048576) (by norm_num) hx3
  have hc3 : (1892103117/2000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (9704286421/10000000000) := cos_encl2 _ (591/2048) (isub (1892103117/2000000000) (9704286421/10000000000) (imul_nn (4789147969/5000000000) (2396626517/2500000000) pt11.1 hd3.1 (by norm_num)) (imul_px (-117780353/10000000000) (117780353/10000000000) pt11.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (38229167/156250000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (1621304911/5000000000) := sin_encl2 _ (591/2048) (iadd (38229167/156250000) (1621304911/5000000000) (imul_nn (1421709811/5000000000) (355732111/1250000000) pt11.2 hd3.1 (by norm_num)) (imul_px (-198376467/5000000000) (198376467/5000000000) pt11.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (5099575167/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (5602774013/10000000000) := imul_nn (5099575167/10000000000) (5602774013/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (65942287/500000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (9360611/50000000) := imul_nn (65942287/500000000) (9360611/50000000) hp3 hs3 (by norm_num)
  have hS3 : (2715559731/1250000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (4518081877/2000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (237057951/1000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (3334861243/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have e1 := imul_py (-11295204693/10000000000) (-4752229529/5000000000) hM hS3 (by norm_num)
  have e2 := imul_nn (533380389/10000000000) (1000458373/10000000000) hT hI3 (by norm_num)
  have e3 := icmul (15298725501/10000000000) (16808322039/10000000000) (((3:ℕ)):ℝ) (by positivity) hr3 (by norm_num)
  have hPR : (4536901197/10000000000) ≤ PRe 3 σ t ∧ PRe 3 σ t ≤ (4152160677/5000000000) := iadd (4536901197/10000000000) (4152160677/5000000000) (iadd (-672614019/625000000) (-1700800137/2000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (977601503/2000000000) (6618284/9765625) hT hS3 (by norm_num)
  have f2 := imul_py (-833715311/5000000000) (-207425707/2000000000) hM hI3 (by norm_num)
  have f3 := icmul (197826861/500000000) (28081833/50000000) (((3:ℕ)):ℝ) (by positivity) hi3 (by norm_num)
  have hPI : (6175389/200000000) ≤ PIm 3 σ t ∧ PIm 3 σ t ≤ (2244008109/5000000000) := isub (6175389/200000000) (2244008109/5000000000) (isub (118502721/200000000) (4222276719/5000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (4536901197/10000000000)^2 ≤ PRe 3 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (6175389/200000000)^2 ≤ PIm 3 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 3 σ t (1/2) (9/16) (3/10) (9686333/16777216) (4536901197/10000000000) (6175389/200000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp3.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx8 (σ t : ℝ) (h1 : (9/16) ≤ σ) (h2 : σ ≤ (5/8)) (h3 : (9/40) ≤ t) (h4 : t ≤ (3/10)) : ZC σ t := by
  refine ⟨2, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (9/40) ≤ t ∧ t ≤ (3/10) := ⟨h3, h4⟩
  have hM : (-7/16) ≤ σ - 1 ∧ σ - 1 ≤ (-3/8) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2719669/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11360321/16777216) := rpow_mid 2 (by norm_num) rp3 rp4 h1 h2
  have hx2 : (163533/1048576) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (218419/1048576) := imul_nn (163533/1048576) (218419/1048576) hT hL2 (by norm_num)
  have hd2 := dtrig _ (373/2048) (27443/1048576) (by norm_num) hx2
  have hc2 : (1956766401/2000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (9882006381/10000000000) := cos_encl2 _ (373/2048) (isub (1956766401/2000000000) (9882006381/10000000000) (imul_nn (4915617561/5000000000) (38416419/39062500) pt10.1 hd2.1 (by norm_num)) (imul_px (-47403117/10000000000) (47403117/10000000000) pt10.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (1553228329/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (258578113/1250000000) := sin_encl2 _ (373/2048) (iadd (1553228329/10000000000) (258578113/1250000000) (imul_nn (1810616461/10000000000) (452809193/2500000000) pt10.2 hd2.1 (by norm_num)) (imul_px (-64347033/2500000000) (64347033/2500000000) pt10.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (6344028617/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (6691382207/10000000000) := imul_nn (6344028617/10000000000) (6691382207/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (25178593/250000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (1400723633/10000000000) := imul_nn (25178593/250000000) (1400723633/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (16344028617/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (16691382207/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (25178593/250000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (1400723633/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have e1 := imul_py (-1825619929/2500000000) (-6129010731/10000000000) hM hS2 (by norm_num)
  have e2 := imul_nn (226607337/10000000000) (42021709/1000000000) hT hI2 (by norm_num)
  have e3 := icmul (6344028617/5000000000) (6691382207/5000000000) (((2:ℕ)):ℝ) (by positivity) hr2 (by norm_num)
  have hPR : (1122436971/2000000000) ≤ PRe 2 σ t ∧ PRe 2 σ t ≤ (7673970773/10000000000) := iadd (1122436971/2000000000) (7673970773/10000000000) (iadd (-7075872379/10000000000) (-5708793641/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (1838703219/5000000000) (5007414663/10000000000) hT hS2 (by norm_num)
  have f2 := imul_py (-61281659/1000000000) (-75535779/2000000000) hM hI2 (by norm_num)
  have f3 := icmul (25178593/125000000) (1400723633/5000000000) (((2:ℕ)):ℝ) (by positivity) hi2 (by norm_num)
  have hPI : (1253638067/10000000000) ≤ PIm 2 σ t ∧ PIm 2 σ t ≤ (3605943813/10000000000) := isub (1253638067/10000000000) (3605943813/10000000000) (isub (4055085333/10000000000) (5620231253/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (1122436971/2000000000)^2 ≤ PRe 2 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (1253638067/10000000000)^2 ≤ PIm 2 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 2 σ t (9/16) (5/8) (3/10) (11360321/16777216) (1122436971/2000000000) (1253638067/10000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp2.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx9 (σ t : ℝ) (h1 : (5/8) ≤ σ) (h2 : σ ≤ (3/4)) (h3 : (3/20) ≤ t) (h4 : t ≤ (3/10)) : ZC σ t := by
  refine ⟨2, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (3/20) ≤ t ∧ t ≤ (3/10) := ⟨h3, h4⟩
  have hM : (-3/8) ≤ σ - 1 ∧ σ - 1 ≤ (-1/4) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (4987895/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (10878681/16777216) := rpow_mid 2 (by norm_num) rp7 rp8 h1 h2
  have hx2 : (54305/524288) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (109023/524288) := imul_nn (54305/524288) (109023/524288) hT hL2 (by norm_num)
  have hd2 := dtrig _ (319/2048) (27359/524288) (by norm_num) hx2
  have hc2 : (1223066603/1250000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (9959889601/10000000000) := cos_encl2 _ (319/2048) (isub (1223066603/1250000000) (9959889601/10000000000) (imul_nn (394619437/400000000) (19757873/20000000) pt14.1 hd2.1 (by norm_num)) (imul_px (-80953101/10000000000) (80953101/10000000000) pt14.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (1033700181/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (516710113/2500000000) := sin_encl2 _ (319/2048) (iadd (1033700181/10000000000) (516710113/2500000000) (imul_nn (1549214219/10000000000) (775663207/5000000000) pt14.2 hd2.1 (by norm_num)) (imul_px (-257757019/5000000000) (257757019/5000000000) pt14.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (5817916673/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (1291638157/2000000000) := imul_nn (5817916673/10000000000) (1291638157/2000000000) hp2 hc2 (by norm_num)
  have hi2 : (307320831/5000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (670090257/5000000000) := imul_nn (307320831/5000000000) (670090257/5000000000) hp2 hs2 (by norm_num)
  have hS2 : (15817916673/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (3291638157/2000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (307320831/5000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (670090257/5000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have e1 := imul_py (-1234364309/2000000000) (-61788737/156250000) hM hS2 (by norm_num)
  have e2 := imul_nn (92196249/10000000000) (80410831/2000000000) hT hI2 (by norm_num)
  have e3 := icmul (5817916673/5000000000) (1291638157/1000000000) (((2:ℕ)):ℝ) (by positivity) hr2 (by norm_num)
  have hPR : (111124161/200000000) ≤ PRe 2 σ t ∧ PRe 2 σ t ≤ (9363956557/10000000000) := iadd (111124161/200000000) (9363956557/10000000000) (iadd (-379976581/625000000) (-3552425013/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (37963/160000) (1234364309/2500000000) hT hS2 (by norm_num)
  have f2 := imul_py (-502567693/10000000000) (-30732083/2000000000) hM hI2 (by norm_num)
  have f3 := icmul (307320831/2500000000) (670090257/2500000000) (((2:ℕ)):ℝ) (by positivity) hi2 (by norm_num)
  have hPI : (-154013113/10000000000) ≤ PIm 2 σ t ∧ PIm 2 σ t ≤ (842148321/2000000000) := isub (-154013113/10000000000) (842148321/2000000000) (isub (505269583/2000000000) (5440024929/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (111124161/200000000)^2 ≤ PRe 2 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (0)^2 ≤ PIm 2 σ t ^ 2 := sq_lo_zero
  exact crit_of_bounds 2 σ t (5/8) (3/4) (3/10) (10878681/16777216) (111124161/200000000) (0) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp2.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx10 (σ t : ℝ) (h1 : (3/4) ≤ σ) (h2 : σ ≤ (1)) (h3 : (0) ≤ t) (h4 : t ≤ (3/10)) : ZC σ t := by
  refine ⟨2, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (0) ≤ t ∧ t ≤ (3/10) := ⟨h3, h4⟩
  have hM : (-1/4) ≤ σ - 1 ∧ σ - 1 ≤ (0) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (4194303/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (9975795/16777216) := rpow_mid 2 (by norm_num) rp16 rp17 h1 h2
  have hx2 : (0) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (213/1024) := imul_nn (0) (213/1024) hT hL2 (by norm_num)
  have hd2 := dtrig _ (213/2048) (213/2048) (by norm_num) hx2
  have hc2 : (2446049907/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (10053937897/10000000000) := cos_encl2 _ (213/2048) (isub (2446049907/2500000000) (10053937897/10000000000) (imul_nn (9892172853/10000000000) (77702849/78125000) pt15.1 hd2.1 (by norm_num)) (imul_px (-4318929/400000000) (4318929/400000000) pt15.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (-934453/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (207258427/1000000000) := sin_encl2 _ (213/2048) (iadd (-934453/5000000000) (207258427/1000000000) (imul_nn (8066799/78125000) (259541273/2500000000) pt15.2 hd2.1 (by norm_num)) (imul_px (-517209589/5000000000) (517209589/5000000000) pt15.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (4892098647/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (373631803/625000000) := imul_nn (4892098647/10000000000) (373631803/625000000) hp2 hc2 (by norm_num)
  have hi2 : (-1111259/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (154045789/1250000000) := imul_px (-1111259/10000000000) (154045789/1250000000) hp2 hs2 (by norm_num)
  have hS2 : (14892098647/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (998631803/625000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-1111259/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (154045789/1250000000) := SI_step 1 hI1 hi2 (by norm_num)
  have e1 := imul_py (-998631803/2500000000) (0) hM hS2 (by norm_num)
  have e2 := imul_px (-166689/5000000000) (184854947/5000000000) hT hI2 (by norm_num)
  have e3 := icmul (4892098647/5000000000) (373631803/312500000) (((2:ℕ)):ℝ) (by positivity) hr2 (by norm_num)
  have hPR : (45229193/78125000) ≤ PRe 2 σ t ∧ PRe 2 σ t ≤ (1232592759/1000000000) := iadd (45229193/78125000) (1232592759/1000000000) (iadd (-399486059/1000000000) (184854947/5000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (0) (958686531/2000000000) hT hS2 (by norm_num)
  have f2 := imul_nx (-154045789/5000000000) (55563/2000000000) hM hI2 (by norm_num)
  have f3 := icmul (-1111259/5000000000) (154045789/625000000) (((2:ℕ)):ℝ) (by positivity) hi2 (by norm_num)
  have hPI : (-2465010439/10000000000) ≤ PIm 2 σ t ∧ PIm 2 σ t ≤ (5103746751/10000000000) := isub (-2465010439/10000000000) (5103746751/10000000000) (isub (-55563/2000000000) (5101524233/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (45229193/78125000)^2 ≤ PRe 2 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (0)^2 ≤ PIm 2 σ t ^ 2 := sq_lo_zero
  exact crit_of_bounds 2 σ t (3/4) (1) (3/10) (9975795/16777216) (45229193/78125000) (0) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp2.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx11 (σ t : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (9/16)) (h3 : (3/10) ≤ t) (h4 : t ≤ (27/80)) : ZC σ t := by
  refine ⟨2, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (3/10) ≤ t ∧ t ≤ (27/80) := ⟨h3, h4⟩
  have hM : (-1/2) ≤ σ - 1 ∧ σ - 1 ≤ (-7/16) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2840079/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5931643/8388608) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2 : (217547/1048576) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (245301/1048576) := imul_nn (217547/1048576) (245301/1048576) hT hL2 (by norm_num)
  have hd2 := dtrig _ (113/512) (13877/1048576) (by norm_num) hx2
  have hc2 : (9727611569/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (9786409269/10000000000) := cos_encl2 _ (113/512) (isub (9727611569/10000000000) (9786409269/10000000000) (imul_nn (9756583183/10000000000) (1951487531/2000000000) pt18.1 hd2.1 (by norm_num)) (imul_px (-14485807/5000000000) (14485807/5000000000) pt18.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (2059834479/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (144893047/625000000) := sin_encl2 _ (113/512) (iadd (2059834479/10000000000) (144893047/625000000) (imul_nn (2188965761/10000000000) (218915747/1000000000) pt18.2 hd2.1 (by norm_num)) (imul_px (-64565641/5000000000) (64565641/5000000000) pt18.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (205838571/312500000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (692003799/1000000000) := imul_nn (205838571/312500000) (692003799/1000000000) hp2 hc2 (by norm_num)
  have hi2 : (174346347/1250000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (409819521/2500000000) := imul_nn (174346347/1250000000) (409819521/2500000000) hp2 hs2 (by norm_num)
  have hS2 : (518338571/312500000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (1692003799/1000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (174346347/1250000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (409819521/2500000000) := SI_step 1 hI1 hi2 (by norm_num)
  have e1 := imul_py (-1692003799/2000000000) (-3628369997/5000000000) hM hS2 (by norm_num)
  have e2 := imul_nn (1634497/39062500) (276628177/5000000000) hT hI2 (by norm_num)
  have e3 := icmul (205838571/156250000) (692003799/500000000) (((2:ℕ)):ℝ) (by positivity) hr2 (by norm_num)
  have hPR : (5132080781/10000000000) ≤ PRe 2 σ t ∧ PRe 2 σ t ≤ (356829617/500000000) := iadd (5132080781/10000000000) (356829617/500000000) (iadd (-8041587763/10000000000) (-167587091/250000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (4976050281/10000000000) (2855256411/5000000000) hT hS2 (by norm_num)
  have f2 := imul_py (-409819521/5000000000) (-305106107/5000000000) hM hI2 (by norm_num)
  have f3 := icmul (174346347/625000000) (409819521/1250000000) (((2:ℕ)):ℝ) (by positivity) hi2 (by norm_num)
  have hPI : (2307706327/10000000000) ≤ PIm 2 σ t ∧ PIm 2 σ t ≤ (467576289/1250000000) := isub (2307706327/10000000000) (467576289/1250000000) (isub (1117252499/2000000000) (816268983/1250000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (5132080781/10000000000)^2 ≤ PRe 2 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (2307706327/10000000000)^2 ≤ PIm 2 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 2 σ t (1/2) (9/16) (27/80) (5931643/8388608) (5132080781/10000000000) (2307706327/10000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp2.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx12 (σ t : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (9/16)) (h3 : (27/80) ≤ t) (h4 : t ≤ (3/8)) : ZC σ t := by
  refine ⟨3, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (27/80) ≤ t ∧ t ≤ (3/8) := ⟨h3, h4⟩
  have hM : (-1/2) ≤ σ - 1 ∧ σ - 1 ≤ (-7/16) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2840079/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5931643/8388608) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2 : (61325/262144) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (68211/262144) := imul_nn (61325/262144) (68211/262144) hT hL2 (by norm_num)
  have hd2 := dtrig _ (253/1024) (3443/262144) (by norm_num) hx2
  have hc2 : (2415843347/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (972845187/1000000000) := cos_encl2 _ (253/1024) (isub (2415843347/2500000000) (972845187/1000000000) (imul_nn (9695494469/10000000000) (9696330789/10000000000) pt19.1 hd2.1 (by norm_num)) (imul_px (-32121081/10000000000) (32121081/10000000000) pt19.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (1159040167/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (514598909/2000000000) := sin_encl2 _ (253/1024) (iadd (1159040167/5000000000) (514598909/2000000000) (imul_nn (2445431969/10000000000) (244564291/1000000000) pt19.2 hd2.1 (by norm_num)) (imul_px (-25470327/2000000000) (25470327/2000000000) pt19.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (6543336827/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (687905591/1000000000) := imul_nn (6543336827/10000000000) (687905591/1000000000) hp2 hc2 (by norm_num)
  have hi2 : (392409043/2500000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (22742279/125000000) := imul_nn (392409043/2500000000) (22742279/125000000) hp2 hs2 (by norm_num)
  have hS2 : (16543336827/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (1687905591/1000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (392409043/2500000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (22742279/125000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9043553/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9686333/16777216) := rpow_mid 3 (by norm_num) rp12 rp13 h1 h2
  have hx3 : (48599/131072) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (54057/131072) := imul_nn (48599/131072) (54057/131072) hT hL3 (by norm_num)
  have hd3 := dtrig _ (401/1024) (2729/131072) (by norm_num) hx3
  have hc3 : (9161520483/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (2330613919/2500000000) := cos_encl2 _ (401/1024) (isub (9161520483/10000000000) (2330613919/2500000000) (imul_nn (4620493187/5000000000) (1848597957/2000000000) pt20.1 hd3.1 (by norm_num)) (imul_px (-79465891/10000000000) (79465891/10000000000) pt20.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (3623420243/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (4009137023/10000000000) := sin_encl2 _ (401/1024) (iadd (3623420243/10000000000) (4009137023/10000000000) (imul_nn (763173/2000000) (1908346133/5000000000) pt20.2 hd3.1 (by norm_num)) (imul_px (-192444757/10000000000) (192444757/10000000000) pt20.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (1234601379/2500000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (1076464773/2000000000) := imul_nn (1234601379/2500000000) (1076464773/2000000000) hp3 hc3 (by norm_num)
  have hi3 : (976580173/5000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (462935403/2000000000) := imul_nn (976580173/5000000000) (462935403/2000000000) hp3 hs3 (by norm_num)
  have hS3 : (21481742343/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (890455191/400000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (1761398259/5000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (826811867/2000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have e1 := imul_py (-347834059/312500000) (-375930491/400000000) hM hS3 (by norm_num)
  have e2 := imul_nn (74308989/625000000) (1550272251/10000000000) hT hI3 (by norm_num)
  have e3 := icmul (3703804137/2500000000) (3229394319/2000000000) (((3:ℕ)):ℝ) (by positivity) hr3 (by norm_num)
  have hPR : (1218367621/2500000000) ≤ PRe 3 σ t ∧ PRe 3 σ t ≤ (8298981571/10000000000) := iadd (1218367621/2500000000) (8298981571/10000000000) (iadd (-621359129/625000000) (-980998753/1250000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (181252201/250000000) (1043502177/1250000000) hT hS3 (by norm_num)
  have f2 := imul_py (-516757417/2500000000) (-385305869/2500000000) hM hI3 (by norm_num)
  have f3 := icmul (2929740519/5000000000) (1388806209/2000000000) (((3:ℕ)):ℝ) (by positivity) hi3 (by norm_num)
  have hPI : (1847280471/10000000000) ≤ PIm 3 σ t ∧ PIm 3 σ t ≤ (2277783023/5000000000) := isub (1847280471/10000000000) (2277783023/5000000000) (isub (2197827879/2500000000) (2603761771/2500000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (1218367621/2500000000)^2 ≤ PRe 3 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (1847280471/10000000000)^2 ≤ PIm 3 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 3 σ t (1/2) (9/16) (3/8) (9686333/16777216) (1218367621/2500000000) (1847280471/10000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp3.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx13 (σ t : ℝ) (h1 : (9/16) ≤ σ) (h2 : σ ≤ (5/8)) (h3 : (3/10) ≤ t) (h4 : t ≤ (3/8)) : ZC σ t := by
  refine ⟨2, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (3/10) ≤ t ∧ t ≤ (3/8) := ⟨h3, h4⟩
  have hM : (-7/16) ≤ σ - 1 ∧ σ - 1 ≤ (-3/8) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2719669/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11360321/16777216) := rpow_mid 2 (by norm_num) rp3 rp4 h1 h2
  have hx2 : (217939/1048576) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (272557/1048576) := imul_nn (217939/1048576) (272557/1048576) hT hL2 (by norm_num)
  have hd2 := dtrig _ (479/2048) (27309/1048576) (by norm_num) hx2
  have hc2 : (9664071133/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (195761779/200000000) := cos_encl2 _ (479/2048) (isub (9664071133/10000000000) (195761779/200000000) (imul_nn (9724430499/10000000000) (607983099/625000000) pt21.1 hd2.1 (by norm_num)) (imul_px (-30179683/5000000000) (30179683/5000000000) pt21.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (2063467659/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (2570949533/10000000000) := sin_encl2 _ (479/2048) (iadd (2063467659/10000000000) (2570949533/10000000000) (imul_nn (2316815597/10000000000) (463520319/2000000000) pt21.2 hd2.1 (by norm_num)) (imul_px (-126673969/5000000000) (126673969/5000000000) pt21.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (3133186659/5000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (3313894047/5000000000) := imul_nn (3133186659/5000000000) (3313894047/5000000000) hp2 hc2 (by norm_num)
  have hi2 : (83624557/625000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (1740861653/10000000000) := imul_nn (83624557/625000000) (1740861653/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (8133186659/5000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (8313894047/5000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (83624557/625000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (1740861653/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have e1 := imul_py (-1818664323/2500000000) (-3049944997/5000000000) hM hS2 (by norm_num)
  have e2 := imul_nn (401397873/10000000000) (8160289/125000000) hT hI2 (by norm_num)
  have e3 := icmul (3133186659/2500000000) (3313894047/2500000000) (((2:ℕ)):ℝ) (by positivity) hr2 (by norm_num)
  have hPR : (5659487217/10000000000) ≤ PRe 2 σ t ∧ PRe 2 σ t ≤ (3904254657/5000000000) := iadd (5659487217/10000000000) (3904254657/5000000000) (iadd (-6873259419/10000000000) (-2723533437/5000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (975982399/2000000000) (779427567/1250000000) hT hS2 (by norm_num)
  have f2 := imul_py (-380813487/5000000000) (-250873671/5000000000) hM hI2 (by norm_num)
  have f3 := icmul (83624557/312500000) (1740861653/5000000000) (((2:ℕ)):ℝ) (by positivity) hi2 (by norm_num)
  have hPI : (1899936031/10000000000) ≤ PIm 2 σ t ∧ PIm 2 σ t ≤ (2160530843/5000000000) := isub (1899936031/10000000000) (2160530843/5000000000) (isub (5381659337/10000000000) (699704751/1000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (5659487217/10000000000)^2 ≤ PRe 2 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (1899936031/10000000000)^2 ≤ PIm 2 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 2 σ t (9/16) (5/8) (3/8) (11360321/16777216) (5659487217/10000000000) (1899936031/10000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp2.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx14 (σ t : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (9/16)) (h3 : (3/8) ≤ t) (h4 : t ≤ (33/80)) : ZC σ t := by
  refine ⟨3, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (3/8) ≤ t ∧ t ≤ (33/80) := ⟨h3, h4⟩
  have hM : (-1/2) ≤ σ - 1 ∧ σ - 1 ≤ (-7/16) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2840079/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5931643/8388608) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2 : (68139/262144) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (74965/262144) := imul_nn (68139/262144) (74965/262144) hT hL2 (by norm_num)
  have hd2 := dtrig _ (559/2048) (3413/262144) (by norm_num) hx2
  have hc2 : (9593887221/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (1932979549/2000000000) := cos_encl2 _ (559/2048) (isub (9593887221/10000000000) (1932979549/2000000000) (imul_nn (4814492199/5000000000) (1203725071/1250000000) pt22.1 hd2.1 (by norm_num)) (imul_px (-35097177/10000000000) (35097177/10000000000) pt22.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (1285061089/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (1410551111/5000000000) := sin_encl2 _ (559/2048) (iadd (1285061089/5000000000) (1410551111/5000000000) (imul_nn (1347748981/5000000000) (1347863219/5000000000) pt22.2 hd2.1 (by norm_num)) (imul_px (-15671973/1250000000) (15671973/1250000000) pt22.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (259851433/400000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (6834116347/10000000000) := imul_nn (259851433/400000000) (6834116347/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (1740300661/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (997410491/5000000000) := imul_nn (1740300661/10000000000) (997410491/5000000000) hp2 hs2 (by norm_num)
  have hS2 : (659851433/400000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (16834116347/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (1740300661/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (997410491/5000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9043553/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9686333/16777216) := rpow_mid 3 (by norm_num) rp12 rp13 h1 h2
  have hx3 : (431991/1048576) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (475273/1048576) := imul_nn (431991/1048576) (475273/1048576) hT hL3 (by norm_num)
  have hd3 := dtrig _ (443/1024) (21641/1048576) (by norm_num) hx3
  have hc3 : (4495128073/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (2291310627/2500000000) := cos_encl2 _ (443/1024) (isub (4495128073/5000000000) (2291310627/2500000000) (imul_nn (1815356513/2000000000) (9078716089/10000000000) pt23.1 hd3.1 (by norm_num)) (imul_px (-86526419/10000000000) (86526419/10000000000) pt23.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (4004219397/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (4379853831/10000000000) := sin_encl2 _ (443/1024) (iadd (4004219397/10000000000) (4379853831/10000000000) (imul_nn (419159017/1000000000) (2096241529/5000000000) pt23.2 hd3.1 (by norm_num)) (imul_px (-187370773/10000000000) (187370773/10000000000) pt23.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (4846087571/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (2645778387/5000000000) := imul_nn (4846087571/10000000000) (2645778387/5000000000) hp3 hc3 (by norm_num)
  have hi3 : (215842547/1000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (2528710527/10000000000) := imul_nn (215842547/1000000000) (2528710527/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (5335593349/2500000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (22125673121/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (3898726131/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (4523531509/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have e1 := imul_py (-11062836561/10000000000) (-233432209/250000000) hM hS3 (by norm_num)
  have e2 := imul_nn (1462022299/10000000000) (466489187/2500000000) hT hI3 (by norm_num)
  have e3 := icmul (14538262713/10000000000) (7937335161/5000000000) (((3:ℕ)):ℝ) (by positivity) hr3 (by norm_num)
  have hPR : (4937448451/10000000000) ≤ PRe 3 σ t ∧ PRe 3 σ t ≤ (840333871/1000000000) := iadd (4937448451/10000000000) (840333871/1000000000) (iadd (-4800407131/5000000000) (-1867832903/2500000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (8003390023/10000000000) (9126840163/10000000000) hT hS3 (by norm_num)
  have f2 := imul_py (-452353151/2000000000) (-852846341/5000000000) hM hI3 (by norm_num)
  have f3 := icmul (647527641/1000000000) (7586131581/10000000000) (((3:ℕ)):ℝ) (by positivity) hi3 (by norm_num)
  have hPI : (530737781/2500000000) ≤ PIm 3 σ t ∧ PIm 3 σ t ≤ (1228332377/2500000000) := isub (530737781/2500000000) (1228332377/2500000000) (isub (1941816541/2000000000) (5694302959/5000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (4937448451/10000000000)^2 ≤ PRe 3 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (530737781/2500000000)^2 ≤ PIm 3 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 3 σ t (1/2) (9/16) (33/80) (9686333/16777216) (4937448451/10000000000) (530737781/2500000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp3.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx15 (σ t : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (17/32)) (h3 : (33/80) ≤ t) (h4 : t ≤ (9/20)) : ZC σ t := by
  refine ⟨3, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (33/80) ≤ t ∧ t ≤ (9/20) := ⟨h3, h4⟩
  have hM : (-1/2) ≤ σ - 1 ∧ σ - 1 ≤ (-15/32) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11609075/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5931643/8388608) := rpow_mid 2 (by norm_num) rp25 rp26 h1 h2
  have hx2 : (74905/262144) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (81767/262144) := imul_nn (74905/262144) (81767/262144) hT hL2 (by norm_num)
  have hd2 := dtrig _ (153/512) (3431/262144) (by norm_num) hx2
  have hc2 : (2379367777/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (9595353259/10000000000) := cos_encl2 _ (153/512) (isub (2379367777/2500000000) (9595353259/10000000000) (imul_nn (2389000727/2500000000) (9556821459/10000000000) pt24.1 hd2.1 (by norm_num)) (imul_px (-192659/50000000) (192659/50000000) pt24.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (281867069/1000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (1534543267/5000000000) := sin_encl2 _ (153/512) (iadd (281867069/1000000000) (1534543267/5000000000) (imul_nn (2943752533/10000000000) (2944004691/10000000000) pt24.2 hd2.1 (by norm_num)) (imul_px (-125081843/10000000000) (125081843/10000000000) pt24.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (823207467/1250000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (6784940957/10000000000) := imul_nn (823207467/1250000000) (6784940957/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (1950392689/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (542543103/2500000000) := imul_nn (1950392689/10000000000) (542543103/2500000000) hp2 hs2 (by norm_num)
  have hS2 : (2073207467/1250000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (16784940957/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (1950392689/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (542543103/2500000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (146241/262144) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9686333/16777216) := rpow_mid 3 (by norm_num) rp28 rp29 h1 h2
  have hx3 : (474889/1048576) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (518391/1048576) := imul_nn (474889/1048576) (518391/1048576) hT hL3 (by norm_num)
  have hd3 := dtrig _ (485/1024) (21751/1048576) (by norm_num) hx3
  have hc3 : (4401320931/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (2248446673/2500000000) := cos_encl2 _ (485/1024) (isub (4401320931/5000000000) (2248446673/2500000000) (imul_nn (556078561/625000000) (4449585789/5000000000) pt27.1 hd3.1 (by norm_num)) (imul_px (-47307557/5000000000) (47307557/5000000000) pt27.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (4375641773/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (4745820713/10000000000) := sin_encl2 _ (485/1024) (iadd (4375641773/10000000000) (4745820713/10000000000) (imul_nn (4560240583/10000000000) (4561221903/10000000000) pt27.2 hd3.1 (by norm_num)) (imul_px (-18459881/1000000000) (18459881/1000000000) pt27.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (4910687059/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (5192566683/10000000000) := imul_nn (4910687059/10000000000) (5192566683/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (1220509011/5000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (1370000833/5000000000) := imul_nn (1220509011/5000000000) (1370000833/5000000000) hp3 hs3 (by norm_num)
  have hS3 : (4299269359/2000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (549437691/250000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (4391410711/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (2455087039/5000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have e1 := imul_py (-549437691/500000000) (-125955157/125000000) hM hS3 (by norm_num)
  have e2 := imul_nn (905728459/5000000000) (69049323/312500000) hT hI3 (by norm_num)
  have e3 := icmul (14732061177/10000000000) (15577700049/10000000000) (((3:ℕ)):ℝ) (by positivity) hr3 (by norm_num)
  have hPR : (222190571/400000000) ≤ PRe 3 σ t ∧ PRe 3 σ t ≤ (308434633/400000000) := iadd (222190571/400000000) (308434633/400000000) (iadd (-4588648451/5000000000) (-491677139/625000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (2216810763/2500000000) (4944939219/5000000000) hT hS3 (by norm_num)
  have f2 := imul_py (-2455087039/10000000000) (-205847377/1000000000) hM hI3 (by norm_num)
  have f3 := icmul (3661527033/5000000000) (4110002499/5000000000) (((3:ℕ)):ℝ) (by positivity) hi3 (by norm_num)
  have hPI : (169106989/625000000) ≤ PIm 3 σ t ∧ PIm 3 σ t ≤ (5021911411/10000000000) := isub (169106989/625000000) (5021911411/10000000000) (isub (5462858411/5000000000) (12344965477/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (222190571/400000000)^2 ≤ PRe 3 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (169106989/625000000)^2 ≤ PIm 3 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 3 σ t (1/2) (17/32) (9/20) (9686333/16777216) (222190571/400000000) (169106989/625000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp3.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx16 (σ t : ℝ) (h1 : (17/32) ≤ σ) (h2 : σ ≤ (9/16)) (h3 : (33/80) ≤ t) (h4 : t ≤ (9/20)) : ZC σ t := by
  refine ⟨2, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (33/80) ≤ t ∧ t ≤ (9/20) := ⟨h3, h4⟩
  have hM : (-15/32) ≤ σ - 1 ∧ σ - 1 ≤ (-7/16) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2840079/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (1451135/2097152) := rpow_mid 2 (by norm_num) rp30 rp31 h1 h2
  have hx2 : (74905/262144) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (81767/262144) := imul_nn (74905/262144) (81767/262144) hT hL2 (by norm_num)
  have hd2 := dtrig _ (153/512) (3431/262144) (by norm_num) hx2
  have hc2 : (2379367777/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (9595353259/10000000000) := cos_encl2 _ (153/512) (isub (2379367777/2500000000) (9595353259/10000000000) (imul_nn (2389000727/2500000000) (9556821459/10000000000) pt24.1 hd2.1 (by norm_num)) (imul_px (-192659/50000000) (192659/50000000) pt24.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (281867069/1000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (1534543267/5000000000) := sin_encl2 _ (153/512) (iadd (281867069/1000000000) (1534543267/5000000000) (imul_nn (2943752533/10000000000) (2944004691/10000000000) pt24.2 hd2.1 (by norm_num)) (imul_px (-125081843/10000000000) (125081843/10000000000) pt24.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (3222271183/5000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (1659888381/2500000000) := imul_nn (3222271183/5000000000) (1659888381/2500000000) hp2 hc2 (by norm_num)
  have hi2 : (954299859/5000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (66364689/312500000) := imul_nn (954299859/5000000000) (66364689/312500000) hp2 hs2 (by norm_num)
  have hS2 : (8222271183/5000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (4159888381/2500000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (954299859/5000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (66364689/312500000) := SI_step 1 hI1 hi2 (by norm_num)
  have e1 := imul_py (-1559958143/2000000000) (-1438897457/2000000000) hM hS2 (by norm_num)
  have e2 := imul_nn (787297383/10000000000) (477825761/5000000000) hT hI2 (by norm_num)
  have e3 := icmul (3222271183/2500000000) (1659888381/1250000000) (((2:ℕ)):ℝ) (by positivity) hr2 (by norm_num)
  have hPR : (29382957/50000000) ≤ PRe 2 σ t ∧ PRe 2 σ t ≤ (1408054257/2000000000) := iadd (29382957/50000000) (1408054257/2000000000) (iadd (-1753123333/2500000000) (-6238835763/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (271334949/400000000) (3743899543/5000000000) hT hS2 (by norm_num)
  have f2 := imul_py (-199094067/2000000000) (-104376547/1250000000) hM hI2 (by norm_num)
  have f3 := icmul (954299859/2500000000) (66364689/156250000) (((2:ℕ)):ℝ) (by positivity) hi2 (by norm_num)
  have hPI : (674209201/2000000000) ≤ PIm 2 σ t ∧ PIm 2 σ t ≤ (933213997/2000000000) := isub (674209201/2000000000) (933213997/2000000000) (isub (7618386101/10000000000) (8483269421/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (29382957/50000000)^2 ≤ PRe 2 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (674209201/2000000000)^2 ≤ PIm 2 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 2 σ t (17/32) (9/16) (9/20) (1451135/2097152) (29382957/50000000) (674209201/2000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp2.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx17 (σ t : ℝ) (h1 : (9/16) ≤ σ) (h2 : σ ≤ (5/8)) (h3 : (3/8) ≤ t) (h4 : t ≤ (9/20)) : ZC σ t := by
  refine ⟨2, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (3/8) ≤ t ∧ t ≤ (9/20) := ⟨h3, h4⟩
  have hM : (-7/16) ≤ σ - 1 ∧ σ - 1 ≤ (-3/8) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2719669/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11360321/16777216) := rpow_mid 2 (by norm_num) rp3 rp4 h1 h2
  have hx2 : (68139/262144) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (81877/262144) := imul_nn (68139/262144) (81877/262144) hT hL2 (by norm_num)
  have hd2 := dtrig _ (293/1024) (6869/262144) (by norm_num) hx2
  have hc2 : (4758087499/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (120842279/125000000) := cos_encl2 _ (293/1024) (isub (4758087499/5000000000) (120842279/125000000) (imul_nn (4795065967/5000000000) (1199178173/1250000000) pt32.1 hd2.1 (by norm_num)) (imul_px (-9244617/1250000000) (9244617/1250000000) pt32.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (1285048451/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (768455473/2500000000) := sin_encl2 _ (293/1024) (iadd (1285048451/5000000000) (768455473/2500000000) (imul_nn (70536873/250000000) (1411221937/5000000000) pt32.2 hd2.1 (by norm_num)) (imul_px (-125689009/5000000000) (125689009/5000000000) pt32.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (3085237281/5000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (6546054267/10000000000) := imul_nn (3085237281/5000000000) (6546054267/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (416625313/2500000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (520342639/2500000000) := imul_nn (416625313/2500000000) (520342639/2500000000) hp2 hs2 (by norm_num)
  have hS2 : (8085237281/5000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (16546054267/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (416625313/2500000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (520342639/2500000000) := SI_step 1 hI1 hi2 (by norm_num)
  have e1 := imul_py (-3619449371/5000000000) (-151598199/250000000) hM hS2 (by norm_num)
  have e2 := imul_nn (624937969/10000000000) (936616751/10000000000) hT hI2 (by norm_num)
  have e3 := icmul (3085237281/2500000000) (6546054267/5000000000) (((2:ℕ)):ℝ) (by positivity) hr2 (by norm_num)
  have hPR : (5726988351/10000000000) ≤ PRe 2 σ t ∧ PRe 2 σ t ≤ (318591893/400000000) := iadd (5726988351/10000000000) (318591893/400000000) (iadd (-6613960773/10000000000) (-5127311209/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (151598199/250000000) (7445724421/10000000000) hT hS2 (by norm_num)
  have f2 := imul_py (-910599619/10000000000) (-624937969/10000000000) hM hI2 (by norm_num)
  have f3 := icmul (416625313/1250000000) (520342639/1250000000) (((2:ℕ)):ℝ) (by positivity) hi2 (by norm_num)
  have hPI : (2526124817/10000000000) ≤ PIm 2 σ t ∧ PIm 2 σ t ≤ (78489399/156250000) := isub (2526124817/10000000000) (78489399/156250000) (isub (6688865929/10000000000) (208908101/250000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (5726988351/10000000000)^2 ≤ PRe 2 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (2526124817/10000000000)^2 ≤ PIm 2 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 2 σ t (9/16) (5/8) (9/20) (11360321/16777216) (5726988351/10000000000) (2526124817/10000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp2.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx18 (σ t : ℝ) (h1 : (5/8) ≤ σ) (h2 : σ ≤ (3/4)) (h3 : (3/10) ≤ t) (h4 : t ≤ (9/20)) : ZC σ t := by
  refine ⟨2, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (3/10) ≤ t ∧ t ≤ (9/20) := ⟨h3, h4⟩
  have hM : (-3/8) ≤ σ - 1 ∧ σ - 1 ≤ (-1/4) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (4987895/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (10878681/16777216) := rpow_mid 2 (by norm_num) rp7 rp8 h1 h2
  have hx2 : (54425/262144) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (81767/262144) := imul_nn (54425/262144) (81767/262144) hT hL2 (by norm_num)
  have hd2 := dtrig _ (133/512) (13671/262144) (by norm_num) hx2
  have hc2 : (9517408531/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (9798453301/10000000000) := cos_encl2 _ (133/512) (isub (9517408531/10000000000) (9798453301/10000000000) (imul_nn (9651359783/10000000000) (9664502049/10000000000) pt33.1 hd2.1 (by norm_num)) (imul_px (-33487813/2500000000) (33487813/2500000000) pt33.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (2061036841/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (1536275637/5000000000) := sin_encl2 _ (133/512) (iadd (2061036841/10000000000) (1536275637/5000000000) (imul_nn (2565047643/10000000000) (321067559/1250000000) pt33.2 hd2.1 (by norm_num)) (imul_px (-252005401/5000000000) (252005401/5000000000) pt33.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (1131816731/2000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (6353512273/10000000000) := imul_nn (1131816731/2000000000) (6353512273/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (38296861/312500000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (1992303441/10000000000) := imul_nn (38296861/312500000) (1992303441/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (3131816731/2000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (16353512273/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (38296861/312500000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (1992303441/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have e1 := imul_py (-6132567103/10000000000) (-3914770913/10000000000) hM hS2 (by norm_num)
  have e2 := imul_nn (73529973/2000000000) (896536549/10000000000) hT hI2 (by norm_num)
  have e3 := icmul (1131816731/1000000000) (6353512273/5000000000) (((2:ℕ)):ℝ) (by positivity) hr2 (by norm_num)
  have hPR : (694156259/1250000000) ≤ PRe 2 σ t ∧ PRe 2 σ t ≤ (4844395091/5000000000) := iadd (694156259/1250000000) (4844395091/5000000000) (iadd (-2882458619/5000000000) (-754558591/2500000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (587215637/1250000000) (7359080523/10000000000) hT hS2 (by norm_num)
  have f2 := imul_py (-747113791/10000000000) (-38296861/1250000000) hM hI2 (by norm_num)
  have f3 := icmul (38296861/156250000) (1992303441/5000000000) (((2:ℕ)):ℝ) (by positivity) hi2 (by norm_num)
  have hPI : (509746551/5000000000) ≤ PIm 2 σ t ∧ PIm 2 σ t ≤ (565519521/1000000000) := isub (509746551/5000000000) (565519521/1000000000) (isub (312756249/625000000) (4053097157/5000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (694156259/1250000000)^2 ≤ PRe 2 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (509746551/5000000000)^2 ≤ PIm 2 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 2 σ t (5/8) (3/4) (9/20) (10878681/16777216) (694156259/1250000000) (509746551/5000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp2.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx19 (σ t : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (17/32)) (h3 : (9/20) ≤ t) (h4 : t ≤ (39/80)) : ZC σ t := by
  refine ⟨3, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (9/20) ≤ t ∧ t ≤ (39/80) := ⟨h3, h4⟩
  have hM : (-1/2) ≤ σ - 1 ∧ σ - 1 ≤ (-15/32) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11609075/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5931643/8388608) := rpow_mid 2 (by norm_num) rp25 rp26 h1 h2
  have hx2 : (81659/262144) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (88581/262144) := imul_nn (81659/262144) (88581/262144) hT hL2 (by norm_num)
  have hd2 := dtrig _ (665/2048) (3461/262144) (by norm_num) hx2
  have hc2 : (9434495703/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (9519562953/10000000000) := cos_encl2 _ (665/2048) (isub (9434495703/10000000000) (9519562953/10000000000) (imul_nn (9476616323/10000000000) (9477442333/10000000000) pt34.1 hd2.1 (by norm_num)) (imul_px (-2106031/500000000) (2106031/500000000) pt34.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (306490583/1000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (82885973/250000000) := sin_encl2 _ (665/2048) (iadd (306490583/1000000000) (82885973/250000000) (imul_nn (797508337/2500000000) (1595155701/5000000000) pt34.2 hd2.1 (by norm_num)) (imul_px (-62563759/5000000000) (62563759/5000000000) pt34.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (6528244507/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (3365674553/5000000000) := imul_nn (6528244507/10000000000) (3365674553/5000000000) hp2 hc2 (by norm_num)
  have hi2 : (1060388137/5000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (293046237/1250000000) := imul_nn (1060388137/5000000000) (293046237/1250000000) hp2 hs2 (by norm_num)
  have hS2 : (16528244507/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (8365674553/5000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (1060388137/5000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (293046237/1250000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (146241/262144) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9686333/16777216) := rpow_mid 3 (by norm_num) rp28 rp29 h1 h2
  have hx3 : (259195/524288) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (280965/524288) := imul_nn (259195/524288) (280965/524288) hT hL3 (by norm_num)
  have hd3 := dtrig _ (1055/2048) (10885/524288) (by norm_num) hx3
  have hc3 : (8598095971/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (880453603/1000000000) := cos_encl2 _ (1055/2048) (isub (8598095971/10000000000) (880453603/1000000000) (imul_nn (4350189123/5000000000) (1740450751/2000000000) pt35.1 hd3.1 (by norm_num)) (imul_px (-4091291/400000000) (4091291/400000000) pt35.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (593100597/1250000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (1276802513/2500000000) := sin_encl2 _ (1055/2048) (iadd (593100597/1250000000) (1276802513/2500000000) (imul_nn (492547653/1000000000) (2463269149/5000000000) pt35.2 hd3.1 (by norm_num)) (imul_px (-90335877/5000000000) (90335877/5000000000) pt35.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (1199144509/2500000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (5083302731/10000000000) := imul_nn (1199144509/2500000000) (5083302731/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (1323480597/5000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (2948649959/10000000000) := imul_nn (1323480597/5000000000) (2948649959/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (21324822543/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (21814651837/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (1191934367/2500000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (1058603971/2000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have e1 := imul_py (-10907325919/10000000000) (-9996010567/10000000000) hM hS3 (by norm_num)
  have e2 := imul_nn (107274093/500000000) (129017359/500000000) hT hI3 (by norm_num)
  have e3 := icmul (3597433527/2500000000) (15249908193/10000000000) (((3:ℕ)):ℝ) (by positivity) hr3 (by norm_num)
  have hPR : (5627890049/10000000000) ≤ PRe 3 σ t ∧ PRe 3 σ t ≤ (3917122403/5000000000) := iadd (5627890049/10000000000) (3917122403/5000000000) (iadd (-8761844059/10000000000) (-7415663387/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (299880317/312500000) (10634642771/10000000000) hT hS3 (by norm_num)
  have f2 := imul_py (-330813741/1250000000) (-1117438469/5000000000) hM hI3 (by norm_num)
  have f3 := icmul (3970441791/5000000000) (8845949877/10000000000) (((3:ℕ)):ℝ) (by positivity) hi3 (by norm_num)
  have hPI : (597019441/2000000000) ≤ PIm 3 σ t ∧ PIm 3 σ t ≤ (5340269117/10000000000) := isub (597019441/2000000000) (5340269117/10000000000) (isub (5915523541/5000000000) (13281152699/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (5627890049/10000000000)^2 ≤ PRe 3 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (597019441/2000000000)^2 ≤ PIm 3 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 3 σ t (1/2) (17/32) (39/80) (9686333/16777216) (5627890049/10000000000) (597019441/2000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp3.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx20 (σ t : ℝ) (h1 : (17/32) ≤ σ) (h2 : σ ≤ (9/16)) (h3 : (9/20) ≤ t) (h4 : t ≤ (39/80)) : ZC σ t := by
  refine ⟨2, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (9/20) ≤ t ∧ t ≤ (39/80) := ⟨h3, h4⟩
  have hM : (-15/32) ≤ σ - 1 ∧ σ - 1 ≤ (-7/16) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2840079/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (1451135/2097152) := rpow_mid 2 (by norm_num) rp30 rp31 h1 h2
  have hx2 : (81659/262144) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (88581/262144) := imul_nn (81659/262144) (88581/262144) hT hL2 (by norm_num)
  have hd2 := dtrig _ (665/2048) (3461/262144) (by norm_num) hx2
  have hc2 : (9434495703/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (9519562953/10000000000) := cos_encl2 _ (665/2048) (isub (9434495703/10000000000) (9519562953/10000000000) (imul_nn (9476616323/10000000000) (9477442333/10000000000) pt34.1 hd2.1 (by norm_num)) (imul_px (-2106031/500000000) (2106031/500000000) pt34.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (306490583/1000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (82885973/250000000) := sin_encl2 _ (665/2048) (iadd (306490583/1000000000) (82885973/250000000) (imul_nn (797508337/2500000000) (1595155701/5000000000) pt34.2 hd2.1 (by norm_num)) (imul_px (-62563759/5000000000) (62563759/5000000000) pt34.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (6388357429/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (1646777509/2500000000) := imul_nn (6388357429/10000000000) (1646777509/2500000000) hp2 hc2 (by norm_num)
  have hi2 : (259416541/1250000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (458826967/2000000000) := imul_nn (259416541/1250000000) (458826967/2000000000) hp2 hs2 (by norm_num)
  have hS2 : (16388357429/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (4146777509/2500000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (259416541/1250000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (458826967/2000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have e1 := imul_py (-777520783/1000000000) (-57359251/80000000) hM hS2 (by norm_num)
  have e2 := imul_nn (933899547/10000000000) (1118390733/10000000000) hT hI2 (by norm_num)
  have e3 := icmul (6388357429/5000000000) (1646777509/1250000000) (((2:ℕ)):ℝ) (by positivity) hr2 (by norm_num)
  have hPR : (237416263/400000000) ≤ PRe 2 σ t ∧ PRe 2 σ t ≤ (712270443/1000000000) := iadd (237416263/400000000) (712270443/1000000000) (iadd (-6841308283/10000000000) (-3025757821/5000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (7374760843/10000000000) (8086216143/10000000000) hT hS2 (by norm_num)
  have f2 := imul_py (-134421963/1250000000) (-907957893/10000000000) hM hI2 (by norm_num)
  have f3 := icmul (259416541/625000000) (458826967/1000000000) (((2:ℕ)):ℝ) (by positivity) hi2 (by norm_num)
  have hPI : (1847224533/5000000000) ≤ PIm 2 σ t ∧ PIm 2 σ t ≤ (5010927191/10000000000) := isub (1847224533/5000000000) (5010927191/10000000000) (isub (517669921/625000000) (9161591847/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (237416263/400000000)^2 ≤ PRe 2 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (1847224533/5000000000)^2 ≤ PIm 2 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 2 σ t (17/32) (9/16) (39/80) (1451135/2097152) (237416263/400000000) (1847224533/5000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp2.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx21 (σ t : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (17/32)) (h3 : (39/80) ≤ t) (h4 : t ≤ (21/40)) : ZC σ t := by
  refine ⟨3, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (39/80) ≤ t ∧ t ≤ (21/40) := ⟨h3, h4⟩
  have hM : (-1/2) ≤ σ - 1 ∧ σ - 1 ≤ (-15/32) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11609075/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5931643/8388608) := rpow_mid 2 (by norm_num) rp25 rp26 h1 h2
  have hx2 : (354323/1048576) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (381933/1048576) := imul_nn (354323/1048576) (381933/1048576) hT hL2 (by norm_num)
  have hd2 := dtrig _ (719/2048) (13805/1048576) (by norm_num) hx2
  have hc2 : (9343947501/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (1887063037/2000000000) := cos_encl2 _ (719/2048) (isub (9343947501/10000000000) (1887063037/2000000000) (imul_nn (9389224449/10000000000) (9390038237/10000000000) pt36.1 hd2.1 (by norm_num)) (imul_px (-11319237/2500000000) (11319237/2500000000) pt36.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (3315144661/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (3562691317/10000000000) := sin_encl2 _ (719/2048) (iadd (3315144661/10000000000) (3562691317/10000000000) (imul_nn (687753793/2000000000) (3439067013/10000000000) pt36.2 hd2.1 (by norm_num)) (imul_px (-7726519/625000000) (7726519/625000000) pt36.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (1293117849/2000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (6671776923/10000000000) := imul_nn (1293117849/2000000000) (6671776923/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (286741279/1250000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (314900473/1250000000) := imul_nn (286741279/1250000000) (314900473/1250000000) hp2 hs2 (by norm_num)
  have hS2 : (3293117849/2000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (16671776923/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (286741279/1250000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (314900473/1250000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (146241/262144) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9686333/16777216) := rpow_mid 3 (by norm_num) rp28 rp29 h1 h2
  have hx3 : (561547/1048576) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (604789/1048576) := imul_nn (561547/1048576) (604789/1048576) hT hL3 (by norm_num)
  have hd3 := dtrig _ (1139/2048) (21621/1048576) (by norm_num) hx3
  have hc3 : (8382266761/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (430089047/500000000) := cos_encl2 _ (1139/2048) (isub (8382266761/10000000000) (430089047/500000000) (imul_nn (4245560569/5000000000) (8492926563/10000000000) pt37.1 hd3.1 (by norm_num)) (imul_px (-108854377/10000000000) (108854377/10000000000) pt37.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (5102982033/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (2727171131/5000000000) := sin_encl2 _ (1139/2048) (iadd (5102982033/10000000000) (2727171131/5000000000) (imul_nn (5278101019/10000000000) (1319805819/2500000000) pt37.2 hd3.1 (by norm_num)) (imul_px (-87559493/5000000000) (87559493/5000000000) pt37.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (4676174443/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (4966241991/10000000000) := imul_nn (4676174443/10000000000) (4966241991/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (14233879/50000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (3149066893/10000000000) := imul_nn (14233879/50000000) (3149066893/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (2642720461/1250000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (10819009457/5000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (321294127/625000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (5668270677/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have e1 := imul_py (-10819009457/10000000000) (-77423451/78125000) hM hS3 (by norm_num)
  have e2 := imul_nn (250609419/1000000000) (1487921053/5000000000) hT hI3 (by norm_num)
  have e3 := icmul (14028523329/10000000000) (14898725973/10000000000) (((3:ℕ)):ℝ) (by positivity) hr3 (by norm_num)
  have hPR : (2857804031/5000000000) ≤ PRe 3 σ t ∧ PRe 3 σ t ≤ (7964366351/10000000000) := iadd (2857804031/5000000000) (7964366351/10000000000) (iadd (-8312915267/10000000000) (-3467179811/5000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (10306609797/10000000000) (1135995993/1000000000) hT hS3 (by norm_num)
  have f2 := imul_py (-2834135339/10000000000) (-75303311/312500000) hM hI3 (by norm_num)
  have f3 := icmul (42701637/50000000) (9447200679/10000000000) (((3:ℕ)):ℝ) (by positivity) hi3 (by norm_num)
  have hPI : (326911507/1000000000) ≤ PIm 3 σ t ∧ PIm 3 σ t ≤ (5653767869/10000000000) := isub (326911507/1000000000) (5653767869/10000000000) (isub (12716315749/10000000000) (14194095269/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (2857804031/5000000000)^2 ≤ PRe 3 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (326911507/1000000000)^2 ≤ PIm 3 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 3 σ t (1/2) (17/32) (21/40) (9686333/16777216) (2857804031/5000000000) (326911507/1000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp3.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx22 (σ t : ℝ) (h1 : (17/32) ≤ σ) (h2 : σ ≤ (9/16)) (h3 : (39/80) ≤ t) (h4 : t ≤ (21/40)) : ZC σ t := by
  refine ⟨2, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (39/80) ≤ t ∧ t ≤ (21/40) := ⟨h3, h4⟩
  have hM : (-15/32) ≤ σ - 1 ∧ σ - 1 ≤ (-7/16) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2840079/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (1451135/2097152) := rpow_mid 2 (by norm_num) rp30 rp31 h1 h2
  have hx2 : (354323/1048576) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (381933/1048576) := imul_nn (354323/1048576) (381933/1048576) hT hL2 (by norm_num)
  have hd2 := dtrig _ (719/2048) (13805/1048576) (by norm_num) hx2
  have hc2 : (9343947501/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (1887063037/2000000000) := cos_encl2 _ (719/2048) (isub (9343947501/10000000000) (1887063037/2000000000) (imul_nn (9389224449/10000000000) (9390038237/10000000000) pt36.1 hd2.1 (by norm_num)) (imul_px (-11319237/2500000000) (11319237/2500000000) pt36.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (3315144661/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (3562691317/10000000000) := sin_encl2 _ (719/2048) (iadd (3315144661/10000000000) (3562691317/10000000000) (imul_nn (687753793/2000000000) (3439067013/10000000000) pt36.2 hd2.1 (by norm_num)) (imul_px (-7726519/625000000) (7726519/625000000) pt36.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (6327044743/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (1632203591/2500000000) := imul_nn (6327044743/10000000000) (1632203591/2500000000) hp2 hc2 (by norm_num)
  have hi2 : (2244775947/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (246522239/1000000000) := imul_nn (2244775947/10000000000) (246522239/1000000000) hp2 hs2 (by norm_num)
  have hS2 : (16327044743/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (4132203591/2500000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (2244775947/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (246522239/1000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have e1 := imul_py (-3873940867/5000000000) (-285723283/400000000) hM hS2 (by norm_num)
  have e2 := imul_nn (547164137/5000000000) (258848351/2000000000) hT hI2 (by norm_num)
  have e3 := icmul (6327044743/5000000000) (1632203591/1250000000) (((2:ℕ)):ℝ) (by positivity) hr2 (by norm_num)
  have hPR : (3000268013/5000000000) ≤ PRe 2 σ t ∧ PRe 2 σ t ≤ (901098551/1250000000) := iadd (3000268013/5000000000) (901098551/1250000000) (iadd (-332677673/500000000) (-9138813/15625000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (994929289/1250000000) (4338813771/5000000000) hT hS2 (by norm_num)
  have f2 := imul_py (-288893249/2500000000) (-245522369/2500000000) hM hI2 (by norm_num)
  have f3 := icmul (2244775947/5000000000) (246522239/500000000) (((2:ℕ)):ℝ) (by positivity) hi2 (by norm_num)
  have hPI : (125346219/312500000) ≤ PIm 2 σ t ∧ PIm 2 σ t ≤ (1335912161/2500000000) := isub (125346219/312500000) (1335912161/2500000000) (isub (2235380947/2500000000) (4916600269/5000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (3000268013/5000000000)^2 ≤ PRe 2 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (125346219/312500000)^2 ≤ PIm 2 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 2 σ t (17/32) (9/16) (21/40) (1451135/2097152) (3000268013/5000000000) (125346219/312500000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp2.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx23 (σ t : ℝ) (h1 : (9/16) ≤ σ) (h2 : σ ≤ (5/8)) (h3 : (9/20) ≤ t) (h4 : t ≤ (21/40)) : ZC σ t := by
  refine ⟨3, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (9/20) ≤ t ∧ t ≤ (21/40) := ⟨h3, h4⟩
  have hM : (-7/16) ≤ σ - 1 ∧ σ - 1 ≤ (-3/8) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2719669/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11360321/16777216) := rpow_mid 2 (by norm_num) rp3 rp4 h1 h2
  have hx2 : (81757/262144) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (95395/262144) := imul_nn (81757/262144) (95395/262144) hT hL2 (by norm_num)
  have hd2 := dtrig _ (173/512) (6819/262144) (by norm_num) hx2
  have hc2 : (1168142207/1250000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (4760395377/5000000000) := cos_encl2 _ (173/512) (isub (1168142207/1250000000) (4760395377/5000000000) (imul_nn (117892103/125000000) (943456017/1000000000) pt38.1 hd2.1 (by norm_num)) (imul_px (-10778823/1250000000) (10778823/1250000000) pt38.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (3068440003/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (1780196517/5000000000) := sin_encl2 _ (173/512) (iadd (3068440003/10000000000) (1780196517/5000000000) (imul_nn (3313855751/10000000000) (1657488643/5000000000) pt38.2 hd2.1 (by norm_num)) (imul_px (-61353937/2500000000) (61353937/2500000000) pt38.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (3029785297/5000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (6446793029/10000000000) := imul_nn (3029785297/5000000000) (6446793029/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (248704587/1250000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (2410841451/10000000000) := imul_nn (248704587/1250000000) (2410841451/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (8029785297/5000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (16446793029/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (248704587/1250000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (2410841451/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (8443431/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4521779/8388608) := rpow_mid 3 (by norm_num) rp40 rp41 h1 h2
  have hx3 : (259195/524288) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (302469/524288) := imul_nn (259195/524288) (302469/524288) hT hL3 (by norm_num)
  have hd3 := dtrig _ (1097/2048) (21637/524288) (by norm_num) hx3
  have hc3 : (4190719371/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (1762007009/2000000000) := cos_encl2 _ (1097/2048) (isub (4190719371/5000000000) (1762007009/2000000000) (imul_nn (1718415073/2000000000) (4299699211/5000000000) pt39.1 hd3.1 (by norm_num)) (imul_px (-210636623/10000000000) (210636623/10000000000) pt39.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (4744716447/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (545884521/1000000000) := sin_encl2 _ (1097/2048) (iadd (4744716447/10000000000) (545884521/1000000000) (imul_nn (5099607621/10000000000) (1275988509/2500000000) pt39.2 hd3.1 (by norm_num)) (imul_px (-177445587/5000000000) (177445587/5000000000) pt39.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (4218107443/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (2374472109/5000000000) := imul_nn (4218107443/10000000000) (2374472109/5000000000) hp3 hc3 (by norm_num)
  have hi3 : (2387862559/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (91953917/312500000) := imul_nn (2387862559/10000000000) (91953917/312500000) hp3 hs3 (by norm_num)
  have hS3 : (20277678037/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (21195737247/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (875499851/2000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (1070673359/2000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have e1 := imul_py (-4636567523/5000000000) (-7604129263/10000000000) hM hS3 (by norm_num)
  have e2 := imul_nn (246234333/1250000000) (43914337/156250000) hT hI3 (by norm_num)
  have e3 := icmul (12654322329/10000000000) (7123416327/5000000000) (((3:ℕ)):ℝ) (by positivity) hr3 (by norm_num)
  have hPR : (5351061947/10000000000) ≤ PRe 3 σ t ∧ PRe 3 σ t ≤ (9453220959/10000000000) := iadd (5351061947/10000000000) (9453220959/10000000000) (iadd (-3651630191/5000000000) (-958722339/2000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (2281238779/2500000000) (2225552411/2000000000) hT hS3 (by norm_num)
  have f2 := imul_py (-2342097973/10000000000) (-82078111/500000000) hM hI3 (by norm_num)
  have f3 := icmul (7163587677/10000000000) (275861751/312500000) (((3:ℕ)):ℝ) (by positivity) hi3 (by norm_num)
  have hPI : (242367663/1250000000) ≤ PIm 3 σ t ∧ PIm 3 σ t ≤ (6306272351/10000000000) := isub (242367663/1250000000) (6306272351/10000000000) (isub (1345814667/1250000000) (3367465007/2500000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (5351061947/10000000000)^2 ≤ PRe 3 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (242367663/1250000000)^2 ≤ PIm 3 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 3 σ t (9/16) (5/8) (21/40) (4521779/8388608) (5351061947/10000000000) (242367663/1250000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp3.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx24 (σ t : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (17/32)) (h3 : (21/40) ≤ t) (h4 : t ≤ (9/16)) : ZC σ t := by
  refine ⟨3, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (21/40) ≤ t ∧ t ≤ (9/16) := ⟨h3, h4⟩
  have hM : (-1/2) ≤ σ - 1 ∧ σ - 1 ≤ (-15/32) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11609075/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5931643/8388608) := rpow_mid 2 (by norm_num) rp25 rp26 h1 h2
  have hx2 : (381579/1048576) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (408949/1048576) := imul_nn (381579/1048576) (408949/1048576) hT hL2 (by norm_num)
  have hd2 := dtrig _ (193/512) (13685/1048576) (by norm_num) hx2
  have hc2 : (4624536707/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (9345944163/10000000000) := cos_encl2 _ (193/512) (isub (4624536707/5000000000) (9345944163/10000000000) (imul_nn (9297112861/10000000000) (2324476179/2500000000) pt42.1 hd2.1 (by norm_num)) (imul_px (-48039447/10000000000) (48039447/10000000000) pt42.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (142369261/400000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (3802239533/10000000000) := sin_encl2 _ (193/512) (iadd (142369261/400000000) (3802239533/10000000000) (imul_nn (3680578787/10000000000) (3680892271/10000000000) pt42.2 hd2.1 (by norm_num)) (imul_px (-60673631/5000000000) (60673631/5000000000) pt42.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (3199970333/5000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (6608582053/10000000000) := imul_nn (3199970333/5000000000) (6608582053/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (2462827307/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (336073749/1250000000) := imul_nn (2462827307/10000000000) (336073749/1250000000) hp2 hs2 (by norm_num)
  have hS2 : (8199970333/5000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (16608582053/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (2462827307/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (336073749/1250000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (146241/262144) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9686333/16777216) := rpow_mid 3 (by norm_num) rp28 rp29 h1 h2
  have hx3 : (151091/262144) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (161997/262144) := imul_nn (151091/262144) (161997/262144) hT hL3 (by norm_num)
  have hd3 := dtrig _ (1223/2048) (5453/262144) (by norm_num) hx3
  have hc3 : (2037639281/2500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (1677256311/2000000000) := cos_encl2 _ (1223/2048) (isub (2037639281/2500000000) (1677256311/2000000000) (imul_nn (8267524797/10000000000) (4134656941/5000000000) pt43.1 hd3.1 (by norm_num)) (imul_px (-116967673/10000000000) (116967673/10000000000) pt43.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (1089959461/2000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (5795042859/10000000000) := sin_encl2 _ (1223/2048) (iadd (1089959461/2000000000) (5795042859/10000000000) (imul_nn (1405452951/2500000000) (140575709/250000000) pt43.2 hd3.1 (by norm_num)) (imul_px (-172014499/10000000000) (172014499/10000000000) pt43.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (2273455857/5000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (2420911663/5000000000) := imul_nn (2273455857/5000000000) (2420911663/5000000000) hp3 hc3 (by norm_num)
  have hi3 : (3040251951/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (3345770531/10000000000) := imul_nn (3040251951/10000000000) (3345770531/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (1047342619/500000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (21450405379/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (2751539629/5000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (6034360523/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have e1 := imul_py (-1072520269/1000000000) (-9818837053/10000000000) hM hS3 (by norm_num)
  have e2 := imul_nn (288911661/1000000000) (678865559/2000000000) hT hI3 (by norm_num)
  have e3 := icmul (6820367571/5000000000) (7262734989/5000000000) (((3:ℕ)):ℝ) (by positivity) hr3 (by norm_num)
  have hPR : (2902324531/5000000000) ≤ PRe 3 σ t ∧ PRe 3 σ t ≤ (101262009/125000000) := iadd (2902324531/5000000000) (101262009/125000000) (iadd (-24487769/31250000) (-3212254629/5000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (10997097499/10000000000) (6032926513/5000000000) hT hS3 (by norm_num)
  have f2 := imul_py (-1508590131/5000000000) (-1289784201/5000000000) hM hI3 (by norm_num)
  have f3 := icmul (9120755853/10000000000) (10037311593/10000000000) (((3:ℕ)):ℝ) (by positivity) hi3 (by norm_num)
  have hPI : (884838577/2500000000) ≤ PIm 3 σ t ∧ PIm 3 σ t ≤ (1192455487/2000000000) := isub (884838577/2500000000) (1192455487/2000000000) (isub (13576665901/10000000000) (1885379161/1250000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (2902324531/5000000000)^2 ≤ PRe 3 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (884838577/2500000000)^2 ≤ PIm 3 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 3 σ t (1/2) (17/32) (9/16) (9686333/16777216) (2902324531/5000000000) (884838577/2500000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp3.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx25 (σ t : ℝ) (h1 : (17/32) ≤ σ) (h2 : σ ≤ (9/16)) (h3 : (21/40) ≤ t) (h4 : t ≤ (9/16)) : ZC σ t := by
  refine ⟨3, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (21/40) ≤ t ∧ t ≤ (9/16) := ⟨h3, h4⟩
  have hM : (-15/32) ≤ σ - 1 ∧ σ - 1 ≤ (-7/16) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2840079/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (1451135/2097152) := rpow_mid 2 (by norm_num) rp30 rp31 h1 h2
  have hx2 : (381579/1048576) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (408949/1048576) := imul_nn (381579/1048576) (408949/1048576) hT hL2 (by norm_num)
  have hd2 := dtrig _ (193/512) (13685/1048576) (by norm_num) hx2
  have hc2 : (4624536707/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (9345944163/10000000000) := cos_encl2 _ (193/512) (isub (4624536707/5000000000) (9345944163/10000000000) (imul_nn (9297112861/10000000000) (2324476179/2500000000) pt42.1 hd2.1 (by norm_num)) (imul_px (-48039447/10000000000) (48039447/10000000000) pt42.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (142369261/400000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (3802239533/10000000000) := sin_encl2 _ (193/512) (iadd (142369261/400000000) (3802239533/10000000000) (imul_nn (3680578787/10000000000) (3680892271/10000000000) pt42.2 hd2.1 (by norm_num)) (imul_px (-60673631/5000000000) (60673631/5000000000) pt42.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (19571259/31250000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (6466973631/10000000000) := imul_nn (19571259/31250000) (6466973631/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (2410053899/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (2630978997/10000000000) := imul_nn (2410053899/10000000000) (2630978997/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (50821259/31250000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (16466973631/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (2410053899/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (2630978997/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9043553/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9359429/16777216) := rpow_mid 3 (by norm_num) rp44 rp45 h1 h2
  have hx3 : (151091/262144) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (161997/262144) := imul_nn (151091/262144) (161997/262144) hT hL3 (by norm_num)
  have hd3 := dtrig _ (1223/2048) (5453/262144) (by norm_num) hx3
  have hc3 : (2037639281/2500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (1677256311/2000000000) := cos_encl2 _ (1223/2048) (isub (2037639281/2500000000) (1677256311/2000000000) (imul_nn (8267524797/10000000000) (4134656941/5000000000) pt43.1 hd3.1 (by norm_num)) (imul_px (-116967673/10000000000) (116967673/10000000000) pt43.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (1089959461/2000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (5795042859/10000000000) := sin_encl2 _ (1223/2048) (iadd (1089959461/2000000000) (5795042859/10000000000) (imul_nn (1405452951/2500000000) (140575709/250000000) pt43.2 hd3.1 (by norm_num)) (imul_px (-172014499/10000000000) (172014499/10000000000) pt43.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (549182261/1250000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (4678416657/10000000000) := imul_nn (549182261/1250000000) (4678416657/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (2937646553/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (161642707/500000000) := imul_nn (2937646553/10000000000) (161642707/500000000) hp3 hs3 (by norm_num)
  have hS3 : (2582032621/1250000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (1321586893/625000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (1336925113/2500000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (5863833137/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have e1 := imul_py (-4955950849/5000000000) (-9037114173/10000000000) hM hS3 (by norm_num)
  have e2 := imul_nn (2807542737/10000000000) (164920307/500000000) hT hI3 (by norm_num)
  have e3 := icmul (1647546783/1250000000) (14035249971/10000000000) (((3:ℕ)):ℝ) (by positivity) hr3 (by norm_num)
  have hPR : (6076015303/10000000000) ≤ PRe 3 σ t ∧ PRe 3 σ t ≤ (4148270969/5000000000) := iadd (6076015303/10000000000) (4148270969/5000000000) (iadd (-7104358961/10000000000) (-5738708033/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (677783563/625000000) (11894282037/10000000000) hT hS3 (by norm_num)
  have f2 := imul_py (-2748671783/10000000000) (-2339618947/10000000000) hM hI3 (by norm_num)
  have f3 := icmul (8812939659/10000000000) (484928121/500000000) (((3:ℕ)):ℝ) (by positivity) hi3 (by norm_num)
  have hPI : (697118707/2000000000) ≤ PIm 3 σ t ∧ PIm 3 σ t ≤ (5830014161/10000000000) := isub (697118707/2000000000) (5830014161/10000000000) (isub (2636831191/2000000000) (732147691/500000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (6076015303/10000000000)^2 ≤ PRe 3 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (697118707/2000000000)^2 ≤ PIm 3 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 3 σ t (17/32) (9/16) (9/16) (9359429/16777216) (6076015303/10000000000) (697118707/2000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp3.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx26 (σ t : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (17/32)) (h3 : (9/16) ≤ t) (h4 : t ≤ (3/5)) : ZC σ t := by
  refine ⟨4, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (9/16) ≤ t ∧ t ≤ (3/5) := ⟨h3, h4⟩
  have hM : (-1/2) ≤ σ - 1 ∧ σ - 1 ≤ (-15/32) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11609075/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5931643/8388608) := rpow_mid 2 (by norm_num) rp25 rp26 h1 h2
  have hx2 : (408709/1048576) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (436091/1048576) := imul_nn (408709/1048576) (436091/1048576) hT hL2 (by norm_num)
  have hd2 := dtrig _ (825/2048) (13691/1048576) (by norm_num) hx2
  have hc2 : (2286893657/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (9250730347/10000000000) := cos_encl2 _ (825/2048) (isub (2286893657/2500000000) (9250730347/10000000000) (imul_nn (1839752081/2000000000) (919954457/1000000000) pt46.1 hd2.1 (by norm_num)) (imul_px (-51185777/10000000000) (51185777/10000000000) pt46.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (118743817/312500000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (1010092177/2500000000) := sin_encl2 _ (825/2048) (iadd (118743817/312500000) (1010092177/2500000000) (imul_nn (783983669/2000000000) (3920252507/10000000000) pt46.2 hd2.1 (by norm_num)) (imul_px (-120116201/10000000000) (120116201/10000000000) pt46.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (3164854047/5000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (3270627851/5000000000) := imul_nn (3164854047/5000000000) (3270627851/5000000000) hp2 hc2 (by norm_num)
  have hi2 : (26292913/100000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (1428486393/5000000000) := imul_nn (26292913/100000000) (1428486393/5000000000) hp2 hs2 (by norm_num)
  have hS2 : (8164854047/5000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (8270627851/5000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (26292913/100000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (1428486393/5000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (146241/262144) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9686333/16777216) := rpow_mid 3 (by norm_num) rp28 rp29 h1 h2
  have hx3 : (647987/1048576) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (691405/1048576) := imul_nn (647987/1048576) (691405/1048576) hT hL3 (by norm_num)
  have hd3 := dtrig _ (327/512) (21709/1048576) (by norm_num) hx3
  have hc3 : (1580748541/2000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (1630460121/2000000000) := cos_encl2 _ (327/512) (isub (1580748541/2000000000) (1630460121/2000000000) (imul_nn (1605432261/2000000000) (1605776401/2000000000) pt47.1 hd3.1 (by norm_num)) (imul_px (-617093/50000000) (617093/50000000) pt47.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (5793794247/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (1531880199/2500000000) := sin_encl2 _ (327/512) (iadd (5793794247/10000000000) (1531880199/2500000000) (imul_nn (5960018727/10000000000) (1490324079/2500000000) pt47.2 hd3.1 (by norm_num)) (imul_px (-1038903/62500000) (1038903/62500000) pt47.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (551152819/1250000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (4706734323/10000000000) := imul_nn (551152819/1250000000) (4706734323/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (646431171/2000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (1768863407/5000000000) := imul_nn (646431171/2000000000) (1768863407/5000000000) hp3 hs3 (by norm_num)
  have hS3 : (10369465323/5000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (849919601/400000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (1172289431/2000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (15986749/25000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (2008239/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (4194305/8388608) := rpow_mid 4 (by norm_num) rp49 rp50 h1 h2
  have hx4 : (817419/1048576) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (872181/1048576) := imul_nn (817419/1048576) (872181/1048576) hT hL4 (by norm_num)
  have hd4 := dtrig _ (825/1024) (27381/1048576) (by norm_num) hx4
  have hc4 : (1683903797/2500000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (7114671513/10000000000) := cos_encl2 _ (825/1024) (isub (1683903797/2500000000) (7114671513/10000000000) (imul_nn (1730990661/2500000000) (6926324057/10000000000) pt48.1 hd4.1 (by norm_num)) (imul_px (-2942929/156250000) (2942929/156250000) pt48.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (7029584387/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (7393771561/10000000000) := sin_encl2 _ (825/1024) (iadd (7029584387/10000000000) (7393771561/10000000000) (imul_nn (1442089683/2000000000) (7212907533/10000000000) pt48.2 hd4.1 (by norm_num)) (imul_px (-45216007/2500000000) (45216007/2500000000) pt48.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (161251129/500000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (711467321/2000000000) := imul_nn (161251129/500000000) (711467321/2000000000) hp4 hc4 (by norm_num)
  have hi4 : (336577547/1000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (1848443331/5000000000) := imul_nn (336577547/1000000000) (1848443331/5000000000) hp4 hs4 (by norm_num)
  have hS4 : (11981976613/5000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (2480532663/1000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (73817781/80000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (5045793131/5000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have e1 := imul_py (-2480532663/2000000000) (-5616551537/5000000000) hM hS4 (by norm_num)
  have e2 := imul_nn (2595156363/5000000000) (3027475879/5000000000) hT hI4 (by norm_num)
  have e3 := icmul (161251129/125000000) (711467321/500000000) (((4:ℕ)):ℝ) (by positivity) hr4 (by norm_num)
  have hPR : (5687739731/10000000000) ≤ PRe 4 σ t ∧ PRe 4 σ t ≤ (282849847/312500000) := iadd (5687739731/10000000000) (282849847/312500000) (iadd (-7212350589/10000000000) (-1294537829/2500000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (13479723689/10000000000) (7441597989/5000000000) hT hS4 (by norm_num)
  have f2 := imul_py (-5045793131/10000000000) (-865052121/2000000000) hM hI4 (by norm_num)
  have f3 := icmul (336577547/250000000) (1848443331/1250000000) (((4:ℕ)):ℝ) (by positivity) hi4 (by norm_num)
  have hPI : (1508718823/5000000000) ≤ PIm 4 σ t ∧ PIm 4 σ t ≤ (6465887229/10000000000) := isub (1508718823/5000000000) (6465887229/10000000000) (isub (8902492147/5000000000) (19928989109/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (5687739731/10000000000)^2 ≤ PRe 4 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (1508718823/5000000000)^2 ≤ PIm 4 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 4 σ t (1/2) (17/32) (3/5) (4194305/8388608) (5687739731/10000000000) (1508718823/5000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp4.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx27 (σ t : ℝ) (h1 : (17/32) ≤ σ) (h2 : σ ≤ (9/16)) (h3 : (9/16) ≤ t) (h4 : t ≤ (3/5)) : ZC σ t := by
  refine ⟨3, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (9/16) ≤ t ∧ t ≤ (3/5) := ⟨h3, h4⟩
  have hM : (-15/32) ≤ σ - 1 ∧ σ - 1 ≤ (-7/16) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2840079/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (1451135/2097152) := rpow_mid 2 (by norm_num) rp30 rp31 h1 h2
  have hx2 : (408709/1048576) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (436091/1048576) := imul_nn (408709/1048576) (436091/1048576) hT hL2 (by norm_num)
  have hd2 := dtrig _ (825/2048) (13691/1048576) (by norm_num) hx2
  have hc2 : (2286893657/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (9250730347/10000000000) := cos_encl2 _ (825/2048) (isub (2286893657/2500000000) (9250730347/10000000000) (imul_nn (1839752081/2000000000) (919954457/1000000000) pt46.1 hd2.1 (by norm_num)) (imul_px (-51185777/10000000000) (51185777/10000000000) pt46.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (118743817/312500000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (1010092177/2500000000) := sin_encl2 _ (825/2048) (iadd (118743817/312500000) (1010092177/2500000000) (imul_nn (783983669/2000000000) (3920252507/10000000000) pt46.2 hd2.1 (by norm_num)) (imul_px (-120116201/10000000000) (120116201/10000000000) pt46.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (6194075251/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (3200544973/5000000000) := imul_nn (6194075251/10000000000) (3200544973/5000000000) hp2 hc2 (by norm_num)
  have hi2 : (514590181/2000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (698938423/2500000000) := imul_nn (514590181/2000000000) (698938423/2500000000) hp2 hs2 (by norm_num)
  have hS2 : (16194075251/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (8200544973/5000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (514590181/2000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (698938423/2500000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9043553/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9359429/16777216) := rpow_mid 3 (by norm_num) rp44 rp45 h1 h2
  have hx3 : (647987/1048576) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (691405/1048576) := imul_nn (647987/1048576) (691405/1048576) hT hL3 (by norm_num)
  have hd3 := dtrig _ (327/512) (21709/1048576) (by norm_num) hx3
  have hc3 : (1580748541/2000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (1630460121/2000000000) := cos_encl2 _ (327/512) (isub (1580748541/2000000000) (1630460121/2000000000) (imul_nn (1605432261/2000000000) (1605776401/2000000000) pt47.1 hd3.1 (by norm_num)) (imul_px (-617093/50000000) (617093/50000000) pt47.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (5793794247/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (1531880199/2500000000) := sin_encl2 _ (327/512) (iadd (5793794247/10000000000) (1531880199/2500000000) (imul_nn (5960018727/10000000000) (1490324079/2500000000) pt47.2 hd3.1 (by norm_num)) (imul_px (-1038903/62500000) (1038903/62500000) pt47.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (852083159/2000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (4547886771/10000000000) := imul_nn (852083159/2000000000) (4547886771/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (390384237/1250000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (3418332091/10000000000) := imul_nn (390384237/1250000000) (3418332091/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (10227245523/5000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (20948976717/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (5696024801/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (6214085783/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have e1 := imul_py (-9819832837/10000000000) (-1118604979/1250000000) hM hS3 (by norm_num)
  have e2 := imul_nn (64080279/200000000) (372845147/1000000000) hT hI3 (by norm_num)
  have e3 := icmul (2556249477/2000000000) (13643660313/10000000000) (((3:ℕ)):ℝ) (by positivity) hr3 (by norm_num)
  have hPR : (3082714249/5000000000) ≤ PRe 3 σ t ∧ PRe 3 σ t ≤ (8423271951/10000000000) := iadd (3082714249/5000000000) (8423271951/10000000000) (iadd (-6615818887/10000000000) (-2610194181/5000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (11505651213/10000000000) (12569386031/10000000000) hT hS3 (by norm_num)
  have f2 := imul_py (-2912852711/10000000000) (-49840217/200000000) hM hI3 (by norm_num)
  have f3 := icmul (1171152711/1250000000) (10254996273/10000000000) (((3:ℕ)):ℝ) (by positivity) hi3 (by norm_num)
  have hPI : (374266579/1000000000) ≤ PIm 3 σ t ∧ PIm 3 σ t ≤ (3056508527/5000000000) := isub (374266579/1000000000) (3056508527/5000000000) (isub (13997662063/10000000000) (7741119371/5000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (3082714249/5000000000)^2 ≤ PRe 3 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (374266579/1000000000)^2 ≤ PIm 3 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 3 σ t (17/32) (9/16) (3/5) (9359429/16777216) (3082714249/5000000000) (374266579/1000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp3.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx28 (σ t : ℝ) (h1 : (9/16) ≤ σ) (h2 : σ ≤ (5/8)) (h3 : (21/40) ≤ t) (h4 : t ≤ (9/16)) : ZC σ t := by
  refine ⟨2, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (21/40) ≤ t ∧ t ≤ (9/16) := ⟨h3, h4⟩
  have hM : (-7/16) ≤ σ - 1 ∧ σ - 1 ≤ (-3/8) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2719669/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11360321/16777216) := rpow_mid 2 (by norm_num) rp3 rp4 h1 h2
  have hx2 : (381579/1048576) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (408949/1048576) := imul_nn (381579/1048576) (408949/1048576) hT hL2 (by norm_num)
  have hd2 := dtrig _ (193/512) (13685/1048576) (by norm_num) hx2
  have hc2 : (4624536707/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (9345944163/10000000000) := cos_encl2 _ (193/512) (isub (4624536707/5000000000) (9345944163/10000000000) (imul_nn (9297112861/10000000000) (2324476179/2500000000) pt42.1 hd2.1 (by norm_num)) (imul_px (-48039447/10000000000) (48039447/10000000000) pt42.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (142369261/400000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (3802239533/10000000000) := sin_encl2 _ (193/512) (iadd (142369261/400000000) (3802239533/10000000000) (imul_nn (3680578787/10000000000) (3680892271/10000000000) pt42.2 hd2.1 (by norm_num)) (imul_px (-60673631/5000000000) (60673631/5000000000) pt42.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (1199456131/2000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (1582099881/2500000000) := imul_nn (1199456131/2000000000) (1582099881/2500000000) hp2 hc2 (by norm_num)
  have hi2 : (2307875547/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (1287301231/5000000000) := imul_nn (2307875547/10000000000) (1287301231/5000000000) hp2 hs2 (by norm_num)
  have hS2 : (3199456131/2000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (4082099881/2500000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (2307875547/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (1287301231/5000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have e1 := imul_py (-892959349/1250000000) (-1199796049/2000000000) hM hS2 (by norm_num)
  have e2 := imul_nn (605817331/5000000000) (289642777/2000000000) hT hI2 (by norm_num)
  have e3 := icmul (1199456131/1000000000) (1582099881/1250000000) (((2:ℕ)):ℝ) (by positivity) hr2 (by norm_num)
  have hPR : (303126059/500000000) ≤ PRe 2 σ t ∧ PRe 2 σ t ≤ (506627043/625000000) := iadd (303126059/500000000) (506627043/625000000) (iadd (-593204013/1000000000) (-113769159/250000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (8398572343/10000000000) (9184724733/10000000000) hT hS2 (by norm_num)
  have f2 := imul_py (-563194289/5000000000) (-86545333/1000000000) hM hI2 (by norm_num)
  have f3 := icmul (2307875547/5000000000) (1287301231/2500000000) (((2:ℕ)):ℝ) (by positivity) hi2 (by norm_num)
  have hPI : (4114820749/10000000000) ≤ PIm 2 σ t ∧ PIm 2 σ t ≤ (5695362217/10000000000) := isub (4114820749/10000000000) (5695362217/10000000000) (isub (9264025673/10000000000) (10311113311/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (303126059/500000000)^2 ≤ PRe 2 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (4114820749/10000000000)^2 ≤ PIm 2 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 2 σ t (9/16) (5/8) (9/16) (11360321/16777216) (303126059/500000000) (4114820749/10000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp2.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx29 (σ t : ℝ) (h1 : (9/16) ≤ σ) (h2 : σ ≤ (5/8)) (h3 : (9/16) ≤ t) (h4 : t ≤ (3/5)) : ZC σ t := by
  refine ⟨3, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (9/16) ≤ t ∧ t ≤ (3/5) := ⟨h3, h4⟩
  have hM : (-7/16) ≤ σ - 1 ∧ σ - 1 ≤ (-3/8) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2719669/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11360321/16777216) := rpow_mid 2 (by norm_num) rp3 rp4 h1 h2
  have hx2 : (408709/1048576) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (436091/1048576) := imul_nn (408709/1048576) (436091/1048576) hT hL2 (by norm_num)
  have hd2 := dtrig _ (825/2048) (13691/1048576) (by norm_num) hx2
  have hc2 : (2286893657/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (9250730347/10000000000) := cos_encl2 _ (825/2048) (isub (2286893657/2500000000) (9250730347/10000000000) (imul_nn (1839752081/2000000000) (919954457/1000000000) pt46.1 hd2.1 (by norm_num)) (imul_px (-51185777/10000000000) (51185777/10000000000) pt46.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (118743817/312500000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (1010092177/2500000000) := sin_encl2 _ (825/2048) (iadd (118743817/312500000) (1010092177/2500000000) (imul_nn (783983669/2000000000) (3920252507/10000000000) pt46.2 hd2.1 (by norm_num)) (imul_px (-120116201/10000000000) (120116201/10000000000) pt46.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (5931466851/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (6263927593/10000000000) := imul_nn (5931466851/10000000000) (6263927593/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (153991641/625000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (273584637/1000000000) := imul_nn (153991641/625000000) (273584637/1000000000) hp2 hs2 (by norm_num)
  have hS2 : (15931466851/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (16263927593/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (153991641/625000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (273584637/1000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (8443431/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4521779/8388608) := rpow_mid 3 (by norm_num) rp40 rp41 h1 h2
  have hx3 : (647987/1048576) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (691405/1048576) := imul_nn (647987/1048576) (691405/1048576) hT hL3 (by norm_num)
  have hd3 := dtrig _ (327/512) (21709/1048576) (by norm_num) hx3
  have hc3 : (1580748541/2000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (1630460121/2000000000) := cos_encl2 _ (327/512) (isub (1580748541/2000000000) (1630460121/2000000000) (imul_nn (1605432261/2000000000) (1605776401/2000000000) pt47.1 hd3.1 (by norm_num)) (imul_px (-617093/50000000) (617093/50000000) pt47.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (5793794247/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (1531880199/2500000000) := sin_encl2 _ (327/512) (iadd (5793794247/10000000000) (1531880199/2500000000) (imul_nn (5960018727/10000000000) (1490324079/2500000000) pt47.2 hd3.1 (by norm_num)) (imul_px (-1038903/62500000) (1038903/62500000) pt47.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (795539691/2000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (13732501/31250000) := imul_nn (795539691/2000000000) (13732501/31250000) hp3 hc3 (by norm_num)
  have hi3 : (91119673/312500000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (412870867/1250000000) := imul_nn (91119673/312500000) (412870867/1250000000) hp3 hs3 (by norm_num)
  have hS3 : (9954582653/5000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (20658327913/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (336230987/625000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (3019406653/5000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have e1 := imul_py (-4519009231/5000000000) (-7465936989/10000000000) hM hS3 (by norm_num)
  have e2 := imul_nn (3026078883/10000000000) (226455499/625000000) hT hI3 (by norm_num)
  have e3 := icmul (2386619073/2000000000) (41197503/31250000) (((3:ℕ)):ℝ) (by positivity) hr3 (by norm_num)
  have hPR : (2960577893/5000000000) ≤ PRe 3 σ t ∧ PRe 3 σ t ≤ (1868110391/2000000000) := iadd (2960577893/5000000000) (1868110391/2000000000) (iadd (-6011939579/10000000000) (-768529801/2000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (2799726371/2500000000) (3098749187/2500000000) hT hS3 (by norm_num)
  have f2 := imul_py (-1320990411/5000000000) (-1008692961/5000000000) hM hI3 (by norm_num)
  have f3 := icmul (273359019/312500000) (1238612601/1250000000) (((3:ℕ)):ℝ) (by positivity) hi3 (by norm_num)
  have hPI : (1653695299/5000000000) ≤ PIm 3 σ t ∧ PIm 3 σ t ≤ (3144744481/5000000000) := isub (1653695299/5000000000) (3144744481/5000000000) (isub (6608145703/5000000000) (1503697757/1000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (2960577893/5000000000)^2 ≤ PRe 3 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (1653695299/5000000000)^2 ≤ PIm 3 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 3 σ t (9/16) (5/8) (3/5) (4521779/8388608) (2960577893/5000000000) (1653695299/5000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp3.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx30 (σ t : ℝ) (h1 : (5/8) ≤ σ) (h2 : σ ≤ (3/4)) (h3 : (9/20) ≤ t) (h4 : t ≤ (21/40)) : ZC σ t := by
  refine ⟨2, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (9/20) ≤ t ∧ t ≤ (21/40) := ⟨h3, h4⟩
  have hM : (-3/8) ≤ σ - 1 ∧ σ - 1 ≤ (-1/4) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (4987895/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (10878681/16777216) := rpow_mid 2 (by norm_num) rp7 rp8 h1 h2
  have hx2 : (81757/262144) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (95395/262144) := imul_nn (81757/262144) (95395/262144) hT hL2 (by norm_num)
  have hd2 := dtrig _ (173/512) (6819/262144) (by norm_num) hx2
  have hc2 : (1168142207/1250000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (4760395377/5000000000) := cos_encl2 _ (173/512) (isub (1168142207/1250000000) (4760395377/5000000000) (imul_nn (117892103/125000000) (943456017/1000000000) pt38.1 hd2.1 (by norm_num)) (imul_px (-10778823/1250000000) (10778823/1250000000) pt38.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (3068440003/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (1780196517/5000000000) := sin_encl2 _ (173/512) (iadd (3068440003/10000000000) (1780196517/5000000000) (imul_nn (3313855751/10000000000) (1657488643/5000000000) pt38.2 hd2.1 (by norm_num)) (imul_px (-61353937/2500000000) (61353937/2500000000) pt38.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (1389162701/2500000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (6173470347/10000000000) := imul_nn (1389162701/2500000000) (6173470347/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (1824504917/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (461725951/2000000000) := imul_nn (1824504917/10000000000) (461725951/2000000000) hp2 hs2 (by norm_num)
  have hS2 : (3889162701/2500000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (16173470347/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (1824504917/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (461725951/2000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have e1 := imul_py (-6065051381/10000000000) (-3889162701/10000000000) hM hS2 (by norm_num)
  have e2 := imul_nn (205256803/2500000000) (606015311/5000000000) hT hI2 (by norm_num)
  have e3 := icmul (1389162701/1250000000) (6173470347/5000000000) (((2:ℕ)):ℝ) (by positivity) hr2 (by norm_num)
  have hPR : (5869277439/10000000000) ≤ PRe 2 σ t ∧ PRe 2 σ t ≤ (1933961723/2000000000) := iadd (5869277439/10000000000) (1933961723/2000000000) (iadd (-5244024169/10000000000) (-2677132079/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (7000492861/10000000000) (8491071933/10000000000) hT hS2 (by norm_num)
  have f2 := imul_py (-865736159/10000000000) (-456126229/10000000000) hM hI2 (by norm_num)
  have f3 := icmul (1824504917/5000000000) (461725951/1000000000) (((2:ℕ)):ℝ) (by positivity) hi2 (by norm_num)
  have hPI : (141967979/500000000) ≤ PIm 2 σ t ∧ PIm 2 σ t ≤ (2853899129/5000000000) := isub (141967979/500000000) (2853899129/5000000000) (isub (745661909/1000000000) (2339202023/2500000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (5869277439/10000000000)^2 ≤ PRe 2 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (141967979/500000000)^2 ≤ PIm 2 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 2 σ t (5/8) (3/4) (21/40) (10878681/16777216) (5869277439/10000000000) (141967979/500000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp2.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx31 (σ t : ℝ) (h1 : (5/8) ≤ σ) (h2 : σ ≤ (11/16)) (h3 : (21/40) ≤ t) (h4 : t ≤ (3/5)) : ZC σ t := by
  refine ⟨2, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (21/40) ≤ t ∧ t ≤ (3/5) := ⟨h3, h4⟩
  have hM : (-3/8) ≤ σ - 1 ∧ σ - 1 ≤ (-5/16) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (651091/1048576) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (10878681/16777216) := rpow_mid 2 (by norm_num) rp52 rp53 h1 h2
  have hx2 : (381579/1048576) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (436597/1048576) := imul_nn (381579/1048576) (436597/1048576) hT hL2 (by norm_num)
  have hd2 := dtrig _ (799/2048) (27509/1048576) (by norm_num) hx2
  have hc2 : (4572806923/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (934834491/1000000000) := cos_encl2 _ (799/2048) (isub (4572806923/5000000000) (934834491/1000000000) (imul_nn (36114797/39062500) (2312142681/2500000000) pt51.1 hd2.1 (by norm_num)) (imul_px (-49887093/5000000000) (49887093/5000000000) pt51.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (3559207067/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (2022890721/5000000000) := sin_encl2 _ (799/2048) (iadd (3559207067/10000000000) (2022890721/5000000000) (imul_nn (3801839869/10000000000) (23769679/62500000) pt51.2 hd2.1 (by norm_num)) (imul_px (-121316401/5000000000) (121316401/5000000000) pt51.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (354923419/625000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (1515413257/2500000000) := imul_nn (354923419/625000000) (1515413257/2500000000) hp2 hc2 (by norm_num)
  have hi2 : (1105007023/5000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (1311682633/5000000000) := imul_nn (1105007023/5000000000) (1311682633/5000000000) hp2 hs2 (by norm_num)
  have hS2 : (979923419/625000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (4015413257/2500000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (1105007023/5000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (1311682633/5000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have e1 := imul_py (-3011559943/5000000000) (-979923419/2000000000) hM hS2 (by norm_num)
  have e2 := imul_nn (580128687/5000000000) (39350479/250000000) hT hI2 (by norm_num)
  have e3 := icmul (354923419/312500000) (1515413257/1250000000) (((2:ℕ)):ℝ) (by positivity) hr2 (by norm_num)
  have hPR : (405917931/625000000) ≤ PRe 2 σ t ∧ PRe 2 σ t ≤ (8797708121/10000000000) := iadd (405917931/625000000) (8797708121/10000000000) (iadd (-303928907/625000000) (-665119587/2000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (8231356719/10000000000) (9636991817/10000000000) hT hS2 (by norm_num)
  have f2 := imul_py (-39350479/400000000) (-690629389/10000000000) hM hI2 (by norm_num)
  have f3 := icmul (1105007023/2500000000) (1311682633/2500000000) (((2:ℕ)):ℝ) (by positivity) hi2 (by norm_num)
  have hPI : (459406947/1250000000) ≤ PIm 2 σ t ∧ PIm 2 σ t ≤ (62007257/100000000) := isub (459406947/1250000000) (62007257/100000000) (isub (2230496527/2500000000) (82974639/78125000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (405917931/625000000)^2 ≤ PRe 2 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (459406947/1250000000)^2 ≤ PIm 2 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 2 σ t (5/8) (11/16) (3/5) (10878681/16777216) (405917931/625000000) (459406947/1250000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp2.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx32 (σ t : ℝ) (h1 : (11/16) ≤ σ) (h2 : σ ≤ (3/4)) (h3 : (21/40) ≤ t) (h4 : t ≤ (3/5)) : ZC σ t := by
  refine ⟨2, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (21/40) ≤ t ∧ t ≤ (3/5) := ⟨h3, h4⟩
  have hM : (-5/16) ≤ σ - 1 ∧ σ - 1 ≤ (-1/4) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (4987895/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (10417461/16777216) := rpow_mid 2 (by norm_num) rp54 rp55 h1 h2
  have hx2 : (381579/1048576) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (436597/1048576) := imul_nn (381579/1048576) (436597/1048576) hT hL2 (by norm_num)
  have hd2 := dtrig _ (799/2048) (27509/1048576) (by norm_num) hx2
  have hc2 : (4572806923/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (934834491/1000000000) := cos_encl2 _ (799/2048) (isub (4572806923/5000000000) (934834491/1000000000) (imul_nn (36114797/39062500) (2312142681/2500000000) pt51.1 hd2.1 (by norm_num)) (imul_px (-49887093/5000000000) (49887093/5000000000) pt51.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (3559207067/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (2022890721/5000000000) := sin_encl2 _ (799/2048) (iadd (3559207067/10000000000) (2022890721/5000000000) (imul_nn (3801839869/10000000000) (23769679/62500000) pt51.2 hd2.1 (by norm_num)) (imul_px (-121316401/5000000000) (121316401/5000000000) pt51.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (339875829/625000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (36279119/62500000) := imul_nn (339875829/625000000) (36279119/62500000) hp2 hc2 (by norm_num)
  have hi2 : (529079173/2500000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (1256071639/5000000000) := imul_nn (529079173/2500000000) (1256071639/5000000000) hp2 hs2 (by norm_num)
  have hS2 : (964875829/625000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (98779119/62500000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (529079173/2500000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (1256071639/5000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have e1 := imul_py (-98779119/200000000) (-964875829/2500000000) hM hS2 (by norm_num)
  have e2 := imul_nn (1111066263/10000000000) (1507285967/10000000000) hT hI2 (by norm_num)
  have e3 := icmul (339875829/312500000) (36279119/31250000) (((2:ℕ)):ℝ) (by positivity) hr2 (by norm_num)
  have hPR : (7048136841/10000000000) ≤ PRe 2 σ t ∧ PRe 2 σ t ≤ (9257100731/10000000000) := iadd (7048136841/10000000000) (9257100731/10000000000) (iadd (-3827889687/10000000000) (-2352217349/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (8104956963/10000000000) (296337357/312500000) hT hS2 (by norm_num)
  have f2 := imul_py (-31401791/400000000) (-529079173/10000000000) hM hI2 (by norm_num)
  have f3 := icmul (529079173/1250000000) (1256071639/2500000000) (((2:ℕ)):ℝ) (by positivity) hi2 (by norm_num)
  have hPI : (180487479/500000000) ≤ PIm 2 σ t ∧ PIm 2 σ t ≤ (1207041363/2000000000) := isub (180487479/500000000) (1207041363/2000000000) (isub (1079254517/1250000000) (10267840199/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (7048136841/10000000000)^2 ≤ PRe 2 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (180487479/500000000)^2 ≤ PIm 2 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 2 σ t (11/16) (3/4) (3/5) (10417461/16777216) (7048136841/10000000000) (180487479/500000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp2.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx33 (σ t : ℝ) (h1 : (3/4) ≤ σ) (h2 : σ ≤ (1)) (h3 : (3/10) ≤ t) (h4 : t ≤ (9/20)) : ZC σ t := by
  refine ⟨2, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (3/10) ≤ t ∧ t ≤ (9/20) := ⟨h3, h4⟩
  have hM : (-1/4) ≤ σ - 1 ∧ σ - 1 ≤ (0) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (4194303/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (9975795/16777216) := rpow_mid 2 (by norm_num) rp16 rp17 h1 h2
  have hx2 : (54425/262144) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (81767/262144) := imul_nn (54425/262144) (81767/262144) hT hL2 (by norm_num)
  have hd2 := dtrig _ (133/512) (13671/262144) (by norm_num) hx2
  have hc2 : (9517408531/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (9798453301/10000000000) := cos_encl2 _ (133/512) (isub (9517408531/10000000000) (9798453301/10000000000) (imul_nn (9651359783/10000000000) (9664502049/10000000000) pt33.1 hd2.1 (by norm_num)) (imul_px (-33487813/2500000000) (33487813/2500000000) pt33.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (2061036841/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (1536275637/5000000000) := sin_encl2 _ (133/512) (iadd (2061036841/10000000000) (1536275637/5000000000) (imul_nn (2565047643/10000000000) (321067559/1250000000) pt33.2 hd2.1 (by norm_num)) (imul_px (-252005401/5000000000) (252005401/5000000000) pt33.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (475870313/1000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (5826196757/10000000000) := imul_nn (475870313/1000000000) (5826196757/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (515259087/5000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (182695041/1000000000) := imul_nn (515259087/5000000000) (182695041/1000000000) hp2 hs2 (by norm_num)
  have hS2 : (1475870313/1000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (15826196757/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (515259087/5000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (182695041/1000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have e1 := imul_py (-395654919/1000000000) (0) hM hS2 (by norm_num)
  have e2 := imul_nn (77288863/2500000000) (164425537/2000000000) hT hI2 (by norm_num)
  have e3 := icmul (475870313/500000000) (5826196757/5000000000) (((2:ℕ)):ℝ) (by positivity) hr2 (by norm_num)
  have hPR : (2935006261/5000000000) ≤ PRe 2 σ t ∧ PRe 2 σ t ≤ (12474521199/10000000000) := iadd (2935006261/5000000000) (12474521199/10000000000) (iadd (-1823696869/5000000000) (164425537/2000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (4427610939/10000000000) (7121788541/10000000000) hT hS2 (by norm_num)
  have f2 := imul_py (-456737603/10000000000) (0) hM hI2 (by norm_num)
  have f3 := icmul (515259087/2500000000) (182695041/500000000) (((2:ℕ)):ℝ) (by positivity) hi2 (by norm_num)
  have hPI : (773710119/10000000000) ≤ PIm 2 σ t ∧ PIm 2 σ t ≤ (1379372449/2500000000) := isub (773710119/10000000000) (1379372449/2500000000) (isub (4427610939/10000000000) (118414471/156250000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (2935006261/5000000000)^2 ≤ PRe 2 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (773710119/10000000000)^2 ≤ PIm 2 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 2 σ t (3/4) (1) (9/20) (9975795/16777216) (2935006261/5000000000) (773710119/10000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp2.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx34 (σ t : ℝ) (h1 : (3/4) ≤ σ) (h2 : σ ≤ (1)) (h3 : (9/20) ≤ t) (h4 : t ≤ (3/5)) : ZC σ t := by
  refine ⟨2, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (9/20) ≤ t ∧ t ≤ (3/5) := ⟨h3, h4⟩
  have hM : (-1/4) ≤ σ - 1 ∧ σ - 1 ≤ (0) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (4194303/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (9975795/16777216) := rpow_mid 2 (by norm_num) rp16 rp17 h1 h2
  have hx2 : (326789/1048576) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (436091/1048576) := imul_nn (326789/1048576) (436091/1048576) hT hL2 (by norm_num)
  have hd2 := dtrig _ (745/2048) (54651/1048576) (by norm_num) hx2
  have hc2 : (2286872319/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (4765531399/5000000000) := cos_encl2 _ (745/2048) (isub (2286872319/2500000000) (4765531399/5000000000) (imul_nn (1866585877/2000000000) (9345622689/10000000000) pt56.1 hd2.1 (by norm_num)) (imul_px (-185440109/10000000000) (185440109/10000000000) pt56.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (12264307/40000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (2022541519/5000000000) := sin_encl2 _ (745/2048) (iadd (12264307/40000000) (2022541519/5000000000) (imul_nn (3553163643/10000000000) (711599229/2000000000) pt56.2 hd2.1 (by norm_num)) (imul_px (-487086893/10000000000) (487086893/10000000000) pt56.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (4573743547/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (566720537/1000000000) := imul_nn (4573743547/10000000000) (566720537/1000000000) hp2 hc2 (by norm_num)
  have hi2 : (1533038009/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (601305353/2500000000) := imul_nn (1533038009/10000000000) (601305353/2500000000) hp2 hs2 (by norm_num)
  have hS2 : (14573743547/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (1566720537/1000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (1533038009/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (601305353/2500000000) := SI_step 1 hI1 hi2 (by norm_num)
  have e1 := imul_py (-3916801343/10000000000) (0) hM hS2 (by norm_num)
  have e2 := imul_nn (21558347/312500000) (90195803/625000000) hT hI2 (by norm_num)
  have e3 := icmul (4573743547/5000000000) (566720537/500000000) (((2:ℕ)):ℝ) (by positivity) hr2 (by norm_num)
  have hPR : (1184110571/2000000000) ≤ PRe 2 σ t ∧ PRe 2 σ t ≤ (3194385897/2500000000) := iadd (1184110571/2000000000) (3194385897/2500000000) (iadd (-3226934239/10000000000) (90195803/625000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (1639546149/2500000000) (4700161611/5000000000) hT hS2 (by norm_num)
  have f2 := imul_py (-601305353/10000000000) (0) hM hI2 (by norm_num)
  have f3 := icmul (1533038009/5000000000) (601305353/1250000000) (((2:ℕ)):ℝ) (by positivity) hi2 (by norm_num)
  have hPI : (436935443/2500000000) ≤ PIm 2 σ t ∧ PIm 2 σ t ≤ (6935552557/10000000000) := isub (436935443/2500000000) (6935552557/10000000000) (isub (1639546149/2500000000) (400065143/400000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (1184110571/2000000000)^2 ≤ PRe 2 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (436935443/2500000000)^2 ≤ PIm 2 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 2 σ t (3/4) (1) (3/5) (9975795/16777216) (1184110571/2000000000) (436935443/2500000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp2.2 hdR hdI (by norm_num)

-- @@PRELUDE_END
theorem cover (σ t : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (1)) (h3 : (0) ≤ t) (h4 : t ≤ (3/5)) : ZC σ t := by
  rcases le_total t (3/10) with g1 | g1
  · 
    rcases le_total σ (3/4) with g2 | g2
    · 
      rcases le_total t (3/20) with g3 | g3
      · 
        rcases le_total σ (5/8) with g4 | g4
        · 
          rcases le_total t (3/40) with g5 | g5
          · 
            rcases le_total σ (9/16) with g6 | g6
            · 
              exact bx0 σ t h1 g6 h3 g5
            · 
              exact bx1 σ t g6 g4 h3 g5
          · 
            rcases le_total σ (9/16) with g7 | g7
            · 
              exact bx2 σ t h1 g7 g5 g3
            · 
              exact bx3 σ t g7 g4 g5 g3
        · 
          exact bx4 σ t g4 g2 h3 g3
      · 
        rcases le_total σ (5/8) with g8 | g8
        · 
          rcases le_total t (9/40) with g9 | g9
          · 
            rcases le_total σ (9/16) with g10 | g10
            · 
              exact bx5 σ t h1 g10 g3 g9
            · 
              exact bx6 σ t g10 g8 g3 g9
          · 
            rcases le_total σ (9/16) with g11 | g11
            · 
              exact bx7 σ t h1 g11 g9 g1
            · 
              exact bx8 σ t g11 g8 g9 g1
        · 
          exact bx9 σ t g8 g2 g3 g1
    · 
      exact bx10 σ t g2 h2 h3 g1
  · 
    rcases le_total σ (3/4) with g12 | g12
    · 
      rcases le_total t (9/20) with g13 | g13
      · 
        rcases le_total σ (5/8) with g14 | g14
        · 
          rcases le_total t (3/8) with g15 | g15
          · 
            rcases le_total σ (9/16) with g16 | g16
            · 
              rcases le_total t (27/80) with g17 | g17
              · 
                exact bx11 σ t h1 g16 g1 g17
              · 
                exact bx12 σ t h1 g16 g17 g15
            · 
              exact bx13 σ t g16 g14 g1 g15
          · 
            rcases le_total σ (9/16) with g18 | g18
            · 
              rcases le_total t (33/80) with g19 | g19
              · 
                exact bx14 σ t h1 g18 g15 g19
              · 
                rcases le_total σ (17/32) with g20 | g20
                · 
                  exact bx15 σ t h1 g20 g19 g13
                · 
                  exact bx16 σ t g20 g18 g19 g13
            · 
              exact bx17 σ t g18 g14 g15 g13
        · 
          exact bx18 σ t g14 g12 g1 g13
      · 
        rcases le_total σ (5/8) with g21 | g21
        · 
          rcases le_total t (21/40) with g22 | g22
          · 
            rcases le_total σ (9/16) with g23 | g23
            · 
              rcases le_total t (39/80) with g24 | g24
              · 
                rcases le_total σ (17/32) with g25 | g25
                · 
                  exact bx19 σ t h1 g25 g13 g24
                · 
                  exact bx20 σ t g25 g23 g13 g24
              · 
                rcases le_total σ (17/32) with g26 | g26
                · 
                  exact bx21 σ t h1 g26 g24 g22
                · 
                  exact bx22 σ t g26 g23 g24 g22
            · 
              exact bx23 σ t g23 g21 g13 g22
          · 
            rcases le_total σ (9/16) with g27 | g27
            · 
              rcases le_total t (9/16) with g28 | g28
              · 
                rcases le_total σ (17/32) with g29 | g29
                · 
                  exact bx24 σ t h1 g29 g22 g28
                · 
                  exact bx25 σ t g29 g27 g22 g28
              · 
                rcases le_total σ (17/32) with g30 | g30
                · 
                  exact bx26 σ t h1 g30 g28 h4
                · 
                  exact bx27 σ t g30 g27 g28 h4
            · 
              rcases le_total t (9/16) with g31 | g31
              · 
                exact bx28 σ t g27 g21 g22 g31
              · 
                exact bx29 σ t g27 g21 g31 h4
        · 
          rcases le_total t (21/40) with g32 | g32
          · 
            exact bx30 σ t g21 g12 g13 g32
          · 
            rcases le_total σ (11/16) with g33 | g33
            · 
              exact bx31 σ t g21 g33 g32 h4
            · 
              exact bx32 σ t g33 g12 g32 h4
    · 
      rcases le_total t (9/20) with g34 | g34
      · 
        exact bx33 σ t g12 h2 g1 g34
      · 
        exact bx34 σ t g12 h2 g34 h4

theorem zeta_ne_zero_rect (s : ℂ) : (1/2) ≤ s.re → s.re < 1 → |s.im| ≤ (3/5) → riemannZeta s ≠ 0 := by
  intro h1 h2 h3
  exact zeta_of_ZC s (by linarith) h2 (cover s.re |s.im| h1 h2.le (abs_nonneg _) h3)

end RB_T060
end EM

#print axioms EM.RB_T060.zeta_ne_zero_rect
