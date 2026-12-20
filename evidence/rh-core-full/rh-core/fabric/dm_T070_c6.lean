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

-- @@PRELUDE_END

namespace RB_T070_c6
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

theorem logb5 : (1609437912433167/1000000000000000) ≤ Real.log (((5:ℕ)):ℝ) ∧ Real.log (((5:ℕ)):ℝ) ≤ (160943791243499/100000000000000) :=
  log_next 4 (by norm_num) 40 (693147180559479/500000000000000) (69314718056039/50000000000000) (1609437912433167/1000000000000000) (160943791243499/100000000000000) logb4.1 logb4.2
    (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])

theorem pt0 : ((2270190529/2500000000) ≤ Real.cos (885/2048) ∧ Real.cos (885/2048) ≤ (9080762117/10000000000)) ∧ ((4188049591/10000000000) ≤ Real.sin (885/2048) ∧ Real.sin (885/2048) ≤ (523506199/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp1 : (11609075/16777216) ≤ (((2:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 2 (by norm_num) (17/32) 17 32 (11609075/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp2 : (((2:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (5931643/8388608) :=
  rpow_hi 2 (by norm_num) (1/2) 16 32 (5931643/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt3 : ((30975279/40000000) ≤ Real.cos (1403/2048) ∧ Real.cos (1403/2048) ≤ (7743819751/10000000000)) ∧ ((1265436773/2000000000) ≤ Real.sin (1403/2048) ∧ Real.sin (1403/2048) ≤ (3163591933/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp4 : (146241/262144) ≤ (((3:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 3 (by norm_num) (17/32) 17 32 (146241/262144) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp5 : (((3:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (9686333/16777216) :=
  rpow_hi 3 (by norm_num) (1/2) 16 32 (9686333/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt6 : ((6492048123/10000000000) ≤ Real.cos (885/1024) ∧ Real.cos (885/1024) ≤ (1623012031/2500000000)) ∧ ((3803068207/5000000000) ≤ Real.sin (885/1024) ∧ Real.sin (885/1024) ≤ (1521227283/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp7 : (2008239/4194304) ≤ (((4:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 4 (by norm_num) (17/32) 17 32 (2008239/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp8 : (((4:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (4194305/8388608) :=
  rpow_hi 4 (by norm_num) (1/2) 16 32 (4194305/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt9 : ((1803266187/2000000000) ≤ Real.cos (229/512) ∧ Real.cos (229/512) ≤ (1127041367/1250000000)) ∧ ((432501751/1000000000) ≤ Real.sin (229/512) ∧ Real.sin (229/512) ≤ (4325017511/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt10 : ((3795117517/5000000000) ≤ Real.cos (363/512) ∧ Real.cos (363/512) ≤ (1518047007/2000000000)) ∧ ((1627658059/2500000000) ≤ Real.sin (363/512) ∧ Real.sin (363/512) ≤ (6510632237/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt11 : ((3129422353/5000000000) ≤ Real.cos (229/256) ∧ Real.cos (229/256) ≤ (6258844707/10000000000)) ∧ ((1559831567/2000000000) ≤ Real.sin (229/256) ∧ Real.sin (229/256) ≤ (1949789459/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt12 : ((904776619/1000000000) ≤ Real.cos (901/2048) ∧ Real.cos (901/2048) ≤ (9047766191/10000000000)) ∧ ((851772903/2000000000) ≤ Real.sin (901/2048) ∧ Real.sin (901/2048) ≤ (1064716129/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp13 : (2840079/4194304) ≤ (((2:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 2 (by norm_num) (9/16) 18 32 (2840079/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp14 : (((2:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (1451135/2097152) :=
  rpow_hi 2 (by norm_num) (17/32) 17 32 (1451135/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt15 : ((3834571521/5000000000) ≤ Real.cos (1427/2048) ∧ Real.cos (1427/2048) ≤ (7669143043/10000000000)) ∧ ((6417495227/10000000000) ≤ Real.sin (1427/2048) ∧ Real.sin (1427/2048) ≤ (1604373807/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp16 : (9043553/16777216) ≤ (((3:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 3 (by norm_num) (9/16) 18 32 (9043553/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp17 : (((3:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (9359429/16777216) :=
  rpow_hi 3 (by norm_num) (17/32) 17 32 (9359429/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt18 : ((8949833969/10000000000) ≤ Real.cos (947/2048) ∧ Real.cos (947/2048) ≤ (894983397/1000000000)) ∧ ((4460994499/10000000000) ≤ Real.sin (947/2048) ∧ Real.sin (947/2048) ≤ (8921989/20000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt19 : ((1858076387/2500000000) ≤ Real.cos (1501/2048) ∧ Real.cos (1501/2048) ≤ (7432305549/10000000000)) ∧ ((334517691/500000000) ≤ Real.sin (1501/2048) ∧ Real.sin (1501/2048) ≤ (6690353821/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt20 : ((1203981123/2000000000) ≤ Real.cos (947/1024) ∧ Real.cos (947/1024) ≤ (376244101/625000000)) ∧ ((7985032021/10000000000) ≤ Real.sin (947/1024) ∧ Real.sin (947/1024) ≤ (3992516011/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt21 : ((4440643227/5000000000) ≤ Real.cos (489/1024) ∧ Real.cos (489/1024) ≤ (1776257291/2000000000)) ∧ ((4595949403/10000000000) ≤ Real.sin (489/1024) ∧ Real.sin (489/1024) ≤ (1148987351/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt22 : ((7270121693/10000000000) ≤ Real.cos (775/1024) ∧ Real.cos (775/1024) ≤ (3635060847/5000000000)) ∧ ((343312287/500000000) ≤ Real.sin (775/1024) ∧ Real.sin (775/1024) ≤ (6866245741/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt23 : ((1155089963/2000000000) ≤ Real.cos (489/512) ∧ Real.cos (489/512) ≤ (721931227/1250000000)) ∧ ((2040897159/2500000000) ≤ Real.sin (489/512) ∧ Real.sin (489/512) ≤ (8163588637/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt24 : ((891316811/2000000000) ≤ Real.cos (2271/2048) ∧ Real.cos (2271/2048) ≤ (557073007/1250000000)) ∧ ((8952030973/10000000000) ≤ Real.sin (2271/2048) ∧ Real.sin (2271/2048) ≤ (4476015487/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp25 : (3567483/8388608) ≤ (((5:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 5 (by norm_num) (17/32) 17 32 (3567483/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp26 : (((5:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (3751501/8388608) :=
  rpow_hi 5 (by norm_num) (1/2) 16 32 (3751501/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt27 : ((4457354839/5000000000) ≤ Real.cos (963/2048) ∧ Real.cos (963/2048) ≤ (8914709679/10000000000)) ∧ ((4530778227/10000000000) ≤ Real.sin (963/2048) ∧ Real.sin (963/2048) ≤ (1132694557/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt28 : ((294003379/400000000) ≤ Real.cos (763/1024) ∧ Real.cos (763/1024) ≤ (1837521119/2500000000)) ∧ ((6780579489/10000000000) ≤ Real.sin (763/1024) ∧ Real.sin (763/1024) ≤ (678057949/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt29 : ((2949176709/5000000000) ≤ Real.cos (1925/2048) ∧ Real.cos (1925/2048) ≤ (5898353419/10000000000)) ∧ ((8075235411/10000000000) ≤ Real.sin (1925/2048) ∧ Real.sin (1925/2048) ≤ (2018808853/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp30 : (7692385/16777216) ≤ (((4:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 4 (by norm_num) (9/16) 18 32 (7692385/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp31 : (((4:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (8032961/16777216) :=
  rpow_hi 4 (by norm_num) (17/32) 17 32 (8032961/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp32 : (2719669/4194304) ≤ (((2:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 2 (by norm_num) (5/8) 10 16 (2719669/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp33 : (((2:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (11360321/16777216) :=
  rpow_hi 2 (by norm_num) (9/16) 9 16 (11360321/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp34 : (8443431/16777216) ≤ (((3:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 3 (by norm_num) (5/8) 10 16 (8443431/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp35 : (((3:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (4521779/8388608) :=
  rpow_hi 3 (by norm_num) (9/16) 9 16 (4521779/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp36 : (1389611/2097152) ≤ (((2:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 2 (by norm_num) (19/32) 19 32 (1389611/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp37 : (((2:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (11360321/16777216) :=
  rpow_hi 2 (by norm_num) (9/16) 18 32 (11360321/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp38 : (4369171/8388608) ≤ (((3:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 3 (by norm_num) (19/32) 19 32 (4369171/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp39 : (((3:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (4521779/8388608) :=
  rpow_hi 3 (by norm_num) (9/16) 18 32 (4521779/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp40 : (2719669/4194304) ≤ (((2:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 2 (by norm_num) (5/8) 20 32 (2719669/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp41 : (((2:ℕ)):ℝ)^(-((19/32):ℝ)) ≤ (11116893/16777216) :=
  rpow_hi 2 (by norm_num) (19/32) 19 32 (11116893/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx0 (σ t : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (17/32)) (h3 : (49/80) ≤ t) (h4 : t ≤ (203/320)) : ZC σ t := by
  refine ⟨4, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (49/80) ≤ t ∧ t ≤ (203/320) := ⟨h3, h4⟩
  have hM : (-1/2) ≤ σ - 1 ∧ σ - 1 ≤ (-15/32) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11609075/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5931643/8388608) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2 : (445165/1048576) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (461075/1048576) := imul_nn (445165/1048576) (461075/1048576) hT hL2 (by norm_num)
  have hd2 := dtrig _ (885/2048) (7955/1048576) (by norm_num) hx2
  have hc2 : (9048728243/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (9112534669/10000000000) := cos_encl2 _ (885/2048) (isub (9048728243/10000000000) (9112534669/10000000000) (imul_nn (1816100159/2000000000) (9080762117/10000000000) pt0.1 hd2.1 (by norm_num)) (imul_px (-3971569/1250000000) (3971569/1250000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (4119038057/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (851388121/2000000000) := sin_encl2 _ (885/2048) (iadd (4119038057/10000000000) (851388121/2000000000) (imul_nn (418792907/1000000000) (523506199/1250000000) pt0.2 hd2.1 (by norm_num)) (imul_px (-68891013/10000000000) (68891013/10000000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (1252262173/2000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (3221768289/5000000000) := imul_nn (1252262173/2000000000) (3221768289/5000000000) hp2 hc2 (by norm_num)
  have hi2 : (71254703/250000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (3010112279/10000000000) := imul_nn (71254703/250000000) (3010112279/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (3252262173/2000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (8221768289/5000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (71254703/250000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (3010112279/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (146241/262144) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9686333/16777216) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3 : (352793/524288) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (365543/524288) := imul_nn (352793/524288) (365543/524288) hT hL3 (by norm_num)
  have hd3 := dtrig _ (1403/2048) (6375/524288) (by norm_num) hx3
  have hc3 : (7666312861/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (7820754179/10000000000) := cos_encl2 _ (1403/2048) (isub (7666312861/10000000000) (7820754179/10000000000) (imul_nn (7743247289/10000000000) (7743819751/10000000000) pt3.1 hd3.1 (by norm_num)) (imul_px (-19233607/2500000000) (19233607/2500000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (1558139083/2500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (3210671831/5000000000) := sin_encl2 _ (1403/2048) (iadd (1558139083/2500000000) (3210671831/5000000000) (imul_nn (197709879/312500000) (3163591933/5000000000) pt3.2 hd3.1 (by norm_num)) (imul_px (-23539949/2500000000) (23539949/2500000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (4276768719/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (564414481/1250000000) := imul_nn (4276768719/10000000000) (564414481/1250000000) hp3 hc3 (by norm_num)
  have hi3 : (434615741/1250000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (1853682787/5000000000) := imul_nn (434615741/1250000000) (1853682787/5000000000) hp3 hs3 (by norm_num)
  have hS3 : (641814987/312500000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (10479426213/5000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (98861157/156250000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (6717477853/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (2008239/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (4194305/8388608) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4 : (445165/524288) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (461075/524288) := imul_nn (445165/524288) (461075/524288) hT hL4 (by norm_num)
  have hd4 := dtrig _ (885/1024) (7955/524288) (by norm_num) hx4
  have hc4 : (1275178647/2000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (1651863929/2500000000) := cos_encl2 _ (885/1024) (isub (1275178647/2000000000) (1651863929/2500000000) (imul_nn (6491300827/10000000000) (1623012031/2500000000) pt6.1 hd4.1 (by norm_num)) (imul_px (-14425949/1250000000) (14425949/1250000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (75067573/100000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (7704639991/10000000000) := sin_encl2 _ (885/1024) (iadd (75067573/100000000) (7704639991/10000000000) (imul_nn (1901315219/2500000000) (1521227283/2000000000) pt6.2 hd4.1 (by norm_num)) (imul_px (-12312947/1250000000) (12312947/1250000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (3052787173/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (1651864323/5000000000) := imul_nn (3052787173/10000000000) (1651864323/5000000000) hp4 hc4 (by norm_num)
  have hi4 : (3594246571/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (1926160457/5000000000) := imul_nn (3594246571/10000000000) (1926160457/5000000000) hp4 hs4 (by norm_num)
  have hS4 : (23590866757/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (1516411317/625000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (9921360619/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (10569798767/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have e1 := imul_py (-1516411317/1250000000) (-1382277349/1250000000) hM hS4 (by norm_num)
  have e2 := imul_nn (6076833379/10000000000) (6705216093/10000000000) hT hI4 (by norm_num)
  have e3 := icmul (3052787173/2500000000) (1651864323/1250000000) (((4:ℕ)):ℝ) (by positivity) hr4 (by norm_num)
  have hPR : (1231338307/2000000000) ≤ PRe 4 σ t ∧ PRe 4 σ t ≤ (1772382377/2000000000) := iadd (1231338307/2000000000) (1772382377/2000000000) (iadd (-6054457157/10000000000) (-4353002699/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (225771967/156250000) (3847893717/2500000000) hT hS4 (by norm_num)
  have f2 := imul_py (-660612423/1250000000) (-465063779/1000000000) hM hI4 (by norm_num)
  have f3 := icmul (3594246571/2500000000) (1926160457/1250000000) (((4:ℕ)):ℝ) (by positivity) hi4 (by norm_num)
  have hPI : (1845380011/5000000000) ≤ PIm 4 σ t ∧ PIm 4 σ t ≤ (196858999/312500000) := isub (1845380011/5000000000) (196858999/312500000) (isub (9550021839/5000000000) (5169118563/2500000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (1231338307/2000000000)^2 ≤ PRe 4 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (1845380011/5000000000)^2 ≤ PIm 4 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 4 σ t (1/2) (17/32) (203/320) (4194305/8388608) (1231338307/2000000000) (1845380011/5000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp4.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx1 (σ t : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (17/32)) (h3 : (203/320) ≤ t) (h4 : t ≤ (21/32)) : ZC σ t := by
  refine ⟨4, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (203/320) ≤ t ∧ t ≤ (21/32) := ⟨h3, h4⟩
  have hM : (-1/2) ≤ σ - 1 ∧ σ - 1 ≤ (-15/32) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11609075/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5931643/8388608) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2 : (230505/524288) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (238487/524288) := imul_nn (230505/524288) (238487/524288) hT hL2 (by norm_num)
  have hd2 := dtrig _ (229/512) (3991/524288) (by norm_num) hx2
  have hc2 : (4491573341/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (4524626979/5000000000) := cos_encl2 _ (229/512) (isub (4491573341/5000000000) (4524626979/5000000000) (imul_nn (1127008713/1250000000) (1127041367/1250000000) pt9.1 hd2.1 (by norm_num)) (imul_px (-16461511/5000000000) (16461511/5000000000) pt9.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (425625783/1000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (2196825941/5000000000) := sin_encl2 _ (229/512) (iadd (425625783/1000000000) (2196825941/5000000000) (imul_nn (4324892201/10000000000) (4325017511/10000000000) pt9.2 hd2.1 (by norm_num)) (imul_px (-68634371/10000000000) (68634371/10000000000) pt9.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (6215931389/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (1599697587/2500000000) := imul_nn (6215931389/10000000000) (1599697587/2500000000) hp2 hc2 (by norm_num)
  have hi2 : (2945137999/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (3106781773/10000000000) := imul_nn (2945137999/10000000000) (3106781773/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (16215931389/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (4099697587/2500000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (2945137999/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (3106781773/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (146241/262144) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9686333/16777216) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3 : (365393/524288) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (378031/524288) := imul_nn (365393/524288) (378031/524288) hT hL3 (by norm_num)
  have hd3 := dtrig _ (363/512) (6319/524288) (by norm_num) hx3
  have hc3 : (7511214111/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (1533740933/2000000000) := cos_encl2 _ (363/512) (isub (7511214111/10000000000) (1533740933/2000000000) (imul_nn (7589683741/10000000000) (1518047007/2000000000) pt10.1 hd3.1 (by norm_num)) (imul_px (-7846963/1000000000) (7846963/1000000000) pt10.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (3209338887/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (6602113819/10000000000) := sin_encl2 _ (363/512) (iadd (3209338887/5000000000) (6602113819/10000000000) (imul_nn (1627539839/2500000000) (6510632237/10000000000) pt10.2 hd3.1 (by norm_num)) (imul_px (-45740791/5000000000) (45740791/5000000000) pt10.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (1047561133/2500000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (885505999/2000000000) := imul_nn (1047561133/2500000000) (885505999/2000000000) hp3 hc3 (by norm_num)
  have hi3 : (3580756593/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (3811733303/10000000000) := imul_nn (3580756593/10000000000) (3811733303/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (20406175921/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (20826320343/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (101967103/156250000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (1729628769/2500000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (2008239/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (4194305/8388608) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4 : (230505/262144) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (238487/262144) := imul_nn (230505/262144) (238487/262144) hT hL4 (by norm_num)
  have hd4 := dtrig _ (229/256) (3991/262144) (by norm_num) hx4
  have hc4 : (6139381413/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (6377582649/10000000000) := cos_encl2 _ (229/256) (isub (6139381413/10000000000) (6377582649/10000000000) (imul_nn (1251623871/2000000000) (6258844707/10000000000) pt11.1 hd4.1 (by norm_num)) (imul_px (-59368971/5000000000) (59368971/5000000000) pt11.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (7702966463/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (7894445347/10000000000) := sin_encl2 _ (229/256) (iadd (7702966463/10000000000) (7894445347/10000000000) (imul_nn (3899126987/5000000000) (1949789459/2500000000) pt11.2 hd4.1 (by norm_num)) (imul_px (-95287511/10000000000) (95287511/10000000000) pt11.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (2939544961/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (637758417/2000000000) := imul_nn (2939544961/10000000000) (637758417/2000000000) hp4 hc4 (by norm_num)
  have hi4 : (3688191811/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (789444723/2000000000) := imul_nn (3688191811/10000000000) (789444723/2000000000) hp4 hs4 (by norm_num)
  have hS4 : (11672860441/5000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (6003778107/2500000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (10214086403/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (10865738691/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have e1 := imul_py (-6003778107/5000000000) (-10943306663/10000000000) hM hS4 (by norm_num)
  have e2 := imul_nn (6479561061/10000000000) (891330127/1250000000) hT hI4 (by norm_num)
  have e3 := icmul (2939544961/2500000000) (637758417/500000000) (((4:ℕ)):ℝ) (by positivity) hr4 (by norm_num)
  have hPR : (6230184691/10000000000) ≤ PRe 4 σ t ∧ PRe 4 σ t ≤ (8942502693/10000000000) := iadd (6230184691/10000000000) (8942502693/10000000000) (iadd (-5527995153/10000000000) (-3812665647/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (3702485421/2500000000) (15759917531/10000000000) hT hS4 (by norm_num)
  have f2 := imul_py (-2716434673/5000000000) (-4787853001/10000000000) hM hI4 (by norm_num)
  have f3 := icmul (3688191811/2500000000) (789444723/500000000) (((4:ℕ)):ℝ) (by positivity) hi4 (by norm_num)
  have hPI : (152356009/400000000) ≤ PIm 4 σ t ∧ PIm 4 σ t ≤ (6440019633/10000000000) := isub (152356009/400000000) (6440019633/10000000000) (isub (3919558937/2000000000) (21192786877/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (6230184691/10000000000)^2 ≤ PRe 4 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (152356009/400000000)^2 ≤ PIm 4 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 4 σ t (1/2) (17/32) (21/32) (4194305/8388608) (6230184691/10000000000) (152356009/400000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp4.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx2 (σ t : ℝ) (h1 : (17/32) ≤ σ) (h2 : σ ≤ (9/16)) (h3 : (49/80) ≤ t) (h4 : t ≤ (21/32)) : ZC σ t := by
  refine ⟨3, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (49/80) ≤ t ∧ t ≤ (21/32) := ⟨h3, h4⟩
  have hM : (-15/32) ≤ σ - 1 ∧ σ - 1 ≤ (-7/16) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2840079/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (1451135/2097152) := rpow_mid 2 (by norm_num) rp13 rp14 h1 h2
  have hx2 : (445175/1048576) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (477449/1048576) := imul_nn (445175/1048576) (477449/1048576) hT hL2 (by norm_num)
  have hd2 := dtrig _ (901/2048) (16137/1048576) (by norm_num) hx2
  have hc2 : (359246129/400000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (4556653871/5000000000) := cos_encl2 _ (901/2048) (isub (359246129/400000000) (4556653871/5000000000) (imul_nn (1130836847/1250000000) (9047766191/10000000000) pt12.1 hd2.1 (by norm_num)) (imul_px (-65541551/10000000000) (65541551/10000000000) pt12.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (4119120113/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (2199052297/5000000000) := sin_encl2 _ (901/2048) (iadd (4119120113/10000000000) (2199052297/5000000000) (imul_nn (4258360191/10000000000) (1064716129/2500000000) pt12.2 hd2.1 (by norm_num)) (imul_px (-69620039/5000000000) (69620039/5000000000) pt12.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (243255469/400000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (252239987/400000000) := imul_nn (243255469/400000000) (252239987/400000000) hp2 hc2 (by norm_num)
  have hi2 : (557833983/2000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (3043290859/10000000000) := imul_nn (557833983/2000000000) (3043290859/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (643255469/400000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (652239987/400000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (557833983/2000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (3043290859/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9043553/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9359429/16777216) := rpow_mid 3 (by norm_num) rp16 rp17 h1 h2
  have hx3 : (352631/524288) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (377993/524288) := imul_nn (352631/524288) (377993/524288) hT hL3 (by norm_num)
  have hd3 := dtrig _ (1427/2048) (12681/524288) (by norm_num) hx3
  have hc3 : (7511679237/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (1564872713/2000000000) := cos_encl2 _ (1427/2048) (isub (7511679237/10000000000) (1564872713/2000000000) (imul_nn (7666899759/10000000000) (7669143043/10000000000) pt15.1 hd3.1 (by norm_num)) (imul_px (-77610261/5000000000) (77610261/5000000000) pt15.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (3115061911/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (3301494733/5000000000) := sin_encl2 _ (1427/2048) (iadd (3115061911/5000000000) (3301494733/5000000000) (imul_nn (320780903/500000000) (1604373807/2500000000) pt15.2 hd3.1 (by norm_num)) (imul_px (-92747119/5000000000) (92747119/5000000000) pt15.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (202453939/500000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (436494203/1000000000) := imul_nn (202453939/500000000) (436494203/1000000000) hp3 hc3 (by norm_num)
  have hi3 : (1679136007/5000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (368357963/1000000000) := imul_nn (1679136007/5000000000) (368357963/1000000000) hp3 hs3 (by norm_num)
  have hS3 : (4026093101/2000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (4134188341/2000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (6147441929/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (6726870489/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have e1 := imul_py (-387580157/400000000) (-4403539329/5000000000) hM hS3 (by norm_num)
  have e2 := imul_nn (3765308181/10000000000) (4414508759/10000000000) hT hI3 (by norm_num)
  have e3 := icmul (607361817/500000000) (1309482609/1000000000) (((3:ℕ)):ℝ) (by positivity) hr3 (by norm_num)
  have hPR : (1555760149/2500000000) ≤ PRe 3 σ t ∧ PRe 3 σ t ≤ (8702256191/10000000000) := iadd (1555760149/2500000000) (8702256191/10000000000) (iadd (-185131117/312500000) (-4392569899/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (12329910121/10000000000) (6782652747/5000000000) hT hS3 (by norm_num)
  have f2 := imul_py (-1576610271/5000000000) (-2689505843/10000000000) hM hI3 (by norm_num)
  have f3 := icmul (5037408021/5000000000) (1105073889/1000000000) (((3:ℕ)):ℝ) (by positivity) hi3 (by norm_num)
  have hPI : (1984338537/5000000000) ≤ PIm 3 σ t ∧ PIm 3 σ t ≤ (3321854997/5000000000) := isub (1984338537/5000000000) (3321854997/5000000000) (isub (3754853991/2500000000) (4179631509/2500000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (1555760149/2500000000)^2 ≤ PRe 3 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (1984338537/5000000000)^2 ≤ PIm 3 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 3 σ t (17/32) (9/16) (21/32) (9359429/16777216) (1555760149/2500000000) (1984338537/5000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp3.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx3 (σ t : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (17/32)) (h3 : (21/32) ≤ t) (h4 : t ≤ (217/320)) : ZC σ t := by
  refine ⟨4, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (21/32) ≤ t ∧ t ≤ (217/320) := ⟨h3, h4⟩
  have hM : (-1/2) ≤ σ - 1 ∧ σ - 1 ≤ (-15/32) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11609075/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5931643/8388608) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2 : (238427/524288) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (246437/524288) := imul_nn (238427/524288) (246437/524288) hT hL2 (by norm_num)
  have hd2 := dtrig _ (947/2048) (4005/524288) (by norm_num) hx2
  have hc2 : (8915495611/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (8983911201/10000000000) := cos_encl2 _ (947/2048) (isub (8915495611/10000000000) (8983911201/10000000000) (imul_nn (4474786421/5000000000) (894983397/1000000000) pt18.1 hd2.1 (by norm_num)) (imul_px (-34077231/10000000000) (34077231/10000000000) pt18.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (175699887/400000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (4529361667/10000000000) := sin_encl2 _ (947/2048) (iadd (175699887/400000000) (4529361667/10000000000) (imul_nn (2230432171/5000000000) (8921989/20000000) pt18.2 hd2.1 (by norm_num)) (imul_px (-68367167/10000000000) (68367167/10000000000) pt18.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (6169119907/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (635258603/1000000000) := imul_nn (6169119907/10000000000) (635258603/1000000000) hp2 hc2 (by norm_num)
  have hi2 : (3039409467/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (640548621/2000000000) := imul_nn (3039409467/10000000000) (640548621/2000000000) hp2 hs2 (by norm_num)
  have hS2 : (16169119907/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (1635258603/1000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (3039409467/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (640548621/2000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (146241/262144) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9686333/16777216) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3 : (377919/524288) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (390593/524288) := imul_nn (377919/524288) (390593/524288) hT hL3 (by norm_num)
  have hd3 := dtrig _ (1501/2048) (6337/524288) (by norm_num) hx3
  have hc3 : (367544861/500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (300526839/400000000) := cos_encl2 _ (1501/2048) (isub (367544861/500000000) (300526839/400000000) (imul_nn (3715881323/5000000000) (7432305549/10000000000) pt19.1 hd3.1 (by norm_num)) (imul_px (-40432713/5000000000) (40432713/5000000000) pt19.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (825003977/1250000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (84752339/125000000) := sin_encl2 _ (1501/2048) (iadd (825003977/1250000000) (84752339/125000000) (imul_nn (1337973023/2000000000) (6690353821/10000000000) pt19.2 hd3.1 (by norm_num)) (imul_px (-89833299/10000000000) (89833299/10000000000) pt19.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (4100809327/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (4337732551/10000000000) := imul_nn (4100809327/10000000000) (4337732551/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (3681927691/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (1957272001/5000000000) := imul_nn (3681927691/10000000000) (1957272001/5000000000) hp3 hs3 (by norm_num)
  have hS3 : (10134964617/5000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (20690318581/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (3360668579/5000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (7117287107/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (2008239/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (4194305/8388608) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4 : (953709/1048576) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (985747/1048576) := imul_nn (953709/1048576) (985747/1048576) hT hL4 (by norm_num)
  have hd4 := dtrig _ (947/1024) (16019/1048576) (by norm_num) hx4
  have hc4 : (5897216533/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (6141892223/10000000000) := cos_encl2 _ (947/1024) (isub (5897216533/10000000000) (6141892223/10000000000) (imul_nn (300960157/500000000) (376244101/625000000) pt20.1 hd4.1 (by norm_num)) (imul_px (-121986607/10000000000) (121986607/10000000000) pt20.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (7892134681/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (2019249393/2500000000) := sin_encl2 _ (947/1024) (iadd (7892134681/10000000000) (2019249393/2500000000) (imul_nn (7984100231/10000000000) (3992516011/5000000000) pt20.2 hd4.1 (by norm_num)) (imul_px (-1839311/200000000) (1839311/200000000) pt20.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (352949507/1250000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (767736711/2500000000) := imul_nn (352949507/1250000000) (767736711/2500000000) hp4 hc4 (by norm_num)
  have hi4 : (755753167/2000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (4038499749/10000000000) := imul_nn (755753167/2000000000) (4038499749/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (2309352529/1000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (950450617/400000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (10500102993/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (1394473357/1250000000) := SI_step 3 hI3 hi4 (by norm_num)
  have e1 := imul_py (-11880632713/10000000000) (-10825089979/10000000000) hM hS4 (by norm_num)
  have e2 := imul_nn (6890692589/10000000000) (3782508981/5000000000) hT hI4 (by norm_num)
  have e3 := icmul (352949507/312500000) (767736711/625000000) (((4:ℕ)):ℝ) (by positivity) hr4 (by norm_num)
  have hPR : (63044441/100000000) ≤ PRe 4 σ t ∧ PRe 4 σ t ≤ (9023715359/10000000000) := iadd (63044441/100000000) (9023715359/10000000000) (iadd (-1247485031/2500000000) (-3260072017/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (15155125971/10000000000) (16113108117/10000000000) hT hS4 (by norm_num)
  have f2 := imul_py (-1394473357/2500000000) (-4921923277/10000000000) hM hI4 (by norm_num)
  have f3 := icmul (755753167/500000000) (4038499749/2500000000) (((4:ℕ)):ℝ) (by positivity) hi4 (by norm_num)
  have hPI : (980762563/2500000000) ≤ PIm 4 σ t ∧ PIm 4 σ t ≤ (1315187641/2000000000) := isub (980762563/2500000000) (1315187641/2000000000) (isub (627407789/312500000) (4338200309/2000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (63044441/100000000)^2 ≤ PRe 4 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (980762563/2500000000)^2 ≤ PIm 4 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 4 σ t (1/2) (17/32) (217/320) (4194305/8388608) (63044441/100000000) (980762563/2500000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp4.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx4 (σ t : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (17/32)) (h3 : (217/320) ≤ t) (h4 : t ≤ (7/10)) : ZC σ t := by
  refine ⟨5, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (217/320) ≤ t ∧ t ≤ (7/10) := ⟨h3, h4⟩
  have hM : (-1/2) ≤ σ - 1 ∧ σ - 1 ≤ (-15/32) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11609075/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5931643/8388608) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2 : (492699/1048576) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (508773/1048576) := imul_nn (492699/1048576) (508773/1048576) hT hL2 (by norm_num)
  have hd2 := dtrig _ (489/1024) (8037/1048576) (by norm_num) hx2
  have hc2 : (4422899547/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (8916512939/10000000000) := cos_encl2 _ (489/1024) (isub (4422899547/5000000000) (8916512939/10000000000) (imul_nn (4440512789/5000000000) (1776257291/2000000000) pt21.1 hd2.1 (by norm_num)) (imul_px (-8806621/2500000000) (8806621/2500000000) pt21.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (226387109/500000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (4664021627/10000000000) := sin_encl2 _ (489/1024) (iadd (226387109/500000000) (4664021627/10000000000) (imul_nn (4595814403/10000000000) (1148987351/2500000000) pt21.2 hd2.1 (by norm_num)) (imul_px (-68072223/10000000000) (68072223/10000000000) pt21.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (1530223267/2500000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (6304928251/10000000000) := imul_nn (1530223267/2500000000) (6304928251/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (24476507/78125000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (1648981049/5000000000) := imul_nn (24476507/78125000) (1648981049/5000000000) hp2 hs2 (by norm_num)
  have hS2 : (4030223267/2500000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (16304928251/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (24476507/78125000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (1648981049/5000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (146241/262144) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9686333/16777216) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3 : (780815/1048576) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (806385/1048576) := imul_nn (780815/1048576) (806385/1048576) hT hL3 (by norm_num)
  have hd3 := dtrig _ (775/1024) (12785/1048576) (by norm_num) hx3
  have hc3 : (7185863041/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (1838459987/2500000000) := cos_encl2 _ (775/1024) (isub (7185863041/10000000000) (1838459987/2500000000) (imul_nn (1453916259/2000000000) (3635060847/5000000000) pt22.1 hd3.1 (by norm_num)) (imul_px (-41859127/5000000000) (41859127/5000000000) pt22.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (169427319/250000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (869361043/1250000000) := sin_encl2 _ (775/1024) (iadd (169427319/250000000) (869361043/1250000000) (imul_nn (6865735363/10000000000) (6866245741/10000000000) pt22.2 hd3.1 (by norm_num)) (imul_px (-88642603/10000000000) (88642603/10000000000) pt22.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (4008742511/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (4245742713/10000000000) := imul_nn (4008742511/10000000000) (4245742713/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (189035191/500000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (401540783/1000000000) := imul_nn (189035191/500000000) (401540783/1000000000) hp3 hs3 (by norm_num)
  have hS3 : (20129635579/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (5137667741/2500000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (1728424179/2500000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (914171241/1250000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (2008239/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (4194305/8388608) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4 : (985399/1048576) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1017545/1048576) := imul_nn (985399/1048576) (1017545/1048576) hT hL4 (by norm_num)
  have hd4 := dtrig _ (489/512) (16073/1048576) (by norm_num) hx4
  have hc4 : (2824818251/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (1475146157/2500000000) := cos_encl2 _ (489/512) (isub (2824818251/5000000000) (1475146157/2500000000) (imul_nn (2887385657/5000000000) (721931227/1250000000) pt23.1 hd4.1 (by norm_num)) (imul_px (-31283703/2500000000) (31283703/2500000000) pt23.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (8074101129/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (1650423417/2000000000) := sin_encl2 _ (489/512) (iadd (8074101129/10000000000) (1650423417/2000000000) (imul_nn (8162629577/10000000000) (8163588637/10000000000) pt23.2 hd4.1 (by norm_num)) (imul_px (-1383257/156250000) (1383257/156250000) pt23.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (84532949/312500000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (1475146509/5000000000) := imul_nn (84532949/312500000) (1475146509/5000000000) hp4 hc4 (by norm_num)
  have hi4 : (3865891641/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (4126059527/10000000000) := imul_nn (3865891641/10000000000) (4126059527/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (22834689947/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (11750481991/5000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (10779588357/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (2287885891/2000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (3567483/8388608) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3751501/8388608) := rpow_mid 5 (by norm_num) rp25 rp26 h1 h2
  have hx5 : (1144171/1048576) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1181333/1048576) := imul_nn (1144171/1048576) (1181333/1048576) hT hL5 (by norm_num)
  have hd5 := dtrig _ (2271/2048) (18581/1048576) (by norm_num) hx5
  have hc5 : (537156547/1250000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (4615216037/10000000000) := cos_encl2 _ (2271/2048) (isub (537156547/1250000000) (4615216037/10000000000) (imul_nn (4455884357/10000000000) (557073007/1250000000) pt24.1 hd5.1 (by norm_num)) (imul_px (-158631981/10000000000) (158631981/10000000000) pt24.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (1774330763/2000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (1806200527/2000000000) := sin_encl2 _ (2271/2048) (iadd (1774330763/2000000000) (1806200527/2000000000) (imul_nn (2237656369/2500000000) (4476015487/5000000000) pt24.2 hd5.1 (by norm_num)) (imul_px (-78971661/10000000000) (78971661/10000000000) pt24.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (114220193/625000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (2063988159/10000000000) := imul_nn (114220193/625000000) (2063988159/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (377291133/1000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (2019394363/5000000000) := imul_nn (377291133/1000000000) (2019394363/5000000000) hp5 hs5 (by norm_num)
  have hS5 : (4932442607/2000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (25564952141/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (14552499687/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (15478218181/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have e1 := imul_py (-12782476071/10000000000) (-289010309/250000000) hM hS5 (by norm_num)
  have e2 := imul_nn (197368277/200000000) (10834752727/10000000000) hT hI5 (by norm_num)
  have e3 := icmul (114220193/125000000) (2063988159/2000000000) (((5:ℕ)):ℝ) (by positivity) hr5 (by norm_num)
  have hPR : (6223553219/10000000000) ≤ PRe 5 σ t ∧ PRe 5 σ t ≤ (4797140581/5000000000) := iadd (6223553219/10000000000) (4797140581/5000000000) (iadd (-2914062221/10000000000) (-725659633/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (8362031607/5000000000) (17895466499/10000000000) hT hS5 (by norm_num)
  have f2 := imul_py (-7739109091/10000000000) (-1705371057/2500000000) hM hI5 (by norm_num)
  have f3 := icmul (377291133/200000000) (2019394363/1000000000) (((5:ℕ)):ℝ) (by positivity) hi5 (by norm_num)
  have hPI : (837900953/2500000000) ≤ PIm 5 σ t ∧ PIm 5 σ t ≤ (338500947/500000000) := isub (837900953/2500000000) (338500947/500000000) (isub (11772773721/5000000000) (2563457559/1000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (6223553219/10000000000)^2 ≤ PRe 5 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (837900953/2500000000)^2 ≤ PIm 5 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 5 σ t (1/2) (17/32) (7/10) (3751501/8388608) (6223553219/10000000000) (837900953/2500000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp5.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx5 (σ t : ℝ) (h1 : (17/32) ≤ σ) (h2 : σ ≤ (9/16)) (h3 : (21/32) ≤ t) (h4 : t ≤ (7/10)) : ZC σ t := by
  refine ⟨4, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (21/32) ≤ t ∧ t ≤ (7/10) := ⟨h3, h4⟩
  have hM : (-15/32) ≤ σ - 1 ∧ σ - 1 ≤ (-7/16) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2840079/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (1451135/2097152) := rpow_mid 2 (by norm_num) rp13 rp14 h1 h2
  have hx2 : (476973/1048576) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (509139/1048576) := imul_nn (476973/1048576) (509139/1048576) hT hL2 (by norm_num)
  have hd2 := dtrig _ (963/2048) (16083/1048576) (by norm_num) hx2
  have hc2 : (8844168251/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (4492101251/5000000000) := cos_encl2 _ (963/2048) (isub (8844168251/10000000000) (4492101251/5000000000) (imul_nn (4456830537/5000000000) (8914709679/10000000000) pt27.1 hd2.1 (by norm_num)) (imul_px (-69492823/10000000000) (69492823/10000000000) pt27.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (4393511969/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (4667511547/10000000000) := sin_encl2 _ (963/2048) (iadd (4393511969/10000000000) (4667511547/10000000000) (imul_nn (566280661/1250000000) (1132694557/2500000000) pt27.2 hd2.1 (by norm_num)) (imul_px (-136733319/10000000000) (136733319/10000000000) pt27.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (5988630419/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (6216664647/10000000000) := imul_nn (5988630419/10000000000) (6216664647/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (2974968213/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (3229708371/10000000000) := imul_nn (2974968213/10000000000) (3229708371/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (15988630419/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (16216664647/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (2974968213/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (3229708371/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9043553/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9359429/16777216) := rpow_mid 3 (by norm_num) rp16 rp17 h1 h2
  have hx3 : (755985/1048576) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (806639/1048576) := imul_nn (755985/1048576) (806639/1048576) hT hL3 (by norm_num)
  have hd3 := dtrig _ (763/1024) (25327/1048576) (by norm_num) hx3
  have hc3 : (3592082151/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (7513860623/10000000000) := cos_encl2 _ (763/1024) (isub (3592082151/5000000000) (7513860623/10000000000) (imul_nn (7347940449/10000000000) (1837521119/2500000000) pt28.1 hd3.1 (by norm_num)) (imul_px (-163776147/10000000000) (163776147/10000000000) pt28.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (6601069783/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (1391622259/2000000000) := sin_encl2 _ (763/1024) (iadd (6601069783/10000000000) (1391622259/2000000000) (imul_nn (1694650397/2500000000) (678057949/1000000000) pt28.2 hd3.1 (by norm_num)) (imul_px (-35506361/2000000000) (35506361/2000000000) pt28.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (1936267931/5000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (4191723169/10000000000) := imul_nn (1936267931/5000000000) (4191723169/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (444778237/1250000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (1940844913/5000000000) := imul_nn (444778237/1250000000) (1940844913/5000000000) hp3 hs3 (by norm_num)
  have hS3 : (19861166281/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (2551048477/1250000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (6533194109/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (7111398197/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (7692385/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (8032961/16777216) := rpow_mid 4 (by norm_num) rp30 rp31 h1 h2
  have hx4 : (953655/1048576) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1017545/1048576) := imul_nn (953655/1048576) (1017545/1048576) hT hL4 (by norm_num)
  have hd4 := dtrig _ (1925/2048) (31945/1048576) (by norm_num) hx4
  have hc4 : (5649603151/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (1536091621/2500000000) := cos_encl2 _ (1925/2048) (isub (5649603151/10000000000) (1536091621/2500000000) (imul_nn (736952027/1250000000) (5898353419/10000000000) pt29.1 hd4.1 (by norm_num)) (imul_px (-49202613/2000000000) (49202613/2000000000) pt29.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (1541366/1953125) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (8254929493/10000000000) := sin_encl2 _ (1925/2048) (iadd (1541366/1953125) (8254929493/10000000000) (imul_nn (8071488001/10000000000) (2018808853/2500000000) pt29.2 hd4.1 (by norm_num)) (imul_px (-179694081/10000000000) (179694081/10000000000) pt29.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (64758841/250000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (735483413/2500000000) := imul_nn (64758841/250000000) (735483413/2500000000) hp4 hc4 (by norm_num)
  have hi4 : (452300289/1250000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (247029687/625000000) := imul_nn (452300289/1250000000) (247029687/625000000) hp4 hs4 (by norm_num)
  have hS4 : (22451519921/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (5837580367/2500000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (10151596421/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (11063873189/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have e1 := imul_py (-10945463189/10000000000) (-1964507993/2000000000) hM hS4 (by norm_num)
  have e2 := imul_nn (6661985151/10000000000) (7744711233/10000000000) hT hI4 (by norm_num)
  have e3 := icmul (64758841/62500000) (735483413/625000000) (((4:ℕ)):ℝ) (by positivity) hr4 (by norm_num)
  have hPR : (3038968261/5000000000) ≤ PRe 4 σ t ∧ PRe 4 σ t ≤ (2422476469/2500000000) := iadd (3038968261/5000000000) (2422476469/2500000000) (iadd (-2141739019/5000000000) (-519457183/2500000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (3683452487/2500000000) (4086306257/2500000000) hT hS4 (by norm_num)
  have f2 := imul_py (-2593095279/5000000000) (-2220661717/5000000000) hM hI4 (by norm_num)
  have f3 := icmul (452300289/312500000) (247029687/156250000) (((4:ℕ)):ℝ) (by positivity) hi4 (by norm_num)
  have hPI : (1682616707/5000000000) ≤ PIm 4 σ t ∧ PIm 4 σ t ≤ (3528903169/5000000000) := isub (1682616707/5000000000) (3528903169/5000000000) (isub (9587566691/5000000000) (10765707793/5000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (3038968261/5000000000)^2 ≤ PRe 4 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (1682616707/5000000000)^2 ≤ PIm 4 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 4 σ t (17/32) (9/16) (7/10) (8032961/16777216) (3038968261/5000000000) (1682616707/5000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp4.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx6 (σ t : ℝ) (h1 : (9/16) ≤ σ) (h2 : σ ≤ (5/8)) (h3 : (49/80) ≤ t) (h4 : t ≤ (21/32)) : ZC σ t := by
  refine ⟨3, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (49/80) ≤ t ∧ t ≤ (21/32) := ⟨h3, h4⟩
  have hM : (-7/16) ≤ σ - 1 ∧ σ - 1 ≤ (-3/8) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2719669/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11360321/16777216) := rpow_mid 2 (by norm_num) rp32 rp33 h1 h2
  have hx2 : (445175/1048576) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (477449/1048576) := imul_nn (445175/1048576) (477449/1048576) hT hL2 (by norm_num)
  have hd2 := dtrig _ (901/2048) (16137/1048576) (by norm_num) hx2
  have hc2 : (359246129/400000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (4556653871/5000000000) := cos_encl2 _ (901/2048) (isub (359246129/400000000) (4556653871/5000000000) (imul_nn (1130836847/1250000000) (9047766191/10000000000) pt12.1 hd2.1 (by norm_num)) (imul_px (-65541551/10000000000) (65541551/10000000000) pt12.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (4119120113/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (2199052297/5000000000) := sin_encl2 _ (901/2048) (iadd (4119120113/10000000000) (2199052297/5000000000) (imul_nn (4258360191/10000000000) (1064716129/2500000000) pt12.2 hd2.1 (by norm_num)) (imul_px (-69620039/5000000000) (69620039/5000000000) pt12.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (1455888987/2500000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (6170874913/10000000000) := imul_nn (1455888987/2500000000) (6170874913/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (667729573/2500000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (1489039659/5000000000) := imul_nn (667729573/2500000000) (1489039659/5000000000) hp2 hs2 (by norm_num)
  have hS2 : (3955888987/2500000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (16170874913/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (667729573/2500000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (1489039659/5000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (8443431/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4521779/8388608) := rpow_mid 3 (by norm_num) rp34 rp35 h1 h2
  have hx3 : (352631/524288) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (377993/524288) := imul_nn (352631/524288) (377993/524288) hT hL3 (by norm_num)
  have hd3 := dtrig _ (1427/2048) (12681/524288) (by norm_num) hx3
  have hc3 : (7511679237/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (1564872713/2000000000) := cos_encl2 _ (1427/2048) (isub (7511679237/10000000000) (1564872713/2000000000) (imul_nn (7666899759/10000000000) (7669143043/10000000000) pt15.1 hd3.1 (by norm_num)) (imul_px (-77610261/5000000000) (77610261/5000000000) pt15.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (3115061911/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (3301494733/5000000000) := sin_encl2 _ (1427/2048) (iadd (3115061911/5000000000) (3301494733/5000000000) (imul_nn (320780903/500000000) (1604373807/2500000000) pt15.2 hd3.1 (by norm_num)) (imul_px (-92747119/5000000000) (92747119/5000000000) pt15.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (3780385573/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (2108814887/5000000000) := imul_nn (3780385573/10000000000) (2108814887/5000000000) hp3 hc3 (by norm_num)
  have hi3 : (78385503/250000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (1779631323/5000000000) := imul_nn (78385503/250000000) (1779631323/5000000000) hp3 hs3 (by norm_num)
  have hS3 : (19603941521/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (20388504687/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (1451584603/2500000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (1634335491/2500000000) := SI_step 2 hI2 hi3 (by norm_num)
  have e1 := imul_py (-8919970801/10000000000) (-735147807/1000000000) hM hS3 (by norm_num)
  have e2 := imul_nn (3556382277/10000000000) (536266333/1250000000) hT hI3 (by norm_num)
  have e3 := icmul (11341156719/10000000000) (6326444661/5000000000) (((3:ℕ)):ℝ) (by positivity) hr3 (by norm_num)
  have hPR : (1195513639/2000000000) ≤ PRe 3 σ t ∧ PRe 3 σ t ≤ (2397885479/2500000000) := iadd (1195513639/2000000000) (2397885479/2500000000) (iadd (-1340897131/2500000000) (-1530673703/5000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (12007414181/10000000000) (13379956201/10000000000) hT hS3 (by norm_num)
  have f2 := imul_py (-286008711/1000000000) (-272172113/1250000000) hM hI3 (by norm_num)
  have f3 := icmul (235156509/250000000) (5338893969/5000000000) (((3:ℕ)):ℝ) (by positivity) hi3 (by norm_num)
  have hPI : (3507003147/10000000000) ≤ PIm 3 σ t ∧ PIm 3 σ t ≤ (6833782951/10000000000) := isub (3507003147/10000000000) (6833782951/10000000000) (isub (2836958217/2000000000) (16240043311/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (1195513639/2000000000)^2 ≤ PRe 3 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (3507003147/10000000000)^2 ≤ PIm 3 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 3 σ t (9/16) (5/8) (21/32) (4521779/8388608) (1195513639/2000000000) (3507003147/10000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp3.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx7 (σ t : ℝ) (h1 : (9/16) ≤ σ) (h2 : σ ≤ (19/32)) (h3 : (21/32) ≤ t) (h4 : t ≤ (7/10)) : ZC σ t := by
  refine ⟨3, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (21/32) ≤ t ∧ t ≤ (7/10) := ⟨h3, h4⟩
  have hM : (-7/16) ≤ σ - 1 ∧ σ - 1 ≤ (-13/32) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (1389611/2097152) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11360321/16777216) := rpow_mid 2 (by norm_num) rp36 rp37 h1 h2
  have hx2 : (476973/1048576) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (509139/1048576) := imul_nn (476973/1048576) (509139/1048576) hT hL2 (by norm_num)
  have hd2 := dtrig _ (963/2048) (16083/1048576) (by norm_num) hx2
  have hc2 : (8844168251/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (4492101251/5000000000) := cos_encl2 _ (963/2048) (isub (8844168251/10000000000) (4492101251/5000000000) (imul_nn (4456830537/5000000000) (8914709679/10000000000) pt27.1 hd2.1 (by norm_num)) (imul_px (-69492823/10000000000) (69492823/10000000000) pt27.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (4393511969/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (4667511547/10000000000) := sin_encl2 _ (963/2048) (iadd (4393511969/10000000000) (4667511547/10000000000) (imul_nn (566280661/1250000000) (1132694557/2500000000) pt27.2 hd2.1 (by norm_num)) (imul_px (-136733319/10000000000) (136733319/10000000000) pt27.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (1172061299/2000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (3041727077/5000000000) := imul_nn (1172061299/2000000000) (3041727077/5000000000) hp2 hc2 (by norm_num)
  have hi2 : (2911220817/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (1580251141/5000000000) := imul_nn (2911220817/10000000000) (1580251141/5000000000) hp2 hs2 (by norm_num)
  have hS2 : (3172061299/2000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (8041727077/5000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (2911220817/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (1580251141/5000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (4369171/8388608) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4521779/8388608) := rpow_mid 3 (by norm_num) rp38 rp39 h1 h2
  have hx3 : (755985/1048576) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (806639/1048576) := imul_nn (755985/1048576) (806639/1048576) hT hL3 (by norm_num)
  have hd3 := dtrig _ (763/1024) (25327/1048576) (by norm_num) hx3
  have hc3 : (3592082151/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (7513860623/10000000000) := cos_encl2 _ (763/1024) (isub (3592082151/5000000000) (7513860623/10000000000) (imul_nn (7347940449/10000000000) (1837521119/2500000000) pt28.1 hd3.1 (by norm_num)) (imul_px (-163776147/10000000000) (163776147/10000000000) pt28.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (6601069783/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (1391622259/2000000000) := sin_encl2 _ (763/1024) (iadd (6601069783/10000000000) (1391622259/2000000000) (imul_nn (1694650397/2500000000) (678057949/1000000000) pt28.2 hd3.1 (by norm_num)) (imul_px (-35506361/2000000000) (35506361/2000000000) pt28.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (3741841593/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (405025687/1000000000) := imul_nn (3741841593/10000000000) (405025687/1000000000) hp3 hc3 (by norm_num)
  have hi3 : (3438139279/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (3750686829/10000000000) := imul_nn (3438139279/10000000000) (3750686829/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (2450268511/1250000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (1258356939/625000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (198417503/312500000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (6911189111/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have e1 := imul_py (-8808498573/10000000000) (-398168633/500000000) hM hS3 (by norm_num)
  have e2 := imul_nn (4166767563/10000000000) (2418916189/5000000000) hT hI3 (by norm_num)
  have e3 := icmul (11225524779/10000000000) (1215077061/1000000000) (((3:ℕ)):ℝ) (by positivity) hr3 (by norm_num)
  have hPR : (6583793769/10000000000) ≤ PRe 3 σ t ∧ PRe 3 σ t ≤ (1128153791/1250000000) := iadd (6583793769/10000000000) (1128153791/1250000000) (iadd (-464173101/1000000000) (-1562770141/5000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (6431954841/5000000000) (14093597717/10000000000) hT hS3 (by norm_num)
  have f2 := imul_py (-3023645237/10000000000) (-2579427539/10000000000) hM hI3 (by norm_num)
  have f3 := icmul (10314417837/10000000000) (11252060487/10000000000) (((3:ℕ)):ℝ) (by positivity) hi3 (by norm_num)
  have hPI : (2095638367/5000000000) ≤ PIm 3 σ t ∧ PIm 3 σ t ≤ (6802825117/10000000000) := isub (2095638367/5000000000) (6802825117/10000000000) (isub (15443337221/10000000000) (8558621477/5000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (6583793769/10000000000)^2 ≤ PRe 3 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (2095638367/5000000000)^2 ≤ PIm 3 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 3 σ t (9/16) (19/32) (7/10) (4521779/8388608) (6583793769/10000000000) (2095638367/5000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp3.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx8 (σ t : ℝ) (h1 : (19/32) ≤ σ) (h2 : σ ≤ (5/8)) (h3 : (21/32) ≤ t) (h4 : t ≤ (7/10)) : ZC σ t := by
  refine ⟨2, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (21/32) ≤ t ∧ t ≤ (7/10) := ⟨h3, h4⟩
  have hM : (-13/32) ≤ σ - 1 ∧ σ - 1 ≤ (-3/8) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2719669/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11116893/16777216) := rpow_mid 2 (by norm_num) rp40 rp41 h1 h2
  have hx2 : (476973/1048576) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (509139/1048576) := imul_nn (476973/1048576) (509139/1048576) hT hL2 (by norm_num)
  have hd2 := dtrig _ (963/2048) (16083/1048576) (by norm_num) hx2
  have hc2 : (8844168251/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (4492101251/5000000000) := cos_encl2 _ (963/2048) (isub (8844168251/10000000000) (4492101251/5000000000) (imul_nn (4456830537/5000000000) (8914709679/10000000000) pt27.1 hd2.1 (by norm_num)) (imul_px (-69492823/10000000000) (69492823/10000000000) pt27.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (4393511969/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (4667511547/10000000000) := sin_encl2 _ (963/2048) (iadd (4393511969/10000000000) (4667511547/10000000000) (imul_nn (566280661/1250000000) (1132694557/2500000000) pt27.2 hd2.1 (by norm_num)) (imul_px (-136733319/10000000000) (136733319/10000000000) pt27.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (1433683051/2500000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (5953098411/10000000000) := imul_nn (1433683051/2500000000) (5953098411/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (569767871/2000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (1546389653/5000000000) := imul_nn (569767871/2000000000) (1546389653/5000000000) hp2 hs2 (by norm_num)
  have hS2 : (3933683051/2500000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (15953098411/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (569767871/2000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (1546389653/5000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have e1 := imul_py (-648094623/1000000000) (-184391393/312500000) hM hS2 (by norm_num)
  have e2 := imul_nn (934775413/5000000000) (432989103/2000000000) hT hI2 (by norm_num)
  have e3 := icmul (1433683051/1250000000) (5953098411/5000000000) (((2:ℕ)):ℝ) (by positivity) hr2 (by norm_num)
  have hPR : (1714517251/2500000000) ≤ PRe 2 σ t ∧ PRe 2 σ t ≤ (8170617761/10000000000) := iadd (1714517251/2500000000) (8170617761/10000000000) (iadd (-1152848851/2500000000) (-3735579061/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (1290739751/1250000000) (1395896111/1250000000) hT hS2 (by norm_num)
  have f2 := imul_py (-628220797/5000000000) (-534157379/5000000000) hM hI2 (by norm_num)
  have f3 := icmul (569767871/1000000000) (1546389653/2500000000) (((2:ℕ)):ℝ) (by positivity) hi2 (by norm_num)
  have hPI : (2604337077/5000000000) ≤ PIm 2 σ t ∧ PIm 2 σ t ≤ (1681482943/2500000000) := isub (2604337077/5000000000) (1681482943/2500000000) (isub (5697116383/5000000000) (6211805241/5000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (1714517251/2500000000)^2 ≤ PRe 2 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (2604337077/5000000000)^2 ≤ PIm 2 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 2 σ t (19/32) (5/8) (7/10) (11116893/16777216) (1714517251/2500000000) (2604337077/5000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp2.2 hdR hdI (by norm_num)

theorem cover (σ t : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (5/8)) (h3 : (49/80) ≤ t) (h4 : t ≤ (7/10)) : ZC σ t := by
  rcases le_total σ (9/16) with g1 | g1
  · 
    rcases le_total t (21/32) with g2 | g2
    · 
      rcases le_total σ (17/32) with g3 | g3
      · 
        rcases le_total t (203/320) with g4 | g4
        · 
          exact bx0 σ t h1 g3 h3 g4
        · 
          exact bx1 σ t h1 g3 g4 g2
      · 
        exact bx2 σ t g3 g1 h3 g2
    · 
      rcases le_total σ (17/32) with g5 | g5
      · 
        rcases le_total t (217/320) with g6 | g6
        · 
          exact bx3 σ t h1 g5 g2 g6
        · 
          exact bx4 σ t h1 g5 g6 h4
      · 
        exact bx5 σ t g5 g1 g2 h4
  · 
    rcases le_total t (21/32) with g7 | g7
    · 
      exact bx6 σ t g1 h2 h3 g7
    · 
      rcases le_total σ (19/32) with g8 | g8
      · 
        exact bx7 σ t g1 g8 g7 h4
      · 
        exact bx8 σ t g8 h2 g7 h4

theorem zeta_ne_zero_rect (s : ℂ) : (1/2) ≤ s.re → s.re ≤ (5/8) → (49/80) ≤ |s.im| → |s.im| ≤ (7/10) → riemannZeta s ≠ 0 := by
  intro h1 h2 h0 h3
  exact zeta_of_ZC s (by linarith) (by linarith) (cover s.re |s.im| h1 h2 h0 h3)

end RB_T070_c6
end EM

#print axioms EM.RB_T070_c6.zeta_ne_zero_rect
