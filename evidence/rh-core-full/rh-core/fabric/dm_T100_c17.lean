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

namespace RB_T100_c17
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

theorem logb6 : (1791759469227121/1000000000000000) ≤ Real.log (((6:ℕ)):ℝ) ∧ Real.log (((6:ℕ)):ℝ) ≤ (358351893845789/200000000000000) :=
  log_next 5 (by norm_num) 40 (1609437912433167/1000000000000000) (160943791243499/100000000000000) (1791759469227121/1000000000000000) (358351893845789/200000000000000) logb5.1 logb5.2
    (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])

theorem logb7 : (1945910149054379/1000000000000000) ≤ Real.log (((7:ℕ)):ℝ) ∧ Real.log (((7:ℕ)):ℝ) ≤ (486477537264051/250000000000000) :=
  log_next 6 (by norm_num) 40 (1791759469227121/1000000000000000) (358351893845789/200000000000000) (1945910149054379/1000000000000000) (486477537264051/250000000000000) logb6.1 logb6.2
    (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])

theorem pt0 : ((4093030531/5000000000) ≤ Real.cos (1253/2048) ∧ Real.cos (1253/2048) ≤ (8186061063/10000000000)) ∧ ((4487151/7812500) ≤ Real.sin (1253/2048) ∧ Real.sin (1253/2048) ≤ (5743553281/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp1 : (5867745/8388608) ≤ (((2:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 2 (by norm_num) (33/64) 33 64 (5867745/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp2 : (((2:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (5931643/8388608) :=
  rpow_hi 2 (by norm_num) (1/2) 32 64 (5931643/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt3 : ((5655250647/10000000000) ≤ Real.cos (993/1024) ∧ Real.cos (993/1024) ≤ (706906331/1250000000)) ∧ ((2061827771/2500000000) ≤ Real.sin (993/1024) ∧ Real.sin (993/1024) ≤ (1649462217/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp4 : (9521473/16777216) ≤ (((3:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 3 (by norm_num) (33/64) 33 64 (9521473/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp5 : (((3:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (9686333/16777216) :=
  rpow_hi 3 (by norm_num) (1/2) 32 64 (9686333/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt6 : ((3402319143/10000000000) ≤ Real.cos (1253/1024) ∧ Real.cos (1253/1024) ≤ (425289893/1250000000)) ∧ ((9403415573/10000000000) ≤ Real.sin (1253/1024) ∧ Real.sin (1253/1024) ≤ (4701707787/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp7 : (8208855/16777216) ≤ (((4:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 4 (by norm_num) (33/64) 33 64 (8208855/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp8 : (((4:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (4194305/8388608) :=
  rpow_hi 4 (by norm_num) (1/2) 32 64 (4194305/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt9 : ((59734867/400000000) ≤ Real.cos (1455/1024) ∧ Real.cos (1455/1024) ≤ (373342919/2500000000)) ∧ ((247196583/250000000) ≤ Real.sin (1455/1024) ∧ Real.sin (1455/1024) ≤ (9887863321/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp10 : (1829167/4194304) ≤ (((5:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 5 (by norm_num) (33/64) 33 64 (1829167/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp11 : (((5:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (3751501/8388608) :=
  rpow_hi 5 (by norm_num) (1/2) 32 64 (3751501/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt12 : ((-112346869/10000000000) ≤ Real.cos (405/256) ∧ Real.cos (405/256) ≤ (-28086717/2500000000)) ∧ ((9999368889/10000000000) ≤ Real.sin (405/256) ∧ Real.sin (405/256) ≤ (999936889/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp13 : (6660173/16777216) ≤ (((6:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 6 (by norm_num) (33/64) 33 64 (6660173/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp14 : (((6:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (856159/2097152) :=
  rpow_hi 6 (by norm_num) (1/2) 32 64 (856159/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt15 : ((-45765159/312500000) ≤ Real.cos (1759/1024) ∧ Real.cos (1759/1024) ≤ (-1464485087/10000000000)) ∧ ((1978436589/2000000000) ≤ Real.sin (1759/1024) ∧ Real.sin (1759/1024) ≤ (4946091473/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp16 : (768911/2097152) ≤ (((7:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 7 (by norm_num) (33/64) 33 64 (768911/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp17 : (((7:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (3170597/8388608) :=
  rpow_hi 7 (by norm_num) (1/2) 32 64 (3170597/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp18 : (11609075/16777216) ≤ (((2:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 2 (by norm_num) (17/32) 34 64 (11609075/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp19 : (((2:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (11735495/16777216) :=
  rpow_hi 2 (by norm_num) (33/64) 33 64 (11735495/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp20 : (146241/262144) ≤ (((3:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 3 (by norm_num) (17/32) 34 64 (146241/262144) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp21 : (((3:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (4760739/8388608) :=
  rpow_hi 3 (by norm_num) (33/64) 33 64 (4760739/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp22 : (2008239/4194304) ≤ (((4:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 4 (by norm_num) (17/32) 34 64 (2008239/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp23 : (((4:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (2052215/4194304) :=
  rpow_hi 4 (by norm_num) (33/64) 33 64 (2052215/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp24 : (3567483/8388608) ≤ (((5:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 5 (by norm_num) (17/32) 34 64 (3567483/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp25 : (((5:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (7316673/16777216) :=
  rpow_hi 5 (by norm_num) (33/64) 33 64 (7316673/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt26 : ((813810361/1000000000) ≤ Real.cos (635/1024) ∧ Real.cos (635/1024) ≤ (8138103611/10000000000)) ∧ ((5811305329/10000000000) ≤ Real.sin (635/1024) ∧ Real.sin (635/1024) ≤ (581130533/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt27 : ((5546033143/10000000000) ≤ Real.cos (2013/2048) ∧ Real.cos (2013/2048) ≤ (693254143/1250000000)) ∧ ((8321148741/10000000000) ≤ Real.sin (2013/2048) ∧ Real.sin (2013/2048) ≤ (4160574371/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt28 : ((3245746073/10000000000) ≤ Real.cos (635/512) ∧ Real.cos (635/512) ≤ (1622873037/5000000000)) ∧ ((591162561/625000000) ≤ Real.sin (635/512) ∧ Real.sin (635/512) ≤ (9458600977/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt29 : ((1309658929/10000000000) ≤ Real.cos (737/512) ∧ Real.cos (737/512) ≤ (130965893/1000000000)) ∧ ((1239233593/1250000000) ≤ Real.sin (737/512) ∧ Real.sin (737/512) ≤ (1982773749/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt30 : ((-10070449/312500000) ≤ Real.cos (3283/2048) ∧ Real.cos (3283/2048) ≤ (-322254367/10000000000)) ∧ ((9994806257/10000000000) ≤ Real.sin (3283/2048) ∧ Real.sin (3283/2048) ≤ (4997403129/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt31 : ((2026693327/2500000000) ≤ Real.cos (1281/2048) ∧ Real.cos (1281/2048) ≤ (8106773309/10000000000)) ∧ ((1463732953/2500000000) ≤ Real.sin (1281/2048) ∧ Real.sin (1281/2048) ≤ (5854931813/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt32 : ((5476770833/10000000000) ≤ Real.cos (1015/1024) ∧ Real.cos (1015/1024) ≤ (2738385417/5000000000)) ∧ ((4183448973/5000000000) ≤ Real.sin (1015/1024) ∧ Real.sin (1015/1024) ≤ (8366897947/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt33 : ((3143954693/10000000000) ≤ Real.cos (1281/1024) ∧ Real.cos (1281/1024) ≤ (1571977347/5000000000)) ∧ ((9492920987/10000000000) ≤ Real.sin (1281/1024) ∧ Real.sin (1281/1024) ≤ (2373230247/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt34 : ((118369711/1000000000) ≤ Real.cos (1487/1024) ∧ Real.cos (1487/1024) ≤ (1183697111/10000000000)) ∧ ((2482423981/2500000000) ≤ Real.sin (1487/1024) ∧ Real.sin (1487/1024) ≤ (397187837/400000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt35 : ((-57358467/1250000000) ≤ Real.cos (3311/2048) ∧ Real.cos (3311/2048) ≤ (-91773547/2000000000)) ∧ ((1248683309/1250000000) ≤ Real.sin (3311/2048) ∧ Real.sin (3311/2048) ≤ (9989466473/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt36 : ((8123891613/10000000000) ≤ Real.cos (1275/2048) ∧ Real.cos (1275/2048) ≤ (4061945807/5000000000)) ∧ ((5831156407/10000000000) ≤ Real.sin (1275/2048) ∧ Real.sin (1275/2048) ≤ (728894551/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt37 : ((2756743213/5000000000) ≤ Real.cos (2021/2048) ∧ Real.cos (2021/2048) ≤ (5513486427/10000000000)) ∧ ((521421837/625000000) ≤ Real.sin (2021/2048) ∧ Real.sin (2021/2048) ≤ (8342749393/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt38 : ((798724117/2500000000) ≤ Real.cos (2551/2048) ∧ Real.cos (2551/2048) ≤ (3194896469/10000000000)) ∧ ((1895179533/2000000000) ≤ Real.sin (2551/2048) ∧ Real.sin (2551/2048) ≤ (4737948833/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt39 : ((38959473/312500000) ≤ Real.cos (2961/2048) ∧ Real.cos (2961/2048) ≤ (1246703137/10000000000)) ∧ ((396879289/400000000) ≤ Real.sin (2961/2048) ∧ Real.sin (2961/2048) ≤ (4960991113/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt40 : ((-195285089/5000000000) ≤ Real.cos (3297/2048) ∧ Real.cos (3297/2048) ≤ (-390570177/10000000000)) ∧ ((1998473967/2000000000) ≤ Real.sin (3297/2048) ∧ Real.sin (3297/2048) ≤ (2498092459/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp41 : (6476299/16777216) ≤ (((6:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 6 (by norm_num) (17/32) 34 64 (6476299/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp42 : (((6:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (3330089/8388608) :=
  rpow_hi 6 (by norm_num) (33/64) 33 64 (3330089/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp43 : (2840079/4194304) ≤ (((2:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 2 (by norm_num) (9/16) 18 32 (2840079/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp44 : (((2:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (1451135/2097152) :=
  rpow_hi 2 (by norm_num) (17/32) 17 32 (1451135/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp45 : (9043553/16777216) ≤ (((3:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 3 (by norm_num) (9/16) 18 32 (9043553/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp46 : (((3:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (9359429/16777216) :=
  rpow_hi 3 (by norm_num) (17/32) 17 32 (9359429/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp47 : (7692385/16777216) ≤ (((4:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 4 (by norm_num) (9/16) 18 32 (7692385/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp48 : (((4:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (8032961/16777216) :=
  rpow_hi 4 (by norm_num) (17/32) 17 32 (8032961/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp49 : (1696247/4194304) ≤ (((5:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 5 (by norm_num) (9/16) 18 32 (1696247/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp50 : (((5:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (7134971/16777216) :=
  rpow_hi 5 (by norm_num) (17/32) 17 32 (7134971/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp51 : (765455/2097152) ≤ (((6:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 6 (by norm_num) (9/16) 18 32 (765455/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp52 : (((6:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (404769/1048576) :=
  rpow_hi 6 (by norm_num) (17/32) 17 32 (404769/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx0 (σ t : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (33/64)) (h3 : (7/8) ≤ t) (h4 : t ≤ (57/64)) : ZC σ t := by
  refine ⟨7, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (7/8) ≤ t ∧ t ≤ (57/64) := ⟨h3, h4⟩
  have hM : (-1/2) ≤ σ - 1 ∧ σ - 1 ≤ (-31/64) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (5867745/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5931643/8388608) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2 : (317875/524288) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (323661/524288) := imul_nn (317875/524288) (323661/524288) hT hL2 (by norm_num)
  have hd2 := dtrig _ (1253/2048) (2893/524288) (by norm_num) hx2
  have hc2 : (4077121871/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (4108876879/5000000000) := cos_encl2 _ (1253/2048) (isub (4077121871/5000000000) (4108876879/5000000000) (imul_nn (8185936437/10000000000) (8186061063/10000000000) pt0.1 hd2.1 (by norm_num)) (imul_px (-6338539/2000000000) (6338539/2000000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (1139659097/2000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (1447180909/2500000000) := sin_encl2 _ (1253/2048) (iadd (1139659097/2000000000) (1447180909/2500000000) (imul_nn (71793323/125000000) (5743553281/10000000000) pt0.2 hd2.1 (by norm_num)) (imul_px (-9034071/2000000000) (9034071/2000000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (1425952403/2500000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (5810830779/10000000000) := imul_nn (1425952403/2500000000) (5810830779/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (3985899071/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (4093246703/10000000000) := imul_nn (3985899071/10000000000) (4093246703/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (3925952403/2500000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (15810830779/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (3985899071/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (4093246703/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9521473/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9686333/16777216) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3 : (1007683/1048576) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (1025981/1048576) := imul_nn (1007683/1048576) (1025981/1048576) hT hL3 (by norm_num)
  have hd3 := dtrig _ (993/1024) (9149/1048576) (by norm_num) hx3
  have hc3 : (5583076223/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (5727209809/10000000000) := cos_encl2 _ (993/1024) (isub (5583076223/10000000000) (5727209809/10000000000) (imul_nn (706879423/1250000000) (706906331/1250000000) pt3.1 hd3.1 (by norm_num)) (imul_px (-71959161/10000000000) (71959161/10000000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (8197654153/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (1037081761/1250000000) := sin_encl2 _ (993/1024) (iadd (8197654153/10000000000) (1037081761/1250000000) (imul_nn (2061749289/2500000000) (1649462217/2000000000) pt3.2 hd3.1 (by norm_num)) (imul_px (-49343003/10000000000) (49343003/10000000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (3168529839/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (330660709/1000000000) := imul_nn (3168529839/10000000000) (330660709/1000000000) hp3 hc3 (by norm_num)
  have hi3 : (930473121/2000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (4790076869/10000000000) := imul_nn (930473121/2000000000) (4790076869/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (18872339451/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (19117437869/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (2159566169/2500000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (2220830893/2500000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (8208855/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (4194305/8388608) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4 : (317875/262144) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (323661/262144) := imul_nn (317875/262144) (323661/262144) hT hL4 (by norm_num)
  have hd4 := dtrig _ (1253/1024) (2893/262144) (by norm_num) hx4
  have hc4 : (3298336621/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (3506094479/10000000000) := cos_encl2 _ (1253/1024) (isub (3298336621/10000000000) (3506094479/10000000000) (imul_nn (850527989/2500000000) (425289893/1250000000) pt6.1 hd4.1 (by norm_num)) (imul_px (-20755067/2000000000) (20755067/2000000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (1170661903/1250000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (4720481647/5000000000) := sin_encl2 _ (1253/1024) (iadd (1170661903/1250000000) (4720481647/5000000000) (imul_nn (146919421/156250000) (4701707787/5000000000) pt6.2 hd4.1 (by norm_num)) (imul_px (-938693/250000000) (938693/250000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (403457389/2500000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (876523829/5000000000) := imul_nn (403457389/2500000000) (876523829/5000000000) hp4 hc4 (by norm_num)
  have hi4 : (2291153387/5000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (4720482773/10000000000) := imul_nn (2291153387/5000000000) (4720482773/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (20486169007/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (20870485527/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (264411429/200000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (2720761269/2000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (1829167/4194304) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3751501/8388608) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5 : (1476665/1048576) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1503175/1048576) := imul_nn (1476665/1048576) (1503175/1048576) hT hL5 (by norm_num)
  have hd5 := dtrig _ (1455/1024) (13255/1048576) (by norm_num) hx5
  have hc5 : (684130171/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (1618363693/10000000000) := cos_encl2 _ (1455/1024) (isub (684130171/5000000000) (1618363693/10000000000) (imul_nn (1493252359/10000000000) (373342919/2500000000) pt9.1 hd5.1 (by norm_num)) (imul_px (-124992017/10000000000) (124992017/10000000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (2467048917/2500000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (9906740963/10000000000) := sin_encl2 _ (1455/1024) (iadd (2467048917/2500000000) (9906740963/10000000000) (imul_nn (988707331/1000000000) (9887863321/10000000000) pt9.2 hd5.1 (by norm_num)) (imul_px (-9438821/5000000000) (9438821/5000000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (74588557/1250000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (723754527/10000000000) := imul_nn (74588557/1250000000) (723754527/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (2151796563/5000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (886086193/2000000000) := imul_nn (2151796563/5000000000) (886086193/2000000000) hp5 hs5 (by norm_num)
  have hS5 : (21082877463/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (10797120027/5000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (547630143/312500000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (1803423731/1000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (6660173/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (856159/2097152) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6 : (821973/524288) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (836907/524288) := imul_nn (821973/524288) (836907/524288) hT hL6 (by norm_num)
  have hd6 := dtrig _ (405/256) (7467/524288) (by norm_num) hx6
  have hc6 : (-63689901/2500000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (15038631/5000000000) := cos_encl2 _ (405/256) (isub (-63689901/2500000000) (15038631/5000000000) (imul_py (-112346869/10000000000) (-112335473/10000000000) pt12.1 hd6.1 (by norm_num)) (imul_px (-28482547/2000000000) (28482547/2000000000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (9996754691/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (5000484477/5000000000) := sin_encl2 _ (405/256) (iadd (9996754691/10000000000) (5000484477/5000000000) (imul_nn (1999670951/2000000000) (999936889/1000000000) pt12.2 hd6.1 (by norm_num)) (imul_nx (-25001/156250000) (25001/156250000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-104005207/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (2455799/2000000000) := imul_px (-104005207/10000000000) (2455799/2000000000) hp6 hc6 (by norm_num)
  have hi6 : (248030259/625000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (204143991/500000000) := imul_nn (248030259/625000000) (204143991/500000000) hp6 hs6 (by norm_num)
  have hS6 : (327794879/156250000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (21606519049/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (268658109/125000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (2211711713/1000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (768911/2097152) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (3170597/8388608) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7 : (1785169/1048576) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (1817263/1048576) := imul_nn (1785169/1048576) (1817263/1048576) hT hL7 (by norm_num)
  have hd7 := dtrig _ (1759/1024) (16047/1048576) (by norm_num) hx7
  have hc7 : (-100991951/625000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-1312927467/10000000000) := cos_encl2 _ (1759/1024) (isub (-100991951/625000000) (-1312927467/10000000000) (imul_py (-45765159/312500000) (-292862719/2000000000) pt15.1 hd7.1 (by norm_num)) (imul_px (-9461633/625000000) (9461633/625000000) pt15.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (1973722531/2000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (4957297429/5000000000) := sin_encl2 _ (1759/1024) (iadd (1973722531/2000000000) (4957297429/5000000000) (imul_nn (9891024567/10000000000) (4946091473/5000000000) pt15.2 hd7.1 (by norm_num)) (imul_nx (-2801489/1250000000) (2801489/1250000000) pt15.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-4771423/78125000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-120344683/2500000000) := imul_px (-4771423/78125000) (-120344683/2500000000) hp7 hc7 (by norm_num)
  have hi7 : (904570201/2500000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (3747366037/10000000000) := imul_nn (904570201/2500000000) (3747366037/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (318252033/156250000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (21125140317/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (6277732381/2500000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (25864483167/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have e1 := imul_py (-10562570159/10000000000) (-9865813023/10000000000) hM hS7 (by norm_num)
  have e2 := imul_nn (21972063333/10000000000) (23035555321/10000000000) hT hI7 (by norm_num)
  have e3 := icmul (-33399961/78125000) (-842412781/2500000000) (((7:ℕ)):ℝ) (by positivity) hr7 (by norm_num)
  have hPR : (3567149083/5000000000) ≤ PRe 7 σ t ∧ PRe 7 σ t ≤ (4900045587/5000000000) := iadd (3567149083/5000000000) (4900045587/5000000000) (iadd (5704746587/5000000000) (6584871149/5000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (2227764231/1250000000) (3762915619/2000000000) hT hS7 (by norm_num)
  have f2 := imul_py (-808265099/625000000) (-1520388311/1250000000) hM hI7 (by norm_num)
  have f3 := icmul (6331991407/2500000000) (26231562259/10000000000) (((7:ℕ)):ℝ) (by positivity) hi7 (by norm_num)
  have hPI : (3753658077/10000000000) ≤ PIm 7 σ t ∧ PIm 7 σ t ≤ (6418854051/10000000000) := isub (3753658077/10000000000) (6418854051/10000000000) (isub (1874076271/625000000) (31746819679/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (3567149083/5000000000)^2 ≤ PRe 7 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (3753658077/10000000000)^2 ≤ PIm 7 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 7 σ t (1/2) (33/64) (57/64) (3170597/8388608) (3567149083/5000000000) (3753658077/10000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp7.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx1 (σ t : ℝ) (h1 : (33/64) ≤ σ) (h2 : σ ≤ (17/32)) (h3 : (7/8) ≤ t) (h4 : t ≤ (57/64)) : ZC σ t := by
  refine ⟨5, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (7/8) ≤ t ∧ t ≤ (57/64) := ⟨h3, h4⟩
  have hM : (-31/64) ≤ σ - 1 ∧ σ - 1 ≤ (-15/32) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11609075/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11735495/16777216) := rpow_mid 2 (by norm_num) rp18 rp19 h1 h2
  have hx2 : (317875/524288) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (323661/524288) := imul_nn (317875/524288) (323661/524288) hT hL2 (by norm_num)
  have hd2 := dtrig _ (1253/2048) (2893/524288) (by norm_num) hx2
  have hc2 : (4077121871/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (4108876879/5000000000) := cos_encl2 _ (1253/2048) (isub (4077121871/5000000000) (4108876879/5000000000) (imul_nn (8185936437/10000000000) (8186061063/10000000000) pt0.1 hd2.1 (by norm_num)) (imul_px (-6338539/2000000000) (6338539/2000000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (1139659097/2000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (1447180909/2500000000) := sin_encl2 _ (1253/2048) (iadd (1139659097/2000000000) (1447180909/2500000000) (imul_nn (71793323/125000000) (5743553281/10000000000) pt0.2 hd2.1 (by norm_num)) (imul_px (-9034071/2000000000) (9034071/2000000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (1410592007/2500000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (1149647333/2000000000) := imul_nn (1410592007/2500000000) (1149647333/2000000000) hp2 hc2 (by norm_num)
  have hi2 : (246435179/625000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (4049154359/10000000000) := imul_nn (246435179/625000000) (4049154359/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (3910592007/2500000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (3149647333/2000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (246435179/625000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (4049154359/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (146241/262144) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4760739/8388608) := rpow_mid 3 (by norm_num) rp20 rp21 h1 h2
  have hx3 : (1007683/1048576) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (1025981/1048576) := imul_nn (1007683/1048576) (1025981/1048576) hT hL3 (by norm_num)
  have hd3 := dtrig _ (993/1024) (9149/1048576) (by norm_num) hx3
  have hc3 : (5583076223/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (5727209809/10000000000) := cos_encl2 _ (993/1024) (isub (5583076223/10000000000) (5727209809/10000000000) (imul_nn (706879423/1250000000) (706906331/1250000000) pt3.1 hd3.1 (by norm_num)) (imul_px (-71959161/10000000000) (71959161/10000000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (8197654153/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (1037081761/1250000000) := sin_encl2 _ (993/1024) (iadd (8197654153/10000000000) (1037081761/1250000000) (imul_nn (2061749289/2500000000) (1649462217/2000000000) pt3.2 hd3.1 (by norm_num)) (imul_px (-49343003/10000000000) (49343003/10000000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (1557301807/5000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (1625165409/5000000000) := imul_nn (1557301807/5000000000) (1625165409/5000000000) hp3 hc3 (by norm_num)
  have hi3 : (142912047/312500000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (117713823/250000000) := imul_nn (142912047/312500000) (117713823/250000000) hp3 hs3 (by norm_num)
  have hS3 : (9378485821/5000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (18998567483/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (532259273/625000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (8757707279/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (2008239/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (2052215/4194304) := rpow_mid 4 (by norm_num) rp22 rp23 h1 h2
  have hx4 : (317875/262144) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (323661/262144) := imul_nn (317875/262144) (323661/262144) hT hL4 (by norm_num)
  have hd4 := dtrig _ (1253/1024) (2893/262144) (by norm_num) hx4
  have hc4 : (3298336621/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (3506094479/10000000000) := cos_encl2 _ (1253/1024) (isub (3298336621/10000000000) (3506094479/10000000000) (imul_nn (850527989/2500000000) (425289893/1250000000) pt6.1 hd4.1 (by norm_num)) (imul_px (-20755067/2000000000) (20755067/2000000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (1170661903/1250000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (4720481647/5000000000) := sin_encl2 _ (1253/1024) (iadd (1170661903/1250000000) (4720481647/5000000000) (imul_nn (146919421/156250000) (4701707787/5000000000) pt6.2 hd4.1 (by norm_num)) (imul_px (-938693/250000000) (938693/250000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (394812121/2500000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (171548359/1000000000) := imul_nn (394812121/2500000000) (171548359/1000000000) hp4 hc4 (by norm_num)
  have hi4 : (4484117297/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (4619332907/10000000000) := imul_nn (4484117297/10000000000) (4619332907/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (10168110063/5000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (20714051073/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (2600053133/2000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (6688520093/5000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (3567483/8388608) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (7316673/16777216) := rpow_mid 5 (by norm_num) rp24 rp25 h1 h2
  have hx5 : (1476665/1048576) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1503175/1048576) := imul_nn (1476665/1048576) (1503175/1048576) hT hL5 (by norm_num)
  have hd5 := dtrig _ (1455/1024) (13255/1048576) (by norm_num) hx5
  have hc5 : (684130171/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (1618363693/10000000000) := cos_encl2 _ (1455/1024) (isub (684130171/5000000000) (1618363693/10000000000) (imul_nn (1493252359/10000000000) (373342919/2500000000) pt9.1 hd5.1 (by norm_num)) (imul_px (-124992017/10000000000) (124992017/10000000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (2467048917/2500000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (9906740963/10000000000) := sin_encl2 _ (1455/1024) (iadd (2467048917/2500000000) (9906740963/10000000000) (imul_nn (988707331/1000000000) (9887863321/10000000000) pt9.2 hd5.1 (by norm_num)) (imul_px (-9438821/5000000000) (9438821/5000000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (581889809/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (35289043/500000000) := imul_nn (581889809/10000000000) (35289043/500000000) hp5 hc5 (by norm_num)
  have hi5 : (4196717773/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (270025373/625000000) := imul_nn (4196717773/10000000000) (270025373/625000000) hp5 hs5 (by norm_num)
  have hS5 : (4183621987/2000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (21419831933/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (8598491719/5000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (8848723077/5000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have e1 := imul_py (-10375231093/10000000000) (-153208813/156250000) hM hS5 (by norm_num)
  have e2 := imul_nn (3761840127/2500000000) (15761787981/10000000000) hT hI5 (by norm_num)
  have e3 := icmul (581889809/2000000000) (35289043/100000000) (((5:ℕ)):ℝ) (by positivity) hr5 (by norm_num)
  have hPR : (379078923/500000000) ≤ PRe 5 σ t ∧ PRe 5 σ t ≤ (9485328249/10000000000) := iadd (379078923/500000000) (9485328249/10000000000) (iadd (934425883/2000000000) (5956423949/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (18303346193/10000000000) (2384629727/1250000000) hT hS5 (by norm_num)
  have f2 := imul_py (-8572200481/10000000000) (-4030542993/5000000000) hM hI5 (by norm_num)
  have f3 := icmul (4196717773/2000000000) (270025373/125000000) (((5:ℕ)):ℝ) (by positivity) hi5 (by norm_num)
  have hPI : (4762402339/10000000000) ≤ PIm 5 σ t ∧ PIm 5 σ t ≤ (833206179/1250000000) := isub (4762402339/10000000000) (833206179/1250000000) (isub (26364432179/10000000000) (27649238297/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (379078923/500000000)^2 ≤ PRe 5 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (4762402339/10000000000)^2 ≤ PIm 5 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 5 σ t (33/64) (17/32) (57/64) (7316673/16777216) (379078923/500000000) (4762402339/10000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp5.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx2 (σ t : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (33/64)) (h3 : (57/64) ≤ t) (h4 : t ≤ (115/128)) : ZC σ t := by
  refine ⟨6, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (57/64) ≤ t ∧ t ≤ (115/128) := ⟨h3, h4⟩
  have hM : (-1/2) ≤ σ - 1 ∧ σ - 1 ≤ (-31/64) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (5867745/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5931643/8388608) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2 : (647321/1048576) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (653159/1048576) := imul_nn (647321/1048576) (653159/1048576) hT hL2 (by norm_num)
  have hd2 := dtrig _ (635/1024) (2919/1048576) (by norm_num) hx2
  have hc2 : (2030473677/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (407714049/500000000) := cos_encl2 _ (635/1024) (isub (2030473677/2500000000) (407714049/500000000) (imul_nn (8138072077/10000000000) (8138103611/10000000000) pt26.1 hd2.1 (by norm_num)) (imul_px (-16177369/10000000000) (16177369/10000000000) pt26.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (2894314079/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (5833959983/10000000000) := sin_encl2 _ (635/1024) (iadd (2894314079/5000000000) (5833959983/10000000000) (imul_nn (5811282811/10000000000) (581130533/1000000000) pt26.2 hd2.1 (by norm_num)) (imul_px (-22654653/10000000000) (22654653/10000000000) pt26.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (1420295449/2500000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (5765948737/10000000000) := imul_nn (1420295449/2500000000) (5765948737/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (4049085847/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (2062616819/5000000000) := imul_nn (4049085847/10000000000) (2062616819/5000000000) hp2 hs2 (by norm_num)
  have hS2 : (3920295449/2500000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (15765948737/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (4049085847/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (2062616819/5000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9521473/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9686333/16777216) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3 : (256495/262144) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (258833/262144) := imul_nn (256495/262144) (258833/262144) hT hL3 (by norm_num)
  have hd3 := dtrig _ (2013/2048) (1169/262144) (by norm_num) hx3
  have hc3 : (688608853/1250000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (2791570159/5000000000) := cos_encl2 _ (2013/2048) (isub (688608853/1250000000) (2791570159/5000000000) (imul_nn (2772988999/5000000000) (693254143/1250000000) pt27.1 hd3.1 (by norm_num)) (imul_px (-18553587/5000000000) (18553587/5000000000) pt27.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (8296334127/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (4172940309/5000000000) := sin_encl2 _ (2013/2048) (iadd (8296334127/10000000000) (4172940309/5000000000) (imul_nn (8321066003/10000000000) (4160574371/5000000000) pt27.2 hd3.1 (by norm_num)) (imul_px (-6182969/2500000000) (6182969/2500000000) pt27.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (3126416493/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (3223428507/10000000000) := imul_nn (3126416493/10000000000) (3223428507/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (4708368861/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (1204624457/2500000000) := imul_nn (4708368861/10000000000) (1204624457/2500000000) hp3 hs3 (by norm_num)
  have hS3 : (18807598289/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (4747344311/2500000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (2189363677/2500000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (4471865733/5000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (8208855/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (4194305/8388608) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4 : (1294643/1048576) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1306317/1048576) := imul_nn (1294643/1048576) (1306317/1048576) hT hL4 (by norm_num)
  have hd4 := dtrig _ (635/512) (5837/1048576) (by norm_num) hx4
  have hc4 : (638608713/2000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (1649199147/5000000000) := cos_encl2 _ (635/512) (isub (638608713/2000000000) (1649199147/5000000000) (imul_nn (649139157/2000000000) (1622873037/5000000000) pt28.1 hd4.1 (by norm_num)) (imul_px (-2632611/500000000) (2632611/500000000) pt28.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (2360096667/2500000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (4738334369/5000000000) := sin_encl2 _ (635/512) (iadd (2360096667/2500000000) (4738334369/5000000000) (imul_nn (9458454429/10000000000) (9458600977/10000000000) pt28.2 hd4.1 (by norm_num)) (imul_px (-18067761/10000000000) (18067761/10000000000) pt28.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (31246223/200000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (1649199541/10000000000) := imul_nn (31246223/200000000) (1649199541/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (4619047957/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (4738335499/10000000000) := imul_nn (4619047957/10000000000) (4738335499/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (20369909439/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (4127715357/2000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (2675300533/2000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (2736413393/2000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (1829167/4194304) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3751501/8388608) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5 : (375633/262144) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (379055/262144) := imul_nn (375633/262144) (379055/262144) hT hL5 (by norm_num)
  have hd5 := dtrig _ (737/512) (1711/262144) (by norm_num) hx5
  have hc5 : (248984747/2000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (1374366227/10000000000) := cos_encl2 _ (737/512) (isub (248984747/2000000000) (1374366227/10000000000) (imul_nn (163703879/1250000000) (130965893/1000000000) pt29.1 hd5.1 (by norm_num)) (imul_px (-64707297/10000000000) (64707297/10000000000) pt29.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (4952554749/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (496120841/500000000) := sin_encl2 _ (737/512) (iadd (4952554749/5000000000) (496120841/500000000) (imul_nn (9913657573/10000000000) (1982773749/2000000000) pt29.2 hd5.1 (by norm_num)) (imul_px (-341923/400000000) (341923/400000000) pt29.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (542920449/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (614635501/10000000000) := imul_nn (542920449/10000000000) (614635501/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (3374759/7812500) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (277340089/625000000) := imul_nn (3374759/7812500) (277340089/625000000) hp5 hs5 (by norm_num)
  have hS5 : (326762967/156250000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (10626606143/5000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (3539238837/2000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (18119508389/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (6660173/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (856159/2097152) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6 : (836651/524288) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (844245/524288) := imul_nn (836651/524288) (844245/524288) hT hL6 (by norm_num)
  have hd6 := dtrig _ (3283/2048) (3797/524288) (by norm_num) hx6
  have hc6 : (-197319391/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-249861501/10000000000) := cos_encl2 _ (3283/2048) (isub (-197319391/5000000000) (-249861501/10000000000) (imul_py (-10070449/312500000) (-64449183/2000000000) pt30.1 hd6.1 (by norm_num)) (imul_px (-36192207/5000000000) (36192207/5000000000) pt30.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (9992210313/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (999714009/1000000000) := sin_encl2 _ (3283/2048) (iadd (9992210313/10000000000) (999714009/1000000000) (imul_nn (1998908829/2000000000) (4997403129/5000000000) pt30.2 hd6.1 (by norm_num)) (imul_nx (-291729/1250000000) (291729/1250000000) pt30.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-80555331/5000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-9918933/1000000000) := imul_px (-80555331/5000000000) (-9918933/1000000000) hp6 hc6 (by norm_num)
  have hi6 : (3966680129/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (1020329173/2500000000) := imul_nn (3966680129/10000000000) (1020329173/2500000000) hp6 hs6 (by norm_num)
  have hS6 : (10375859613/5000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (5288505739/2500000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (10831437157/5000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (22200825081/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have e1 := imul_py (-5288505739/5000000000) (-5025807/5000000) hM hS6 (by norm_num)
  have e2 := imul_nn (3858699487/2000000000) (2493256723/1250000000) hT hI6 (by norm_num)
  have e3 := icmul (-241665993/2500000000) (-29756799/500000000) (((6:ℕ)):ℝ) (by positivity) hr6 (by norm_num)
  have hPR : (1549964397/2000000000) ≤ PRe 6 σ t ∧ PRe 6 σ t ≤ (2324825951/2500000000) := iadd (1549964397/2000000000) (2324825951/2500000000) (iadd (8716485957/10000000000) (1236804973/1250000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (3696399987/2000000000) (7602227/4000000) hT hS6 (by norm_num)
  have f2 := imul_py (-11100412541/10000000000) (-2098590949/2000000000) hM hI6 (by norm_num)
  have f3 := icmul (11900040387/5000000000) (3060987519/1250000000) (((6:ℕ)):ℝ) (by positivity) hi6 (by norm_num)
  have hPI : (70110227/156250000) ≤ PIm 6 σ t ∧ PIm 6 σ t ≤ (6305899267/10000000000) := isub (70110227/156250000) (6305899267/10000000000) (isub (724373867/250000000) (30105980041/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (1549964397/2000000000)^2 ≤ PRe 6 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (70110227/156250000)^2 ≤ PIm 6 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 6 σ t (1/2) (33/64) (115/128) (856159/2097152) (1549964397/2000000000) (70110227/156250000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp6.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx3 (σ t : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (33/64)) (h3 : (115/128) ≤ t) (h4 : t ≤ (29/32)) : ZC σ t := by
  refine ⟨6, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (115/128) ≤ t ∧ t ≤ (29/32) := ⟨h3, h4⟩
  have hM : (-1/2) ≤ σ - 1 ∧ σ - 1 ≤ (-31/64) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (5867745/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5931643/8388608) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2 : (81625/131072) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (82343/131072) := imul_nn (81625/131072) (82343/131072) hT hL2 (by norm_num)
  have hd2 := dtrig _ (1281/2048) (359/131072) (by norm_num) hx2
  have hc2 : (8090706519/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (812280969/1000000000) := cos_encl2 _ (1281/2048) (isub (8090706519/10000000000) (812280969/1000000000) (imul_nn (81067429/100000000) (8106773309/10000000000) pt31.1 hd2.1 (by norm_num)) (imul_px (-16036381/10000000000) (16036381/10000000000) pt31.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (5832705781/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (2938567941/5000000000) := sin_encl2 _ (1281/2048) (iadd (5832705781/10000000000) (2938567941/5000000000) (imul_nn (117098197/200000000) (5854931813/10000000000) pt31.2 hd2.1 (by norm_num)) (imul_px (-22204069/10000000000) (22204069/10000000000) pt31.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (2829682989/5000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (5743695169/10000000000) := imul_nn (2829682989/5000000000) (5743695169/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (4079917691/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (129867613/312500000) := imul_nn (4079917691/10000000000) (129867613/312500000) hp2 hs2 (by norm_num)
  have hS2 : (7829682989/5000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (15743695169/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (4079917691/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (129867613/312500000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9521473/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9686333/16777216) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3 : (1034739/1048576) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (1043981/1048576) := imul_nn (1034739/1048576) (1043981/1048576) hT hL3 (by norm_num)
  have hd3 := dtrig _ (1015/1024) (4621/1048576) (by norm_num) hx3
  have hc3 : (1359961331/2500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (137841079/250000000) := cos_encl2 _ (1015/1024) (isub (1359961331/2500000000) (137841079/250000000) (imul_nn (109534353/200000000) (2738385417/5000000000) pt32.1 hd3.1 (by norm_num)) (imul_px (-18436163/5000000000) (18436163/5000000000) pt32.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (4171340479/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (1048879211/1250000000) := sin_encl2 _ (1015/1024) (iadd (4171340479/5000000000) (1048879211/1250000000) (imul_nn (8366816699/10000000000) (8366897947/10000000000) pt32.2 hd3.1 (by norm_num)) (imul_px (-24135741/10000000000) (24135741/10000000000) pt32.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (192952679/625000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (795826073/2500000000) := imul_nn (192952679/625000000) (795826073/2500000000) hp3 hc3 (by norm_num)
  have hi3 : (23673359/50000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (4844566973/10000000000) := imul_nn (23673359/50000000) (4844566973/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (9373304421/5000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (18926999461/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (8814589491/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (9000330589/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (8208855/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (4194305/8388608) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4 : (81625/65536) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (82343/65536) := imul_nn (81625/65536) (82343/65536) hT hL4 (by norm_num)
  have hd4 := dtrig _ (1281/1024) (359/65536) (by norm_num) hx4
  have hc4 : (3091906199/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (199747251/625000000) := cos_encl2 _ (1281/1024) (isub (3091906199/10000000000) (199747251/625000000) (imul_nn (3143907521/10000000000) (1571977347/5000000000) pt33.1 hd4.1 (by norm_num)) (imul_px (-26000661/5000000000) (26000661/5000000000) pt33.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (9475556271/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (4755071637/5000000000) := sin_encl2 _ (1281/1024) (iadd (9475556271/10000000000) (4755071637/5000000000) (imul_nn (9492778557/10000000000) (2373230247/2500000000) pt33.2 hd4.1 (by norm_num)) (imul_px (-8611143/5000000000) (8611143/5000000000) pt33.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (94551629/625000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (1597978389/10000000000) := imul_nn (94551629/625000000) (1597978389/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (1159063987/2500000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (4755072771/10000000000) := imul_nn (1159063987/2500000000) (4755072771/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (10129717453/5000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (410499557/200000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (13450845439/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (85971271/62500000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (1829167/4194304) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3751501/8388608) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5 : (378993/262144) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (382351/262144) := imul_nn (378993/262144) (382351/262144) hT hL5 (by norm_num)
  have hd5 := dtrig _ (1487/1024) (1679/262144) (by norm_num) hx5
  have hc5 : (1120074351/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (124729559/1000000000) := cos_encl2 _ (1487/1024) (isub (1120074351/10000000000) (124729559/1000000000) (imul_nn (118367283/1000000000) (1183697111/10000000000) pt34.1 hd5.1 (by norm_num)) (imul_px (-63598479/10000000000) (63598479/10000000000) pt34.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (4960955409/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (124215967/125000000) := sin_encl2 _ (1487/1024) (iadd (4960955409/5000000000) (124215967/125000000) (imul_nn (9929492253/10000000000) (397187837/400000000) pt34.2 hd5.1 (by norm_num)) (imul_px (-1516287/2000000000) (1516287/2000000000) pt34.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (488472709/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (278903881/5000000000) := imul_nn (488472709/10000000000) (278903881/5000000000) hp5 hc5 (by norm_num)
  have hi5 : (43270187/100000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (2222043631/5000000000) := imul_nn (43270187/100000000) (2222043631/5000000000) hp5 hs5 (by norm_num)
  have hS5 : (4149581523/2000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (5270696403/2500000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (17777864139/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (9099745311/5000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (6660173/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (856159/2097152) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6 : (1687805/1048576) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (1702659/1048576) := imul_nn (1687805/1048576) (1702659/1048576) hT hL6 (by norm_num)
  have hd6 := dtrig _ (3311/2048) (7427/1048576) (by norm_num) hx6
  have hc6 : (-13240563/250000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-1212817/31250000) := cos_encl2 _ (3311/2048) (isub (-13240563/250000000) (-1212817/31250000) (imul_py (-57358467/1250000000) (-14339257/312500000) pt35.1 hd6.1 (by norm_num)) (imul_px (-2211087/312500000) (2211087/312500000) pt35.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (9985965763/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (4996358303/5000000000) := sin_encl2 _ (3311/2048) (iadd (9985965763/10000000000) (4996358303/5000000000) (imul_nn (1248651987/1250000000) (9989466473/10000000000) pt35.2 hd6.1 (by norm_num)) (imul_nx (-3250133/10000000000) (3250133/10000000000) pt35.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-5405439/250000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-1925843/125000000) := imul_px (-5405439/250000000) (-1925843/125000000) hp6 hc6 (by norm_num)
  have hi6 : (792840237/2000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (1019877703/2500000000) := imul_nn (792840237/2000000000) (1019877703/2500000000) hp6 hs6 (by norm_num)
  have hS6 : (4106338011/2000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (5232179543/2500000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (5435516331/2500000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (11139500717/5000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have e1 := imul_py (-5232179543/5000000000) (-994503737/1000000000) hM hS6 (by norm_num)
  have e2 := imul_nn (9766943407/5000000000) (403806901/200000000) hT hI6 (by norm_num)
  have e3 := icmul (-16216317/125000000) (-5777529/62500000) (((6:ℕ)):ℝ) (by positivity) hr6 (by norm_num)
  have hPR : (242881949/312500000) ≤ PRe 6 σ t ∧ PRe 6 σ t ≤ (14563911/15625000) := iadd (242881949/312500000) (14563911/15625000) (iadd (566845483/625000000) (64033173/62500000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (18446440283/10000000000) (4741662711/2500000000) hT hS6 (by norm_num)
  have f2 := imul_py (-11139500717/10000000000) (-10531312891/10000000000) hM hI6 (by norm_num)
  have f3 := icmul (2378520711/1000000000) (3059633109/1250000000) (((6:ℕ)):ℝ) (by positivity) hi6 (by norm_num)
  have hPI : (2250344151/5000000000) ≤ PIm 6 σ t ∧ PIm 6 σ t ≤ (6320944451/10000000000) := isub (2250344151/5000000000) (6320944451/10000000000) (isub (14488876587/5000000000) (30106151561/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (242881949/312500000)^2 ≤ PRe 6 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (2250344151/5000000000)^2 ≤ PIm 6 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 6 σ t (1/2) (33/64) (29/32) (856159/2097152) (242881949/312500000) (2250344151/5000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp6.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx4 (σ t : ℝ) (h1 : (33/64) ≤ σ) (h2 : σ ≤ (17/32)) (h3 : (57/64) ≤ t) (h4 : t ≤ (29/32)) : ZC σ t := by
  refine ⟨6, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (57/64) ≤ t ∧ t ≤ (29/32) := ⟨h3, h4⟩
  have hM : (-31/64) ≤ σ - 1 ∧ σ - 1 ≤ (-15/32) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11609075/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11735495/16777216) := rpow_mid 2 (by norm_num) rp18 rp19 h1 h2
  have hx2 : (646921/1048576) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (658679/1048576) := imul_nn (646921/1048576) (658679/1048576) hT hL2 (by norm_num)
  have hd2 := dtrig _ (1275/2048) (5879/1048576) (by norm_num) hx2
  have hc2 : (4045535333/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (65252679/80000000) := cos_encl2 _ (1275/2048) (isub (4045535333/5000000000) (65252679/80000000) (imul_nn (8123763927/10000000000) (4061945807/5000000000) pt36.1 hd2.1 (by norm_num)) (imul_px (-32693261/10000000000) (32693261/10000000000) pt36.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (5785516929/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (1469176059/2500000000) := sin_encl2 _ (1275/2048) (iadd (5785516929/10000000000) (1469176059/2500000000) (imul_nn (5831064757/10000000000) (728894551/1250000000) pt36.2 hd2.1 (by norm_num)) (imul_px (-11386957/2500000000) (11386957/2500000000) pt36.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (1399663779/2500000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (2852724821/5000000000) := imul_nn (1399663779/2500000000) (2852724821/5000000000) hp2 hc2 (by norm_num)
  have hi2 : (12510363/31250000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (411069591/1000000000) := imul_nn (12510363/31250000) (411069591/1000000000) hp2 hs2 (by norm_num)
  have hS2 : (3899663779/2500000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (7852724821/5000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (12510363/31250000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (411069591/1000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (146241/262144) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4760739/8388608) := rpow_mid 3 (by norm_num) rp20 rp21 h1 h2
  have hx3 : (1025523/1048576) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (1043981/1048576) := imul_nn (1025523/1048576) (1043981/1048576) hT hL3 (by norm_num)
  have hd3 := dtrig _ (2021/2048) (9229/1048576) (by norm_num) hx3
  have hc3 : (2719922247/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (1117382961/2000000000) := cos_encl2 _ (2021/2048) (isub (2719922247/5000000000) (1117382961/2000000000) (imul_nn (689159109/1250000000) (5513486427/10000000000) pt37.1 hd3.1 (by norm_num)) (imul_px (-36714189/5000000000) (36714189/5000000000) pt37.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (8293899521/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (67130209/80000000) := sin_encl2 _ (2021/2048) (iadd (8293899521/10000000000) (67130209/80000000) (imul_nn (8342426253/10000000000) (8342749393/10000000000) pt37.2 hd3.1 (by norm_num)) (imul_px (-12131683/2500000000) (12131683/2500000000) pt37.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (24277597/80000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (396338749/1250000000) := imul_nn (24277597/80000000) (396338749/1250000000) hp3 hc3 (by norm_num)
  have hi3 : (903687/1953125) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (2381126613/5000000000) := imul_nn (903687/1953125) (2381126613/5000000000) hp3 hs3 (by norm_num)
  have hS3 : (18633354741/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (9438079817/5000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (5393871/6250000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (554559321/625000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (2008239/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (2052215/4194304) := rpow_mid 4 (by norm_num) rp22 rp23 h1 h2
  have hx4 : (1294643/1048576) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1317581/1048576) := imul_nn (1294643/1048576) (1317581/1048576) hT hL4 (by norm_num)
  have hd4 := dtrig _ (2551/2048) (11469/1048576) (by norm_num) hx4
  have hc4 : (3091060921/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (824635227/2500000000) := cos_encl2 _ (2551/2048) (isub (3091060921/10000000000) (824635227/2500000000) (imul_nn (39933817/125000000) (3194896469/10000000000) pt38.1 hd4.1 (by norm_num)) (imul_px (-103644439/10000000000) (103644439/10000000000) pt38.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (9440386059/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (1188855307/1250000000) := sin_encl2 _ (2551/2048) (iadd (9440386059/10000000000) (1188855307/1250000000) (imul_nn (9475330849/10000000000) (4737948833/5000000000) pt38.2 hd4.1 (by norm_num)) (imul_px (-3494479/1000000000) (3494479/1000000000) pt38.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (1480004571/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (322786099/2000000000) := imul_nn (1480004571/10000000000) (322786099/2000000000) hp4 hc4 (by norm_num)
  have hi4 : (45200709/100000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (930704763/2000000000) := imul_nn (45200709/100000000) (930704763/2000000000) hp4 hs4 (by norm_num)
  have hS4 : (1257084957/625000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (20490090129/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (26300529/20000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (13526472951/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (3567483/8388608) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (7316673/16777216) := rpow_mid 5 (by norm_num) rp24 rp25 h1 h2
  have hx5 : (375665/262144) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (382351/262144) := imul_nn (375665/262144) (382351/262144) hT hL5 (by norm_num)
  have hd5 := dtrig _ (2961/2048) (3343/262144) (by norm_num) hx5
  have hc5 : (280017839/2500000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (1373233543/10000000000) := cos_encl2 _ (2961/2048) (isub (280017839/2500000000) (1373233543/10000000000) (imul_nn (623300881/5000000000) (1246703137/10000000000) pt39.1 hd5.1 (by norm_num)) (imul_px (-63265203/5000000000) (63265203/5000000000) pt39.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (990527681/1000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (9937880849/10000000000) := sin_encl2 _ (2961/2048) (iadd (990527681/1000000000) (9937880849/10000000000) (imul_nn (9921175433/10000000000) (4960991113/5000000000) pt39.2 hd5.1 (by norm_num)) (imul_px (-15898623/10000000000) (15898623/10000000000) pt39.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (476340713/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (149719429/2500000000) := imul_nn (476340713/10000000000) (149719429/2500000000) hp5 hc5 (by norm_num)
  have hi5 : (2106243767/5000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (541748289/1250000000) := imul_nn (2106243767/5000000000) (541748289/1250000000) hp5 hs5 (by norm_num)
  have hS5 : (823588001/400000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (4217793569/2000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (8681376017/5000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (17860459263/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (6476299/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (3330089/8388608) := rpow_mid 6 (by norm_num) rp41 rp42 h1 h2
  have hx6 : (836651/524288) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (851413/524288) := imul_nn (836651/524288) (851413/524288) hT hL6 (by norm_num)
  have hd6 := dtrig _ (3297/2048) (7381/524288) (by norm_num) hx6
  have hc6 : (-531244163/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-249857487/10000000000) := cos_encl2 _ (3297/2048) (isub (-531244163/10000000000) (-249857487/10000000000) (imul_py (-195285089/5000000000) (-24408217/625000000) pt40.1 hd6.1 (by norm_num)) (imul_px (-28134797/2000000000) (28134797/2000000000) pt40.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (4992940559/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (4998934169/5000000000) := sin_encl2 _ (3297/2048) (iadd (4992940559/5000000000) (4998934169/5000000000) (imul_nn (499568981/500000000) (2498092459/2500000000) pt40.2 hd6.1 (by norm_num)) (imul_nx (-2749251/5000000000) (2749251/5000000000) pt40.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-52723001/2500000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-48224681/5000000000) := imul_px (-52723001/2500000000) (-48224681/5000000000) hp6 hc6 (by norm_num)
  have hi6 : (3854724877/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (3968929217/10000000000) := imul_nn (3854724877/10000000000) (3968929217/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (20378808021/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (20992518483/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (21217476911/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (68216839/31250000) := SI_step 5 hI5 hi6 (by norm_num)
  have e1 := imul_py (-10168251141/10000000000) (-9552566259/10000000000) hM hS6 (by norm_num)
  have e2 := imul_nn (18896815373/10000000000) (1978288331/1000000000) hT hI6 (by norm_num)
  have e3 := icmul (-158169003/1250000000) (-144674043/2500000000) (((6:ℕ)):ℝ) (by positivity) hr6 (by norm_num)
  have hPR : (466450763/625000000) ≤ PRe 6 σ t ∧ PRe 6 σ t ≤ (9651620879/10000000000) := iadd (466450763/625000000) (9651620879/10000000000) (iadd (1091070529/1250000000) (10230317051/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (18149875893/10000000000) (4756117469/2500000000) hT hS6 (by norm_num)
  have f2 := imul_py (-2114722009/2000000000) (-4972846151/5000000000) hM hI6 (by norm_num)
  have f3 := icmul (11564174631/5000000000) (11906787651/5000000000) (((6:ℕ)):ℝ) (by positivity) hi6 (by norm_num)
  have hPI : (4281992893/10000000000) ≤ PIm 6 σ t ∧ PIm 6 σ t ≤ (6469730659/10000000000) := isub (4281992893/10000000000) (6469730659/10000000000) (isub (5619113639/2000000000) (29598079921/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (466450763/625000000)^2 ≤ PRe 6 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (4281992893/10000000000)^2 ≤ PIm 6 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 6 σ t (33/64) (17/32) (29/32) (3330089/8388608) (466450763/625000000) (4281992893/10000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp6.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx5 (σ t : ℝ) (h1 : (17/32) ≤ σ) (h2 : σ ≤ (9/16)) (h3 : (7/8) ≤ t) (h4 : t ≤ (57/64)) : ZC σ t := by
  refine ⟨6, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (7/8) ≤ t ∧ t ≤ (57/64) := ⟨h3, h4⟩
  have hM : (-15/32) ≤ σ - 1 ∧ σ - 1 ≤ (-7/16) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2840079/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (1451135/2097152) := rpow_mid 2 (by norm_num) rp43 rp44 h1 h2
  have hx2 : (317875/524288) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (323661/524288) := imul_nn (317875/524288) (323661/524288) hT hL2 (by norm_num)
  have hd2 := dtrig _ (1253/2048) (2893/524288) (by norm_num) hx2
  have hc2 : (4077121871/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (4108876879/5000000000) := cos_encl2 _ (1253/2048) (isub (4077121871/5000000000) (4108876879/5000000000) (imul_nn (8185936437/10000000000) (8186061063/10000000000) pt0.1 hd2.1 (by norm_num)) (imul_px (-6338539/2000000000) (6338539/2000000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (1139659097/2000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (1447180909/2500000000) := sin_encl2 _ (1253/2048) (iadd (1139659097/2000000000) (1447180909/2500000000) (imul_nn (71793323/125000000) (5743553281/10000000000) pt0.2 hd2.1 (by norm_num)) (imul_px (-9034071/2000000000) (9034071/2000000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (1380365873/2500000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (2843158269/5000000000) := imul_nn (1380365873/2500000000) (2843158269/5000000000) hp2 hc2 (by norm_num)
  have hi2 : (482309143/1250000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (4005536783/10000000000) := imul_nn (482309143/1250000000) (4005536783/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (3880365873/2500000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (7843158269/5000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (482309143/1250000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (4005536783/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9043553/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9359429/16777216) := rpow_mid 3 (by norm_num) rp45 rp46 h1 h2
  have hx3 : (1007683/1048576) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (1025981/1048576) := imul_nn (1007683/1048576) (1025981/1048576) hT hL3 (by norm_num)
  have hd3 := dtrig _ (993/1024) (9149/1048576) (by norm_num) hx3
  have hc3 : (5583076223/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (5727209809/10000000000) := cos_encl2 _ (993/1024) (isub (5583076223/10000000000) (5727209809/10000000000) (imul_nn (706879423/1250000000) (706906331/1250000000) pt3.1 hd3.1 (by norm_num)) (imul_px (-71959161/10000000000) (71959161/10000000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (8197654153/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (1037081761/1250000000) := sin_encl2 _ (993/1024) (iadd (8197654153/10000000000) (1037081761/1250000000) (imul_nn (2061749289/2500000000) (1649462217/2000000000) pt3.2 hd3.1 (by norm_num)) (imul_px (-49343003/10000000000) (49343003/10000000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (3009488923/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (127800497/400000000) := imul_nn (3009488923/10000000000) (127800497/400000000) hp3 hc3 (by norm_num)
  have hi3 : (883769033/2000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (4628416591/10000000000) := imul_nn (883769033/2000000000) (4628416591/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (3706190483/2000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (18881328963/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (8277318309/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (4316976687/5000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (7692385/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (8032961/16777216) := rpow_mid 4 (by norm_num) rp47 rp48 h1 h2
  have hx4 : (317875/262144) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (323661/262144) := imul_nn (317875/262144) (323661/262144) hT hL4 (by norm_num)
  have hd4 := dtrig _ (1253/1024) (2893/262144) (by norm_num) hx4
  have hc4 : (3298336621/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (3506094479/10000000000) := cos_encl2 _ (1253/1024) (isub (3298336621/10000000000) (3506094479/10000000000) (imul_nn (850527989/2500000000) (425289893/1250000000) pt6.1 hd4.1 (by norm_num)) (imul_px (-20755067/2000000000) (20755067/2000000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (1170661903/1250000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (4720481647/5000000000) := sin_encl2 _ (1253/1024) (iadd (1170661903/1250000000) (4720481647/5000000000) (imul_nn (146919421/156250000) (4701707787/5000000000) pt6.2 hd4.1 (by norm_num)) (imul_px (-938693/250000000) (938693/250000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (756146763/5000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (839362151/5000000000) := imul_nn (756146763/5000000000) (839362151/5000000000) hp4 hc4 (by norm_num)
  have hi4 : (4294005423/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (282521881/625000000) := imul_nn (4294005423/10000000000) (282521881/625000000) hp4 hs4 (by norm_num)
  have hS4 : (20043245941/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (4112010653/2000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (3142830933/2500000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (1315430347/1000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (1696247/4194304) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (7134971/16777216) := rpow_mid 5 (by norm_num) rp49 rp50 h1 h2
  have hx5 : (1476665/1048576) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1503175/1048576) := imul_nn (1476665/1048576) (1503175/1048576) hT hL5 (by norm_num)
  have hd5 := dtrig _ (1455/1024) (13255/1048576) (by norm_num) hx5
  have hc5 : (684130171/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (1618363693/10000000000) := cos_encl2 _ (1455/1024) (isub (684130171/5000000000) (1618363693/10000000000) (imul_nn (1493252359/10000000000) (373342919/2500000000) pt9.1 hd5.1 (by norm_num)) (imul_px (-124992017/10000000000) (124992017/10000000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (2467048917/2500000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (9906740963/10000000000) := sin_encl2 _ (1455/1024) (iadd (2467048917/2500000000) (9906740963/10000000000) (imul_nn (988707331/1000000000) (9887863321/10000000000) pt9.2 hd5.1 (by norm_num)) (imul_px (-9438821/5000000000) (9438821/5000000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (138336867/2500000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (688253523/10000000000) := imul_nn (138336867/2500000000) (688253523/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (3990864109/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (2106556579/5000000000) := imul_nn (3990864109/10000000000) (2106556579/5000000000) hp5 hs5 (by norm_num)
  have hS5 : (20596593409/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (5312076697/2500000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (16562187841/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (4341854157/2500000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (765455/2097152) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (404769/1048576) := rpow_mid 6 (by norm_num) rp51 rp52 h1 h2
  have hx6 : (821973/524288) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (836907/524288) := imul_nn (821973/524288) (836907/524288) hT hL6 (by norm_num)
  have hd6 := dtrig _ (405/256) (7467/524288) (by norm_num) hx6
  have hc6 : (-63689901/2500000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (15038631/5000000000) := cos_encl2 _ (405/256) (isub (-63689901/2500000000) (15038631/5000000000) (imul_py (-112346869/10000000000) (-112335473/10000000000) pt12.1 hd6.1 (by norm_num)) (imul_px (-28482547/2000000000) (28482547/2000000000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (9996754691/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (5000484477/5000000000) := sin_encl2 _ (405/256) (iadd (9996754691/10000000000) (5000484477/5000000000) (imul_nn (1999670951/2000000000) (999936889/1000000000) pt12.2 hd6.1 (by norm_num)) (imul_nx (-25001/156250000) (25001/156250000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-49170871/5000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (11610359/10000000000) := imul_px (-49170871/5000000000) (11610359/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (182439467/500000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (965138007/2500000000) := imul_nn (182439467/500000000) (965138007/2500000000) hp6 hs6 (by norm_num)
  have hS6 : (20498251667/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (21259917147/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (20210977181/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (1326748041/625000000) := SI_step 5 hI5 hi6 (by norm_num)
  have e1 := imul_py (-9965586163/10000000000) (-560499069/625000000) hM hS6 (by norm_num)
  have e2 := imul_nn (17684605033/10000000000) (3781231917/2000000000) hT hI6 (by norm_num)
  have e3 := icmul (-147512613/2500000000) (34831077/5000000000) (((6:ℕ)):ℝ) (by positivity) hr6 (by norm_num)
  have hPR : (3564484209/5000000000) ≤ PRe 6 σ t ∧ PRe 6 σ t ≤ (2001567327/2000000000) := iadd (3564484209/5000000000) (2001567327/2000000000) (iadd (771901887/1000000000) (9938174481/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (560499069/312500000) (1893461371/1000000000) hT hS6 (by norm_num)
  have f2 := imul_py (-2487652577/2500000000) (-2210575629/2500000000) hM hI6 (by norm_num)
  have f3 := icmul (547318401/250000000) (2895414021/1250000000) (((6:ℕ)):ℝ) (by positivity) hi6 (by norm_num)
  have hPI : (903740139/2500000000) ≤ PIm 6 σ t ∧ PIm 6 σ t ≤ (3496243989/5000000000) := isub (903740139/2500000000) (3496243989/5000000000) (isub (6694568181/2500000000) (14442612009/5000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (3564484209/5000000000)^2 ≤ PRe 6 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (903740139/2500000000)^2 ≤ PIm 6 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 6 σ t (17/32) (9/16) (57/64) (404769/1048576) (3564484209/5000000000) (903740139/2500000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp6.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx6 (σ t : ℝ) (h1 : (17/32) ≤ σ) (h2 : σ ≤ (9/16)) (h3 : (57/64) ≤ t) (h4 : t ≤ (29/32)) : ZC σ t := by
  refine ⟨6, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (57/64) ≤ t ∧ t ≤ (29/32) := ⟨h3, h4⟩
  have hM : (-15/32) ≤ σ - 1 ∧ σ - 1 ≤ (-7/16) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2840079/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (1451135/2097152) := rpow_mid 2 (by norm_num) rp43 rp44 h1 h2
  have hx2 : (646921/1048576) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (658679/1048576) := imul_nn (646921/1048576) (658679/1048576) hT hL2 (by norm_num)
  have hd2 := dtrig _ (1275/2048) (5879/1048576) (by norm_num) hx2
  have hc2 : (4045535333/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (65252679/80000000) := cos_encl2 _ (1275/2048) (isub (4045535333/5000000000) (65252679/80000000) (imul_nn (8123763927/10000000000) (4061945807/5000000000) pt36.1 hd2.1 (by norm_num)) (imul_px (-32693261/10000000000) (32693261/10000000000) pt36.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (5785516929/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (1469176059/2500000000) := sin_encl2 _ (1275/2048) (iadd (5785516929/10000000000) (1469176059/2500000000) (imul_nn (5831064757/10000000000) (728894551/1250000000) pt36.2 hd2.1 (by norm_num)) (imul_px (-11386957/2500000000) (11386957/2500000000) pt36.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (5478687259/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (2821995209/5000000000) := imul_nn (5478687259/10000000000) (2821995209/5000000000) hp2 hc2 (by norm_num)
  have hi2 : (3917533191/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (2033207703/5000000000) := imul_nn (3917533191/10000000000) (2033207703/5000000000) hp2 hs2 (by norm_num)
  have hS2 : (15478687259/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (7821995209/5000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (3917533191/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (2033207703/5000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9043553/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9359429/16777216) := rpow_mid 3 (by norm_num) rp45 rp46 h1 h2
  have hx3 : (1025523/1048576) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (1043981/1048576) := imul_nn (1025523/1048576) (1043981/1048576) hT hL3 (by norm_num)
  have hd3 := dtrig _ (2021/2048) (9229/1048576) (by norm_num) hx3
  have hc3 : (2719922247/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (1117382961/2000000000) := cos_encl2 _ (2021/2048) (isub (2719922247/5000000000) (1117382961/2000000000) (imul_nn (689159109/1250000000) (5513486427/10000000000) pt37.1 hd3.1 (by norm_num)) (imul_px (-36714189/5000000000) (36714189/5000000000) pt37.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (8293899521/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (67130209/80000000) := sin_encl2 _ (2021/2048) (iadd (8293899521/10000000000) (67130209/80000000) (imul_nn (8342426253/10000000000) (8342749393/10000000000) pt37.2 hd3.1 (by norm_num)) (imul_px (-12131683/2500000000) (12131683/2500000000) pt37.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (733070403/2500000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (3116746691/10000000000) := imul_nn (733070403/2500000000) (3116746691/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (4470725053/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (936240591/2000000000) := imul_nn (4470725053/10000000000) (936240591/2000000000) hp3 hs3 (by norm_num)
  have hS3 : (18410968871/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (18760737109/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (2097064561/2500000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (8747618361/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (7692385/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (8032961/16777216) := rpow_mid 4 (by norm_num) rp47 rp48 h1 h2
  have hx4 : (1294643/1048576) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1317581/1048576) := imul_nn (1294643/1048576) (1317581/1048576) hT hL4 (by norm_num)
  have hd4 := dtrig _ (2551/2048) (11469/1048576) (by norm_num) hx4
  have hc4 : (3091060921/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (824635227/2500000000) := cos_encl2 _ (2551/2048) (isub (3091060921/10000000000) (824635227/2500000000) (imul_nn (39933817/125000000) (3194896469/10000000000) pt38.1 hd4.1 (by norm_num)) (imul_px (-103644439/10000000000) (103644439/10000000000) pt38.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (9440386059/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (1188855307/1250000000) := sin_encl2 _ (2551/2048) (iadd (9440386059/10000000000) (1188855307/1250000000) (imul_nn (9475330849/10000000000) (4737948833/5000000000) pt38.2 hd4.1 (by norm_num)) (imul_px (-3494479/1000000000) (3494479/1000000000) pt38.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (1417257229/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (1579347281/10000000000) := imul_nn (1417257229/10000000000) (1579347281/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (541054339/1250000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (4553808363/10000000000) := imul_nn (541054339/1250000000) (4553808363/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (198282261/100000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (2034008439/1000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (3179173239/2500000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (3325356681/2500000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (1696247/4194304) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (7134971/16777216) := rpow_mid 5 (by norm_num) rp49 rp50 h1 h2
  have hx5 : (375665/262144) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (382351/262144) := imul_nn (375665/262144) (382351/262144) hT hL5 (by norm_num)
  have hd5 := dtrig _ (2961/2048) (3343/262144) (by norm_num) hx5
  have hc5 : (280017839/2500000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (1373233543/10000000000) := cos_encl2 _ (2961/2048) (isub (280017839/2500000000) (1373233543/10000000000) (imul_nn (623300881/5000000000) (1246703137/10000000000) pt39.1 hd5.1 (by norm_num)) (imul_px (-63265203/5000000000) (63265203/5000000000) pt39.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (990527681/1000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (9937880849/10000000000) := sin_encl2 _ (2961/2048) (iadd (990527681/1000000000) (9937880849/10000000000) (imul_nn (9921175433/10000000000) (4960991113/5000000000) pt39.2 hd5.1 (by norm_num)) (imul_px (-15898623/10000000000) (15898623/10000000000) pt39.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (452975673/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (73000651/1250000000) := imul_nn (452975673/10000000000) (73000651/1250000000) hp5 hc5 (by norm_num)
  have hi5 : (2002930173/5000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (528294531/1250000000) := imul_nn (2002930173/5000000000) (528294531/1250000000) hp5 hs5 (by norm_num)
  have hS5 : (20281201773/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (10462044799/5000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (8361276651/5000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (4381945743/2500000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (765455/2097152) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (404769/1048576) := rpow_mid 6 (by norm_num) rp51 rp52 h1 h2
  have hx6 : (836651/524288) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (851413/524288) := imul_nn (836651/524288) (851413/524288) hT hL6 (by norm_num)
  have hd6 := dtrig _ (3297/2048) (7381/524288) (by norm_num) hx6
  have hc6 : (-531244163/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-249857487/10000000000) := cos_encl2 _ (3297/2048) (isub (-531244163/10000000000) (-249857487/10000000000) (imul_py (-195285089/5000000000) (-24408217/625000000) pt40.1 hd6.1 (by norm_num)) (imul_px (-28134797/2000000000) (28134797/2000000000) pt40.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (4992940559/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (4998934169/5000000000) := sin_encl2 _ (3297/2048) (iadd (4992940559/5000000000) (4998934169/5000000000) (imul_nn (499568981/500000000) (2498092459/2500000000) pt40.2 hd6.1 (by norm_num)) (imul_nx (-2749251/5000000000) (2749251/5000000000) pt40.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-205069703/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-91197329/10000000000) := imul_px (-205069703/10000000000) (-91197329/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (1822410257/5000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (771871027/2000000000) := imul_nn (1822410257/5000000000) (771871027/2000000000) hp6 hs6 (by norm_num)
  have hS6 : (2007613207/1000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (20832892269/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (2545921727/1250000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (21387138107/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have e1 := imul_py (-2441354563/2500000000) (-439165389/500000000) hM hS6 (by norm_num)
  have e2 := imul_nn (1133730769/625000000) (1938209391/1000000000) hT hI6 (by norm_num)
  have e3 := icmul (-615209109/5000000000) (-273591987/5000000000) (((6:ℕ)):ℝ) (by positivity) hr6 (by norm_num)
  have hPR : (3571927917/5000000000) ≤ PRe 6 σ t ∧ PRe 6 σ t ≤ (2512900539/2500000000) := iadd (3571927917/5000000000) (2512900539/2500000000) (iadd (2093568513/2500000000) (1059878613/1000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (4470076281/2500000000) (18879808619/10000000000) hT hS6 (by norm_num)
  have f2 := imul_py (-2506305247/2500000000) (-2227681511/2500000000) hM hI6 (by norm_num)
  have f3 := icmul (5467230771/2500000000) (2315613081/1000000000) (((6:ℕ)):ℝ) (by positivity) hi6 (by norm_num)
  have hPI : (1817450179/5000000000) ≤ PIm 6 σ t ∧ PIm 6 σ t ≤ (7036106523/10000000000) := isub (1817450179/5000000000) (7036106523/10000000000) (isub (209304931/78125000) (28905029607/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (3571927917/5000000000)^2 ≤ PRe 6 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (1817450179/5000000000)^2 ≤ PIm 6 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 6 σ t (17/32) (9/16) (29/32) (404769/1048576) (3571927917/5000000000) (1817450179/5000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp6.2 hdR hdI (by norm_num)

theorem cover (σ t : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (9/16)) (h3 : (7/8) ≤ t) (h4 : t ≤ (29/32)) : ZC σ t := by
  rcases le_total σ (17/32) with g1 | g1
  · 
    rcases le_total t (57/64) with g2 | g2
    · 
      rcases le_total σ (33/64) with g3 | g3
      · 
        exact bx0 σ t h1 g3 h3 g2
      · 
        exact bx1 σ t g3 g1 h3 g2
    · 
      rcases le_total σ (33/64) with g4 | g4
      · 
        rcases le_total t (115/128) with g5 | g5
        · 
          exact bx2 σ t h1 g4 g2 g5
        · 
          exact bx3 σ t h1 g4 g5 h4
      · 
        exact bx4 σ t g4 g1 g2 h4
  · 
    rcases le_total t (57/64) with g6 | g6
    · 
      exact bx5 σ t g1 h2 h3 g6
    · 
      exact bx6 σ t g1 h2 g6 h4

theorem zeta_ne_zero_rect (s : ℂ) : (1/2) ≤ s.re → s.re ≤ (9/16) → (7/8) ≤ |s.im| → |s.im| ≤ (29/32) → riemannZeta s ≠ 0 := by
  intro h1 h2 h0 h3
  exact zeta_of_ZC s (by linarith) (by linarith) (cover s.re |s.im| h1 h2 h0 h3)

end RB_T100_c17
end EM

#print axioms EM.RB_T100_c17.zeta_ne_zero_rect
