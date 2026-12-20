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

namespace RB_T100_c23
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

theorem logb8 : (2079441541678901/1000000000000000) ≤ Real.log (((8:ℕ)):ℝ) ∧ Real.log (((8:ℕ)):ℝ) ≤ (2079441541680727/1000000000000000) :=
  log_next 7 (by norm_num) 40 (1945910149054379/1000000000000000) (486477537264051/250000000000000) (2079441541678901/1000000000000000) (2079441541680727/1000000000000000) logb7.1 logb7.2
    (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])

theorem logb9 : (549306144333821/250000000000000) ≤ Real.log (((9:ℕ)):ℝ) ∧ Real.log (((9:ℕ)):ℝ) ≤ (2197224577337111/1000000000000000) :=
  log_next 8 (by norm_num) 40 (2079441541678901/1000000000000000) (2079441541680727/1000000000000000) (549306144333821/250000000000000) (2197224577337111/1000000000000000) logb8.1 logb8.2
    (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])

theorem logb10 : (230258509299311/100000000000000) ≤ Real.log (((10:ℕ)):ℝ) ∧ Real.log (((10:ℕ)):ℝ) ≤ (1151292546497469/500000000000000) :=
  log_next 9 (by norm_num) 40 (549306144333821/250000000000000) (2197224577337111/1000000000000000) (230258509299311/100000000000000) (1151292546497469/500000000000000) logb9.1 logb9.2
    (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])

theorem pt0 : ((30975279/40000000) ≤ Real.cos (1403/2048) ∧ Real.cos (1403/2048) ≤ (7743819751/10000000000)) ∧ ((1265436773/2000000000) ≤ Real.sin (1403/2048) ∧ Real.sin (1403/2048) ≤ (3163591933/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp1 : (2949803/4194304) ≤ (((2:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 2 (by norm_num) (65/128) 65 128 (2949803/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp2 : (((2:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (5931643/8388608) :=
  rpow_hi 2 (by norm_num) (1/2) 64 128 (5931643/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt3 : ((72825541/156250000) ≤ Real.cos (139/128) ∧ Real.cos (139/128) ≤ (37286677/80000000)) ∧ ((2211851891/2500000000) ≤ Real.sin (139/128) ∧ Real.sin (139/128) ≤ (1769481513/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp4 : (9603547/16777216) ≤ (((3:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 3 (by norm_num) (65/128) 65 128 (9603547/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp5 : (((3:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (9686333/16777216) :=
  rpow_hi 3 (by norm_num) (1/2) 64 128 (9686333/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt6 : ((996674433/5000000000) ≤ Real.cos (1403/1024) ∧ Real.cos (1403/1024) ≤ (1993348867/10000000000)) ∧ ((2449828569/2500000000) ≤ Real.sin (1403/1024) ∧ Real.sin (1403/1024) ≤ (9799314277/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp7 : (2074561/4194304) ≤ (((4:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 4 (by norm_num) (65/128) 65 128 (2074561/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp8 : (((4:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (4194305/8388608) :=
  rpow_hi 4 (by norm_num) (1/2) 64 128 (4194305/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt9 : ((-50056619/2500000000) ≤ Real.cos (1629/1024) ∧ Real.cos (1629/1024) ≤ (-8009059/400000000)) ∧ ((4998997633/5000000000) ≤ Real.sin (1629/1024) ∧ Real.sin (1629/1024) ≤ (9997995267/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp10 : (7409247/16777216) ≤ (((5:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 5 (by norm_num) (65/128) 65 128 (7409247/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp11 : (((5:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (3751501/8388608) :=
  rpow_hi 5 (by norm_num) (1/2) 64 128 (3751501/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt12 : ((-994325559/5000000000) ≤ Real.cos (3627/2048) ∧ Real.cos (3627/2048) ≤ (-1988651117/10000000000)) ∧ ((9800268707/10000000000) ≤ Real.sin (3627/2048) ∧ Real.sin (3627/2048) ≤ (2450067177/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp13 : (3377029/8388608) ≤ (((6:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 6 (by norm_num) (65/128) 65 128 (3377029/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp14 : (((6:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (856159/2097152) :=
  rpow_hi 6 (by norm_num) (1/2) 64 128 (856159/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt15 : ((-1726430031/5000000000) ≤ Real.cos (3939/2048) ∧ Real.cos (3939/2048) ≤ (-3452860061/10000000000)) ∧ ((9384975087/10000000000) ≤ Real.sin (3939/2048) ∧ Real.sin (3939/2048) ≤ (586560943/625000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp16 : (6245517/16777216) ≤ (((7:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 7 (by norm_num) (65/128) 65 128 (6245517/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp17 : (((7:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (3170597/8388608) :=
  rpow_hi 7 (by norm_num) (1/2) 64 128 (3170597/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt18 : ((-4656592887/10000000000) ≤ Real.cos (4209/2048) ∧ Real.cos (4209/2048) ≤ (-2328296443/5000000000)) ∧ ((4424820411/5000000000) ≤ Real.sin (4209/2048) ∧ Real.sin (4209/2048) ≤ (8849640823/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp19 : (2918027/8388608) ≤ (((8:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 8 (by norm_num) (65/128) 65 128 (2918027/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp20 : (((8:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (1482911/4194304) :=
  rpow_hi 8 (by norm_num) (1/2) 64 128 (1482911/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt21 : ((-1130259293/2000000000) ≤ Real.cos (4447/2048) ∧ Real.cos (4447/2048) ≤ (-353206029/625000000)) ∧ ((8250021107/10000000000) ≤ Real.sin (4447/2048) ∧ Real.sin (4447/2048) ≤ (2062505277/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp22 : (687153/2097152) ≤ (((9:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 9 (by norm_num) (65/128) 65 128 (687153/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp23 : (((9:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (699051/2097152) :=
  rpow_hi 9 (by norm_num) (1/2) 64 128 (699051/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp24 : (5867745/8388608) ≤ (((2:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 2 (by norm_num) (33/64) 66 128 (5867745/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp25 : (((2:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (11799217/16777216) :=
  rpow_hi 2 (by norm_num) (65/128) 65 128 (11799217/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp26 : (9521473/16777216) ≤ (((3:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 3 (by norm_num) (33/64) 66 128 (9521473/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp27 : (((3:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (300111/524288) :=
  rpow_hi 3 (by norm_num) (65/128) 65 128 (300111/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp28 : (8208855/16777216) ≤ (((4:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 4 (by norm_num) (33/64) 66 128 (8208855/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp29 : (((4:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (8298249/16777216) :=
  rpow_hi 4 (by norm_num) (65/128) 65 128 (8298249/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp30 : (1829167/4194304) ≤ (((5:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 5 (by norm_num) (33/64) 66 128 (1829167/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp31 : (((5:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (1852313/4194304) :=
  rpow_hi 5 (by norm_num) (65/128) 65 128 (1852313/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp32 : (6660173/16777216) ≤ (((6:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 6 (by norm_num) (33/64) 66 128 (6660173/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp33 : (((6:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (6754063/16777216) :=
  rpow_hi 6 (by norm_num) (65/128) 65 128 (6754063/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp34 : (768911/2097152) ≤ (((7:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 7 (by norm_num) (33/64) 66 128 (768911/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp35 : (((7:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (3122761/8388608) :=
  rpow_hi 7 (by norm_num) (65/128) 65 128 (3122761/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp36 : (2871005/8388608) ≤ (((8:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 8 (by norm_num) (33/64) 66 128 (2871005/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp37 : (((8:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (5836059/16777216) :=
  rpow_hi 8 (by norm_num) (65/128) 65 128 (5836059/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt38 : ((7709724317/10000000000) ≤ Real.cos (707/1024) ∧ Real.cos (707/1024) ≤ (3854862159/5000000000)) ∧ ((3184342591/5000000000) ≤ Real.sin (707/1024) ∧ Real.sin (707/1024) ≤ (6368685183/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt39 : ((9174469/20000000) ≤ Real.cos (2241/2048) ∧ Real.cos (2241/2048) ≤ (4587234501/10000000000)) ∧ ((8885790883/10000000000) ≤ Real.sin (2241/2048) ∧ Real.sin (2241/2048) ≤ (2221447721/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt40 : ((1887969809/10000000000) ≤ Real.cos (707/512) ∧ Real.cos (707/512) ≤ (188796981/1000000000)) ∧ ((9820161403/10000000000) ≤ Real.sin (707/512) ∧ Real.sin (707/512) ≤ (2455040351/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt41 : ((-10070449/312500000) ≤ Real.cos (3283/2048) ∧ Real.cos (3283/2048) ≤ (-322254367/10000000000)) ∧ ((9994806257/10000000000) ≤ Real.sin (3283/2048) ∧ Real.sin (3283/2048) ≤ (4997403129/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt42 : ((-132653071/625000000) ≤ Real.cos (3655/2048) ∧ Real.cos (3655/2048) ≤ (-424489827/2000000000)) ∧ ((1954433009/2000000000) ≤ Real.sin (3655/2048) ∧ Real.sin (3655/2048) ≤ (4886082523/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt43 : ((-3594516813/10000000000) ≤ Real.cos (1985/1024) ∧ Real.cos (1985/1024) ≤ (-898629203/2500000000)) ∧ ((2332909247/2500000000) ≤ Real.sin (1985/1024) ∧ Real.sin (1985/1024) ≤ (9331636989/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt44 : ((-4798578967/10000000000) ≤ Real.cos (2121/1024) ∧ Real.cos (2121/1024) ≤ (-2399289483/5000000000)) ∧ ((2193365563/2500000000) ≤ Real.sin (2121/1024) ∧ Real.sin (2121/1024) ≤ (8773462253/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt45 : ((-5791455927/10000000000) ≤ Real.cos (2241/1024) ∧ Real.cos (2241/1024) ≤ (-2895727963/5000000000)) ∧ ((4076120651/5000000000) ≤ Real.sin (2241/1024) ∧ Real.sin (2241/1024) ≤ (8152241303/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt46 : ((-1322765337/2000000000) ≤ Real.cos (4697/2048) ∧ Real.cos (4697/2048) ≤ (-1653456671/2500000000)) ∧ ((7500486423/10000000000) ≤ Real.sin (4697/2048) ∧ Real.sin (4697/2048) ≤ (937560803/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp47 : (5210833/16777216) ≤ (((10:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 10 (by norm_num) (65/128) 65 128 (5210833/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp48 : (((10:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (331589/1048576) :=
  rpow_hi 10 (by norm_num) (1/2) 64 128 (331589/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp49 : (11609075/16777216) ≤ (((2:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 2 (by norm_num) (17/32) 34 64 (11609075/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp50 : (((2:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (11735495/16777216) :=
  rpow_hi 2 (by norm_num) (33/64) 33 64 (11735495/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp51 : (146241/262144) ≤ (((3:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 3 (by norm_num) (17/32) 34 64 (146241/262144) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp52 : (((3:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (4760739/8388608) :=
  rpow_hi 3 (by norm_num) (33/64) 33 64 (4760739/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp53 : (2008239/4194304) ≤ (((4:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 4 (by norm_num) (17/32) 34 64 (2008239/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp54 : (((4:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (2052215/4194304) :=
  rpow_hi 4 (by norm_num) (33/64) 33 64 (2052215/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp55 : (3567483/8388608) ≤ (((5:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 5 (by norm_num) (17/32) 34 64 (3567483/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp56 : (((5:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (7316673/16777216) :=
  rpow_hi 5 (by norm_num) (33/64) 33 64 (7316673/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp57 : (6476299/16777216) ≤ (((6:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 6 (by norm_num) (17/32) 34 64 (6476299/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp58 : (((6:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (3330089/8388608) :=
  rpow_hi 6 (by norm_num) (33/64) 33 64 (3330089/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp59 : (5967073/16777216) ≤ (((7:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 7 (by norm_num) (17/32) 34 64 (5967073/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp60 : (((7:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (6151293/16777216) :=
  rpow_hi 7 (by norm_num) (33/64) 33 64 (6151293/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp61 : (5558443/16777216) ≤ (((8:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 8 (by norm_num) (17/32) 34 64 (5558443/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp62 : (((8:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (5742015/16777216) :=
  rpow_hi 8 (by norm_num) (33/64) 33 64 (5742015/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp63 : (326331/1048576) ≤ (((9:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 9 (by norm_num) (17/32) 34 64 (326331/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp64 : (((9:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (2701835/8388608) :=
  rpow_hi 9 (by norm_num) (33/64) 33 64 (2701835/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp65 : (11672111/16777216) ≤ (((2:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 2 (by norm_num) (67/128) 67 128 (11672111/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp66 : (((2:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (11735495/16777216) :=
  rpow_hi 2 (by norm_num) (33/64) 66 128 (11735495/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp67 : (9440101/16777216) ≤ (((3:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 3 (by norm_num) (67/128) 67 128 (9440101/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp68 : (((3:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (4760739/8388608) :=
  rpow_hi 3 (by norm_num) (33/64) 66 128 (4760739/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp69 : (8120429/16777216) ≤ (((4:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 4 (by norm_num) (67/128) 67 128 (8120429/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp70 : (((4:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (2052215/4194304) :=
  rpow_hi 4 (by norm_num) (33/64) 66 128 (2052215/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp71 : (3612623/8388608) ≤ (((5:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 5 (by norm_num) (67/128) 67 128 (3612623/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp72 : (((5:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (7316673/16777216) :=
  rpow_hi 5 (by norm_num) (33/64) 66 128 (7316673/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp73 : (820949/2097152) ≤ (((6:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 6 (by norm_num) (67/128) 67 128 (820949/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp74 : (((6:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (3330089/8388608) :=
  rpow_hi 6 (by norm_num) (33/64) 66 128 (3330089/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp75 : (378655/1048576) ≤ (((7:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 7 (by norm_num) (67/128) 67 128 (378655/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp76 : (((7:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (6151293/16777216) :=
  rpow_hi 7 (by norm_num) (33/64) 66 128 (6151293/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp77 : (11609075/16777216) ≤ (((2:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 2 (by norm_num) (17/32) 68 128 (11609075/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp78 : (((2:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (2918029/4194304) :=
  rpow_hi 2 (by norm_num) (67/128) 67 128 (2918029/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp79 : (146241/262144) ≤ (((3:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 3 (by norm_num) (17/32) 68 128 (146241/262144) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp80 : (((3:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (4720053/8388608) :=
  rpow_hi 3 (by norm_num) (67/128) 67 128 (4720053/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp81 : (2008239/4194304) ≤ (((4:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 4 (by norm_num) (17/32) 68 128 (2008239/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp82 : (((4:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (4060217/8388608) :=
  rpow_hi 4 (by norm_num) (67/128) 67 128 (4060217/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp83 : (3567483/8388608) ≤ (((5:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 5 (by norm_num) (17/32) 68 128 (3567483/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp84 : (((5:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (7225251/16777216) :=
  rpow_hi 5 (by norm_num) (67/128) 67 128 (7225251/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp85 : (6476299/16777216) ≤ (((6:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 6 (by norm_num) (17/32) 68 128 (6476299/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp86 : (((6:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (6567597/16777216) :=
  rpow_hi 6 (by norm_num) (67/128) 67 128 (6567597/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx0 (σ t : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (65/128)) (h3 : (63/64) ≤ t) (h4 : t ≤ (127/128)) : ZC σ t := by
  refine ⟨9, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (63/64) ≤ t ∧ t ≤ (127/128) := ⟨h3, h4⟩
  have hM : (-1/2) ≤ σ - 1 ∧ σ - 1 ≤ (-63/128) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2949803/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5931643/8388608) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2 : (178865/262144) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (180303/262144) := imul_nn (178865/262144) (180303/262144) hT hL2 (by norm_num)
  have hd2 := dtrig _ (1403/2048) (719/262144) (by norm_num) hx2
  have hc2 : (1931609157/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (1552234749/2000000000) := cos_encl2 _ (1403/2048) (isub (1931609157/2500000000) (1552234749/2000000000) (imul_nn (3871895311/5000000000) (7743819751/10000000000) pt0.1 hd2.1 (by norm_num)) (imul_px (-8676997/5000000000) (8676997/5000000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (630592057/1000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (3174211681/5000000000) := sin_encl2 _ (1403/2048) (iadd (630592057/1000000000) (3174211681/5000000000) (imul_nn (3163580033/5000000000) (3163591933/5000000000) pt0.2 hd2.1 (by norm_num)) (imul_px (-2654937/1250000000) (2654937/1250000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (2716954463/5000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (5487979879/10000000000) := imul_nn (2716954463/5000000000) (5487979879/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (554359657/1250000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (1122253567/2500000000) := imul_nn (554359657/1250000000) (1122253567/2500000000) hp2 hs2 (by norm_num)
  have hS2 : (7716954463/5000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (15487979879/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (554359657/1250000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (1122253567/2500000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9603547/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9686333/16777216) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3 : (566989/524288) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (571699/524288) := imul_nn (566989/524288) (571699/524288) hT hL3 (by norm_num)
  have hd3 := dtrig _ (139/128) (2355/524288) (by norm_num) hx3
  have hc3 : (924209353/2000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (587571933/1250000000) := cos_encl2 _ (139/128) (isub (924209353/2000000000) (587571933/1250000000) (imul_nn (1165196901/2500000000) (37286677/80000000) pt3.1 hd3.1 (by norm_num)) (imul_px (-39740839/10000000000) (39740839/10000000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (8826382743/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (8868343131/10000000000) := sin_encl2 _ (139/128) (iadd (8826382743/10000000000) (8868343131/10000000000) (imul_nn (8847318309/10000000000) (1769481513/2000000000) pt3.2 hd3.1 (by norm_num)) (imul_px (-10467783/5000000000) (10467783/5000000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (2645161139/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (1356939651/5000000000) := imul_nn (2645161139/10000000000) (1356939651/5000000000) hp3 hc3 (by norm_num)
  have hi3 : (505236277/1000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (1280035447/2500000000) := imul_nn (505236277/1000000000) (1280035447/2500000000) hp3 hs3 (by norm_num)
  have hS3 : (3615814013/2000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (18201859181/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (4743620013/5000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (1201144507/1250000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (2074561/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (4194305/8388608) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4 : (1430921/1048576) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1442423/1048576) := imul_nn (1430921/1048576) (1442423/1048576) hT hL4 (by norm_num)
  have hd4 := dtrig _ (1403/1024) (5751/1048576) (by norm_num) hx4
  have hc4 : (242446719/1250000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (1023547/5000000) := cos_encl2 _ (1403/1024) (isub (242446719/1250000000) (1023547/5000000) (imul_nn (398663777/2000000000) (1993348867/10000000000) pt6.1 hd4.1 (by norm_num)) (imul_px (-53745133/10000000000) (53745133/10000000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (9788234207/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (9810246961/10000000000) := sin_encl2 _ (1403/1024) (iadd (9788234207/10000000000) (9810246961/10000000000) (imul_nn (9799166891/10000000000) (9799314277/10000000000) pt6.2 hd4.1 (by norm_num)) (imul_px (-2733171/2500000000) (2733171/2500000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (95934011/1000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (204709449/2000000000) := imul_nn (95934011/1000000000) (204709449/2000000000) hp4 hc4 (by norm_num)
  have hi4 : (4841396557/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (98102493/200000000) := imul_nn (4841396557/10000000000) (98102493/200000000) hp4 hs4 (by norm_num)
  have hS4 : (761536407/400000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (9612703213/5000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (14328636583/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (7257140353/5000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (7409247/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3751501/8388608) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5 : (25957/16384) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (26171/16384) := imul_nn (25957/16384) (26171/16384) hT hL5 (by norm_num)
  have hd5 := dtrig _ (1629/1024) (107/16384) (by norm_num) hx5
  have hc5 : (-265521001/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-421649/31250000) := cos_encl2 _ (1629/1024) (isub (-265521001/10000000000) (-421649/31250000) (imul_py (-50056619/2500000000) (-40044441/2000000000) pt9.1 hd5.1 (by norm_num)) (imul_px (-2611781/400000000) (2611781/400000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (4998237211/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (9999302899/10000000000) := sin_encl2 _ (1629/1024) (iadd (4998237211/5000000000) (9999302899/10000000000) (imul_nn (4998891027/5000000000) (9997995267/10000000000) pt9.2 hd5.1 (by norm_num)) (imul_nx (-81727/625000000) (81727/625000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-14843081/1250000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-14896877/2500000000) := imul_px (-14843081/1250000000) (-14896877/2500000000) hp5 hc5 (by norm_num)
  have hi5 : (4414698369/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (4471825937/10000000000) := imul_nn (4414698369/10000000000) (4471825937/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (18919665527/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (9582909459/5000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (2342916869/1250000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (18986106643/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (3377029/8388608) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (856159/2097152) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6 : (1849439/1048576) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (1864609/1048576) := imul_nn (1849439/1048576) (1864609/1048576) hT hL6 (by norm_num)
  have hd6 := dtrig _ (3627/2048) (7585/1048576) (by norm_num) hx6
  have hc6 : (-411908507/2000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-1917707671/10000000000) := cos_encl2 _ (3627/2048) (isub (-411908507/2000000000) (-1917707671/10000000000) (imul_py (-994325559/5000000000) (-124287443/625000000) pt12.1 hd6.1 (by norm_num)) (imul_px (-70891417/10000000000) (70891417/10000000000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (244640679/250000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (4907326927/5000000000) := sin_encl2 _ (3627/2048) (iadd (244640679/250000000) (4907326927/5000000000) (imul_nn (4900006153/5000000000) (2450067177/2500000000) pt12.2 hd6.1 (by norm_num)) (imul_nx (-7192573/5000000000) (7192573/5000000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-210201249/2500000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-772017767/10000000000) := imul_px (-210201249/2500000000) (-772017767/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (492428939/1250000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (2003408487/5000000000) := imul_nn (492428939/1250000000) (2003408487/5000000000) hp6 hs6 (by norm_num)
  have hS6 : (18078860531/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (18393801151/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (177209113/78125000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (22992923617/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (6245517/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (3170597/8388608) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7 : (251069/131072) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (253123/131072) := imul_nn (251069/131072) (253123/131072) hT hL7 (by norm_num)
  have hd7 := dtrig _ (3939/2048) (1027/131072) (by norm_num) hx7
  have hc7 : (-705278997/2000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-1689609573/5000000000) := cos_encl2 _ (3939/2048) (isub (-705278997/2000000000) (-1689609573/5000000000) (imul_py (-1726430031/5000000000) (-3452754069/10000000000) pt15.1 hd7.1 (by norm_num)) (imul_px (-73534923/10000000000) (73534923/10000000000) pt15.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (3743053/4000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (9412029587/10000000000) := sin_encl2 _ (3939/2048) (iadd (3743053/4000000) (9412029587/10000000000) (imul_nn (9384686999/10000000000) (586560943/625000000) pt15.2 hd7.1 (by norm_num)) (imul_nx (-27054499/10000000000) (27054499/10000000000) pt15.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-666426263/5000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-314488569/2500000000) := imul_px (-666426263/5000000000) (-314488569/2500000000) hp7 hc7 (by norm_num)
  have hi7 : (1741744663/5000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (3557414147/10000000000) := imul_nn (1741744663/5000000000) (3557414147/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (3349201601/2000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (5483471/3200000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (2616625579/1000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (6637584441/2500000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (2918027/8388608) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (1482911/4194304) := rpow_mid 8 (by norm_num) rp19 rp20 h1 h2
  have hx8 : (1073191/524288) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (1081817/524288) := imul_nn (1073191/524288) (1081817/524288) hT hL8 (by norm_num)
  have hd8 := dtrig _ (4209/2048) (4313/524288) (by norm_num) hx8
  have hc8 : (-189175741/400000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-4583634683/10000000000) := cos_encl2 _ (4209/2048) (isub (-189175741/400000000) (-4583634683/10000000000) (imul_py (-4656592887/10000000000) (-4656435321/10000000000) pt18.1 hd8.1 (by norm_num)) (imul_px (-36400319/5000000000) (36400319/5000000000) pt18.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8 : (8811034407/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (4443973897/5000000000) := sin_encl2 _ (4209/2048) (iadd (8811034407/10000000000) (4443973897/5000000000) (imul_nn (4424670689/5000000000) (8849640823/10000000000) pt18.2 hd8.1 (by norm_num)) (imul_nx (-38306971/10000000000) (38306971/10000000000) pt18.1 hd8.2 (by norm_num)) (by norm_num))
  have hr8 : (-1672093793/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-318888897/2000000000) := imul_px (-1672093793/10000000000) (-318888897/2000000000) hp8 hc8 (by norm_num)
  have hi8 : (95780329/312500000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (3142365349/10000000000) := imul_nn (95780329/312500000) (3142365349/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (3768478553/2500000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (1554140239/1000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (14615613159/5000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (29692703113/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (687153/2097152) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (699051/2097152) := rpow_mid 9 (by norm_num) rp22 rp23 h1 h2
  have hx9 : (1133885/524288) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (1142979/524288) := imul_nn (1133885/524288) (1142979/524288) hT hL9 (by norm_num)
  have hd9 := dtrig _ (4447/2048) (4547/524288) (by norm_num) hx9
  have hc9 : (-5722846541/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-2789766927/5000000000) := cos_encl2 _ (4447/2048) (isub (-5722846541/10000000000) (-2789766927/5000000000) (imul_py (-1130259293/2000000000) (-565108393/1000000000) pt21.1 hd9.1 (by norm_num)) (imul_px (-17887519/2500000000) (17887519/2500000000) pt21.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9 : (205017469/250000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (2074758297/2500000000) := sin_encl2 _ (4447/2048) (iadd (205017469/250000000) (2074758297/2500000000) (imul_nn (206242771/250000000) (2062505277/2500000000) pt21.2 hd9.1 (by norm_num)) (imul_nx (-612651/125000000) (612651/125000000) pt21.1 hd9.2 (by norm_num)) (by norm_num))
  have hr9 : (-238452053/1250000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-182819053/1000000000) := imul_px (-238452053/1250000000) (-182819053/1000000000) hp9 hc9 (by norm_num)
  have hi9 : (1343520821/5000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (691586429/2500000000) := imul_nn (1343520821/5000000000) (691586429/2500000000) hp9 hs9 (by norm_num)
  have hS9 : (3291574447/2500000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (685660593/500000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (797956699/250000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (32459048829/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have e1 := imul_py (-685660593/1000000000) (-810035899/1250000000) hM hS9 (by norm_num)
  have e2 := imul_nn (31419545023/10000000000) (32205462511/10000000000) hT hI9 (by norm_num)
  have e3 := icmul (-2146068477/1250000000) (-1645371477/1000000000) (((9:ℕ)):ℝ) (by positivity) hr9 (by norm_num)
  have hPR : (7394391277/10000000000) ≤ PRe 9 σ t ∧ PRe 9 σ t ≤ (9271460549/10000000000) := iadd (7394391277/10000000000) (9271460549/10000000000) (iadd (24562939093/10000000000) (25725175319/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (2592114877/2000000000) (13606077393/10000000000) hT hS9 (by norm_num)
  have f2 := imul_py (-3245904883/2000000000) (-15709772511/10000000000) hM hI9 (by norm_num)
  have f3 := icmul (12091687389/5000000000) (6224277861/2500000000) (((9:ℕ)):ℝ) (by positivity) hi9 (by norm_num)
  have hPI : (943308863/2500000000) ≤ PIm 9 σ t ∧ PIm 9 σ t ≤ (565222703/1000000000) := isub (943308863/2500000000) (565222703/1000000000) (isub (1791896681/625000000) (1864725113/625000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (7394391277/10000000000)^2 ≤ PRe 9 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (943308863/2500000000)^2 ≤ PIm 9 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 9 σ t (1/2) (65/128) (127/128) (699051/2097152) (7394391277/10000000000) (943308863/2500000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp9.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx1 (σ t : ℝ) (h1 : (65/128) ≤ σ) (h2 : σ ≤ (33/64)) (h3 : (63/64) ≤ t) (h4 : t ≤ (127/128)) : ZC σ t := by
  refine ⟨8, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (63/64) ≤ t ∧ t ≤ (127/128) := ⟨h3, h4⟩
  have hM : (-63/128) ≤ σ - 1 ∧ σ - 1 ≤ (-31/64) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (5867745/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11799217/16777216) := rpow_mid 2 (by norm_num) rp24 rp25 h1 h2
  have hx2 : (178865/262144) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (180303/262144) := imul_nn (178865/262144) (180303/262144) hT hL2 (by norm_num)
  have hd2 := dtrig _ (1403/2048) (719/262144) (by norm_num) hx2
  have hc2 : (1931609157/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (1552234749/2000000000) := cos_encl2 _ (1403/2048) (isub (1931609157/2500000000) (1552234749/2000000000) (imul_nn (3871895311/5000000000) (7743819751/10000000000) pt0.1 hd2.1 (by norm_num)) (imul_px (-8676997/5000000000) (8676997/5000000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (630592057/1000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (3174211681/5000000000) := sin_encl2 _ (1403/2048) (iadd (630592057/1000000000) (3174211681/5000000000) (imul_nn (3163580033/5000000000) (3163591933/5000000000) pt0.2 hd2.1 (by norm_num)) (imul_px (-2654937/1250000000) (2654937/1250000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (5404562937/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (682292679/1250000000) := imul_nn (5404562937/10000000000) (682292679/1250000000) hp2 hc2 (by norm_num)
  have hi2 : (4410926567/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (892954169/2000000000) := imul_nn (4410926567/10000000000) (892954169/2000000000) hp2 hs2 (by norm_num)
  have hS2 : (15404562937/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (1932292679/1250000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (4410926567/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (892954169/2000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9521473/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (300111/524288) := rpow_mid 3 (by norm_num) rp26 rp27 h1 h2
  have hx3 : (566989/524288) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (571699/524288) := imul_nn (566989/524288) (571699/524288) hT hL3 (by norm_num)
  have hd3 := dtrig _ (139/128) (2355/524288) (by norm_num) hx3
  have hc3 : (924209353/2000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (587571933/1250000000) := cos_encl2 _ (139/128) (isub (924209353/2000000000) (587571933/1250000000) (imul_nn (1165196901/2500000000) (37286677/80000000) pt3.1 hd3.1 (by norm_num)) (imul_px (-39740839/10000000000) (39740839/10000000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (8826382743/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (8868343131/10000000000) := sin_encl2 _ (139/128) (iadd (8826382743/10000000000) (8868343131/10000000000) (imul_nn (8847318309/10000000000) (1769481513/2000000000) pt3.2 hd3.1 (by norm_num)) (imul_px (-10467783/5000000000) (10467783/5000000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (2622555017/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (1345343021/5000000000) := imul_nn (2622555017/10000000000) (1345343021/5000000000) hp3 hc3 (by norm_num)
  have hi3 : (250459209/500000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (1269096053/2500000000) := imul_nn (250459209/500000000) (1269096053/2500000000) hp3 hs3 (by norm_num)
  have hS3 : (9013558977/5000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (9074513737/5000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (9420110747/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (9541155057/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (8208855/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (8298249/16777216) := rpow_mid 4 (by norm_num) rp28 rp29 h1 h2
  have hx4 : (1430921/1048576) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1442423/1048576) := imul_nn (1430921/1048576) (1442423/1048576) hT hL4 (by norm_num)
  have hd4 := dtrig _ (1403/1024) (5751/1048576) (by norm_num) hx4
  have hc4 : (242446719/1250000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (1023547/5000000) := cos_encl2 _ (1403/1024) (isub (242446719/1250000000) (1023547/5000000) (imul_nn (398663777/2000000000) (1993348867/10000000000) pt6.1 hd4.1 (by norm_num)) (imul_px (-53745133/10000000000) (53745133/10000000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (9788234207/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (9810246961/10000000000) := sin_encl2 _ (1403/1024) (iadd (9788234207/10000000000) (9810246961/10000000000) (imul_nn (9799166891/10000000000) (9799314277/10000000000) pt6.2 hd4.1 (by norm_num)) (imul_px (-2733171/2500000000) (2733171/2500000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (474503031/5000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (1012521729/10000000000) := imul_nn (474503031/5000000000) (1012521729/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (4789244849/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (970457459/2000000000) := imul_nn (4789244849/10000000000) (970457459/2000000000) hp4 hs4 (by norm_num)
  have hS4 : (1186007751/625000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (19161549203/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (3552338899/2500000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (899590147/625000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (1829167/4194304) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (1852313/4194304) := rpow_mid 5 (by norm_num) rp30 rp31 h1 h2
  have hx5 : (25957/16384) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (26171/16384) := imul_nn (25957/16384) (26171/16384) hT hL5 (by norm_num)
  have hd5 := dtrig _ (1629/1024) (107/16384) (by norm_num) hx5
  have hc5 : (-265521001/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-421649/31250000) := cos_encl2 _ (1629/1024) (isub (-265521001/10000000000) (-421649/31250000) (imul_py (-50056619/2500000000) (-40044441/2000000000) pt9.1 hd5.1 (by norm_num)) (imul_px (-2611781/400000000) (2611781/400000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (4998237211/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (9999302899/10000000000) := sin_encl2 _ (1629/1024) (iadd (4998237211/5000000000) (9999302899/10000000000) (imul_nn (4998891027/5000000000) (9997995267/10000000000) pt9.2 hd5.1 (by norm_num)) (imul_nx (-81727/625000000) (81727/625000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-58630467/5000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-58842959/10000000000) := imul_px (-58630467/5000000000) (-58842959/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (108988411/250000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (2207975239/5000000000) := imul_nn (108988411/250000000) (2207975239/5000000000) hp5 hs5 (by norm_num)
  have hS5 : (9429431541/5000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (4775676561/2500000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (4642223009/2500000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (1880939283/1000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (6660173/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6754063/16777216) := rpow_mid 6 (by norm_num) rp32 rp33 h1 h2
  have hx6 : (1849439/1048576) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (1864609/1048576) := imul_nn (1849439/1048576) (1864609/1048576) hT hL6 (by norm_num)
  have hd6 := dtrig _ (3627/2048) (7585/1048576) (by norm_num) hx6
  have hc6 : (-411908507/2000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-1917707671/10000000000) := cos_encl2 _ (3627/2048) (isub (-411908507/2000000000) (-1917707671/10000000000) (imul_py (-994325559/5000000000) (-124287443/625000000) pt12.1 hd6.1 (by norm_num)) (imul_px (-70891417/10000000000) (70891417/10000000000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (244640679/250000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (4907326927/5000000000) := sin_encl2 _ (3627/2048) (iadd (244640679/250000000) (4907326927/5000000000) (imul_nn (4900006153/5000000000) (2450067177/2500000000) pt12.2 hd6.1 (by norm_num)) (imul_nx (-7192573/5000000000) (7192573/5000000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-829117301/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-761286309/10000000000) := imul_px (-829117301/10000000000) (-761286309/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (1942335659/5000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (61736247/156250000) := imul_nn (1942335659/5000000000) (61736247/156250000) hp6 hs6 (by norm_num)
  have hS6 : (18029745781/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (3668283987/2000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (11226781677/5000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (11380256319/5000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (768911/2097152) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (3122761/8388608) := rpow_mid 7 (by norm_num) rp34 rp35 h1 h2
  have hx7 : (251069/131072) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (253123/131072) := imul_nn (251069/131072) (253123/131072) hT hL7 (by norm_num)
  have hd7 := dtrig _ (3939/2048) (1027/131072) (by norm_num) hx7
  have hc7 : (-705278997/2000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-1689609573/5000000000) := cos_encl2 _ (3939/2048) (isub (-705278997/2000000000) (-1689609573/5000000000) (imul_py (-1726430031/5000000000) (-3452754069/10000000000) pt15.1 hd7.1 (by norm_num)) (imul_px (-73534923/10000000000) (73534923/10000000000) pt15.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (3743053/4000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (9412029587/10000000000) := sin_encl2 _ (3939/2048) (iadd (3743053/4000000) (9412029587/10000000000) (imul_nn (9384686999/10000000000) (586560943/625000000) pt15.2 hd7.1 (by norm_num)) (imul_nx (-27054499/10000000000) (27054499/10000000000) pt15.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-656371637/5000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-1238974939/10000000000) := imul_px (-656371637/5000000000) (-1238974939/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (3430932313/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (350374209/1000000000) := imul_nn (3430932313/10000000000) (350374209/1000000000) hp7 hs7 (by norm_num)
  have hS7 : (16717002507/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (4275611249/2500000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (25884495667/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (3283031841/1250000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (2871005/8388608) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (5836059/16777216) := rpow_mid 8 (by norm_num) rp36 rp37 h1 h2
  have hx8 : (1073191/524288) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (1081817/524288) := imul_nn (1073191/524288) (1081817/524288) hT hL8 (by norm_num)
  have hd8 := dtrig _ (4209/2048) (4313/524288) (by norm_num) hx8
  have hc8 : (-189175741/400000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-4583634683/10000000000) := cos_encl2 _ (4209/2048) (isub (-189175741/400000000) (-4583634683/10000000000) (imul_py (-4656592887/10000000000) (-4656435321/10000000000) pt18.1 hd8.1 (by norm_num)) (imul_px (-36400319/5000000000) (36400319/5000000000) pt18.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8 : (8811034407/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (4443973897/5000000000) := sin_encl2 _ (4209/2048) (iadd (8811034407/10000000000) (4443973897/5000000000) (imul_nn (4424670689/5000000000) (8849640823/10000000000) pt18.2 hd8.1 (by norm_num)) (imul_nx (-38306971/10000000000) (38306971/10000000000) pt18.1 hd8.2 (by norm_num)) (by norm_num))
  have hr8 : (-411287243/2500000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-1568751107/10000000000) := imul_px (-411287243/2500000000) (-1568751107/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (1507790317/5000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (772931989/2500000000) := imul_nn (1507790317/5000000000) (772931989/2500000000) hp8 hs8 (by norm_num)
  have hS8 : (3014370707/2000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (15533693889/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (28900076301/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (7338995671/2500000000) := SI_step 7 hI7 hi8 (by norm_num)
  have e1 := imul_py (-7645489961/10000000000) (-28517301/39062500) hM hS8 (by norm_num)
  have e2 := imul_nn (889016019/312500000) (2912663907/1000000000) hT hI8 (by norm_num)
  have e3 := icmul (-411287243/312500000) (-1568751107/1250000000) (((8:ℕ)):ℝ) (by positivity) hr8 (by norm_num)
  have hPR : (7641830871/10000000000) ≤ PRe 8 σ t ∧ PRe 8 σ t ≤ (4638100579/5000000000) := iadd (7641830871/10000000000) (4638100579/5000000000) (iadd (20803022647/10000000000) (10913105007/5000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (14836355823/10000000000) (7706168453/5000000000) hT hS8 (by norm_num)
  have f2 := imul_py (-903040483/625000000) (-6999237229/5000000000) hM hI8 (by norm_num)
  have f3 := icmul (1507790317/625000000) (772931989/312500000) (((8:ℕ)):ℝ) (by positivity) hi8 (by norm_num)
  have hPI : (4101006633/10000000000) ≤ PIm 8 σ t ∧ PIm 8 σ t ≤ (2868169781/5000000000) := isub (4101006633/10000000000) (2868169781/5000000000) (isub (28834830281/10000000000) (14930492317/5000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (7641830871/10000000000)^2 ≤ PRe 8 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (4101006633/10000000000)^2 ≤ PIm 8 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 8 σ t (65/128) (33/64) (127/128) (5836059/16777216) (7641830871/10000000000) (4101006633/10000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp8.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx2 (σ t : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (65/128)) (h3 : (127/128) ≤ t) (h4 : t ≤ (1)) : ZC σ t := by
  refine ⟨10, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (127/128) ≤ t ∧ t ≤ (1) := ⟨h3, h4⟩
  have hM : (-1/2) ≤ σ - 1 ∧ σ - 1 ≤ (-63/128) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2949803/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5931643/8388608) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2 : (360559/524288) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (363409/524288) := imul_nn (360559/524288) (363409/524288) hT hL2 (by norm_num)
  have hd2 := dtrig _ (707/1024) (1425/524288) (by norm_num) hx2
  have hc2 : (1923096483/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (309081369/400000000) := cos_encl2 _ (707/1024) (isub (1923096483/2500000000) (309081369/400000000) (imul_nn (7709695839/10000000000) (3854862159/5000000000) pt38.1 hd2.1 (by norm_num)) (imul_px (-17309907/10000000000) (17309907/10000000000) pt38.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (1586926711/2500000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (6389639997/10000000000) := sin_encl2 _ (707/1024) (iadd (1586926711/2500000000) (6389639997/10000000000) (imul_nn (3184330829/5000000000) (6368685183/10000000000) pt38.2 hd2.1 (by norm_num)) (imul_px (-10477407/5000000000) (10477407/5000000000) pt38.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (1081992297/2000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (1365959897/2500000000) := imul_nn (1081992297/2000000000) (1365959897/2500000000) hp2 hc2 (by norm_num)
  have hi2 : (2232132517/5000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (4518158837/10000000000) := imul_nn (2232132517/5000000000) (4518158837/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (3081992297/2000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (3865959897/2500000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (2232132517/5000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (4518158837/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9603547/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9686333/16777216) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3 : (1142805/1048576) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (1151979/1048576) := imul_nn (1142805/1048576) (1151979/1048576) hT hL3 (by norm_num)
  have hd3 := dtrig _ (2241/2048) (4587/1048576) (by norm_num) hx3
  have hc3 : (4548319679/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (462610543/1000000000) := cos_encl2 _ (2241/2048) (isub (4548319679/10000000000) (462610543/1000000000) (imul_nn (286699413/625000000) (4587234501/10000000000) pt39.1 hd3.1 (by norm_num)) (imul_px (-38870929/10000000000) (38870929/10000000000) pt39.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (1773127797/2000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (8905857761/10000000000) := sin_encl2 _ (2241/2048) (iadd (1773127797/2000000000) (8905857761/10000000000) (imul_nn (4442852931/5000000000) (2221447721/2500000000) pt39.2 hd3.1 (by norm_num)) (imul_px (-20066877/10000000000) (20066877/10000000000) pt39.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (2603530991/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (534176799/2000000000) := imul_nn (2603530991/10000000000) (534176799/2000000000) hp3 hc3 (by norm_num)
  have hi3 : (5074833671/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (1285450219/2500000000) := imul_nn (5074833671/10000000000) (1285450219/2500000000) hp3 hs3 (by norm_num)
  have hS3 : (4503373119/2500000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (18134723583/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (1907819741/2000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (9659959713/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (2074561/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (4194305/8388608) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4 : (1442237/1048576) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1453635/1048576) := imul_nn (1442237/1048576) (1453635/1048576) hT hL4 (by norm_num)
  have hd4 := dtrig _ (707/512) (5699/1048576) (by norm_num) hx4
  have hc4 : (366913889/2000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (1941342289/10000000000) := cos_encl2 _ (707/512) (isub (366913889/2000000000) (1941342289/10000000000) (imul_nn (471985481/2500000000) (188796981/1000000000) pt40.1 hd4.1 (by norm_num)) (imul_px (-53372479/10000000000) (53372479/10000000000) pt40.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (4904877633/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (9830422501/10000000000) := sin_encl2 _ (707/512) (iadd (4904877633/5000000000) (9830422501/10000000000) (imul_nn (9820016363/10000000000) (2455040351/2500000000) pt40.2 hd4.1 (by norm_num)) (imul_px (-10261097/10000000000) (10261097/10000000000) pt40.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (453701761/5000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (60666961/625000000) := imul_nn (453701761/5000000000) (60666961/625000000) hp4 hc4 (by norm_num)
  have hi4 : (4852041171/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (4915212423/10000000000) := imul_nn (4852041171/10000000000) (4915212423/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (9460447999/5000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (19105394959/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (3597784969/2500000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (1821896517/1250000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (7409247/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3751501/8388608) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5 : (837087/524288) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (843809/524288) := imul_nn (837087/524288) (843809/524288) hT hL5 (by norm_num)
  have hd5 := dtrig _ (3283/2048) (3361/524288) (by norm_num) hx5
  have hc5 : (-386327061/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-64543763/2500000000) := cos_encl2 _ (3283/2048) (isub (-386327061/10000000000) (-64543763/2500000000) (imul_py (-10070449/312500000) (-64449549/2000000000) pt41.1 hd5.1 (by norm_num)) (imul_px (-64072693/10000000000) (64072693/10000000000) pt41.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (1951667/1953125) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (4998436051/5000000000) := sin_encl2 _ (3283/2048) (iadd (1951667/1953125) (4998436051/5000000000) (imul_nn (2498650221/2500000000) (4997403129/5000000000) pt41.2 hd5.1 (by norm_num)) (imul_nx (-516461/2500000000) (516461/2500000000) pt41.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-86385391/5000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-22803339/2000000000) := imul_px (-86385391/5000000000) (-22803339/2000000000) hp5 hc5 (by norm_num)
  have hi5 : (4412958637/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (4470738851/10000000000) := imul_nn (4412958637/10000000000) (4470738851/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (585878913/312500000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (2373922283/1250000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (18804098513/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (19045910987/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (3377029/8388608) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (856159/2097152) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6 : (465981/262144) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (469699/262144) := imul_nn (465981/262144) (469699/262144) hT hL6 (by norm_num)
  have hd6 := dtrig _ (3655/2048) (1859/262144) (by norm_num) hx6
  have hc6 : (-1095874331/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-25663703/125000000) := cos_encl2 _ (3655/2048) (isub (-1095874331/5000000000) (-25663703/125000000) (imul_py (-132653071/625000000) (-1061197883/5000000000) pt42.1 hd6.1 (by norm_num)) (imul_px (-34649763/5000000000) (34649763/5000000000) pt42.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (9756867929/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (4893608221/5000000000) := sin_encl2 _ (3655/2048) (iadd (9756867929/10000000000) (4893608221/5000000000) (imul_nn (390876773/400000000) (4886082523/5000000000) pt42.2 hd6.1 (by norm_num)) (imul_nx (-3762849/2500000000) (3762849/2500000000) pt42.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-894777939/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-41326079/500000000) := imul_px (-894777939/10000000000) (-41326079/500000000) hp6 hc6 (by norm_num)
  have hi6 : (490981727/1250000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (3995615693/10000000000) := imul_nn (490981727/1250000000) (3995615693/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (17853347277/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (4541214171/2500000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (22731952329/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (576038167/250000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (6245517/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (3170597/8388608) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7 : (2024493/1048576) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (2040787/1048576) := imul_nn (2024493/1048576) (2040787/1048576) hT hL7 (by norm_num)
  have hd7 := dtrig _ (1985/1024) (8147/1048576) (by norm_num) hx7
  have hc7 : (-3667019757/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-3521905373/10000000000) := cos_encl2 _ (1985/1024) (isub (-3667019757/10000000000) (-3521905373/10000000000) (imul_py (-3594516813/10000000000) (-3594408317/10000000000) pt43.1 hd7.1 (by norm_num)) (imul_px (-2265717/312500000) (2265717/312500000) pt43.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (4651713713/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (2339891223/2500000000) := sin_encl2 _ (1985/1024) (iadd (4651713713/5000000000) (2339891223/2500000000) (imul_nn (9331355329/10000000000) (9331636989/10000000000) pt43.2 hd7.1 (by norm_num)) (imul_nx (-27927903/10000000000) (27927903/10000000000) pt43.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-693001857/5000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-1311070911/10000000000) := imul_px (-693001857/5000000000) (-1311070911/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (1731655423/5000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (3537584349/10000000000) := imul_nn (1731655423/5000000000) (3537584349/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (16467343563/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (16853785773/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (1047810527/400000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (26579111029/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (2918027/8388608) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (1482911/4194304) := rpow_mid 8 (by norm_num) rp19 rp20 h1 h2
  have hx8 : (2163355/1048576) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (2180453/1048576) := imul_nn (2163355/1048576) (2180453/1048576) hT hL8 (by norm_num)
  have hd8 := dtrig _ (2121/1024) (8549/1048576) (by norm_num) hx8
  have hc8 : (-4870108669/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-4726889781/10000000000) := cos_encl2 _ (2121/1024) (isub (-4870108669/10000000000) (-4726889781/10000000000) (imul_py (-4798578967/10000000000) (-4798419483/10000000000) pt44.1 hd8.1 (by norm_num)) (imul_px (-35764851/5000000000) (35764851/5000000000) pt44.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8 : (8734048031/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (2203146221/2500000000) := sin_encl2 _ (2121/1024) (iadd (8734048031/10000000000) (2203146221/2500000000) (imul_nn (4386585331/5000000000) (8773462253/10000000000) pt44.2 hd8.1 (by norm_num)) (imul_nx (-39122631/10000000000) (39122631/10000000000) pt44.1 hd8.2 (by norm_num)) (by norm_num))
  have hr8 : (-1721844129/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-1644276619/10000000000) := imul_px (-1721844129/10000000000) (-1644276619/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (3038190361/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (1557860263/5000000000) := imul_nn (3038190361/10000000000) (1557860263/5000000000) hp8 hs8 (by norm_num)
  have hS8 : (7372749717/5000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (7604754577/5000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (913545423/312500000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (5938966311/2000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (687153/2097152) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (699051/2097152) := rpow_mid 9 (by norm_num) rp22 rp23 h1 h2
  have hx9 : (2285611/1048576) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (2303957/1048576) := imul_nn (2285611/1048576) (2303957/1048576) hT hL9 (by norm_num)
  have hd9 := dtrig _ (2241/1024) (9173/1048576) (by norm_num) hx9
  have hc9 : (-5862772179/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-1429979517/2500000000) := cos_encl2 _ (2241/1024) (isub (-5862772179/10000000000) (-1429979517/2500000000) (imul_py (-5791455927/10000000000) (-72390429/125000000) pt45.1 hd9.1 (by norm_num)) (imul_px (-17829063/2500000000) (17829063/2500000000) pt45.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9 : (8101265389/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (2050726319/2500000000) := sin_encl2 _ (2241/1024) (iadd (8101265389/10000000000) (2050726319/2500000000) (imul_nn (4075964681/5000000000) (8152241303/10000000000) pt45.2 hd9.1 (by norm_num)) (imul_nx (-50663973/10000000000) (50663973/10000000000) pt45.1 hd9.2 (by norm_num)) (by norm_num))
  have hr9 : (-78170333/400000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-1874188833/10000000000) := imul_px (-78170333/400000000) (-1874188833/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (165903831/625000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (2734303063/10000000000) := imul_nn (165903831/625000000) (2734303063/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (12791241109/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (13335320321/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (1992994677/625000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (16214567309/5000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (5210833/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (331589/1048576) := rpow_mid 10 (by norm_num) rp47 rp48 h1 h2
  have hx10 : (598823/262144) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (603609/262144) := imul_nn (598823/262144) (603609/262144) hT hL10 (by norm_num)
  have hd10 := dtrig _ (4697/2048) (2393/262144) (by norm_num) hx10
  have hc10 : (-1336459081/2000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (-1636270599/2500000000) := cos_encl2 _ (4697/2048) (isub (-1336459081/2000000000) (-1636270599/2500000000) (imul_py (-1322765337/2000000000) (-1653387779/2500000000) pt46.1 hd10.1 (by norm_num)) (imul_px (-855859/125000000) (855859/125000000) pt46.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10 : (929974891/1250000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (945107651/1250000000) := sin_encl2 _ (4697/2048) (iadd (929974891/1250000000) (945107651/1250000000) (imul_nn (937521739/1250000000) (937560803/1250000000) pt46.2 hd10.1 (by norm_num)) (imul_nx (-235839/39062500) (235839/39062500) pt46.1 hd10.2 (by norm_num)) (by norm_num))
  have hr10 : (-211312833/1000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (-2032836159/10000000000) := imul_px (-211312833/1000000000) (-2032836159/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (1155363047/5000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (14943471/62500000) := imul_nn (1155363047/5000000000) (14943471/62500000) hp10 hs10 (by norm_num)
  have hS10 : (10678112779/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (5651242081/5000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (17099320463/5000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (17410044989/5000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have e1 := imul_py (-5651242081/10000000000) (-5255633633/10000000000) hM hS10 (by norm_num)
  have e2 := imul_nn (33931464043/10000000000) (17410044989/5000000000) hT hI10 (by norm_num)
  have e3 := icmul (-211312833/100000000) (-2032836159/1000000000) (((10:ℕ)):ℝ) (by positivity) hr10 (by norm_num)
  have hPR : (3574469331/5000000000) ≤ PRe 10 σ t ∧ PRe 10 σ t ≤ (1847218951/2000000000) := iadd (3574469331/5000000000) (1847218951/2000000000) (iadd (14140110981/5000000000) (5912891269/2000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (5297345011/5000000000) (5651242081/5000000000) hT hS10 (by norm_num)
  have f2 := imul_py (-17410044989/10000000000) (-841607179/500000000) hM hI10 (by norm_num)
  have f3 := icmul (1155363047/500000000) (14943471/6250000) (((10:ℕ)):ℝ) (by positivity) hi10 (by norm_num)
  have hPI : (1758640001/5000000000) ≤ PIm 10 σ t ∧ PIm 10 σ t ≤ (5605268211/10000000000) := isub (1758640001/5000000000) (5605268211/10000000000) (isub (13713416801/5000000000) (28712529151/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (3574469331/5000000000)^2 ≤ PRe 10 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (1758640001/5000000000)^2 ≤ PIm 10 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 10 σ t (1/2) (65/128) (1) (331589/1048576) (3574469331/5000000000) (1758640001/5000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp10.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx3 (σ t : ℝ) (h1 : (65/128) ≤ σ) (h2 : σ ≤ (33/64)) (h3 : (127/128) ≤ t) (h4 : t ≤ (1)) : ZC σ t := by
  refine ⟨8, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (127/128) ≤ t ∧ t ≤ (1) := ⟨h3, h4⟩
  have hM : (-63/128) ≤ σ - 1 ∧ σ - 1 ≤ (-31/64) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (5867745/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11799217/16777216) := rpow_mid 2 (by norm_num) rp24 rp25 h1 h2
  have hx2 : (360559/524288) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (363409/524288) := imul_nn (360559/524288) (363409/524288) hT hL2 (by norm_num)
  have hd2 := dtrig _ (707/1024) (1425/524288) (by norm_num) hx2
  have hc2 : (1923096483/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (309081369/400000000) := cos_encl2 _ (707/1024) (isub (1923096483/2500000000) (309081369/400000000) (imul_nn (7709695839/10000000000) (3854862159/5000000000) pt38.1 hd2.1 (by norm_num)) (imul_px (-17309907/10000000000) (17309907/10000000000) pt38.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (1586926711/2500000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (6389639997/10000000000) := sin_encl2 _ (707/1024) (iadd (1586926711/2500000000) (6389639997/10000000000) (imul_nn (3184330829/5000000000) (6368685183/10000000000) pt38.2 hd2.1 (by norm_num)) (imul_px (-10477407/5000000000) (10477407/5000000000) pt38.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (215229793/400000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (679291439/1250000000) := imul_nn (215229793/400000000) (679291439/1250000000) hp2 hc2 (by norm_num)
  have hi2 : (1110038909/2500000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (70214969/156250000) := imul_nn (1110038909/2500000000) (70214969/156250000) hp2 hs2 (by norm_num)
  have hS2 : (615229793/400000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (1929291439/1250000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (1110038909/2500000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (70214969/156250000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9521473/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (300111/524288) := rpow_mid 3 (by norm_num) rp26 rp27 h1 h2
  have hx3 : (1142805/1048576) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (1151979/1048576) := imul_nn (1142805/1048576) (1151979/1048576) hT hL3 (by norm_num)
  have hd3 := dtrig _ (2241/2048) (4587/1048576) (by norm_num) hx3
  have hc3 : (4548319679/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (462610543/1000000000) := cos_encl2 _ (2241/2048) (isub (4548319679/10000000000) (462610543/1000000000) (imul_nn (286699413/625000000) (4587234501/10000000000) pt39.1 hd3.1 (by norm_num)) (imul_px (-38870929/10000000000) (38870929/10000000000) pt39.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (1773127797/2000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (8905857761/10000000000) := sin_encl2 _ (2241/2048) (iadd (1773127797/2000000000) (8905857761/10000000000) (imul_nn (4442852931/5000000000) (2221447721/2500000000) pt39.2 hd3.1 (by norm_num)) (imul_px (-20066877/10000000000) (20066877/10000000000) pt39.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (2581280649/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (132402909/500000000) := imul_nn (2581280649/10000000000) (132402909/500000000) hp3 hc3 (by norm_num)
  have hi3 : (7861661/15625000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (2548929099/5000000000) := imul_nn (7861661/15625000) (2548929099/5000000000) hp3 hs3 (by norm_num)
  have hS3 : (8981012737/5000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (4520597423/2500000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (2367904669/2500000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (4795808107/5000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (8208855/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (8298249/16777216) := rpow_mid 4 (by norm_num) rp28 rp29 h1 h2
  have hx4 : (1442237/1048576) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1453635/1048576) := imul_nn (1442237/1048576) (1453635/1048576) hT hL4 (by norm_num)
  have hd4 := dtrig _ (707/512) (5699/1048576) (by norm_num) hx4
  have hc4 : (366913889/2000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (1941342289/10000000000) := cos_encl2 _ (707/512) (isub (366913889/2000000000) (1941342289/10000000000) (imul_nn (471985481/2500000000) (188796981/1000000000) pt40.1 hd4.1 (by norm_num)) (imul_px (-53372479/10000000000) (53372479/10000000000) pt40.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (4904877633/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (9830422501/10000000000) := sin_encl2 _ (707/512) (iadd (4904877633/5000000000) (9830422501/10000000000) (imul_nn (9820016363/10000000000) (2455040351/2500000000) pt40.2 hd4.1 (by norm_num)) (imul_px (-10261097/10000000000) (10261097/10000000000) pt40.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (112203617/1250000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (120026929/1250000000) := imul_nn (112203617/1250000000) (120026929/1250000000) hp4 hc4 (by norm_num)
  have hi4 : (4799774799/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (4862266403/10000000000) := imul_nn (4799774799/10000000000) (4862266403/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (1885965441/1000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (4760651281/2500000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (570855739/400000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (14453882617/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (1829167/4194304) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (1852313/4194304) := rpow_mid 5 (by norm_num) rp30 rp31 h1 h2
  have hx5 : (837087/524288) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (843809/524288) := imul_nn (837087/524288) (843809/524288) hT hL5 (by norm_num)
  have hd5 := dtrig _ (3283/2048) (3361/524288) (by norm_num) hx5
  have hc5 : (-386327061/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-64543763/2500000000) := cos_encl2 _ (3283/2048) (isub (-386327061/10000000000) (-64543763/2500000000) (imul_py (-10070449/312500000) (-64449549/2000000000) pt41.1 hd5.1 (by norm_num)) (imul_px (-64072693/10000000000) (64072693/10000000000) pt41.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (1951667/1953125) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (4998436051/5000000000) := sin_encl2 _ (3283/2048) (iadd (1951667/1953125) (4998436051/5000000000) (imul_nn (2498650221/2500000000) (4997403129/5000000000) pt41.2 hd5.1 (by norm_num)) (imul_nx (-516461/2500000000) (516461/2500000000) pt41.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-170612011/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-112592049/10000000000) := imul_px (-170612011/10000000000) (-112592049/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (2178909223/5000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (176595079/400000000) := imul_nn (2178909223/5000000000) (176595079/400000000) hp5 hs5 (by norm_num)
  have hS5 : (18689042399/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (757200523/400000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (18629211921/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (2358594949/1250000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (6660173/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6754063/16777216) := rpow_mid 6 (by norm_num) rp32 rp33 h1 h2
  have hx6 : (465981/262144) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (469699/262144) := imul_nn (465981/262144) (469699/262144) hT hL6 (by norm_num)
  have hd6 := dtrig _ (3655/2048) (1859/262144) (by norm_num) hx6
  have hc6 : (-1095874331/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-25663703/125000000) := cos_encl2 _ (3655/2048) (isub (-1095874331/5000000000) (-25663703/125000000) (imul_py (-132653071/625000000) (-1061197883/5000000000) pt42.1 hd6.1 (by norm_num)) (imul_px (-34649763/5000000000) (34649763/5000000000) pt42.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (9756867929/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (4893608221/5000000000) := sin_encl2 _ (3655/2048) (iadd (9756867929/10000000000) (4893608221/5000000000) (imul_nn (390876773/400000000) (4886082523/5000000000) pt42.2 hd6.1 (by norm_num)) (imul_nx (-3762849/2500000000) (3762849/2500000000) pt42.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-882339987/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-81503249/1000000000) := imul_px (-882339987/10000000000) (-81503249/1000000000) hp6 hc6 (by norm_num)
  have hi6 : (1936627279/5000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (492509279/1250000000) := imul_nn (1936627279/5000000000) (492509279/1250000000) hp6 hs6 (by norm_num)
  have hS6 : (4451675603/2500000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (3622996117/2000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (22502466479/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (712776057/312500000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (768911/2097152) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (3122761/8388608) := rpow_mid 7 (by norm_num) rp34 rp35 h1 h2
  have hx7 : (2024493/1048576) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (2040787/1048576) := imul_nn (2024493/1048576) (2040787/1048576) hT hL7 (by norm_num)
  have hd7 := dtrig _ (1985/1024) (8147/1048576) (by norm_num) hx7
  have hc7 : (-3667019757/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-3521905373/10000000000) := cos_encl2 _ (1985/1024) (isub (-3667019757/10000000000) (-3521905373/10000000000) (imul_py (-3594516813/10000000000) (-3594408317/10000000000) pt43.1 hd7.1 (by norm_num)) (imul_px (-2265717/312500000) (2265717/312500000) pt43.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (4651713713/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (2339891223/2500000000) := sin_encl2 _ (1985/1024) (iadd (4651713713/5000000000) (2339891223/2500000000) (imul_nn (9331355329/10000000000) (9331636989/10000000000) pt43.2 hd7.1 (by norm_num)) (imul_nx (-27927903/10000000000) (27927903/10000000000) pt43.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-27301851/200000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-1291290179/10000000000) := imul_px (-27301851/200000000) (-1291290179/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (136442331/400000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (217763217/625000000) := imul_nn (136442331/400000000) (217763217/625000000) hp7 hs7 (by norm_num)
  have hS7 : (8220804931/5000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (8411845203/5000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (12956762377/5000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (1643315331/625000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (2871005/8388608) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (5836059/16777216) := rpow_mid 8 (by norm_num) rp36 rp37 h1 h2
  have hx8 : (2163355/1048576) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (2180453/1048576) := imul_nn (2163355/1048576) (2180453/1048576) hT hL8 (by norm_num)
  have hd8 := dtrig _ (2121/1024) (8549/1048576) (by norm_num) hx8
  have hc8 : (-4870108669/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-4726889781/10000000000) := cos_encl2 _ (2121/1024) (isub (-4870108669/10000000000) (-4726889781/10000000000) (imul_py (-4798578967/10000000000) (-4798419483/10000000000) pt44.1 hd8.1 (by norm_num)) (imul_px (-35764851/5000000000) (35764851/5000000000) pt44.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8 : (8734048031/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (2203146221/2500000000) := sin_encl2 _ (2121/1024) (iadd (8734048031/10000000000) (2203146221/2500000000) (imul_nn (4386585331/5000000000) (8773462253/10000000000) pt44.2 hd8.1 (by norm_num)) (imul_nx (-39122631/10000000000) (39122631/10000000000) pt44.1 hd8.2 (by norm_num)) (by norm_num))
  have hr8 : (-1694097611/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-1617780231/10000000000) := imul_px (-1694097611/10000000000) (-1617780231/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (2989232011/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (1532756249/5000000000) := imul_nn (2989232011/10000000000) (1532756249/5000000000) hp8 hs8 (by norm_num)
  have hS8 : (14747512251/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (608236407/400000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (5780551353/2000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (14679278897/5000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have e1 := imul_py (-1496831783/2000000000) (-3571663123/5000000000) hM hS8 (by norm_num)
  have e2 := imul_nn (28676953977/10000000000) (14679278897/5000000000) hT hI8 (by norm_num)
  have e3 := icmul (-1694097611/1250000000) (-1617780231/1250000000) (((8:ℕ)):ℝ) (by positivity) hr8 (by norm_num)
  have hPR : (3820007087/5000000000) ≤ PRe 8 σ t ∧ PRe 8 σ t ≤ (92729897/100000000) := iadd (3820007087/5000000000) (92729897/100000000) (iadd (10596397531/5000000000) (5553807887/2500000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (14632297311/10000000000) (608236407/400000000) hT hS8 (by norm_num)
  have f2 := imul_py (-2889983033/2000000000) (-1749971601/1250000000) hM hI8 (by norm_num)
  have f3 := icmul (2989232011/1250000000) (1532756249/625000000) (((8:ℕ)):ℝ) (by positivity) hi8 (by norm_num)
  have hPI : (821594027/2000000000) ≤ PIm 8 σ t ∧ PIm 8 σ t ≤ (1435492313/2500000000) := isub (821594027/2000000000) (1435492313/2500000000) (isub (28632070119/10000000000) (1482791267/500000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (3820007087/5000000000)^2 ≤ PRe 8 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (821594027/2000000000)^2 ≤ PIm 8 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 8 σ t (65/128) (33/64) (1) (5836059/16777216) (3820007087/5000000000) (821594027/2000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp8.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx4 (σ t : ℝ) (h1 : (33/64) ≤ σ) (h2 : σ ≤ (17/32)) (h3 : (63/64) ≤ t) (h4 : t ≤ (127/128)) : ZC σ t := by
  refine ⟨9, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (63/64) ≤ t ∧ t ≤ (127/128) := ⟨h3, h4⟩
  have hM : (-31/64) ≤ σ - 1 ∧ σ - 1 ≤ (-15/32) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11609075/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11735495/16777216) := rpow_mid 2 (by norm_num) rp49 rp50 h1 h2
  have hx2 : (178865/262144) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (180303/262144) := imul_nn (178865/262144) (180303/262144) hT hL2 (by norm_num)
  have hd2 := dtrig _ (1403/2048) (719/262144) (by norm_num) hx2
  have hc2 : (1931609157/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (1552234749/2000000000) := cos_encl2 _ (1403/2048) (isub (1931609157/2500000000) (1552234749/2000000000) (imul_nn (3871895311/5000000000) (7743819751/10000000000) pt0.1 hd2.1 (by norm_num)) (imul_px (-8676997/5000000000) (8676997/5000000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (630592057/1000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (3174211681/5000000000) := sin_encl2 _ (1403/2048) (iadd (630592057/1000000000) (3174211681/5000000000) (imul_nn (3163580033/5000000000) (3163591933/5000000000) pt0.2 hd2.1 (by norm_num)) (imul_px (-2654937/1250000000) (2654937/1250000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (2673172423/5000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (5428863507/10000000000) := imul_nn (2673172423/5000000000) (5428863507/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (4363411953/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (2220329363/5000000000) := imul_nn (4363411953/10000000000) (2220329363/5000000000) hp2 hs2 (by norm_num)
  have hS2 : (7673172423/5000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (15428863507/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (4363411953/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (2220329363/5000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (146241/262144) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4760739/8388608) := rpow_mid 3 (by norm_num) rp51 rp52 h1 h2
  have hx3 : (566989/524288) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (571699/524288) := imul_nn (566989/524288) (571699/524288) hT hL3 (by norm_num)
  have hd3 := dtrig _ (139/128) (2355/524288) (by norm_num) hx3
  have hc3 : (924209353/2000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (587571933/1250000000) := cos_encl2 _ (139/128) (isub (924209353/2000000000) (587571933/1250000000) (imul_nn (1165196901/2500000000) (37286677/80000000) pt3.1 hd3.1 (by norm_num)) (imul_px (-39740839/10000000000) (39740839/10000000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (8826382743/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (8868343131/10000000000) := sin_encl2 _ (139/128) (iadd (8826382743/10000000000) (8868343131/10000000000) (imul_nn (8847318309/10000000000) (1769481513/2000000000) pt3.2 hd3.1 (by norm_num)) (imul_px (-10467783/5000000000) (10467783/5000000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (2577920913/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (1333845433/5000000000) := imul_nn (2577920913/10000000000) (1333845433/5000000000) hp3 hc3 (by norm_num)
  have hi3 : (4923931269/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (157281261/312500000) := imul_nn (4923931269/10000000000) (157281261/312500000) hp3 hs3 (by norm_num)
  have hS3 : (17924265759/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (18096554373/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (4643671611/5000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (4736829539/5000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (2008239/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (2052215/4194304) := rpow_mid 4 (by norm_num) rp53 rp54 h1 h2
  have hx4 : (1430921/1048576) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1442423/1048576) := imul_nn (1430921/1048576) (1442423/1048576) hT hL4 (by norm_num)
  have hd4 := dtrig _ (1403/1024) (5751/1048576) (by norm_num) hx4
  have hc4 : (242446719/1250000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (1023547/5000000) := cos_encl2 _ (1403/1024) (isub (242446719/1250000000) (1023547/5000000) (imul_nn (398663777/2000000000) (1993348867/10000000000) pt6.1 hd4.1 (by norm_num)) (imul_px (-53745133/10000000000) (53745133/10000000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (9788234207/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (9810246961/10000000000) := sin_encl2 _ (1403/1024) (iadd (9788234207/10000000000) (9810246961/10000000000) (imul_nn (9799166891/10000000000) (9799314277/10000000000) pt6.2 hd4.1 (by norm_num)) (imul_px (-2733171/2500000000) (2733171/2500000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (2321677/25000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (1001614813/10000000000) := imul_nn (2321677/25000000) (1001614813/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (4686621111/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (4800018303/10000000000) := imul_nn (4686621111/10000000000) (4800018303/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (18852936559/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (9549084593/5000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (13973964333/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (14273677381/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (3567483/8388608) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (7316673/16777216) := rpow_mid 5 (by norm_num) rp55 rp56 h1 h2
  have hx5 : (25957/16384) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (26171/16384) := imul_nn (25957/16384) (26171/16384) hT hL5 (by norm_num)
  have hd5 := dtrig _ (1629/1024) (107/16384) (by norm_num) hx5
  have hc5 : (-265521001/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-421649/31250000) := cos_encl2 _ (1629/1024) (isub (-265521001/10000000000) (-421649/31250000) (imul_py (-50056619/2500000000) (-40044441/2000000000) pt9.1 hd5.1 (by norm_num)) (imul_px (-2611781/400000000) (2611781/400000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (4998237211/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (9999302899/10000000000) := sin_encl2 _ (1629/1024) (iadd (4998237211/5000000000) (9999302899/10000000000) (imul_nn (4998891027/5000000000) (9997995267/10000000000) pt9.2 hd5.1 (by norm_num)) (imul_nx (-81727/625000000) (81727/625000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-14474469/1250000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-28690827/5000000000) := imul_px (-14474469/1250000000) (-28690827/5000000000) hp5 hc5 (by norm_num)
  have hi5 : (4251271791/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (218038647/500000000) := imul_nn (4251271791/10000000000) (218038647/500000000) hp5 hs5 (by norm_num)
  have hS5 : (18737140807/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (4760196883/2500000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (4556309031/2500000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (18634450321/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (6476299/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (3330089/8388608) := rpow_mid 6 (by norm_num) rp57 rp58 h1 h2
  have hx6 : (1849439/1048576) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (1864609/1048576) := imul_nn (1849439/1048576) (1864609/1048576) hT hL6 (by norm_num)
  have hd6 := dtrig _ (3627/2048) (7585/1048576) (by norm_num) hx6
  have hc6 : (-411908507/2000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-1917707671/10000000000) := cos_encl2 _ (3627/2048) (isub (-411908507/2000000000) (-1917707671/10000000000) (imul_py (-994325559/5000000000) (-124287443/625000000) pt12.1 hd6.1 (by norm_num)) (imul_px (-70891417/10000000000) (70891417/10000000000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (244640679/250000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (4907326927/5000000000) := sin_encl2 _ (3627/2048) (iadd (244640679/250000000) (4907326927/5000000000) (imul_nn (4900006153/5000000000) (2450067177/2500000000) pt12.2 hd6.1 (by norm_num)) (imul_nx (-7192573/5000000000) (7192573/5000000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-817592137/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-740268723/10000000000) := imul_px (-817592137/10000000000) (-740268723/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (755484669/2000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (3896197181/10000000000) := imul_nn (755484669/2000000000) (3896197181/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (1791954867/1000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (18300518809/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (22002659469/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (11265323751/5000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (5967073/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (6151293/16777216) := rpow_mid 7 (by norm_num) rp59 rp60 h1 h2
  have hx7 : (251069/131072) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (253123/131072) := imul_nn (251069/131072) (253123/131072) hT hL7 (by norm_num)
  have hd7 := dtrig _ (3939/2048) (1027/131072) (by norm_num) hx7
  have hc7 : (-705278997/2000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-1689609573/5000000000) := cos_encl2 _ (3939/2048) (isub (-705278997/2000000000) (-1689609573/5000000000) (imul_py (-1726430031/5000000000) (-3452754069/10000000000) pt15.1 hd7.1 (by norm_num)) (imul_px (-73534923/10000000000) (73534923/10000000000) pt15.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (3743053/4000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (9412029587/10000000000) := sin_encl2 _ (3939/2048) (iadd (3743053/4000000) (9412029587/10000000000) (imul_nn (9384686999/10000000000) (586560943/625000000) pt15.2 hd7.1 (by norm_num)) (imul_nx (-27054499/10000000000) (27054499/10000000000) pt15.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-646468663/5000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-600935439/5000000000) := imul_px (-646468663/5000000000) (-600935439/5000000000) hp7 hc7 (by norm_num)
  have hi7 : (3328184857/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (3450879557/10000000000) := imul_nn (3328184857/10000000000) (3450879557/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (1039163209/625000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (17098647931/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (12665422163/5000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (25981527059/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5558443/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (5742015/16777216) := rpow_mid 8 (by norm_num) rp61 rp62 h1 h2
  have hx8 : (1073191/524288) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (1081817/524288) := imul_nn (1073191/524288) (1081817/524288) hT hL8 (by norm_num)
  have hd8 := dtrig _ (4209/2048) (4313/524288) (by norm_num) hx8
  have hc8 : (-189175741/400000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-4583634683/10000000000) := cos_encl2 _ (4209/2048) (isub (-189175741/400000000) (-4583634683/10000000000) (imul_py (-4656592887/10000000000) (-4656435321/10000000000) pt18.1 hd8.1 (by norm_num)) (imul_px (-36400319/5000000000) (36400319/5000000000) pt18.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8 : (8811034407/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (4443973897/5000000000) := sin_encl2 _ (4209/2048) (iadd (8811034407/10000000000) (4443973897/5000000000) (imul_nn (4424670689/5000000000) (8849640823/10000000000) pt18.2 hd8.1 (by norm_num)) (imul_nx (-38306971/10000000000) (38306971/10000000000) pt18.1 hd8.2 (by norm_num)) (by norm_num))
  have hr8 : (-1618638549/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-1518599517/10000000000) := imul_px (-1618638549/10000000000) (-1518599517/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (2919175179/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (3041906927/10000000000) := imul_nn (2919175179/10000000000) (3041906927/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (3001594559/2000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (7790024207/5000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (5650003901/2000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (14511716993/5000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (326331/1048576) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (2701835/8388608) := rpow_mid 9 (by norm_num) rp63 rp64 h1 h2
  have hx9 : (1133885/524288) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (1142979/524288) := imul_nn (1133885/524288) (1142979/524288) hT hL9 (by norm_num)
  have hd9 := dtrig _ (4447/2048) (4547/524288) (by norm_num) hx9
  have hc9 : (-5722846541/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-2789766927/5000000000) := cos_encl2 _ (4447/2048) (isub (-5722846541/10000000000) (-2789766927/5000000000) (imul_py (-1130259293/2000000000) (-565108393/1000000000) pt21.1 hd9.1 (by norm_num)) (imul_px (-17887519/2500000000) (17887519/2500000000) pt21.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9 : (205017469/250000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (2074758297/2500000000) := sin_encl2 _ (4447/2048) (iadd (205017469/250000000) (2074758297/2500000000) (imul_nn (206242771/250000000) (2062505277/2500000000) pt21.2 hd9.1 (by norm_num)) (imul_nx (-612651/125000000) (612651/125000000) pt21.1 hd9.2 (by norm_num)) (by norm_num))
  have hr9 : (-921618169/5000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-1736426221/10000000000) := imul_px (-921618169/5000000000) (-1736426221/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (638042027/2500000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (1336492201/5000000000) := imul_nn (638042027/2500000000) (1336492201/5000000000) hp9 hs9 (by norm_num)
  have hS9 : (13164736457/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (13843622193/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (30802187613/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (7924104597/2500000000) := SI_step 8 hI8 hi9 (by norm_num)
  have e1 := imul_py (-13411009/20000000) (-3085485107/5000000000) hM hS9 (by norm_num)
  have e2 := imul_nn (30320903431/10000000000) (786219753/250000000) hT hI9 (by norm_num)
  have e3 := icmul (-8294563521/5000000000) (-15627835989/10000000000) (((9:ℕ)):ℝ) (by positivity) hr9 (by norm_num)
  have hPR : (7026271889/10000000000) ≤ PRe 9 σ t ∧ PRe 9 σ t ≤ (9649983917/10000000000) := iadd (7026271889/10000000000) (9649983917/10000000000) (iadd (23615398931/10000000000) (12638909953/5000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (12959037449/10000000000) (2747093779/2000000000) hT hS9 (by norm_num)
  have f2 := imul_py (-15352952657/10000000000) (-14438525443/10000000000) hM hI9 (by norm_num)
  have f3 := icmul (5742378243/2500000000) (12028429809/5000000000) (((9:ℕ)):ℝ) (by positivity) hi9 (by norm_num)
  have hPI : (1670351637/5000000000) ≤ PIm 9 σ t ∧ PIm 9 σ t ≤ (305945429/500000000) := isub (1670351637/5000000000) (305945429/500000000) (isub (6849390723/2500000000) (1818026347/625000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (7026271889/10000000000)^2 ≤ PRe 9 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (1670351637/5000000000)^2 ≤ PIm 9 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 9 σ t (33/64) (17/32) (127/128) (2701835/8388608) (7026271889/10000000000) (1670351637/5000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp9.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx5 (σ t : ℝ) (h1 : (33/64) ≤ σ) (h2 : σ ≤ (67/128)) (h3 : (127/128) ≤ t) (h4 : t ≤ (1)) : ZC σ t := by
  refine ⟨7, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (127/128) ≤ t ∧ t ≤ (1) := ⟨h3, h4⟩
  have hM : (-31/64) ≤ σ - 1 ∧ σ - 1 ≤ (-61/128) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11672111/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11735495/16777216) := rpow_mid 2 (by norm_num) rp65 rp66 h1 h2
  have hx2 : (360559/524288) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (363409/524288) := imul_nn (360559/524288) (363409/524288) hT hL2 (by norm_num)
  have hd2 := dtrig _ (707/1024) (1425/524288) (by norm_num) hx2
  have hc2 : (1923096483/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (309081369/400000000) := cos_encl2 _ (707/1024) (isub (1923096483/2500000000) (309081369/400000000) (imul_nn (7709695839/10000000000) (3854862159/5000000000) pt38.1 hd2.1 (by norm_num)) (imul_px (-17309907/10000000000) (17309907/10000000000) pt38.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (1586926711/2500000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (6389639997/10000000000) := sin_encl2 _ (707/1024) (iadd (1586926711/2500000000) (6389639997/10000000000) (imul_nn (3184330829/5000000000) (6368685183/10000000000) pt38.2 hd2.1 (by norm_num)) (imul_px (-10477407/5000000000) (10477407/5000000000) pt38.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (5351685431/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (2702491627/5000000000) := imul_nn (5351685431/10000000000) (2702491627/5000000000) hp2 hc2 (by norm_num)
  have hi2 : (4416176013/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (4469489351/10000000000) := imul_nn (4416176013/10000000000) (4469489351/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (15351685431/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (7702491627/5000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (4416176013/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (4469489351/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9440101/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4760739/8388608) := rpow_mid 3 (by norm_num) rp67 rp68 h1 h2
  have hx3 : (1142805/1048576) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (1151979/1048576) := imul_nn (1142805/1048576) (1151979/1048576) hT hL3 (by norm_num)
  have hd3 := dtrig _ (2241/2048) (4587/1048576) (by norm_num) hx3
  have hc3 : (4548319679/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (462610543/1000000000) := cos_encl2 _ (2241/2048) (isub (4548319679/10000000000) (462610543/1000000000) (imul_nn (286699413/625000000) (4587234501/10000000000) pt39.1 hd3.1 (by norm_num)) (imul_px (-38870929/10000000000) (38870929/10000000000) pt39.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (1773127797/2000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (8905857761/10000000000) := sin_encl2 _ (2241/2048) (iadd (1773127797/2000000000) (8905857761/10000000000) (imul_nn (4442852931/5000000000) (2221447721/2500000000) pt39.2 hd3.1 (by norm_num)) (imul_px (-20066877/10000000000) (20066877/10000000000) pt39.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (127961031/500000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (2625427311/10000000000) := imul_nn (127961031/500000000) (2625427311/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (623557921/1250000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (39486647/78125000) := imul_nn (623557921/1250000000) (39486647/78125000) hp3 hs3 (by norm_num)
  have hS3 : (17910906051/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (3606082113/2000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (9404639381/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (9523780167/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (8120429/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (2052215/4194304) := rpow_mid 4 (by norm_num) rp69 rp70 h1 h2
  have hx4 : (1442237/1048576) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1453635/1048576) := imul_nn (1442237/1048576) (1453635/1048576) hT hL4 (by norm_num)
  have hd4 := dtrig _ (707/512) (5699/1048576) (by norm_num) hx4
  have hc4 : (366913889/2000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (1941342289/10000000000) := cos_encl2 _ (707/512) (isub (366913889/2000000000) (1941342289/10000000000) (imul_nn (471985481/2500000000) (188796981/1000000000) pt40.1 hd4.1 (by norm_num)) (imul_px (-53372479/10000000000) (53372479/10000000000) pt40.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (4904877633/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (9830422501/10000000000) := sin_encl2 _ (707/512) (iadd (4904877633/5000000000) (9830422501/10000000000) (imul_nn (9820016363/10000000000) (2455040351/2500000000) pt40.2 hd4.1 (by norm_num)) (imul_px (-10261097/10000000000) (10261097/10000000000) pt40.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (443979827/5000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (474935981/5000000000) := imul_nn (443979827/5000000000) (474935981/5000000000) hp4 hc4 (by norm_num)
  have hi4 : (9496143/20000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (1202472479/2500000000) := imul_nn (9496143/20000000) (1202472479/2500000000) hp4 hs4 (by norm_num)
  have hS4 : (3759773141/2000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (18980282527/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (14152710881/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (14333670083/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (3612623/8388608) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (7316673/16777216) := rpow_mid 5 (by norm_num) rp71 rp72 h1 h2
  have hx5 : (837087/524288) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (843809/524288) := imul_nn (837087/524288) (843809/524288) hT hL5 (by norm_num)
  have hd5 := dtrig _ (3283/2048) (3361/524288) (by norm_num) hx5
  have hc5 : (-386327061/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-64543763/2500000000) := cos_encl2 _ (3283/2048) (isub (-386327061/10000000000) (-64543763/2500000000) (imul_py (-10070449/312500000) (-64449549/2000000000) pt41.1 hd5.1 (by norm_num)) (imul_px (-64072693/10000000000) (64072693/10000000000) pt41.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (1951667/1953125) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (4998436051/5000000000) := sin_encl2 _ (3283/2048) (iadd (1951667/1953125) (4998436051/5000000000) (imul_nn (2498650221/2500000000) (4997403129/5000000000) pt41.2 hd5.1 (by norm_num)) (imul_nx (-516461/2500000000) (516461/2500000000) pt41.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-33696041/2000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-13898151/1250000000) := imul_px (-33696041/2000000000) (-13898151/1250000000) hp5 hc5 (by norm_num)
  have hi5 : (2151683683/5000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (4359712851/10000000000) := imul_nn (2151683683/5000000000) (4359712851/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (37260771/20000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (18869097319/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (18456078247/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (9346691467/5000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (820949/2097152) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (3330089/8388608) := rpow_mid 6 (by norm_num) rp73 rp74 h1 h2
  have hx6 : (465981/262144) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (469699/262144) := imul_nn (465981/262144) (469699/262144) hT hL6 (by norm_num)
  have hd6 := dtrig _ (3655/2048) (1859/262144) (by norm_num) hx6
  have hc6 : (-1095874331/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-25663703/125000000) := cos_encl2 _ (3655/2048) (isub (-1095874331/5000000000) (-25663703/125000000) (imul_py (-132653071/625000000) (-1061197883/5000000000) pt42.1 hd6.1 (by norm_num)) (imul_px (-34649763/5000000000) (34649763/5000000000) pt42.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (9756867929/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (4893608221/5000000000) := sin_encl2 _ (3655/2048) (iadd (9756867929/10000000000) (4893608221/5000000000) (imul_nn (390876773/400000000) (4886082523/5000000000) pt42.2 hd6.1 (by norm_num)) (imul_nx (-3762849/2500000000) (3762849/2500000000) pt42.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-870075001/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-12557859/156250000) := imul_px (-870075001/10000000000) (-12557859/156250000) hp6 hc6 (by norm_num)
  have hi6 : (3819413647/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (777061029/2000000000) := imul_nn (3819413647/10000000000) (777061029/2000000000) hp6 hs6 (by norm_num)
  have hS6 : (17760310499/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (18065394343/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (11137745947/5000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (22578688079/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (378655/1048576) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (6151293/16777216) := rpow_mid 7 (by norm_num) rp75 rp76 h1 h2
  have hx7 : (2024493/1048576) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (2040787/1048576) := imul_nn (2024493/1048576) (2040787/1048576) hT hL7 (by norm_num)
  have hd7 := dtrig _ (1985/1024) (8147/1048576) (by norm_num) hx7
  have hc7 : (-3667019757/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-3521905373/10000000000) := cos_encl2 _ (1985/1024) (isub (-3667019757/10000000000) (-3521905373/10000000000) (imul_py (-3594516813/10000000000) (-3594408317/10000000000) pt43.1 hd7.1 (by norm_num)) (imul_px (-2265717/312500000) (2265717/312500000) pt43.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (4651713713/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (2339891223/2500000000) := sin_encl2 _ (1985/1024) (iadd (4651713713/5000000000) (2339891223/2500000000) (imul_nn (9331355329/10000000000) (9331636989/10000000000) pt43.2 hd7.1 (by norm_num)) (imul_nx (-27927903/10000000000) (27927903/10000000000) pt43.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-268899357/2000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-254361549/2000000000) := imul_px (-268899357/2000000000) (-254361549/2000000000) hp7 hc7 (by norm_num)
  have hi7 : (419949211/1250000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (1715821803/5000000000) := imul_nn (419949211/1250000000) (1715821803/5000000000) hp7 hs7 (by norm_num)
  have hS7 : (8207906857/5000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (8396793299/5000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (12817542791/5000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (5202066337/2000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have e1 := imul_py (-8134393509/10000000000) (-7823161223/10000000000) hM hS7 (by norm_num)
  have e2 := imul_nn (1017392459/400000000) (5202066337/2000000000) hT hI7 (by norm_num)
  have e3 := icmul (-1882295499/2000000000) (-1780530843/2000000000) (((7:ℕ)):ℝ) (by positivity) hr7 (by norm_num)
  have hPR : (7888940471/10000000000) ≤ PRe 7 σ t ∧ PRe 7 σ t ≤ (9284516247/10000000000) := iadd (7888940471/10000000000) (9284516247/10000000000) (iadd (8650208983/5000000000) (9093585231/5000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (16287565169/10000000000) (8396793299/5000000000) hT hS7 (by norm_num)
  have f2 := imul_py (-1259875441/1000000000) (-1527090059/1250000000) hM hI7 (by norm_num)
  have f3 := icmul (2939644477/1250000000) (12010752621/5000000000) (((7:ℕ)):ℝ) (by positivity) hi7 (by norm_num)
  have hPI : (4482780399/10000000000) ≤ PIm 7 σ t ∧ PIm 7 σ t ≤ (734398149/1250000000) := isub (4482780399/10000000000) (734398149/1250000000) (isub (28504285641/10000000000) (1837021313/625000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (7888940471/10000000000)^2 ≤ PRe 7 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (4482780399/10000000000)^2 ≤ PIm 7 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 7 σ t (33/64) (67/128) (1) (6151293/16777216) (7888940471/10000000000) (4482780399/10000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp7.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx6 (σ t : ℝ) (h1 : (67/128) ≤ σ) (h2 : σ ≤ (17/32)) (h3 : (127/128) ≤ t) (h4 : t ≤ (1)) : ZC σ t := by
  refine ⟨6, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (127/128) ≤ t ∧ t ≤ (1) := ⟨h3, h4⟩
  have hM : (-61/128) ≤ σ - 1 ∧ σ - 1 ≤ (-15/32) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11609075/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (2918029/4194304) := rpow_mid 2 (by norm_num) rp77 rp78 h1 h2
  have hx2 : (360559/524288) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (363409/524288) := imul_nn (360559/524288) (363409/524288) hT hL2 (by norm_num)
  have hd2 := dtrig _ (707/1024) (1425/524288) (by norm_num) hx2
  have hc2 : (1923096483/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (309081369/400000000) := cos_encl2 _ (707/1024) (isub (1923096483/2500000000) (309081369/400000000) (imul_nn (7709695839/10000000000) (3854862159/5000000000) pt38.1 hd2.1 (by norm_num)) (imul_px (-17309907/10000000000) (17309907/10000000000) pt38.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (1586926711/2500000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (6389639997/10000000000) := sin_encl2 _ (707/1024) (iadd (1586926711/2500000000) (6389639997/10000000000) (imul_nn (3184330829/5000000000) (6368685183/10000000000) pt38.2 hd2.1 (by norm_num)) (imul_px (-10477407/5000000000) (10477407/5000000000) pt38.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (665347913/1250000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (5375792969/10000000000) := imul_nn (665347913/1250000000) (5375792969/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (2196163083/5000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (2222675659/5000000000) := imul_nn (2196163083/5000000000) (2222675659/5000000000) hp2 hs2 (by norm_num)
  have hS2 : (1915347913/1250000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (15375792969/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (2196163083/5000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (2222675659/5000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (146241/262144) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4720053/8388608) := rpow_mid 3 (by norm_num) rp79 rp80 h1 h2
  have hx3 : (1142805/1048576) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (1151979/1048576) := imul_nn (1142805/1048576) (1151979/1048576) hT hL3 (by norm_num)
  have hd3 := dtrig _ (2241/2048) (4587/1048576) (by norm_num) hx3
  have hc3 : (4548319679/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (462610543/1000000000) := cos_encl2 _ (2241/2048) (isub (4548319679/10000000000) (462610543/1000000000) (imul_nn (286699413/625000000) (4587234501/10000000000) pt39.1 hd3.1 (by norm_num)) (imul_px (-38870929/10000000000) (38870929/10000000000) pt39.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (1773127797/2000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (8905857761/10000000000) := sin_encl2 _ (2241/2048) (iadd (1773127797/2000000000) (8905857761/10000000000) (imul_nn (4442852931/5000000000) (2221447721/2500000000) pt39.2 hd3.1 (by norm_num)) (imul_px (-20066877/10000000000) (20066877/10000000000) pt39.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (2537349007/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (2602990009/10000000000) := imul_nn (2537349007/10000000000) (2602990009/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (2472915479/5000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (2505548039/5000000000) := imul_nn (2472915479/5000000000) (2505548039/5000000000) hp3 hs3 (by norm_num)
  have hS3 : (17860132311/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (8989391489/5000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (2334539281/2500000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (2364111849/2500000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (2008239/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (4060217/8388608) := rpow_mid 4 (by norm_num) rp81 rp82 h1 h2
  have hx4 : (1442237/1048576) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1453635/1048576) := imul_nn (1442237/1048576) (1453635/1048576) hT hL4 (by norm_num)
  have hd4 := dtrig _ (707/512) (5699/1048576) (by norm_num) hx4
  have hc4 : (366913889/2000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (1941342289/10000000000) := cos_encl2 _ (707/512) (isub (366913889/2000000000) (1941342289/10000000000) (imul_nn (471985481/2500000000) (188796981/1000000000) pt40.1 hd4.1 (by norm_num)) (imul_px (-53372479/10000000000) (53372479/10000000000) pt40.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (4904877633/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (9830422501/10000000000) := sin_encl2 _ (707/512) (iadd (4904877633/5000000000) (9830422501/10000000000) (imul_nn (9820016363/10000000000) (2455040351/2500000000) pt40.2 hd4.1 (by norm_num)) (imul_px (-10261097/10000000000) (10261097/10000000000) pt40.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (878394581/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (469819961/5000000000) := imul_nn (878394581/10000000000) (469819961/5000000000) hp4 hc4 (by norm_num)
  have hi4 : (2348462713/5000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (594759711/1250000000) := imul_nn (2348462713/5000000000) (594759711/1250000000) hp4 hs4 (by norm_num)
  have hS4 : (4684631723/2500000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (189184229/100000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (280701651/200000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (3553631271/2500000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (3567483/8388608) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (7225251/16777216) := rpow_mid 5 (by norm_num) rp83 rp84 h1 h2
  have hx5 : (837087/524288) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (843809/524288) := imul_nn (837087/524288) (843809/524288) hT hL5 (by norm_num)
  have hd5 := dtrig _ (3283/2048) (3361/524288) (by norm_num) hx5
  have hc5 : (-386327061/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-64543763/2500000000) := cos_encl2 _ (3283/2048) (isub (-386327061/10000000000) (-64543763/2500000000) (imul_py (-10070449/312500000) (-64449549/2000000000) pt41.1 hd5.1 (by norm_num)) (imul_px (-64072693/10000000000) (64072693/10000000000) pt41.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (1951667/1953125) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (4998436051/5000000000) := sin_encl2 _ (3283/2048) (iadd (1951667/1953125) (4998436051/5000000000) (imul_nn (2498650221/2500000000) (4997403129/5000000000) pt41.2 hd5.1 (by norm_num)) (imul_nx (-516461/2500000000) (516461/2500000000) pt41.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-166375041/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-5489797/500000000) := imul_px (-166375041/10000000000) (-5489797/500000000) hp5 hc5 (by norm_num)
  have hi5 : (2124798231/5000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (4305238137/10000000000) := imul_nn (2124798231/5000000000) (4305238137/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (18572151851/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (235107837/125000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (4571169753/2500000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (18519763221/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (6476299/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6567597/16777216) := rpow_mid 6 (by norm_num) rp85 rp86 h1 h2
  have hx6 : (465981/262144) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (469699/262144) := imul_nn (465981/262144) (469699/262144) hT hL6 (by norm_num)
  have hd6 := dtrig _ (3655/2048) (1859/262144) (by norm_num) hx6
  have hc6 : (-1095874331/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-25663703/125000000) := cos_encl2 _ (3655/2048) (isub (-1095874331/5000000000) (-25663703/125000000) (imul_py (-132653071/625000000) (-1061197883/5000000000) pt42.1 hd6.1 (by norm_num)) (imul_px (-34649763/5000000000) (34649763/5000000000) pt42.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (9756867929/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (4893608221/5000000000) := sin_encl2 _ (3655/2048) (iadd (9756867929/10000000000) (4893608221/5000000000) (imul_nn (390876773/400000000) (4886082523/5000000000) pt42.2 hd6.1 (by norm_num)) (imul_nx (-3762849/2500000000) (3762849/2500000000) pt42.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-857980367/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-19813277/250000000) := imul_px (-857980367/10000000000) (-19813277/250000000) hp6 hc6 (by norm_num)
  have hi6 : (1883160889/5000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (3831296763/10000000000) := imul_nn (1883160889/5000000000) (3831296763/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (4428542871/2500000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (450402397/250000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (2205100079/1000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (1396941249/625000000) := SI_step 5 hI5 hi6 (by norm_num)
  have e1 := imul_py (-8585795693/10000000000) (-8303517883/10000000000) hM hS6 (by norm_num)
  have e2 := imul_nn (10939363673/5000000000) (1396941249/625000000) hT hI6 (by norm_num)
  have e3 := icmul (-2573941101/5000000000) (-59439831/125000000) (((6:ℕ)):ℝ) (by positivity) hr6 (by norm_num)
  have hPR : (8145049451/10000000000) ≤ PRe 6 σ t ∧ PRe 6 σ t ≤ (9292355621/10000000000) := iadd (8145049451/10000000000) (9292355621/10000000000) (iadd (13292931653/10000000000) (14047542101/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (17575779519/10000000000) (450402397/250000000) hT hS6 (by norm_num)
  have f2 := imul_py (-332864907/312500000) (-516820331/500000000) hM hI6 (by norm_num)
  have f3 := icmul (5649482667/2500000000) (11493890289/5000000000) (((6:ℕ)):ℝ) (by positivity) hi6 (by norm_num)
  have hPI : (4924405561/10000000000) ≤ PIm 6 σ t ∧ PIm 6 σ t ≤ (1517460559/2500000000) := isub (4924405561/10000000000) (1517460559/2500000000) (isub (27912186139/10000000000) (3583471613/1250000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (8145049451/10000000000)^2 ≤ PRe 6 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (4924405561/10000000000)^2 ≤ PIm 6 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 6 σ t (67/128) (17/32) (1) (6567597/16777216) (8145049451/10000000000) (4924405561/10000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp6.2 hdR hdI (by norm_num)

theorem cover (σ t : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (17/32)) (h3 : (63/64) ≤ t) (h4 : t ≤ (1)) : ZC σ t := by
  rcases le_total σ (33/64) with g1 | g1
  · 
    rcases le_total t (127/128) with g2 | g2
    · 
      rcases le_total σ (65/128) with g3 | g3
      · 
        exact bx0 σ t h1 g3 h3 g2
      · 
        exact bx1 σ t g3 g1 h3 g2
    · 
      rcases le_total σ (65/128) with g4 | g4
      · 
        exact bx2 σ t h1 g4 g2 h4
      · 
        exact bx3 σ t g4 g1 g2 h4
  · 
    rcases le_total t (127/128) with g5 | g5
    · 
      exact bx4 σ t g1 h2 h3 g5
    · 
      rcases le_total σ (67/128) with g6 | g6
      · 
        exact bx5 σ t g1 g6 g5 h4
      · 
        exact bx6 σ t g6 h2 g5 h4

theorem zeta_ne_zero_rect (s : ℂ) : (1/2) ≤ s.re → s.re ≤ (17/32) → (63/64) ≤ |s.im| → |s.im| ≤ (1) → riemannZeta s ≠ 0 := by
  intro h1 h2 h0 h3
  exact zeta_of_ZC s (by linarith) (by linarith) (cover s.re |s.im| h1 h2 h0 h3)

end RB_T100_c23
end EM

#print axioms EM.RB_T100_c23.zeta_ne_zero_rect
