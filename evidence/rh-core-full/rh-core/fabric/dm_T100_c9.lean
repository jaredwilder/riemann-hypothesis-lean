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

namespace RB_T100_c9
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

theorem pt0 : ((4430501859/5000000000) ≤ Real.cos (987/2048) ∧ Real.cos (987/2048) ≤ (8861003719/10000000000)) ∧ ((463493399/1000000000) ≤ Real.sin (987/2048) ∧ Real.sin (987/2048) ≤ (4634933991/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp1 : (11609075/16777216) ≤ (((2:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 2 (by norm_num) (17/32) 17 32 (11609075/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp2 : (((2:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (5931643/8388608) :=
  rpow_hi 2 (by norm_num) (1/2) 16 32 (5931643/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt3 : ((3611507483/5000000000) ≤ Real.cos (391/512) ∧ Real.cos (391/512) ≤ (7223014967/10000000000)) ∧ ((6915783021/10000000000) ≤ Real.sin (391/512) ∧ Real.sin (391/512) ≤ (3457891511/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp4 : (146241/262144) ≤ (((3:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 3 (by norm_num) (17/32) 17 32 (146241/262144) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp5 : (((3:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (9686333/16777216) :=
  rpow_hi 3 (by norm_num) (1/2) 16 32 (9686333/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt6 : ((285173869/500000000) ≤ Real.cos (987/1024) ∧ Real.cos (987/1024) ≤ (5703477381/10000000000)) ∧ ((1642806693/2000000000) ≤ Real.sin (987/1024) ∧ Real.sin (987/1024) ≤ (4107016733/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp7 : (2008239/4194304) ≤ (((4:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 4 (by norm_num) (17/32) 17 32 (2008239/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp8 : (((4:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (4194305/8388608) :=
  rpow_hi 4 (by norm_num) (1/2) 16 32 (4194305/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt9 : ((1762140819/2000000000) ≤ Real.cos (1009/2048) ∧ Real.cos (1009/2048) ≤ (275334503/312500000)) ∧ ((2364925651/5000000000) ≤ Real.sin (1009/2048) ∧ Real.sin (1009/2048) ≤ (4729851303/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt10 : ((1420067767/2000000000) ≤ Real.cos (25/32) ∧ Real.cos (25/32) ≤ (1775084709/2500000000)) ∧ ((3520837557/5000000000) ≤ Real.sin (25/32) ∧ Real.sin (25/32) ≤ (1408335023/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt11 : ((552570133/1000000000) ≤ Real.cos (1009/1024) ∧ Real.cos (1009/1024) ≤ (5525701331/10000000000)) ∧ ((520916503/625000000) ≤ Real.sin (1009/1024) ∧ Real.sin (1009/1024) ≤ (8334664049/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt12 : ((8835981359/10000000000) ≤ Real.cos (499/1024) ∧ Real.cos (499/1024) ≤ (110449767/125000000)) ∧ ((4682460187/10000000000) ≤ Real.sin (499/1024) ∧ Real.sin (499/1024) ≤ (1170615047/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp13 : (2840079/4194304) ≤ (((2:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 2 (by norm_num) (9/16) 18 32 (2840079/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp14 : (((2:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (1451135/2097152) :=
  rpow_hi 2 (by norm_num) (17/32) 17 32 (1451135/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt15 : ((7161953521/10000000000) ≤ Real.cos (791/1024) ∧ Real.cos (791/1024) ≤ (3580976761/5000000000)) ∧ ((6978998621/10000000000) ≤ Real.sin (791/1024) ∧ Real.sin (791/1024) ≤ (3489499311/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp16 : (9043553/16777216) ≤ (((3:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 3 (by norm_num) (9/16) 18 32 (9043553/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp17 : (((3:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (9359429/16777216) :=
  rpow_hi 3 (by norm_num) (17/32) 17 32 (9359429/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt18 : ((5614913317/10000000000) ≤ Real.cos (499/512) ∧ Real.cos (499/512) ≤ (2807456659/5000000000)) ∧ ((8274826187/10000000000) ≤ Real.sin (499/512) ∧ Real.sin (499/512) ≤ (2068706547/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp19 : (7692385/16777216) ≤ (((4:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 4 (by norm_num) (9/16) 18 32 (7692385/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp20 : (((4:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (8032961/16777216) :=
  rpow_hi 4 (by norm_num) (17/32) 17 32 (8032961/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt21 : ((8759387773/10000000000) ≤ Real.cos (1031/2048) ∧ Real.cos (1031/2048) ≤ (4379693887/5000000000)) ∧ ((241211141/500000000) ≤ Real.sin (1031/2048) ∧ Real.sin (1031/2048) ≤ (4824222821/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt22 : ((3489483359/5000000000) ≤ Real.cos (1635/2048) ∧ Real.cos (1635/2048) ≤ (6978966719/10000000000)) ∧ ((223812019/312500000) ≤ Real.sin (1635/2048) ∧ Real.sin (1635/2048) ≤ (7161984609/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt23 : ((2670623757/5000000000) ≤ Real.cos (2063/2048) ∧ Real.cos (2063/2048) ≤ (1068249503/2000000000)) ∧ ((8454056717/10000000000) ≤ Real.sin (2063/2048) ∧ Real.sin (2063/2048) ≤ (4227028359/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt24 : ((781346281/2000000000) ≤ Real.cos (2395/2048) ∧ Real.cos (2395/2048) ≤ (1953365703/5000000000)) ∧ ((143832729/156250000) ≤ Real.sin (2395/2048) ∧ Real.sin (2395/2048) ≤ (9205294657/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp25 : (3567483/8388608) ≤ (((5:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 5 (by norm_num) (17/32) 17 32 (3567483/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp26 : (((5:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (3751501/8388608) :=
  rpow_hi 5 (by norm_num) (1/2) 16 32 (3751501/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt27 : ((2176164563/2500000000) ≤ Real.cos (527/1024) ∧ Real.cos (527/1024) ≤ (8704658253/10000000000)) ∧ ((4922288563/10000000000) ≤ Real.sin (527/1024) ∧ Real.sin (527/1024) ≤ (1230572141/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt28 : ((1371111271/2000000000) ≤ Real.cos (835/1024) ∧ Real.cos (835/1024) ≤ (1713889089/2500000000)) ∧ ((1820050601/2500000000) ≤ Real.sin (835/1024) ∧ Real.sin (835/1024) ≤ (1456040481/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt29 : ((5158398707/10000000000) ≤ Real.cos (2107/2048) ∧ Real.cos (2107/2048) ≤ (1289599677/2500000000)) ∧ ((535428139/625000000) ≤ Real.sin (2107/2048) ∧ Real.sin (2107/2048) ≤ (342674009/400000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt30 : ((3676310413/10000000000) ≤ Real.cos (1223/1024) ∧ Real.cos (1223/1024) ≤ (1838155207/5000000000)) ∧ ((9299717293/10000000000) ≤ Real.sin (1223/1024) ∧ Real.sin (1223/1024) ≤ (4649858647/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt31 : ((8733350197/10000000000) ≤ Real.cos (521/1024) ∧ Real.cos (521/1024) ≤ (4366675099/5000000000)) ∧ ((4871200501/10000000000) ≤ Real.sin (521/1024) ∧ Real.sin (521/1024) ≤ (2435600251/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt32 : ((6919276899/10000000000) ≤ Real.cos (413/512) ∧ Real.cos (413/512) ≤ (69192769/100000000)) ∧ ((7219668079/10000000000) ≤ Real.sin (413/512) ∧ Real.sin (413/512) ≤ (90245851/125000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt33 : ((210005041/400000000) ≤ Real.cos (2085/2048) ∧ Real.cos (2085/2048) ≤ (2625063013/5000000000)) ∧ ((340437781/400000000) ≤ Real.sin (2085/2048) ∧ Real.sin (2085/2048) ≤ (4255472263/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp34 : (2719669/4194304) ≤ (((2:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 2 (by norm_num) (5/8) 10 16 (2719669/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp35 : (((2:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (11360321/16777216) :=
  rpow_hi 2 (by norm_num) (9/16) 9 16 (11360321/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp36 : (8443431/16777216) ≤ (((3:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 3 (by norm_num) (5/8) 10 16 (8443431/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp37 : (((3:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (4521779/8388608) :=
  rpow_hi 3 (by norm_num) (9/16) 9 16 (4521779/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp38 : (1763487/4194304) ≤ (((4:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 4 (by norm_num) (5/8) 10 16 (1763487/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp39 : (((4:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (3846195/8388608) :=
  rpow_hi 4 (by norm_num) (9/16) 9 16 (3846195/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx0 (σ t : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (17/32)) (h3 : (11/16) ≤ t) (h4 : t ≤ (45/64)) : ZC σ t := by
  refine ⟨4, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (11/16) ≤ t ∧ t ≤ (45/64) := ⟨h3, h4⟩
  have hM : (-1/2) ≤ σ - 1 ∧ σ - 1 ≤ (-15/32) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11609075/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5931643/8388608) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2 : (124911/262144) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (127761/262144) := imul_nn (124911/262144) (127761/262144) hT hL2 (by norm_num)
  have hd2 := dtrig _ (987/2048) (1425/262144) (by norm_num) hx2
  have hc2 : (4417838779/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (8886198959/10000000000) := cos_encl2 _ (987/2048) (isub (4417838779/5000000000) (8886198959/10000000000) (imul_nn (4430436399/5000000000) (8861003719/10000000000) pt0.1 hd2.1 (by norm_num)) (imul_px (-629881/250000000) (629881/250000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (4586697593/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (1170775477/2500000000) := sin_encl2 _ (987/2048) (iadd (4586697593/10000000000) (1170775477/2500000000) (imul_nn (463486551/1000000000) (4634933991/10000000000) pt0.2 hd2.1 (by norm_num)) (imul_px (-48167917/10000000000) (48167917/10000000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (3056944711/5000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (251339721/400000000) := imul_nn (3056944711/5000000000) (251339721/400000000) hp2 hc2 (by norm_num)
  have hi2 : (198361711/625000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (3311453897/10000000000) := imul_nn (198361711/625000000) (3311453897/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (8056944711/5000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (651339721/400000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (198361711/625000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (3311453897/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (146241/262144) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9686333/16777216) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3 : (791551/1048576) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (809985/1048576) := imul_nn (791551/1048576) (809985/1048576) hT hL3 (by norm_num)
  have hd3 := dtrig _ (391/512) (9217/1048576) (by norm_num) hx3
  have hc3 : (44762163/62500000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (1820951203/2500000000) := cos_encl2 _ (391/512) (isub (44762163/62500000) (1820951203/2500000000) (imul_nn (288909437/400000000) (7223014967/10000000000) pt3.1 hd3.1 (by norm_num)) (imul_px (-12157969/2000000000) (12157969/2000000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (685202543/1000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (6979273441/10000000000) := sin_encl2 _ (391/512) (iadd (685202543/1000000000) (6979273441/10000000000) (imul_nn (6915515849/10000000000) (3457891511/5000000000) pt3.2 hd3.1 (by norm_num)) (imul_px (-63490419/10000000000) (63490419/10000000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (499425009/1250000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (525663487/1250000000) := imul_nn (499425009/1250000000) (525663487/1250000000) hp3 hc3 (by norm_num)
  have hi3 : (764501229/2000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (251842911/625000000) := imul_nn (764501229/2000000000) (251842911/625000000) hp3 hs3 (by norm_num)
  have hS3 : (10054644747/5000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (20488800921/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (6996293521/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (7340940473/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (2008239/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (4194305/8388608) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4 : (124911/131072) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (127761/131072) := imul_nn (124911/131072) (127761/131072) hT hL4 (by norm_num)
  have hd4 := dtrig _ (987/1024) (1425/131072) (by norm_num) hx4
  have hc4 : (701729783/1250000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (5792779427/10000000000) := cos_encl2 _ (987/1024) (isub (701729783/1250000000) (5792779427/10000000000) (imul_nn (570314031/1000000000) (5703477381/10000000000) pt6.1 hd4.1 (by norm_num)) (imul_px (-44651023/5000000000) (44651023/5000000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (8151540461/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (8276041029/10000000000) := sin_encl2 _ (987/1024) (iadd (8151540461/10000000000) (8276041029/10000000000) (imul_nn (1026693503/1250000000) (4107016733/5000000000) pt6.2 hd4.1 (by norm_num)) (imul_px (-62007563/10000000000) (62007563/10000000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (2687914119/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (579278081/2000000000) := imul_nn (2687914119/10000000000) (579278081/2000000000) hp4 hc4 (by norm_num)
  have hi4 : (3902969709/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (2069010751/5000000000) := imul_nn (3902969709/10000000000) (2069010751/5000000000) hp4 hs4 (by norm_num)
  have hS4 : (22797203613/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (11692595663/5000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (1089926323/1000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (459158479/400000000) := SI_step 3 hI3 hi4 (by norm_num)
  have e1 := imul_py (-11692595663/10000000000) (-10686189193/10000000000) hM hS4 (by norm_num)
  have e2 := imul_nn (749324347/1000000000) (8071145139/10000000000) hT hI4 (by norm_num)
  have e3 := icmul (2687914119/2500000000) (579278081/500000000) (((4:ℕ)):ℝ) (by positivity) hr4 (by norm_num)
  have hPR : (6552304283/10000000000) ≤ PRe 4 σ t ∧ PRe 4 σ t ≤ (4485258783/5000000000) := iadd (6552304283/10000000000) (4485258783/5000000000) (iadd (-4199352193/10000000000) (-1307522027/5000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (15673077483/10000000000) (4110678163/2500000000) hT hS4 (by norm_num)
  have f2 := imul_py (-1434870247/2500000000) (-5109029639/10000000000) hM hI4 (by norm_num)
  have f3 := icmul (3902969709/2500000000) (2069010751/1250000000) (((4:ℕ)):ℝ) (by positivity) hi4 (by norm_num)
  have hPI : (2115010557/5000000000) ≤ PIm 4 σ t ∧ PIm 4 σ t ≤ (1642578701/2500000000) := isub (2115010557/5000000000) (1642578701/2500000000) (isub (10391053561/5000000000) (554554841/250000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (6552304283/10000000000)^2 ≤ PRe 4 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (2115010557/5000000000)^2 ≤ PIm 4 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 4 σ t (1/2) (17/32) (45/64) (4194305/8388608) (6552304283/10000000000) (2115010557/5000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp4.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx1 (σ t : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (17/32)) (h3 : (45/64) ≤ t) (h4 : t ≤ (23/32)) : ZC σ t := by
  refine ⟨4, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (45/64) ≤ t ∧ t ≤ (23/32) := ⟨h3, h4⟩
  have hM : (-1/2) ≤ σ - 1 ∧ σ - 1 ≤ (-15/32) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11609075/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5931643/8388608) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2 : (510815/1048576) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (522401/1048576) := imul_nn (510815/1048576) (522401/1048576) hT hL2 (by norm_num)
  have hd2 := dtrig _ (1009/2048) (5793/1048576) (by norm_num) hx2
  have hc2 : (2196109733/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (22092087/25000000) := cos_encl2 _ (1009/2048) (isub (2196109733/2500000000) (22092087/25000000) (imul_nn (2202642409/2500000000) (275334503/312500000) pt9.1 hd2.1 (by norm_num)) (imul_px (-1633169/625000000) (1633169/625000000) pt9.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (4681103193/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (477852723/1000000000) := sin_encl2 _ (1009/2048) (iadd (4681103193/10000000000) (477852723/1000000000) (imul_nn (59122239/125000000) (4729851303/10000000000) pt9.2 hd2.1 (by norm_num)) (imul_px (-48675927/10000000000) (48675927/10000000000) pt9.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (607843461/1000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (1249717457/2000000000) := imul_nn (607843461/1000000000) (1249717457/2000000000) hp2 hc2 (by norm_num)
  have hi2 : (404888973/1250000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (1689464903/5000000000) := imul_nn (404888973/1250000000) (1689464903/5000000000) hp2 hs2 (by norm_num)
  have hS2 : (1607843461/1000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (3249717457/2000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (404888973/1250000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (1689464903/5000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (146241/262144) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9686333/16777216) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3 : (791/1024) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (809/1024) := imul_nn (791/1024) (809/1024) hT hL3 (by norm_num)
  have hd3 := dtrig _ (25/32) (9/1024) (by norm_num) hx3
  have hc3 : (7038174869/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (7162228559/10000000000) := cos_encl2 _ (25/32) (isub (7038174869/10000000000) (7162228559/10000000000) (imul_nn (443754037/625000000) (1775084709/2500000000) pt10.1 hd3.1 (by norm_num)) (imul_px (-61889723/10000000000) (61889723/10000000000) pt10.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (1395799563/2000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (7104080437/10000000000) := sin_encl2 _ (25/32) (iadd (1395799563/2000000000) (7104080437/10000000000) (imul_nn (7041403137/10000000000) (1408335023/2000000000) pt10.2 hd3.1 (by norm_num)) (imul_px (-31202661/5000000000) (31202661/5000000000) pt10.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (981588107/2500000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (2067557897/5000000000) := imul_nn (981588107/2500000000) (2067557897/5000000000) hp3 hc3 (by norm_num)
  have hi3 : (973334903/2500000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (82030879/200000000) := imul_nn (973334903/2500000000) (82030879/200000000) hp3 hs3 (by norm_num)
  have hS3 : (10002393519/5000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (20383703079/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (1783112849/2500000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (1870118439/2500000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (2008239/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (4194305/8388608) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4 : (1021631/1048576) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1044801/1048576) := imul_nn (1021631/1048576) (1044801/1048576) hT hL4 (by norm_num)
  have hd4 := dtrig _ (1009/1024) (11585/1048576) (by norm_num) hx4
  have hc4 : (543328007/1000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (2808892671/5000000000) := cos_encl2 _ (1009/1024) (isub (543328007/1000000000) (2808892671/5000000000) (imul_nn (5525364081/10000000000) (5525701331/10000000000) pt11.1 hd4.1 (by norm_num)) (imul_px (-92084011/10000000000) (92084011/10000000000) pt11.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (8273105661/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (8395713749/10000000000) := sin_encl2 _ (1009/1024) (iadd (8273105661/10000000000) (8395713749/10000000000) (imul_nn (8334155361/10000000000) (8334664049/10000000000) pt11.2 hd4.1 (by norm_num)) (imul_px (-610497/100000000) (610497/100000000) pt11.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (1300731293/5000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (2808893341/10000000000) := imul_nn (1300731293/5000000000) (2808893341/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (990293827/2500000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (1049464469/2500000000) := imul_nn (990293827/2500000000) (1049464469/2500000000) hp4 hs4 (by norm_num)
  have hS4 : (2825781203/1250000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (1159629821/500000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (693351669/625000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (729895727/625000000) := SI_step 3 hI3 hi4 (by norm_num)
  have e1 := imul_py (-1159629821/1000000000) (-10596679511/10000000000) hM hS4 (by norm_num)
  have e2 := imul_nn (1950051569/2500000000) (8393800861/10000000000) hT hI4 (by norm_num)
  have e3 := icmul (1300731293/1250000000) (2808893341/2500000000) (((4:ℕ)):ℝ) (by positivity) hr4 (by norm_num)
  have hPR : (660975841/1000000000) ≤ PRe 4 σ t ∧ PRe 4 σ t ≤ (4516347357/5000000000) := iadd (660975841/1000000000) (4516347357/5000000000) (iadd (-1898045967/5000000000) (-44057573/200000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (7947509633/5000000000) (16669678677/10000000000) hT hS4 (by norm_num)
  have f2 := imul_py (-729895727/1250000000) (-5200137517/10000000000) hM hI4 (by norm_num)
  have f3 := icmul (990293827/625000000) (1049464469/625000000) (((4:ℕ)):ℝ) (by positivity) hi4 (by norm_num)
  have hPI : (4303725279/10000000000) ≤ PIm 4 σ t ∧ PIm 4 σ t ≤ (6664143261/10000000000) := isub (4303725279/10000000000) (6664143261/10000000000) (isub (21095156783/10000000000) (22508844493/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (660975841/1000000000)^2 ≤ PRe 4 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (4303725279/10000000000)^2 ≤ PIm 4 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 4 σ t (1/2) (17/32) (23/32) (4194305/8388608) (660975841/1000000000) (4303725279/10000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp4.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx2 (σ t : ℝ) (h1 : (17/32) ≤ σ) (h2 : σ ≤ (9/16)) (h3 : (11/16) ≤ t) (h4 : t ≤ (23/32)) : ZC σ t := by
  refine ⟨4, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (11/16) ≤ t ∧ t ≤ (23/32) := ⟨h3, h4⟩
  have hM : (-15/32) ≤ σ - 1 ∧ σ - 1 ≤ (-7/16) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2840079/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (1451135/2097152) := rpow_mid 2 (by norm_num) rp13 rp14 h1 h2
  have hx2 : (499551/1048576) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (522401/1048576) := imul_nn (499551/1048576) (522401/1048576) hT hL2 (by norm_num)
  have hd2 := dtrig _ (499/1024) (11425/1048576) (by norm_num) hx2
  have hc2 : (175688761/200000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (4443500089/5000000000) := cos_encl2 _ (499/1024) (isub (175688761/200000000) (4443500089/5000000000) (imul_nn (2208864217/2500000000) (110449767/125000000) pt12.1 hd2.1 (by norm_num)) (imul_px (-25509409/5000000000) (25509409/5000000000) pt12.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (573238473/1250000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (4778734647/10000000000) := sin_encl2 _ (499/1024) (iadd (573238473/1250000000) (4778734647/10000000000) (imul_nn (4682182243/10000000000) (1170615047/2500000000) pt12.2 hd2.1 (by norm_num)) (imul_px (-96274459/10000000000) (96274459/10000000000) pt12.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (5948185451/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (1229881001/2000000000) := imul_nn (5948185451/10000000000) (1229881001/2000000000) hp2 hc2 (by norm_num)
  have hi2 : (310524473/1000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (3306669761/10000000000) := imul_nn (310524473/1000000000) (3306669761/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (15948185451/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (3229881001/2000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (310524473/1000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (3306669761/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9043553/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9359429/16777216) := rpow_mid 3 (by norm_num) rp16 rp17 h1 h2
  have hx3 : (791983/1048576) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (827985/1048576) := imul_nn (791983/1048576) (827985/1048576) hT hL3 (by norm_num)
  have hd3 := dtrig _ (791/1024) (18001/1048576) (by norm_num) hx3
  have hc3 : (3520544533/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (728176263/1000000000) := cos_encl2 _ (791/1024) (isub (3520544533/5000000000) (728176263/1000000000) (imul_nn (3580449087/5000000000) (3580976761/5000000000) pt15.1 hd3.1 (by norm_num)) (imul_px (-29952277/2500000000) (29952277/2500000000) pt15.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (6855020323/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (7101948533/10000000000) := sin_encl2 _ (791/1024) (iadd (6855020323/10000000000) (7101948533/10000000000) (imul_nn (3488985117/5000000000) (3489499311/5000000000) pt15.2 hd3.1 (by norm_num)) (imul_px (-122949911/10000000000) (122949911/10000000000) pt15.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (1897706453/5000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (101556093/250000000) := imul_nn (1897706453/5000000000) (101556093/250000000) hp3 hc3 (by norm_num)
  have hi3 : (3695114827/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (79238633/200000000) := imul_nn (3695114827/10000000000) (79238633/200000000) hp3 hs3 (by norm_num)
  have hS3 : (19743598357/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (808465949/400000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (6800359557/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (7268601411/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (7692385/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (8032961/16777216) := rpow_mid 4 (by norm_num) rp19 rp20 h1 h2
  have hx4 : (999103/1048576) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1044801/1048576) := imul_nn (999103/1048576) (1044801/1048576) hT hL4 (by norm_num)
  have hd4 := dtrig _ (499/512) (22849/1048576) (by norm_num) hx4
  have hc4 : (2716633813/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (1159045191/2000000000) := cos_encl2 _ (499/512) (isub (2716633813/5000000000) (1159045191/2000000000) (imul_nn (5613580263/10000000000) (2807456659/5000000000) pt18.1 hd4.1 (by norm_num)) (imul_px (-180312637/10000000000) (180312637/10000000000) pt18.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (8150509841/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (4198588991/5000000000) := sin_encl2 _ (499/512) (iadd (8150509841/10000000000) (4198588991/5000000000) (imul_nn (1654572327/2000000000) (2068706547/2500000000) pt18.2 hd4.1 (by norm_num)) (imul_px (-61175897/5000000000) (61175897/5000000000) pt18.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (622790849/2500000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (2774764543/10000000000) := imul_nn (622790849/2500000000) (2774764543/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (3737024047/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (4020583823/10000000000) := imul_nn (3737024047/10000000000) (4020583823/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (22234761753/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (5746603317/2500000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (2634345901/2500000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (5644592617/5000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have e1 := imul_py (-538744061/500000000) (-4863854133/5000000000) hM hS4 (by norm_num)
  have e2 := imul_nn (7244451227/10000000000) (8114101887/10000000000) hT hI4 (by norm_num)
  have e3 := icmul (622790849/625000000) (2774764543/2500000000) (((4:ℕ)):ℝ) (by positivity) hr4 (by norm_num)
  have hPR : (6434223591/10000000000) ≤ PRe 4 σ t ∧ PRe 4 σ t ≤ (9485451793/10000000000) := iadd (6434223591/10000000000) (9485451793/10000000000) (iadd (-3530429993/10000000000) (-1613606379/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (3057279741/2000000000) (16521484537/10000000000) hT hS4 (by norm_num)
  have f2 := imul_py (-5291805579/10000000000) (-2305052663/5000000000) hM hI4 (by norm_num)
  have f3 := icmul (3737024047/2500000000) (4020583823/2500000000) (((4:ℕ)):ℝ) (by positivity) hi4 (by norm_num)
  have hPI : (3814168739/10000000000) ≤ PIm 4 σ t ∧ PIm 4 σ t ≤ (858149241/1250000000) := isub (3814168739/10000000000) (858149241/1250000000) (isub (19896504031/10000000000) (5453322529/2500000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (6434223591/10000000000)^2 ≤ PRe 4 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (3814168739/10000000000)^2 ≤ PIm 4 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 4 σ t (17/32) (9/16) (23/32) (8032961/16777216) (6434223591/10000000000) (3814168739/10000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp4.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx3 (σ t : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (17/32)) (h3 : (23/32) ≤ t) (h4 : t ≤ (47/64)) : ZC σ t := by
  refine ⟨5, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (23/32) ≤ t ∧ t ≤ (47/64) := ⟨h3, h4⟩
  have hM : (-1/2) ≤ σ - 1 ∧ σ - 1 ≤ (-15/32) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11609075/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5931643/8388608) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2 : (521987/1048576) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (533757/1048576) := imul_nn (521987/1048576) (533757/1048576) hT hL2 (by norm_num)
  have hd2 := dtrig _ (1031/2048) (5885/1048576) (by norm_num) hx2
  have hc2 : (4366087239/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (4393231557/5000000000) := cos_encl2 _ (1031/2048) (isub (4366087239/5000000000) (4393231557/5000000000) (imul_nn (4379624909/5000000000) (4379693887/5000000000) pt21.1 hd2.1 (by norm_num)) (imul_px (-1353767/500000000) (1353767/500000000) pt21.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (2387492943/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (152293243/312500000) := sin_encl2 _ (1031/2048) (iadd (2387492943/5000000000) (152293243/312500000) (imul_nn (4824146841/10000000000) (4824222821/10000000000) pt21.2 hd2.1 (by norm_num)) (imul_px (-9832191/2000000000) (9832191/2000000000) pt21.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (604226997/1000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (1553242279/2500000000) := imul_nn (604226997/1000000000) (1553242279/2500000000) hp2 hc2 (by norm_num)
  have hi2 : (3304074363/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (430750441/1250000000) := imul_nn (3304074363/10000000000) (430750441/1250000000) hp2 hs2 (by norm_num)
  have hS2 : (1604226997/1000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (4053242279/2500000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (3304074363/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (430750441/1250000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (146241/262144) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9686333/16777216) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3 : (51749/65536) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (52891/65536) := imul_nn (51749/65536) (52891/65536) hT hL3 (by norm_num)
  have hd3 := dtrig _ (1635/2048) (571/65536) (by norm_num) hx3
  have hc3 : (1729075277/2500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (3520683717/5000000000) := cos_encl2 _ (1635/2048) (isub (1729075277/2500000000) (3520683717/5000000000) (imul_nn (6978701823/10000000000) (6978966719/10000000000) pt22.1 hd3.1 (by norm_num)) (imul_px (-12480143/2000000000) (12480143/2000000000) pt22.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (1775226661/2500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (7222790731/10000000000) := sin_encl2 _ (1635/2048) (iadd (1775226661/2500000000) (7222790731/10000000000) (imul_nn (3580856383/5000000000) (7161984609/10000000000) pt22.2 hd3.1 (by norm_num)) (imul_px (-30403061/5000000000) (30403061/5000000000) pt22.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (771672661/2000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (406533657/1000000000) := imul_nn (771672661/2000000000) (406533657/1000000000) hp3 hc3 (by norm_num)
  have hi3 : (3961348299/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (417008139/1000000000) := imul_nn (3961348299/10000000000) (417008139/1000000000) hp3 hs3 (by norm_num)
  have hS3 : (796025331/400000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (10139152843/5000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (3632711331/5000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (3808042459/5000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (2008239/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (4194305/8388608) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4 : (16325/16384) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (16683/16384) := imul_nn (16325/16384) (16683/16384) hT hL4 (by norm_num)
  have hd4 := dtrig _ (2063/2048) (179/16384) (by norm_num) hx4
  have hc4 : (1049713139/2000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (2716805281/5000000000) := cos_encl2 _ (2063/2048) (isub (1049713139/2000000000) (2716805281/5000000000) (imul_nn (2670464371/5000000000) (1068249503/2000000000) pt23.1 hd4.1 (by norm_num)) (imul_px (-92363047/10000000000) (92363047/10000000000) pt23.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (2098799369/2500000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (2128102853/2500000000) := sin_encl2 _ (2063/2048) (iadd (2098799369/2500000000) (2128102853/2500000000) (imul_nn (845355217/1000000000) (4227028359/5000000000) pt23.2 hd4.1 (by norm_num)) (imul_px (-29177347/5000000000) (29177347/5000000000) pt23.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (2513021069/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (2716805929/10000000000) := imul_nn (2513021069/10000000000) (2716805929/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (80392661/200000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (4256206721/10000000000) := imul_nn (80392661/200000000) (4256206721/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (2801706793/1250000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (4599022323/2000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (352657991/312500000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (11872291639/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (3567483/8388608) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3751501/8388608) := rpow_mid 5 (by norm_num) rp25 rp26 h1 h2
  have hx5 : (1212975/1048576) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1239505/1048576) := imul_nn (1212975/1048576) (1239505/1048576) hT hL5 (by norm_num)
  have hd5 := dtrig _ (2395/2048) (13265/1048576) (by norm_num) hx5
  have hc5 : (3789967311/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (4023182893/10000000000) := cos_encl2 _ (2395/2048) (isub (3789967311/10000000000) (4023182893/10000000000) (imul_nn (1953209399/5000000000) (1953365703/5000000000) pt24.1 hd5.1 (by norm_num)) (imul_px (-116451487/10000000000) (116451487/10000000000) pt24.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (1831027201/2000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (9254716723/10000000000) := sin_encl2 _ (2395/2048) (iadd (1831027201/2000000000) (9254716723/10000000000) (imul_nn (9204558071/10000000000) (9205294657/10000000000) pt24.2 hd5.1 (by norm_num)) (imul_px (-24711033/5000000000) (24711033/5000000000) pt24.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (1611786359/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (359844557/2000000000) := imul_nn (1611786359/10000000000) (359844557/2000000000) hp5 hc5 (by norm_num)
  have hi5 : (3893469817/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (4138836747/10000000000) := imul_nn (3893469817/10000000000) (4138836747/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (24025440703/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (15496459/6250000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (15178525529/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (8005564193/5000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have e1 := imul_py (-15496459/12500000) (-11261925329/10000000000) hM hS5 (by norm_num)
  have e2 := imul_nn (10909565223/10000000000) (11758172409/10000000000) hT hI5 (by norm_num)
  have e3 := icmul (1611786359/2000000000) (359844557/400000000) (((5:ℕ)):ℝ) (by positivity) hr5 (by norm_num)
  have hPR : (3285664909/5000000000) ≤ PRe 5 σ t ∧ PRe 5 σ t ≤ (1898472201/2000000000) := iadd (3285664909/5000000000) (1898472201/2000000000) (iadd (-1487601977/10000000000) (12406177/250000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (3453657101/2000000000) (728333573/400000000) hT hS5 (by norm_num)
  have f2 := imul_py (-8005564193/10000000000) (-7114933841/10000000000) hM hI5 (by norm_num)
  have f3 := icmul (3893469817/2000000000) (4138836747/2000000000) (((5:ℕ)):ℝ) (by positivity) hi5 (by norm_num)
  have hPI : (3689035611/10000000000) ≤ PIm 5 σ t ∧ PIm 5 σ t ≤ (6746554433/10000000000) := isub (3689035611/10000000000) (6746554433/10000000000) (isub (12191609673/5000000000) (13106951759/5000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (3285664909/5000000000)^2 ≤ PRe 5 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (3689035611/10000000000)^2 ≤ PIm 5 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 5 σ t (1/2) (17/32) (47/64) (3751501/8388608) (3285664909/5000000000) (3689035611/10000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp5.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx4 (σ t : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (17/32)) (h3 : (47/64) ≤ t) (h4 : t ≤ (3/4)) : ZC σ t := by
  refine ⟨5, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (47/64) ≤ t ∧ t ≤ (3/4) := ⟨h3, h4⟩
  have hM : (-1/2) ≤ σ - 1 ∧ σ - 1 ≤ (-15/32) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11609075/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5931643/8388608) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2 : (133439/262144) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (136385/262144) := imul_nn (133439/262144) (136385/262144) hT hL2 (by norm_num)
  have hd2 := dtrig _ (527/1024) (1473/262144) (by norm_num) hx2
  have hc2 : (8676862251/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (4366158417/5000000000) := cos_encl2 _ (527/1024) (isub (8676862251/10000000000) (4366158417/5000000000) (imul_nn (68004069/78125000) (8704658253/10000000000) pt27.1 hd2.1 (by norm_num)) (imul_px (-27658581/10000000000) (27658581/10000000000) pt27.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (4873298953/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (2485600233/5000000000) := sin_encl2 _ (527/1024) (iadd (4873298953/10000000000) (2485600233/5000000000) (imul_nn (984442171/2000000000) (1230572141/2500000000) pt27.2 hd2.1 (by norm_num)) (imul_px (-24455951/5000000000) (24455951/5000000000) pt27.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (600399641/1000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (1234936381/2000000000) := imul_nn (600399641/1000000000) (1234936381/2000000000) hp2 hc2 (by norm_num)
  have hi2 : (3372102561/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (3515170389/10000000000) := imul_nn (3372102561/10000000000) (3515170389/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (1600399641/1000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (3234936381/2000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (3372102561/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (3515170389/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (146241/262144) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9686333/16777216) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3 : (26437/32768) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (27003/32768) := imul_nn (26437/32768) (27003/32768) hT hL3 (by norm_num)
  have hd3 := dtrig _ (835/1024) (283/32768) (by norm_num) hx3
  have hc3 : (6792425397/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (172960791/250000000) := cos_encl2 _ (835/1024) (isub (6792425397/10000000000) (172960791/250000000) (imul_nn (6855300681/10000000000) (1713889089/2500000000) pt28.1 hd3.1 (by norm_num)) (imul_px (-15718821/2500000000) (15718821/2500000000) pt28.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (3610361527/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (1834852561/2500000000) := sin_encl2 _ (835/1024) (iadd (3610361527/5000000000) (1834852561/2500000000) (imul_nn (7279930893/10000000000) (1456040481/2000000000) pt28.2 hd3.1 (by norm_num)) (imul_px (-59207839/10000000000) (59207839/10000000000) pt28.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (947314341/2500000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (249647471/625000000) := imul_nn (947314341/2500000000) (249647471/625000000) hp3 hc3 (by norm_num)
  have hi3 : (4028189697/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (4237411717/10000000000) := imul_nn (4028189697/10000000000) (4237411717/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (9896626887/5000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (20169041441/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (3700146129/5000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (3876291053/5000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (2008239/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (4194305/8388608) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4 : (1067341/1048576) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1090227/1048576) := imul_nn (1067341/1048576) (1090227/1048576) hT hL4 (by norm_num)
  have hd4 := dtrig _ (2107/2048) (11443/1048576) (by norm_num) hx4
  have hc4 : (5064602407/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (5251887847/10000000000) := cos_encl2 _ (2107/2048) (isub (5064602407/10000000000) (5251887847/10000000000) (imul_nn (2579045773/5000000000) (1289599677/2500000000) pt29.1 hd4.1 (by norm_num)) (imul_px (-93489139/10000000000) (93489139/10000000000) pt29.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (26593897/31250000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (862314329/1000000000) := sin_encl2 _ (2107/2048) (iadd (26593897/31250000) (862314329/1000000000) (imul_nn (1713268021/2000000000) (342674009/400000000) pt29.2 hd4.1 (by norm_num)) (imul_px (-11258613/2000000000) (11258613/2000000000) pt29.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (2424939173/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (52518891/200000000) := imul_nn (2424939173/10000000000) (52518891/200000000) hp4 hc4 (by norm_num)
  have hi4 : (4074623193/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (4311572673/10000000000) := imul_nn (4074623193/10000000000) (4311572673/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (22218192947/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (22794985991/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (11474915451/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (12064154779/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (3567483/8388608) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3751501/8388608) := rpow_mid 5 (by norm_num) rp25 rp26 h1 h2
  have hx5 : (619495/524288) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (632857/524288) := imul_nn (619495/524288) (632857/524288) hT hL5 (by norm_num)
  have hd5 := dtrig _ (1223/1024) (6681/524288) (by norm_num) hx5
  have hc5 : (3557505663/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (3794816677/10000000000) := cos_encl2 _ (1223/1024) (isub (3557505663/10000000000) (3794816677/10000000000) (imul_nn (1838005963/5000000000) (1838155207/5000000000) pt30.1 hd5.1 (by norm_num)) (imul_px (-118506263/10000000000) (118506263/10000000000) pt30.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (462605751/500000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (1168320563/1250000000) := sin_encl2 _ (1223/1024) (iadd (462605751/500000000) (1168320563/1250000000) (imul_nn (929896223/1000000000) (4649858647/5000000000) pt30.2 hd5.1 (by norm_num)) (imul_px (-4684721/1000000000) (4684721/1000000000) pt30.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (1512925741/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (1697094269/10000000000) := imul_nn (1512925741/10000000000) (1697094269/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (3934712773/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (4179912339/10000000000) := imul_nn (3934712773/10000000000) (4179912339/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (741597459/312500000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (1224604013/500000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (240775441/156250000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (8122033559/5000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have e1 := imul_py (-1224604013/1000000000) (-2224792377/2000000000) hM hS5 (by norm_num)
  have e2 := imul_nn (11316445727/10000000000) (12183050339/10000000000) hT hI5 (by norm_num)
  have e3 := icmul (1512925741/2000000000) (1697094269/2000000000) (((5:ℕ)):ℝ) (by positivity) hr5 (by norm_num)
  have hPR : (3317517151/5000000000) ≤ PRe 5 σ t ∧ PRe 5 σ t ≤ (9544559799/10000000000) := iadd (3317517151/5000000000) (9544559799/10000000000) (iadd (-929594403/10000000000) (529544227/5000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (8713770143/5000000000) (3673812039/2000000000) hT hS5 (by norm_num)
  have f2 := imul_py (-8122033559/10000000000) (-722326323/1000000000) hM hI5 (by norm_num)
  have f3 := icmul (3934712773/2000000000) (4179912339/2000000000) (((5:ℕ)):ℝ) (by positivity) hi5 (by norm_num)
  have hPI : (3751241821/10000000000) ≤ PIm 5 σ t ∧ PIm 5 σ t ≤ (6817529889/10000000000) := isub (3751241821/10000000000) (6817529889/10000000000) (isub (6162700879/2500000000) (13245546877/5000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (3317517151/5000000000)^2 ≤ PRe 5 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (3751241821/10000000000)^2 ≤ PIm 5 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 5 σ t (1/2) (17/32) (3/4) (3751501/8388608) (3317517151/5000000000) (3751241821/10000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp5.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx5 (σ t : ℝ) (h1 : (17/32) ≤ σ) (h2 : σ ≤ (9/16)) (h3 : (23/32) ≤ t) (h4 : t ≤ (3/4)) : ZC σ t := by
  refine ⟨4, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (23/32) ≤ t ∧ t ≤ (3/4) := ⟨h3, h4⟩
  have hM : (-15/32) ≤ σ - 1 ∧ σ - 1 ≤ (-7/16) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2840079/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (1451135/2097152) := rpow_mid 2 (by norm_num) rp13 rp14 h1 h2
  have hx2 : (260947/524288) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (272557/524288) := imul_nn (260947/524288) (272557/524288) hT hL2 (by norm_num)
  have hd2 := dtrig _ (521/1024) (5805/524288) (by norm_num) hx2
  have hc2 : (1084860021/1250000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (1098410613/1250000000) := cos_encl2 _ (521/1024) (isub (1084860021/1250000000) (1098410613/1250000000) (imul_nn (4366407437/5000000000) (4366675099/5000000000) pt31.1 hd2.1 (by norm_num)) (imul_px (-26967353/5000000000) (26967353/5000000000) pt31.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (4774204873/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (4967897543/10000000000) := sin_encl2 _ (521/1024) (iadd (4774204873/10000000000) (4967897543/10000000000) (imul_nn (2435450957/5000000000) (2435600251/5000000000) pt31.2 hd2.1 (by norm_num)) (imul_px (-96697041/10000000000) (96697041/10000000000) pt31.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (367294331/625000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (6080406513/10000000000) := imul_nn (367294331/625000000) (6080406513/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (1616372943/5000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (343756199/1000000000) := imul_nn (1616372943/5000000000) (343756199/1000000000) hp2 hs2 (by norm_num)
  have hS2 : (992294331/625000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (16080406513/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (1616372943/5000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (343756199/1000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9043553/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9359429/16777216) := rpow_mid 3 (by norm_num) rp16 rp17 h1 h2
  have hx3 : (51729/65536) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (53999/65536) := imul_nn (51729/65536) (53999/65536) hT hL3 (by norm_num)
  have hd3 := dtrig _ (413/512) (1135/65536) (by norm_num) hx3
  have hc3 : (679320377/1000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (7044312351/10000000000) := cos_encl2 _ (413/512) (isub (679320377/1000000000) (7044312351/10000000000) (imul_nn (6918239221/10000000000) (69192769/100000000) pt32.1 hd3.1 (by norm_num)) (imul_px (-125035451/10000000000) (125035451/10000000000) pt32.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (7098752293/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (3669750569/5000000000) := sin_encl2 _ (413/512) (iadd (7098752293/10000000000) (3669750569/5000000000) (imul_nn (7218585351/10000000000) (90245851/125000000) pt32.2 hd3.1 (by norm_num)) (imul_px (-59916529/5000000000) (59916529/5000000000) pt32.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (3661793371/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (245611151/625000000) := imul_nn (3661793371/10000000000) (245611151/625000000) hp3 hc3 (by norm_num)
  have hi3 : (3826495563/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (2047227019/5000000000) := imul_nn (3826495563/10000000000) (2047227019/5000000000) hp3 hs3 (by norm_num)
  have hS3 : (19538502667/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (20010184929/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (7059241449/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (1883004007/2500000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (7692385/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (8032961/16777216) := rpow_mid 4 (by norm_num) rp19 rp20 h1 h2
  have hx4 : (16325/16384) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (17035/16384) := imul_nn (16325/16384) (17035/16384) hT hL4 (by norm_num)
  have hd4 := dtrig _ (2085/2048) (355/16384) (by norm_num) hx4
  have hc4 : (2532241443/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (5434536751/10000000000) := cos_encl2 _ (2085/2048) (isub (2532241443/5000000000) (5434536751/10000000000) (imul_nn (5248893611/10000000000) (2625063013/5000000000) pt33.1 hd4.1 (by norm_num)) (imul_px (-7376429/400000000) (7376429/400000000) pt33.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (8395189663/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (862470153/1000000000) := sin_encl2 _ (2085/2048) (iadd (8395189663/10000000000) (862470153/1000000000) (imul_nn (8508946667/10000000000) (4255472263/5000000000) pt33.2 hd4.1 (by norm_num)) (imul_px (-28439251/2500000000) (28439251/2500000000) pt33.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (2322074901/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (650516477/2500000000) := imul_nn (2322074901/10000000000) (650516477/2500000000) hp4 hc4 (by norm_num)
  have hi4 : (962302551/2500000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (825904501/2000000000) := imul_nn (962302551/2500000000) (825904501/2000000000) hp4 hs4 (by norm_num)
  have hS4 : (683143049/312500000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (22612250837/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (10908451653/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (11661538533/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have e1 := imul_py (-529974629/500000000) (-4782001343/5000000000) hM hS4 (by norm_num)
  have e2 := imul_nn (62723597/80000000) (87461539/100000000) hT hI4 (by norm_num)
  have e3 := icmul (2322074901/2500000000) (650516477/625000000) (((4:ℕ)):ℝ) (by positivity) hr4 (by norm_num)
  have hPR : (6529256649/10000000000) ≤ PRe 4 σ t ∧ PRe 4 σ t ≤ (4795207423/5000000000) := iadd (6529256649/10000000000) (4795207423/5000000000) (iadd (-551808591/2000000000) (-408924393/5000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (15712290127/10000000000) (529974629/312500000) hT hS4 (by norm_num)
  have f2 := imul_py (-1366586547/2500000000) (-2386223799/5000000000) hM hI4 (by norm_num)
  have f3 := icmul (962302551/625000000) (825904501/500000000) (((4:ℕ)):ℝ) (by positivity) hi4 (by norm_num)
  have hPI : (793329541/2000000000) ≤ PIm 4 σ t ∧ PIm 4 σ t ≤ (14057387/20000000) := isub (793329541/2000000000) (14057387/20000000) (isub (819389509/400000000) (5606383579/2500000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (6529256649/10000000000)^2 ≤ PRe 4 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (793329541/2000000000)^2 ≤ PIm 4 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 4 σ t (17/32) (9/16) (3/4) (8032961/16777216) (6529256649/10000000000) (793329541/2000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp4.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx6 (σ t : ℝ) (h1 : (9/16) ≤ σ) (h2 : σ ≤ (5/8)) (h3 : (11/16) ≤ t) (h4 : t ≤ (23/32)) : ZC σ t := by
  refine ⟨4, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (11/16) ≤ t ∧ t ≤ (23/32) := ⟨h3, h4⟩
  have hM : (-7/16) ≤ σ - 1 ∧ σ - 1 ≤ (-3/8) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2719669/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11360321/16777216) := rpow_mid 2 (by norm_num) rp34 rp35 h1 h2
  have hx2 : (499551/1048576) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (522401/1048576) := imul_nn (499551/1048576) (522401/1048576) hT hL2 (by norm_num)
  have hd2 := dtrig _ (499/1024) (11425/1048576) (by norm_num) hx2
  have hc2 : (175688761/200000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (4443500089/5000000000) := cos_encl2 _ (499/1024) (isub (175688761/200000000) (4443500089/5000000000) (imul_nn (2208864217/2500000000) (110449767/125000000) pt12.1 hd2.1 (by norm_num)) (imul_px (-25509409/5000000000) (25509409/5000000000) pt12.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (573238473/1250000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (4778734647/10000000000) := sin_encl2 _ (499/1024) (iadd (573238473/1250000000) (4778734647/10000000000) (imul_nn (4682182243/10000000000) (1170615047/2500000000) pt12.2 hd2.1 (by norm_num)) (imul_px (-96274459/10000000000) (96274459/10000000000) pt12.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (569600197/1000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (1504408937/2500000000) := imul_nn (569600197/1000000000) (1504408937/2500000000) hp2 hc2 (by norm_num)
  have hi2 : (2903899/9765625) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (1617907273/5000000000) := imul_nn (2903899/9765625) (1617907273/5000000000) hp2 hs2 (by norm_num)
  have hS2 : (1569600197/1000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (4004408937/2500000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (2903899/9765625) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (1617907273/5000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (8443431/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4521779/8388608) := rpow_mid 3 (by norm_num) rp36 rp37 h1 h2
  have hx3 : (791983/1048576) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (827985/1048576) := imul_nn (791983/1048576) (827985/1048576) hT hL3 (by norm_num)
  have hd3 := dtrig _ (791/1024) (18001/1048576) (by norm_num) hx3
  have hc3 : (3520544533/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (728176263/1000000000) := cos_encl2 _ (791/1024) (isub (3520544533/5000000000) (728176263/1000000000) (imul_nn (3580449087/5000000000) (3580976761/5000000000) pt15.1 hd3.1 (by norm_num)) (imul_px (-29952277/2500000000) (29952277/2500000000) pt15.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (6855020323/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (7101948533/10000000000) := sin_encl2 _ (791/1024) (iadd (6855020323/10000000000) (7101948533/10000000000) (imul_nn (3488985117/5000000000) (3489499311/5000000000) pt15.2 hd3.1 (by norm_num)) (imul_px (-122949911/10000000000) (122949911/10000000000) pt15.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (1771776369/5000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (3925147217/10000000000) := imul_nn (1771776369/5000000000) (3925147217/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (862477587/2500000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (153128823/400000000) := imul_nn (862477587/2500000000) (153128823/400000000) hp3 hs3 (by norm_num)
  have hS3 : (4809888677/2500000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (3988556593/2000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (1605875731/2500000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (7064035121/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (1763487/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (3846195/8388608) := rpow_mid 4 (by norm_num) rp38 rp39 h1 h2
  have hx4 : (999103/1048576) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1044801/1048576) := imul_nn (999103/1048576) (1044801/1048576) hT hL4 (by norm_num)
  have hd4 := dtrig _ (499/512) (22849/1048576) (by norm_num) hx4
  have hc4 : (2716633813/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (1159045191/2000000000) := cos_encl2 _ (499/512) (isub (2716633813/5000000000) (1159045191/2000000000) (imul_nn (5613580263/10000000000) (2807456659/5000000000) pt18.1 hd4.1 (by norm_num)) (imul_px (-180312637/10000000000) (180312637/10000000000) pt18.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (8150509841/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (4198588991/5000000000) := sin_encl2 _ (499/512) (iadd (8150509841/10000000000) (4198588991/5000000000) (imul_nn (1654572327/2000000000) (2068706547/2500000000) pt18.2 hd4.1 (by norm_num)) (imul_px (-61175897/5000000000) (61175897/5000000000) pt18.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (1142203429/5000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (166070231/625000000) := imul_nn (1142203429/5000000000) (166070231/625000000) hp4 hc4 (by norm_num)
  have hi4 : (3426866089/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (962531089/2500000000) := imul_nn (3426866089/10000000000) (962531089/2500000000) hp4 hs4 (by norm_num)
  have hS4 : (10761980783/5000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (22599906661/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (9850369013/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (10914159477/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have e1 := imul_py (-1977491833/2000000000) (-8071485587/10000000000) hM hS4 (by norm_num)
  have e2 := imul_nn (846516087/1250000000) (62756417/80000000) hT hI4 (by norm_num)
  have e3 := icmul (1142203429/1250000000) (166070231/156250000) (((4:ℕ)):ℝ) (by positivity) hr4 (by norm_num)
  have hPR : (6022296963/10000000000) ≤ PRe 4 σ t ∧ PRe 4 σ t ≤ (5200780661/5000000000) := iadd (6022296963/10000000000) (5200780661/5000000000) (iadd (-3115330469/10000000000) (-113466731/5000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (1849715447/1250000000) (16243682913/10000000000) hT hS4 (by norm_num)
  have f2 := imul_py (-1193736193/2500000000) (-3693888379/10000000000) hM hI4 (by norm_num)
  have f3 := icmul (3426866089/2500000000) (962531089/625000000) (((4:ℕ)):ℝ) (by positivity) hi4 (by norm_num)
  have hPI : (3091114531/10000000000) ≤ PIm 4 σ t ∧ PIm 4 σ t ≤ (7311163329/10000000000) := isub (3091114531/10000000000) (7311163329/10000000000) (isub (3698322391/2000000000) (4203725537/2000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (6022296963/10000000000)^2 ≤ PRe 4 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (3091114531/10000000000)^2 ≤ PIm 4 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 4 σ t (9/16) (5/8) (23/32) (3846195/8388608) (6022296963/10000000000) (3091114531/10000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp4.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx7 (σ t : ℝ) (h1 : (9/16) ≤ σ) (h2 : σ ≤ (5/8)) (h3 : (23/32) ≤ t) (h4 : t ≤ (3/4)) : ZC σ t := by
  refine ⟨4, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (23/32) ≤ t ∧ t ≤ (3/4) := ⟨h3, h4⟩
  have hM : (-7/16) ≤ σ - 1 ∧ σ - 1 ≤ (-3/8) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2719669/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11360321/16777216) := rpow_mid 2 (by norm_num) rp34 rp35 h1 h2
  have hx2 : (260947/524288) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (272557/524288) := imul_nn (260947/524288) (272557/524288) hT hL2 (by norm_num)
  have hd2 := dtrig _ (521/1024) (5805/524288) (by norm_num) hx2
  have hc2 : (1084860021/1250000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (1098410613/1250000000) := cos_encl2 _ (521/1024) (isub (1084860021/1250000000) (1098410613/1250000000) (imul_nn (4366407437/5000000000) (4366675099/5000000000) pt31.1 hd2.1 (by norm_num)) (imul_px (-26967353/5000000000) (26967353/5000000000) pt31.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (4774204873/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (4967897543/10000000000) := sin_encl2 _ (521/1024) (iadd (4774204873/10000000000) (4967897543/10000000000) (imul_nn (2435450957/5000000000) (2435600251/5000000000) pt31.2 hd2.1 (by norm_num)) (imul_px (-96697041/10000000000) (96697041/10000000000) pt31.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (703444521/1250000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (2975057877/5000000000) := imul_nn (703444521/1250000000) (2975057877/5000000000) hp2 hc2 (by norm_num)
  have hi2 : (1547844051/5000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (168195101/500000000) := imul_nn (1547844051/5000000000) (168195101/500000000) hp2 hs2 (by norm_num)
  have hS2 : (1953444521/1250000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (7975057877/5000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (1547844051/5000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (168195101/500000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (8443431/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4521779/8388608) := rpow_mid 3 (by norm_num) rp36 rp37 h1 h2
  have hx3 : (51729/65536) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (53999/65536) := imul_nn (51729/65536) (53999/65536) hT hL3 (by norm_num)
  have hd3 := dtrig _ (413/512) (1135/65536) (by norm_num) hx3
  have hc3 : (679320377/1000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (7044312351/10000000000) := cos_encl2 _ (413/512) (isub (679320377/1000000000) (7044312351/10000000000) (imul_nn (6918239221/10000000000) (69192769/100000000) pt32.1 hd3.1 (by norm_num)) (imul_px (-125035451/10000000000) (125035451/10000000000) pt32.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (7098752293/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (3669750569/5000000000) := sin_encl2 _ (413/512) (iadd (7098752293/10000000000) (3669750569/5000000000) (imul_nn (7218585351/10000000000) (90245851/125000000) pt32.2 hd3.1 (by norm_num)) (imul_px (-59916529/5000000000) (59916529/5000000000) pt32.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (3418800073/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (3797152479/10000000000) := imul_nn (3418800073/10000000000) (3797152479/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (3572572777/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (3956270471/10000000000) := imul_nn (3572572777/10000000000) (3956270471/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (19046356241/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (19747268233/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (6668260879/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (7320172491/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (1763487/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (3846195/8388608) := rpow_mid 4 (by norm_num) rp38 rp39 h1 h2
  have hx4 : (16325/16384) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (17035/16384) := imul_nn (16325/16384) (17035/16384) hT hL4 (by norm_num)
  have hd4 := dtrig _ (2085/2048) (355/16384) (by norm_num) hx4
  have hc4 : (2532241443/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (5434536751/10000000000) := cos_encl2 _ (2085/2048) (isub (2532241443/5000000000) (5434536751/10000000000) (imul_nn (5248893611/10000000000) (2625063013/5000000000) pt33.1 hd4.1 (by norm_num)) (imul_px (-7376429/400000000) (7376429/400000000) pt33.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (8395189663/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (862470153/1000000000) := sin_encl2 _ (2085/2048) (iadd (8395189663/10000000000) (862470153/1000000000) (imul_nn (8508946667/10000000000) (4255472263/5000000000) pt33.2 hd4.1 (by norm_num)) (imul_px (-28439251/2500000000) (28439251/2500000000) pt33.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (532338007/2500000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (77867091/312500000) := imul_nn (532338007/2500000000) (77867091/312500000) hp4 hc4 (by norm_num)
  have hi4 : (3529741247/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (3954444397/10000000000) := imul_nn (3529741247/10000000000) (3954444397/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (21175708269/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (4447803029/2000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (5099001063/5000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (1409327111/1250000000) := SI_step 3 hI3 hi4 (by norm_num)
  have e1 := imul_py (-4864784563/5000000000) (-39704453/50000000) hM hS4 (by norm_num)
  have e2 := imul_nn (1832453507/2500000000) (4227981333/5000000000) hT hI4 (by norm_num)
  have e3 := icmul (532338007/625000000) (77867091/78125000) (((4:ℕ)):ℝ) (by positivity) hr4 (by norm_num)
  have hPR : (3058826507/5000000000) ≤ PRe 4 σ t ∧ PRe 4 σ t ≤ (5241029857/5000000000) := iadd (3058826507/5000000000) (5241029857/5000000000) (iadd (-1199877549/5000000000) (257536033/5000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (7610020159/5000000000) (16679261359/10000000000) hT hS4 (by norm_num)
  have f2 := imul_py (-4932644889/10000000000) (-3824250797/10000000000) hM hI4 (by norm_num)
  have f3 := icmul (3529741247/2500000000) (3954444397/2500000000) (((4:ℕ)):ℝ) (by positivity) hi4 (by norm_num)
  have hPI : (3226513527/10000000000) ≤ PIm 4 σ t ∧ PIm 4 σ t ≤ (374647063/500000000) := isub (3226513527/10000000000) (374647063/500000000) (isub (3808858223/2000000000) (2701488281/1250000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (3058826507/5000000000)^2 ≤ PRe 4 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (3226513527/10000000000)^2 ≤ PIm 4 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 4 σ t (9/16) (5/8) (3/4) (3846195/8388608) (3058826507/5000000000) (3226513527/10000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp4.2 hdR hdI (by norm_num)

theorem cover (σ t : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (5/8)) (h3 : (11/16) ≤ t) (h4 : t ≤ (3/4)) : ZC σ t := by
  rcases le_total σ (9/16) with g1 | g1
  · 
    rcases le_total t (23/32) with g2 | g2
    · 
      rcases le_total σ (17/32) with g3 | g3
      · 
        rcases le_total t (45/64) with g4 | g4
        · 
          exact bx0 σ t h1 g3 h3 g4
        · 
          exact bx1 σ t h1 g3 g4 g2
      · 
        exact bx2 σ t g3 g1 h3 g2
    · 
      rcases le_total σ (17/32) with g5 | g5
      · 
        rcases le_total t (47/64) with g6 | g6
        · 
          exact bx3 σ t h1 g5 g2 g6
        · 
          exact bx4 σ t h1 g5 g6 h4
      · 
        exact bx5 σ t g5 g1 g2 h4
  · 
    rcases le_total t (23/32) with g7 | g7
    · 
      exact bx6 σ t g1 h2 h3 g7
    · 
      exact bx7 σ t g1 h2 g7 h4

theorem zeta_ne_zero_rect (s : ℂ) : (1/2) ≤ s.re → s.re ≤ (5/8) → (11/16) ≤ |s.im| → |s.im| ≤ (3/4) → riemannZeta s ≠ 0 := by
  intro h1 h2 h0 h3
  exact zeta_of_ZC s (by linarith) (by linarith) (cover s.re |s.im| h1 h2 h0 h3)

end RB_T100_c9
end EM

#print axioms EM.RB_T100_c9.zeta_ne_zero_rect
