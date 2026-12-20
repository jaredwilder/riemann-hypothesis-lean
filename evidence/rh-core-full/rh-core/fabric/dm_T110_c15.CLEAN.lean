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

namespace RB_T110_c15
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

theorem pt0 : ((8244523539/10000000000) ≤ Real.cos (77/128) ∧ Real.cos (77/128) ≤ (412226177/500000000)) ∧ ((1131862741/2000000000) ≤ Real.sin (77/128) ∧ Real.sin (77/128) ≤ (2829656853/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp1 : (5867745/8388608) ≤ (((2:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 2 (by norm_num) (33/64) 33 64 (5867745/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp2 : (((2:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (5931643/8388608) :=
  rpow_hi 2 (by norm_num) (1/2) 32 64 (5931643/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt3 : ((5787401997/10000000000) ≤ Real.cos (1953/2048) ∧ Real.cos (1953/2048) ≤ (2893700999/5000000000)) ∧ ((8155119749/10000000000) ≤ Real.sin (1953/2048) ∧ Real.sin (1953/2048) ≤ (32620479/40000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp4 : (9521473/16777216) ≤ (((3:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 3 (by norm_num) (33/64) 33 64 (9521473/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp5 : (((3:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (9686333/16777216) :=
  rpow_hi 3 (by norm_num) (1/2) 32 64 (9686333/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt6 : ((3594433677/10000000000) ≤ Real.cos (77/64) ∧ Real.cos (77/64) ≤ (1797216839/5000000000)) ∧ ((9331669011/10000000000) ≤ Real.sin (77/64) ∧ Real.sin (77/64) ≤ (2332917253/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp7 : (8208855/16777216) ≤ (((4:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 4 (by norm_num) (33/64) 33 64 (8208855/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp8 : (((4:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (4194305/8388608) :=
  rpow_hi 4 (by norm_num) (1/2) 32 64 (4194305/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt9 : ((345899309/2000000000) ≤ Real.cos (2861/2048) ∧ Real.cos (2861/2048) ≤ (864748273/5000000000)) ∧ ((492465333/500000000) ≤ Real.sin (2861/2048) ∧ Real.sin (2861/2048) ≤ (9849306661/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp10 : (1829167/4194304) ≤ (((5:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 5 (by norm_num) (33/64) 33 64 (1829167/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp11 : (((5:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (3751501/8388608) :=
  rpow_hi 5 (by norm_num) (1/2) 32 64 (3751501/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt12 : ((156199103/10000000000) ≤ Real.cos (3185/2048) ∧ Real.cos (3185/2048) ≤ (2440611/156250000)) ∧ ((9998780017/10000000000) ≤ Real.sin (3185/2048) ∧ Real.sin (3185/2048) ≤ (4999390009/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp13 : (6660173/16777216) ≤ (((6:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 6 (by norm_num) (33/64) 33 64 (6660173/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp14 : (((6:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (856159/2097152) :=
  rpow_hi 6 (by norm_num) (1/2) 32 64 (856159/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp15 : (11609075/16777216) ≤ (((2:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 2 (by norm_num) (17/32) 34 64 (11609075/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp16 : (((2:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (11735495/16777216) :=
  rpow_hi 2 (by norm_num) (33/64) 33 64 (11735495/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp17 : (146241/262144) ≤ (((3:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 3 (by norm_num) (17/32) 34 64 (146241/262144) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp18 : (((3:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (4760739/8388608) :=
  rpow_hi 3 (by norm_num) (33/64) 33 64 (4760739/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp19 : (2008239/4194304) ≤ (((4:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 4 (by norm_num) (17/32) 34 64 (2008239/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp20 : (((4:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (2052215/4194304) :=
  rpow_hi 4 (by norm_num) (33/64) 33 64 (2052215/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp21 : (3567483/8388608) ≤ (((5:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 5 (by norm_num) (17/32) 34 64 (3567483/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp22 : (((5:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (7316673/16777216) :=
  rpow_hi 5 (by norm_num) (33/64) 33 64 (7316673/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt23 : ((4087413789/5000000000) ≤ Real.cos (1257/2048) ∧ Real.cos (1257/2048) ≤ (8174827579/10000000000)) ∧ ((1151906143/2000000000) ≤ Real.sin (1257/2048) ∧ Real.sin (1257/2048) ≤ (1439882679/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt24 : ((5631064367/10000000000) ≤ Real.cos (249/256) ∧ Real.cos (249/256) ≤ (351941523/625000000)) ∧ ((8263843783/10000000000) ≤ Real.sin (249/256) ∧ Real.sin (249/256) ≤ (1032980473/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt25 : ((3370158751/10000000000) ≤ Real.cos (2513/2048) ∧ Real.cos (2513/2048) ≤ (105317461/312500000)) ∧ ((9414989643/10000000000) ≤ Real.sin (2513/2048) ∧ Real.sin (2513/2048) ≤ (2353747411/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt26 : ((727367957/5000000000) ≤ Real.cos (1459/1024) ∧ Real.cos (1459/1024) ≤ (290947183/2000000000)) ∧ ((197872427/200000000) ≤ Real.sin (1459/1024) ∧ Real.sin (1459/1024) ≤ (9893621351/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt27 : ((-151405947/10000000000) ≤ Real.cos (203/128) ∧ Real.cos (203/128) ≤ (-75702973/5000000000)) ∧ ((4999426873/5000000000) ≤ Real.sin (203/128) ∧ Real.sin (203/128) ≤ (9998853747/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt28 : ((-1512769113/10000000000) ≤ Real.cos (441/256) ∧ Real.cos (441/256) ≤ (-189096139/1250000000)) ∧ ((2471228561/2500000000) ≤ Real.sin (441/256) ∧ Real.sin (441/256) ≤ (1976982849/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp29 : (768911/2097152) ≤ (((7:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 7 (by norm_num) (33/64) 33 64 (768911/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp30 : (((7:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (3170597/8388608) :=
  rpow_hi 7 (by norm_num) (1/2) 32 64 (3170597/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt31 : ((-1333772767/5000000000) ≤ Real.cos (1885/1024) ∧ Real.cos (1885/1024) ≤ (-2667545533/10000000000)) ∧ ((9637644983/10000000000) ≤ Real.sin (1885/1024) ∧ Real.sin (1885/1024) ≤ (1204705623/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp32 : (2871005/8388608) ≤ (((8:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 8 (by norm_num) (33/64) 33 64 (2871005/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp33 : (((8:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (1482911/4194304) :=
  rpow_hi 8 (by norm_num) (1/2) 32 64 (1482911/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp34 : (6476299/16777216) ≤ (((6:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 6 (by norm_num) (17/32) 34 64 (6476299/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp35 : (((6:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (3330089/8388608) :=
  rpow_hi 6 (by norm_num) (33/64) 33 64 (3330089/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp36 : (2840079/4194304) ≤ (((2:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 2 (by norm_num) (9/16) 18 32 (2840079/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp37 : (((2:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (1451135/2097152) :=
  rpow_hi 2 (by norm_num) (17/32) 17 32 (1451135/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp38 : (9043553/16777216) ≤ (((3:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 3 (by norm_num) (9/16) 18 32 (9043553/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp39 : (((3:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (9359429/16777216) :=
  rpow_hi 3 (by norm_num) (17/32) 17 32 (9359429/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp40 : (7692385/16777216) ≤ (((4:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 4 (by norm_num) (9/16) 18 32 (7692385/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp41 : (((4:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (8032961/16777216) :=
  rpow_hi 4 (by norm_num) (17/32) 17 32 (8032961/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp42 : (1696247/4194304) ≤ (((5:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 5 (by norm_num) (9/16) 18 32 (1696247/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp43 : (((5:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (7134971/16777216) :=
  rpow_hi 5 (by norm_num) (17/32) 17 32 (7134971/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp44 : (765455/2097152) ≤ (((6:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 6 (by norm_num) (9/16) 18 32 (765455/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp45 : (((6:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (404769/1048576) :=
  rpow_hi 6 (by norm_num) (17/32) 17 32 (404769/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx0 (σ t : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (33/64)) (h3 : (55/64) ≤ t) (h4 : t ≤ (561/640)) : ZC σ t := by
  refine ⟨6, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (55/64) ≤ t ∧ t ≤ (561/640) := ⟨h3, h4⟩
  have hM : (-1/2) ≤ σ - 1 ∧ σ - 1 ≤ (-31/64) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (5867745/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5931643/8388608) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2 : (624467/1048576) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (637101/1048576) := imul_nn (624467/1048576) (637101/1048576) hT hL2 (by norm_num)
  have hd2 := dtrig _ (77/128) (6317/1048576) (by norm_num) hx2
  have hc2 : (8210280183/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (8278617287/10000000000) := cos_encl2 _ (77/128) (isub (8210280183/10000000000) (8278617287/10000000000) (imul_nn (824437393/1000000000) (412226177/500000000) pt0.1 hd2.1 (by norm_num)) (imul_px (-34093747/10000000000) (34093747/10000000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (350596439/625000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (570898169/1000000000) := sin_encl2 _ (77/128) (iadd (350596439/625000000) (570898169/1000000000) (imul_nn (22106293/39062500) (2829656853/5000000000) pt0.2 hd2.1 (by norm_num)) (imul_px (-3104249/625000000) (3104249/625000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (2871503263/5000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (5853867803/10000000000) := imul_nn (2871503263/5000000000) (5853867803/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (1961908819/5000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (4036860619/10000000000) := imul_nn (1961908819/5000000000) (4036860619/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (7871503263/5000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (15853867803/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (1961908819/5000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (4036860619/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9521473/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9686333/16777216) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3 : (989981/1048576) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (1009891/1048576) := imul_nn (989981/1048576) (1009891/1048576) hT hL3 (by norm_num)
  have hd3 := dtrig _ (1953/2048) (9955/1048576) (by norm_num) hx3
  have hc3 : (1427429469/2500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (5864825301/10000000000) := cos_encl2 _ (1953/2048) (isub (1427429469/2500000000) (5864825301/10000000000) (imul_nn (5787141179/10000000000) (2893700999/5000000000) pt3.1 hd3.1 (by norm_num)) (imul_px (-77423303/10000000000) (77423303/10000000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (2024951907/2500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (8210064349/10000000000) := sin_encl2 _ (1953/2048) (iadd (2024951907/2500000000) (8210064349/10000000000) (imul_nn (8154752227/10000000000) (32620479/40000000) pt3.2 hd3.1 (by norm_num)) (imul_px (-54944599/10000000000) (54944599/10000000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (1620201009/5000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (677211891/2000000000) := imul_nn (1620201009/5000000000) (677211891/2000000000) hp3 hc3 (by norm_num)
  have hi3 : (4596835353/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (948016849/2000000000) := imul_nn (4596835353/10000000000) (948016849/2000000000) hp3 hs3 (by norm_num)
  have hS3 : (593231517/312500000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (9619963629/5000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (8520652991/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (274279527/312500000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (8208855/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (4194305/8388608) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4 : (624467/524288) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (637101/524288) := imul_nn (624467/524288) (637101/524288) hT hL4 (by norm_num)
  have hd4 := dtrig _ (77/64) (6317/524288) (by norm_num) hx4
  have hc4 : (870434523/2500000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (1853434179/5000000000) := cos_encl2 _ (77/64) (isub (870434523/2500000000) (1853434179/5000000000) (imul_nn (898543193/2500000000) (1797216839/5000000000) pt6.1 hd4.1 (by norm_num)) (imul_px (-2810867/250000000) (2810867/250000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (9287683333/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (4687488671/5000000000) := sin_encl2 _ (77/64) (iadd (9287683333/10000000000) (4687488671/5000000000) (imul_nn (9330991663/10000000000) (2332917253/2500000000) pt6.2 hd4.1 (by norm_num)) (imul_px (-4330833/1000000000) (4330833/1000000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (425891327/2500000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (1853434621/10000000000) := imul_nn (425891327/2500000000) (1853434621/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (4544332371/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (4687489789/10000000000) := imul_nn (4544332371/10000000000) (4687489789/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (5171743463/2500000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (21093361879/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (6532492681/5000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (13464434653/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (1829167/4194304) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3751501/8388608) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5 : (181287/131072) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (184921/131072) := imul_nn (181287/131072) (184921/131072) hT hL5 (by norm_num)
  have hd5 := dtrig _ (2861/2048) (1817/131072) (by norm_num) hx5
  have hc5 : (398198317/2500000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (933016821/5000000000) := cos_encl2 _ (2861/2048) (isub (398198317/2500000000) (933016821/5000000000) (imul_nn (432332591/2500000000) (864748273/5000000000) pt9.1 hd5.1 (by norm_num)) (imul_px (-17067137/1250000000) (17067137/1250000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (9824384943/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (9873281997/10000000000) := sin_encl2 _ (2861/2048) (iadd (9824384943/10000000000) (9873281997/10000000000) (imul_nn (9848360279/10000000000) (9849306661/10000000000) pt9.2 hd5.1 (by norm_num)) (imul_px (-2996917/1250000000) (2996917/1250000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (347314463/5000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (834515939/10000000000) := imul_nn (347314463/5000000000) (834515939/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (856897389/2000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (2207733827/5000000000) := imul_nn (856897389/2000000000) (2207733827/5000000000) hp5 hs5 (by norm_num)
  have hS5 : (10690801389/5000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (10963938909/5000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (17349472307/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (17879902307/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (6660173/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (856159/2097152) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6 : (1614557/1048576) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (1646883/1048576) := imul_nn (1614557/1048576) (1646883/1048576) hT hL6 (by norm_num)
  have hd6 := dtrig _ (3185/2048) (16163/1048576) (by norm_num) hx6
  have hc6 : (2056971/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (310322679/10000000000) := cos_encl2 _ (3185/2048) (isub (2056971/10000000000) (310322679/10000000000) (imul_nn (78090273/5000000000) (2440611/156250000) pt12.1 hd6.1 (by norm_num)) (imul_px (-6164943/400000000) (6164943/400000000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (9995184477/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (10001187709/10000000000) := sin_encl2 _ (3185/2048) (iadd (9995184477/10000000000) (10001187709/10000000000) (imul_nn (1249699021/1250000000) (4999390009/5000000000) pt12.2 hd6.1 (by norm_num)) (imul_px (-2407691/10000000000) (2407691/10000000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (81657/1000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (25337749/2000000000) := imul_nn (81657/1000000000) (25337749/2000000000) hp6 hc6 (by norm_num)
  have hi6 : (793572161/2000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (2041484563/5000000000) := imul_nn (793572161/2000000000) (2041484563/5000000000) hp6 hs6 (by norm_num)
  have hS6 : (5345604837/2500000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (22054566563/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (2664666639/1250000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (21962871433/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have e1 := imul_py (-5513641641/5000000000) (-10357109371/10000000000) hM hS6 (by norm_num)
  have e2 := imul_nn (18319583143/10000000000) (19251829491/10000000000) hT hI6 (by norm_num)
  have e3 := icmul (244971/500000000) (76013247/1000000000) (((6:ℕ)):ℝ) (by positivity) hr6 (by norm_num)
  have hPR : (7297199281/10000000000) ≤ PRe 6 σ t ∧ PRe 6 σ t ≤ (965485259/1000000000) := iadd (7297199281/10000000000) (965485259/1000000000) (iadd (7292299861/10000000000) (222368003/250000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (18375516627/10000000000) (19332206003/10000000000) hT hS6 (by norm_num)
  have f2 := imul_py (-10981435717/10000000000) (-5162791613/5000000000) hM hI6 (by norm_num)
  have f3 := icmul (2380716483/1000000000) (6124453689/2500000000) (((6:ℕ)):ℝ) (by positivity) hi6 (by norm_num)
  have hPI : (4203285097/10000000000) ≤ PIm 6 σ t ∧ PIm 6 σ t ≤ (650647689/1000000000) := isub (4203285097/10000000000) (650647689/1000000000) (isub (28701099853/10000000000) (757841043/250000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (7297199281/10000000000)^2 ≤ PRe 6 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (4203285097/10000000000)^2 ≤ PIm 6 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 6 σ t (1/2) (33/64) (561/640) (856159/2097152) (7297199281/10000000000) (4203285097/10000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp6.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx1 (σ t : ℝ) (h1 : (33/64) ≤ σ) (h2 : σ ≤ (17/32)) (h3 : (55/64) ≤ t) (h4 : t ≤ (561/640)) : ZC σ t := by
  refine ⟨5, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (55/64) ≤ t ∧ t ≤ (561/640) := ⟨h3, h4⟩
  have hM : (-31/64) ≤ σ - 1 ∧ σ - 1 ≤ (-15/32) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11609075/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11735495/16777216) := rpow_mid 2 (by norm_num) rp15 rp16 h1 h2
  have hx2 : (624467/1048576) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (637101/1048576) := imul_nn (624467/1048576) (637101/1048576) hT hL2 (by norm_num)
  have hd2 := dtrig _ (77/128) (6317/1048576) (by norm_num) hx2
  have hc2 : (8210280183/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (8278617287/10000000000) := cos_encl2 _ (77/128) (isub (8210280183/10000000000) (8278617287/10000000000) (imul_nn (824437393/1000000000) (412226177/500000000) pt0.1 hd2.1 (by norm_num)) (imul_px (-34093747/10000000000) (34093747/10000000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (350596439/625000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (570898169/1000000000) := sin_encl2 _ (77/128) (iadd (350596439/625000000) (570898169/1000000000) (imul_nn (22106293/39062500) (2829656853/5000000000) pt0.2 hd2.1 (by norm_num)) (imul_px (-3104249/625000000) (3104249/625000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (710142839/1250000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (1158162019/2000000000) := imul_nn (710142839/1250000000) (1158162019/2000000000) hp2 hc2 (by norm_num)
  have hi2 : (3881550173/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (249585979/625000000) := imul_nn (3881550173/10000000000) (249585979/625000000) hp2 hs2 (by norm_num)
  have hS2 : (1960142839/1250000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (3158162019/2000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (3881550173/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (249585979/625000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (146241/262144) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4760739/8388608) := rpow_mid 3 (by norm_num) rp17 rp18 h1 h2
  have hx3 : (989981/1048576) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (1009891/1048576) := imul_nn (989981/1048576) (1009891/1048576) hT hL3 (by norm_num)
  have hd3 := dtrig _ (1953/2048) (9955/1048576) (by norm_num) hx3
  have hc3 : (1427429469/2500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (5864825301/10000000000) := cos_encl2 _ (1953/2048) (isub (1427429469/2500000000) (5864825301/10000000000) (imul_nn (5787141179/10000000000) (2893700999/5000000000) pt3.1 hd3.1 (by norm_num)) (imul_px (-77423303/10000000000) (77423303/10000000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (2024951907/2500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (8210064349/10000000000) := sin_encl2 _ (1953/2048) (iadd (2024951907/2500000000) (8210064349/10000000000) (imul_nn (8154752227/10000000000) (32620479/40000000) pt3.2 hd3.1 (by norm_num)) (imul_px (-54944599/10000000000) (54944599/10000000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (1592626289/5000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (832107739/2500000000) := imul_nn (1592626289/5000000000) (832107739/2500000000) hp3 hc3 (by norm_num)
  have hi3 : (4518600339/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (4659411137/10000000000) := imul_nn (4518600339/10000000000) (4659411137/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (1886639529/1000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (19119241051/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (525009407/625000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (8652786801/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (2008239/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (2052215/4194304) := rpow_mid 4 (by norm_num) rp19 rp20 h1 h2
  have hx4 : (624467/524288) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (637101/524288) := imul_nn (624467/524288) (637101/524288) hT hL4 (by norm_num)
  have hd4 := dtrig _ (77/64) (6317/524288) (by norm_num) hx4
  have hc4 : (870434523/2500000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (1853434179/5000000000) := cos_encl2 _ (77/64) (isub (870434523/2500000000) (1853434179/5000000000) (imul_nn (898543193/2500000000) (1797216839/5000000000) pt6.1 hd4.1 (by norm_num)) (imul_px (-2810867/250000000) (2810867/250000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (9287683333/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (4687488671/5000000000) := sin_encl2 _ (77/64) (iadd (9287683333/10000000000) (4687488671/5000000000) (imul_nn (9330991663/10000000000) (2332917253/2500000000) pt6.2 hd4.1 (by norm_num)) (imul_px (-4330833/1000000000) (4330833/1000000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (833530691/5000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (72548779/400000000) := imul_nn (833530691/5000000000) (72548779/400000000) hp4 hc4 (by norm_num)
  have hi4 : (69483697/156250000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (1146761723/2500000000) := imul_nn (69483697/156250000) (1146761723/2500000000) hp4 hs4 (by norm_num)
  have hS4 : (641670521/312500000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (10466480263/5000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (160588839/125000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (13239833693/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (3567483/8388608) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (7316673/16777216) := rpow_mid 5 (by norm_num) rp21 rp22 h1 h2
  have hx5 : (181287/131072) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (184921/131072) := imul_nn (181287/131072) (184921/131072) hT hL5 (by norm_num)
  have hd5 := dtrig _ (2861/2048) (1817/131072) (by norm_num) hx5
  have hc5 : (398198317/2500000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (933016821/5000000000) := cos_encl2 _ (2861/2048) (isub (398198317/2500000000) (933016821/5000000000) (imul_nn (432332591/2500000000) (864748273/5000000000) pt9.1 hd5.1 (by norm_num)) (imul_px (-17067137/1250000000) (17067137/1250000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (9824384943/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (9873281997/10000000000) := sin_encl2 _ (2861/2048) (iadd (9824384943/10000000000) (9873281997/10000000000) (imul_nn (9848360279/10000000000) (9849306661/10000000000) pt9.2 hd5.1 (by norm_num)) (imul_px (-2996917/1250000000) (2996917/1250000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (169344631/2500000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (813791631/10000000000) := imul_nn (169344631/2500000000) (813791631/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (2089043037/5000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (861162851/2000000000) := imul_nn (2089043037/5000000000) (861162851/2000000000) hp5 hs5 (by norm_num)
  have hS5 : (5302708799/2500000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (21746752157/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (8512596597/5000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (4386411987/2500000000) := SI_step 4 hI4 hi5 (by norm_num)
  have e1 := imul_py (-10533583077/10000000000) (-4971289499/5000000000) hM hS5 (by norm_num)
  have e2 := imul_nn (14631025401/10000000000) (1537985703/1000000000) hT hI5 (by norm_num)
  have e3 := icmul (169344631/500000000) (813791631/2000000000) (((5:ℕ)):ℝ) (by positivity) hr5 (by norm_num)
  have hPR : (233885467/312500000) ≤ PRe 5 σ t ∧ PRe 5 σ t ≤ (9506236187/10000000000) := iadd (233885467/312500000) (9506236187/10000000000) (iadd (1024360581/2500000000) (339829877/625000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (2278507687/1250000000) (9531193719/5000000000) hT hS5 (by norm_num)
  have f2 := imul_py (-339946929/400000000) (-7980559309/10000000000) hM hI5 (by norm_num)
  have f3 := icmul (2089043037/1000000000) (861162851/400000000) (((5:ℕ)):ℝ) (by positivity) hi5 (by norm_num)
  have hPI : (467954953/1000000000) ≤ PIm 5 σ t ∧ PIm 5 σ t ≤ (6670630293/10000000000) := isub (467954953/1000000000) (6670630293/10000000000) (isub (5241724161/2000000000) (27561060663/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (233885467/312500000)^2 ≤ PRe 5 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (467954953/1000000000)^2 ≤ PIm 5 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 5 σ t (33/64) (17/32) (561/640) (7316673/16777216) (233885467/312500000) (467954953/1000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp5.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx2 (σ t : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (33/64)) (h3 : (561/640) ≤ t) (h4 : t ≤ (143/160)) : ZC σ t := by
  refine ⟨8, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (561/640) ≤ t ∧ t ≤ (143/160) := ⟨h3, h4⟩
  have hM : (-1/2) ≤ σ - 1 ∧ σ - 1 ≤ (-31/64) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (5867745/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5931643/8388608) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2 : (159275/262144) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (162517/262144) := imul_nn (159275/262144) (162517/262144) hT hL2 (by norm_num)
  have hd2 := dtrig _ (1257/2048) (1621/262144) (by norm_num) hx2
  have hc2 : (63586379/78125000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (8210442353/10000000000) := cos_encl2 _ (1257/2048) (isub (63586379/78125000) (8210442353/10000000000) (imul_nn (4087335643/5000000000) (8174827579/10000000000) pt23.1 hd2.1 (by norm_num)) (imul_px (-17807387/5000000000) (17807387/5000000000) pt23.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (5708870537/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (5810080779/10000000000) := sin_encl2 _ (1257/2048) (iadd (5708870537/10000000000) (5810080779/10000000000) (imul_nn (28797103/50000000) (1439882679/2500000000) pt23.2 hd2.1 (by norm_num)) (imul_px (-50550063/10000000000) (50550063/10000000000) pt23.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (5693186301/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (2902830417/5000000000) := imul_nn (5693186301/10000000000) (2902830417/5000000000) hp2 hc2 (by norm_num)
  have hi2 : (3993296211/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (4108348487/10000000000) := imul_nn (3993296211/10000000000) (4108348487/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (15693186301/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (7902830417/5000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (3993296211/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (4108348487/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9521473/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9686333/16777216) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3 : (1009781/1048576) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (1030027/1048576) := imul_nn (1009781/1048576) (1030027/1048576) hT hL3 (by norm_num)
  have hd3 := dtrig _ (249/256) (10123/1048576) (by norm_num) hx3
  have hc3 : (1387755609/2500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (5710843889/10000000000) := cos_encl2 _ (249/256) (isub (1387755609/2500000000) (5710843889/10000000000) (imul_nn (5630801957/10000000000) (351941523/625000000) pt24.1 hd3.1 (by norm_num)) (imul_px (-79779521/10000000000) (79779521/10000000000) pt24.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (1641819227/2000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (4159103167/5000000000) := sin_encl2 _ (249/256) (iadd (1641819227/2000000000) (4159103167/5000000000) (imul_nn (1652691737/2000000000) (1032980473/1250000000) pt24.2 hd3.1 (by norm_num)) (imul_px (-1087251/200000000) (1087251/200000000) pt24.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (630067709/2000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (3297158219/10000000000) := imul_nn (630067709/2000000000) (3297158219/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (931771841/2000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (1200630017/2500000000) := imul_nn (931771841/2000000000) (1200630017/2500000000) hp3 hs3 (by norm_num)
  have hS3 : (9421762423/5000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (19102819053/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (1081519427/1250000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (1782173711/2000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (8208855/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (4194305/8388608) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4 : (1274125/1048576) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1299187/1048576) := imul_nn (1274125/1048576) (1299187/1048576) hT hL4 (by norm_num)
  have hd4 := dtrig _ (2513/2048) (12531/1048576) (by norm_num) hx4
  have hc4 : (325740433/1000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (3482672519/10000000000) := cos_encl2 _ (2513/2048) (isub (325740433/1000000000) (3482672519/10000000000) (imul_nn (3369918097/10000000000) (105317461/312500000) pt25.1 hd4.1 (by norm_num)) (imul_px (-112513767/10000000000) (112513767/10000000000) pt25.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (4687021143/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (9455264703/10000000000) := sin_encl2 _ (2513/2048) (iadd (4687021143/5000000000) (9455264703/10000000000) (imul_nn (1882863469/2000000000) (2353747411/2500000000) pt25.2 hd4.1 (by norm_num)) (imul_px (-40275059/10000000000) (40275059/10000000000) pt25.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (398450491/2500000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (69653467/400000000) := imul_nn (398450491/2500000000) (69653467/400000000) hp4 hc4 (by norm_num)
  have hi4 : (1146646647/2500000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (4727633479/10000000000) := imul_nn (1146646647/2500000000) (4727633479/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (2043732681/1000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (1302759733/625000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (3309685501/2500000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (6819251017/5000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (1829167/4194304) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3751501/8388608) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5 : (739651/524288) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (754365/524288) := imul_nn (739651/524288) (754365/524288) hT hL5 (by norm_num)
  have hd5 := dtrig _ (1459/1024) (7357/524288) (by norm_num) hx5
  have hc5 : (1315761793/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (1593566811/10000000000) := cos_encl2 _ (1459/1024) (isub (1315761793/10000000000) (1593566811/10000000000) (imul_nn (1454592689/10000000000) (290947183/2000000000) pt26.1 hd5.1 (by norm_num)) (imul_px (-8676931/625000000) (8676931/625000000) pt26.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (9872233903/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (1982806947/2000000000) := sin_encl2 _ (1459/1024) (iadd (9872233903/10000000000) (1982806947/2000000000) (imul_nn (9892647287/10000000000) (9893621351/10000000000) pt26.2 hd5.1 (by norm_num)) (imul_px (-2551673/1250000000) (2551673/1250000000) pt26.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (11476269/200000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (35633251/500000000) := imul_nn (11476269/200000000) (35633251/500000000) hp5 hc5 (by norm_num)
  have hi5 : (430535423/1000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (110842321/250000000) := imul_nn (430535423/1000000000) (110842321/250000000) hp5 hs5 (by norm_num)
  have hS5 : (1050557013/500000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (5389205187/2500000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (8772048117/5000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (9036097437/5000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (6660173/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (856159/2097152) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6 : (823389/524288) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (839587/524288) := imul_nn (823389/524288) (839587/524288) hT hL6 (by norm_num)
  have hd6 := dtrig _ (203/128) (8099/524288) (by norm_num) hx6
  have hc6 : (-152932203/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (1535289/5000000000) := cos_encl2 _ (203/128) (isub (-152932203/5000000000) (1535289/5000000000) (imul_py (-151405947/10000000000) (-151387881/10000000000) pt27.1 hd6.1 (by norm_num)) (imul_px (-154458459/10000000000) (154458459/10000000000) pt27.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (2498830469/2500000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (10001192609/10000000000) := sin_encl2 _ (203/128) (iadd (2498830469/2500000000) (10001192609/10000000000) (imul_nn (4998830369/5000000000) (9998853747/10000000000) pt27.2 hd6.1 (by norm_num)) (imul_nx (-1169431/5000000000) (1169431/5000000000) pt27.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-62434331/5000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (1253559/10000000000) := imul_px (-62434331/5000000000) (1253559/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (3967915349/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (4082971127/10000000000) := imul_nn (3967915349/10000000000) (4082971127/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (10443135799/5000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (21558074307/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (21512011583/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (22155166001/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (768911/2097152) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (3170597/8388608) := rpow_mid 7 (by norm_num) rp29 rp30 h1 h2
  have hx7 : (223571/131072) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (228013/131072) := imul_nn (223571/131072) (228013/131072) hT hL7 (by norm_num)
  have hd7 := dtrig _ (441/256) (2221/131072) (by norm_num) hx7
  have hc7 : (-1680267851/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-1345053193/10000000000) := cos_encl2 _ (441/256) (isub (-1680267851/10000000000) (-1345053193/10000000000) (imul_py (-1512769113/10000000000) (-1512551931/10000000000) pt28.1 hd7.1 (by norm_num)) (imul_px (-83749369/5000000000) (83749369/5000000000) pt28.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (492893071/500000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (1982109589/2000000000) := sin_encl2 _ (441/256) (iadd (492893071/500000000) (1982109589/2000000000) (imul_nn (123543689/125000000) (1976982849/2000000000) pt28.2 hd7.1 (by norm_num)) (imul_nx (-256337/100000000) (256337/100000000) pt28.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-635081793/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-12328937/250000000) := imul_px (-635081793/10000000000) (-12328937/250000000) hp7 hc7 (by norm_num)
  have hi7 : (1807169457/5000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (3745836447/10000000000) := imul_nn (1807169457/5000000000) (3745836447/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (4050237961/2000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (21064916827/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (25126350497/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (1618812653/625000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (2871005/8388608) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (1482911/4194304) := rpow_mid 8 (by norm_num) rp32 rp33 h1 h2
  have hx8 : (955651/524288) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (974589/524288) := imul_nn (955651/524288) (974589/524288) hT hL8 (by norm_num)
  have hd8 := dtrig _ (1885/1024) (9469/524288) (by norm_num) hx8
  have hc8 : (-2841607997/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-311631001/1250000000) := cos_encl2 _ (1885/1024) (isub (-2841607997/10000000000) (-311631001/1250000000) (imul_py (-1333772767/5000000000) (-2667110471/10000000000) pt31.1 hd8.1 (by norm_num)) (imul_px (-174062463/10000000000) (174062463/10000000000) pt31.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8 : (9587895441/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (4842911341/5000000000) := sin_encl2 _ (1885/1024) (iadd (9587895441/10000000000) (4842911341/5000000000) (imul_nn (9636073139/10000000000) (1204705623/1250000000) pt31.2 hd8.1 (by norm_num)) (imul_nx (-24088849/5000000000) (24088849/5000000000) pt31.1 hd8.2 (by norm_num)) (by norm_num))
  have hr8 : (-1004660549/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-853246843/10000000000) := imul_px (-1004660549/10000000000) (-853246843/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (656292337/2000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (684891367/2000000000) := imul_nn (656292337/2000000000) (684891367/2000000000) hp8 hs8 (by norm_num)
  have hS8 : (2405816157/1250000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (631614687/312500000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (14203906091/5000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (29325459283/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have e1 := imul_py (-631614687/625000000) (-1165317201/1250000000) hM hS8 (by norm_num)
  have e2 := imul_nn (4980244573/2000000000) (5241925847/2000000000) hT hI8 (by norm_num)
  have e3 := icmul (-1004660549/1250000000) (-853246843/1250000000) (((8:ℕ)):ℝ) (by positivity) hr8 (by norm_num)
  have hPR : (6758103481/10000000000) ≤ PRe 8 σ t ∧ PRe 8 σ t ≤ (10061116883/10000000000) := iadd (6758103481/10000000000) (10061116883/10000000000) (iadd (14795387873/10000000000) (16887091627/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (84353929/50000000) (18064180049/10000000000) hT hS8 (by norm_num)
  have f2 := imul_py (-7331364821/5000000000) (-550401361/400000000) hM hI8 (by norm_num)
  have f3 := icmul (656292337/250000000) (684891367/250000000) (((8:ℕ)):ℝ) (by positivity) hi8 (by norm_num)
  have hPI : (647033029/2000000000) ≤ PIm 8 σ t ∧ PIm 8 σ t ≤ (6475216211/10000000000) := isub (647033029/2000000000) (6475216211/10000000000) (isub (1225232793/400000000) (32726909691/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (6758103481/10000000000)^2 ≤ PRe 8 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (647033029/2000000000)^2 ≤ PIm 8 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 8 σ t (1/2) (33/64) (143/160) (1482911/4194304) (6758103481/10000000000) (647033029/2000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp8.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx3 (σ t : ℝ) (h1 : (33/64) ≤ σ) (h2 : σ ≤ (17/32)) (h3 : (561/640) ≤ t) (h4 : t ≤ (143/160)) : ZC σ t := by
  refine ⟨6, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (561/640) ≤ t ∧ t ≤ (143/160) := ⟨h3, h4⟩
  have hM : (-31/64) ≤ σ - 1 ∧ σ - 1 ≤ (-15/32) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11609075/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11735495/16777216) := rpow_mid 2 (by norm_num) rp15 rp16 h1 h2
  have hx2 : (159275/262144) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (162517/262144) := imul_nn (159275/262144) (162517/262144) hT hL2 (by norm_num)
  have hd2 := dtrig _ (1257/2048) (1621/262144) (by norm_num) hx2
  have hc2 : (63586379/78125000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (8210442353/10000000000) := cos_encl2 _ (1257/2048) (isub (63586379/78125000) (8210442353/10000000000) (imul_nn (4087335643/5000000000) (8174827579/10000000000) pt23.1 hd2.1 (by norm_num)) (imul_px (-17807387/5000000000) (17807387/5000000000) pt23.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (5708870537/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (5810080779/10000000000) := sin_encl2 _ (1257/2048) (iadd (5708870537/10000000000) (5810080779/10000000000) (imul_nn (28797103/50000000) (1439882679/2500000000) pt23.2 hd2.1 (by norm_num)) (imul_px (-50550063/10000000000) (50550063/10000000000) pt23.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (351991197/625000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (574312241/1000000000) := imul_nn (351991197/625000000) (574312241/1000000000) hp2 hc2 (by norm_num)
  have hi2 : (1975140161/5000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (4064093467/10000000000) := imul_nn (1975140161/5000000000) (4064093467/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (976991197/625000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (1574312241/1000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (1975140161/5000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (4064093467/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (146241/262144) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4760739/8388608) := rpow_mid 3 (by norm_num) rp17 rp18 h1 h2
  have hx3 : (1009781/1048576) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (1030027/1048576) := imul_nn (1009781/1048576) (1030027/1048576) hT hL3 (by norm_num)
  have hd3 := dtrig _ (249/256) (10123/1048576) (by norm_num) hx3
  have hc3 : (1387755609/2500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (5710843889/10000000000) := cos_encl2 _ (249/256) (isub (1387755609/2500000000) (5710843889/10000000000) (imul_nn (5630801957/10000000000) (351941523/625000000) pt24.1 hd3.1 (by norm_num)) (imul_px (-79779521/10000000000) (79779521/10000000000) pt24.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (1641819227/2000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (4159103167/5000000000) := sin_encl2 _ (249/256) (iadd (1641819227/2000000000) (4159103167/5000000000) (imul_nn (1652691737/2000000000) (1032980473/1250000000) pt24.2 hd3.1 (by norm_num)) (imul_px (-1087251/200000000) (1087251/200000000) pt24.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (774180481/2500000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (3241042761/10000000000) := imul_nn (774180481/2500000000) (3241042761/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (4579568587/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (4720784343/10000000000) := imul_nn (4579568587/10000000000) (4720784343/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (4682145269/2500000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (18984165171/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (8529848909/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (878487781/1000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (2008239/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (2052215/4194304) := rpow_mid 4 (by norm_num) rp19 rp20 h1 h2
  have hx4 : (1274125/1048576) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1299187/1048576) := imul_nn (1274125/1048576) (1299187/1048576) hT hL4 (by norm_num)
  have hd4 := dtrig _ (2513/2048) (12531/1048576) (by norm_num) hx4
  have hc4 : (325740433/1000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (3482672519/10000000000) := cos_encl2 _ (2513/2048) (isub (325740433/1000000000) (3482672519/10000000000) (imul_nn (3369918097/10000000000) (105317461/312500000) pt25.1 hd4.1 (by norm_num)) (imul_px (-112513767/10000000000) (112513767/10000000000) pt25.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (4687021143/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (9455264703/10000000000) := sin_encl2 _ (2513/2048) (iadd (4687021143/5000000000) (9455264703/10000000000) (imul_nn (1882863469/2000000000) (2353747411/2500000000) pt25.2 hd4.1 (by norm_num)) (imul_px (-40275059/10000000000) (40275059/10000000000) pt25.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (1559650043/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (1704023549/10000000000) := imul_nn (1559650043/10000000000) (1704023549/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (4488305403/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (4626330389/10000000000) := imul_nn (4488305403/10000000000) (4626330389/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (20288231119/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (258602359/125000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (1627269289/1250000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (13411208199/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (3567483/8388608) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (7316673/16777216) := rpow_mid 5 (by norm_num) rp21 rp22 h1 h2
  have hx5 : (739651/524288) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (754365/524288) := imul_nn (739651/524288) (754365/524288) hT hL5 (by norm_num)
  have hd5 := dtrig _ (1459/1024) (7357/524288) (by norm_num) hx5
  have hc5 : (1315761793/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (1593566811/10000000000) := cos_encl2 _ (1459/1024) (isub (1315761793/10000000000) (1593566811/10000000000) (imul_nn (1454592689/10000000000) (290947183/2000000000) pt26.1 hd5.1 (by norm_num)) (imul_px (-8676931/625000000) (8676931/625000000) pt26.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (9872233903/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (1982806947/2000000000) := sin_encl2 _ (1459/1024) (iadd (9872233903/10000000000) (1982806947/2000000000) (imul_nn (9892647287/10000000000) (9893621351/10000000000) pt26.2 hd5.1 (by norm_num)) (imul_px (-2551673/1250000000) (2551673/1250000000) pt26.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (559563377/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (694966749/10000000000) := imul_nn (559563377/10000000000) (694966749/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (2099217571/5000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (2161793419/5000000000) := imul_nn (2099217571/5000000000) (2161793419/5000000000) hp5 hs5 (by norm_num)
  have hS5 : (325746789/156250000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (21383155469/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (8608294727/5000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (17734795037/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (6476299/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (3330089/8388608) := rpow_mid 6 (by norm_num) rp34 rp35 h1 h2
  have hx6 : (823389/524288) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (839587/524288) := imul_nn (823389/524288) (839587/524288) hT hL6 (by norm_num)
  have hd6 := dtrig _ (203/128) (8099/524288) (by norm_num) hx6
  have hc6 : (-152932203/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (1535289/5000000000) := cos_encl2 _ (203/128) (isub (-152932203/5000000000) (1535289/5000000000) (imul_py (-151405947/10000000000) (-151387881/10000000000) pt27.1 hd6.1 (by norm_num)) (imul_px (-154458459/10000000000) (154458459/10000000000) pt27.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (2498830469/2500000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (10001192609/10000000000) := sin_encl2 _ (203/128) (iadd (2498830469/2500000000) (10001192609/10000000000) (imul_nn (4998830369/5000000000) (9998853747/10000000000) pt27.2 hd6.1 (by norm_num)) (imul_nx (-1169431/5000000000) (1169431/5000000000) pt27.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-121421301/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (1218951/10000000000) := imul_px (-121421301/10000000000) (1218951/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (154334767/400000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (1985124439/5000000000) := imul_nn (154334767/400000000) (1985124439/5000000000) hp6 hs6 (by norm_num)
  have hS6 : (4145274639/2000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (1069218721/500000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (21074958629/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (4341008783/2000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have e1 := imul_py (-258951409/250000000) (-1943097487/2000000000) hM hS6 (by norm_num)
  have e2 := imul_nn (18473518423/10000000000) (19398883/10000000) hT hI6 (by norm_num)
  have e3 := icmul (-364263903/5000000000) (3656853/5000000000) (((6:ℕ)):ℝ) (by positivity) hr6 (by norm_num)
  have hPR : (7386934257/10000000000) ≤ PRe 6 σ t ∧ PRe 6 σ t ≤ (9690709271/10000000000) := iadd (7386934257/10000000000) (9690709271/10000000000) (iadd (8115462063/10000000000) (1936679113/2000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (18167961503/10000000000) (9556142319/5000000000) hT hS6 (by norm_num)
  have f2 := imul_py (-10513380647/10000000000) (-9878886857/10000000000) hM hI6 (by norm_num)
  have f3 := icmul (463004301/200000000) (5955373317/2500000000) (((6:ℕ)):ℝ) (by positivity) hi6 (by norm_num)
  have hPI : (1056338773/2500000000) ≤ PIm 6 σ t ∧ PIm 6 σ t ≤ (1295090047/2000000000) := isub (1056338773/2500000000) (1295090047/2000000000) (isub (701171209/250000000) (5925133057/2000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (7386934257/10000000000)^2 ≤ PRe 6 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (1056338773/2500000000)^2 ≤ PIm 6 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 6 σ t (33/64) (17/32) (143/160) (3330089/8388608) (7386934257/10000000000) (1056338773/2500000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp6.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx4 (σ t : ℝ) (h1 : (17/32) ≤ σ) (h2 : σ ≤ (9/16)) (h3 : (55/64) ≤ t) (h4 : t ≤ (561/640)) : ZC σ t := by
  refine ⟨5, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (55/64) ≤ t ∧ t ≤ (561/640) := ⟨h3, h4⟩
  have hM : (-15/32) ≤ σ - 1 ∧ σ - 1 ≤ (-7/16) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2840079/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (1451135/2097152) := rpow_mid 2 (by norm_num) rp36 rp37 h1 h2
  have hx2 : (624467/1048576) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (637101/1048576) := imul_nn (624467/1048576) (637101/1048576) hT hL2 (by norm_num)
  have hd2 := dtrig _ (77/128) (6317/1048576) (by norm_num) hx2
  have hc2 : (8210280183/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (8278617287/10000000000) := cos_encl2 _ (77/128) (isub (8210280183/10000000000) (8278617287/10000000000) (imul_nn (824437393/1000000000) (412226177/500000000) pt0.1 hd2.1 (by norm_num)) (imul_px (-34093747/10000000000) (34093747/10000000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (350596439/625000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (570898169/1000000000) := sin_encl2 _ (77/128) (iadd (350596439/625000000) (570898169/1000000000) (imul_nn (22106293/39062500) (2829656853/5000000000) pt0.2 hd2.1 (by norm_num)) (imul_px (-3104249/625000000) (3104249/625000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (5559407313/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (5728431367/10000000000) := imul_nn (5559407313/10000000000) (5728431367/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (3798376403/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (3950358937/10000000000) := imul_nn (3798376403/10000000000) (3950358937/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (15559407313/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (15728431367/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (3798376403/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (3950358937/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9043553/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9359429/16777216) := rpow_mid 3 (by norm_num) rp38 rp39 h1 h2
  have hx3 : (989981/1048576) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (1009891/1048576) := imul_nn (989981/1048576) (1009891/1048576) hT hL3 (by norm_num)
  have hd3 := dtrig _ (1953/2048) (9955/1048576) (by norm_num) hx3
  have hc3 : (1427429469/2500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (5864825301/10000000000) := cos_encl2 _ (1953/2048) (isub (1427429469/2500000000) (5864825301/10000000000) (imul_nn (5787141179/10000000000) (2893700999/5000000000) pt3.1 hd3.1 (by norm_num)) (imul_px (-77423303/10000000000) (77423303/10000000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (2024951907/2500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (8210064349/10000000000) := sin_encl2 _ (1953/2048) (iadd (2024951907/2500000000) (8210064349/10000000000) (imul_nn (8154752227/10000000000) (32620479/40000000) pt3.2 hd3.1 (by norm_num)) (imul_px (-54944599/10000000000) (54944599/10000000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (3077753557/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (3271783353/10000000000) := imul_nn (3077753557/10000000000) (3271783353/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (4366102193/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (71564237/156250000) := imul_nn (4366102193/10000000000) (71564237/156250000) hp3 hs3 (by norm_num)
  have hS3 : (1863716087/1000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (59375671/31250000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (2041119649/2500000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (1706094021/2000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (7692385/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (8032961/16777216) := rpow_mid 4 (by norm_num) rp40 rp41 h1 h2
  have hx4 : (624467/524288) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (637101/524288) := imul_nn (624467/524288) (637101/524288) hT hL4 (by norm_num)
  have hd4 := dtrig _ (77/64) (6317/524288) (by norm_num) hx4
  have hc4 : (870434523/2500000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (1853434179/5000000000) := cos_encl2 _ (77/64) (isub (870434523/2500000000) (1853434179/5000000000) (imul_nn (898543193/2500000000) (1797216839/5000000000) pt6.1 hd4.1 (by norm_num)) (imul_px (-2810867/250000000) (2810867/250000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (9287683333/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (4687488671/5000000000) := sin_encl2 _ (77/64) (iadd (9287683333/10000000000) (4687488671/5000000000) (imul_nn (9330991663/10000000000) (2332917253/2500000000) pt6.2 hd4.1 (by norm_num)) (imul_px (-4330833/1000000000) (4330833/1000000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (399095861/2500000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (887427597/5000000000) := imul_nn (399095861/2500000000) (887427597/5000000000) hp4 hc4 (by norm_num)
  have hi4 : (2129210113/5000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (70136811/156250000) := imul_nn (2129210113/5000000000) (70136811/156250000) hp4 hs4 (by norm_num)
  have hS4 : (10116772157/5000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (10387534957/5000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (6211449411/5000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (13019226009/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (1696247/4194304) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (7134971/16777216) := rpow_mid 5 (by norm_num) rp42 rp43 h1 h2
  have hx5 : (181287/131072) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (184921/131072) := imul_nn (181287/131072) (184921/131072) hT hL5 (by norm_num)
  have hd5 := dtrig _ (2861/2048) (1817/131072) (by norm_num) hx5
  have hc5 : (398198317/2500000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (933016821/5000000000) := cos_encl2 _ (2861/2048) (isub (398198317/2500000000) (933016821/5000000000) (imul_nn (432332591/2500000000) (864748273/5000000000) pt9.1 hd5.1 (by norm_num)) (imul_px (-17067137/1250000000) (17067137/1250000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (9824384943/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (9873281997/10000000000) := sin_encl2 _ (2861/2048) (iadd (9824384943/10000000000) (9873281997/10000000000) (imul_nn (9848360279/10000000000) (9849306661/10000000000) pt9.2 hd5.1 (by norm_num)) (imul_px (-2996917/1250000000) (2996917/1250000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (128830471/2000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (396790979/5000000000) := imul_nn (128830471/2000000000) (396790979/5000000000) hp5 hc5 (by norm_num)
  have hi5 : (993286579/2500000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (524860477/1250000000) := imul_nn (993286579/2500000000) (524860477/1250000000) hp5 hs5 (by norm_num)
  have hS5 : (20877696669/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (674020371/312500000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (8198022569/5000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (688724393/400000000) := SI_step 4 hI4 hi5 (by norm_num)
  have e1 := imul_py (-2022061113/2000000000) (-2283498073/2500000000) hM hS5 (by norm_num)
  have e2 := imul_nn (1409035129/1000000000) (7546374697/5000000000) hT hI5 (by norm_num)
  have e3 := icmul (128830471/400000000) (396790979/1000000000) (((5:ℕ)):ℝ) (by positivity) hr5 (by norm_num)
  have hPR : (2880323/4000000) ≤ PRe 5 σ t ∧ PRe 5 σ t ≤ (2481666723/2500000000) := iadd (2880323/4000000) (2481666723/2500000000) (iadd (159201829/400000000) (2979378551/5000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (8970885287/5000000000) (18906271407/10000000000) hT hS5 (by norm_num)
  have f2 := imul_py (-8070988981/10000000000) (-7173269747/10000000000) hM hI5 (by norm_num)
  have f3 := icmul (993286579/500000000) (524860477/250000000) (((5:ℕ)):ℝ) (by positivity) hi5 (by norm_num)
  have hPI : (4120621241/10000000000) ≤ PIm 5 σ t ∧ PIm 5 σ t ≤ (888941101/1250000000) := isub (4120621241/10000000000) (888941101/1250000000) (isub (25115040321/10000000000) (6744315097/2500000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (2880323/4000000)^2 ≤ PRe 5 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (4120621241/10000000000)^2 ≤ PIm 5 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 5 σ t (17/32) (9/16) (561/640) (7134971/16777216) (2880323/4000000) (4120621241/10000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp5.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx5 (σ t : ℝ) (h1 : (17/32) ≤ σ) (h2 : σ ≤ (9/16)) (h3 : (561/640) ≤ t) (h4 : t ≤ (143/160)) : ZC σ t := by
  refine ⟨6, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (561/640) ≤ t ∧ t ≤ (143/160) := ⟨h3, h4⟩
  have hM : (-15/32) ≤ σ - 1 ∧ σ - 1 ≤ (-7/16) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2840079/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (1451135/2097152) := rpow_mid 2 (by norm_num) rp36 rp37 h1 h2
  have hx2 : (159275/262144) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (162517/262144) := imul_nn (159275/262144) (162517/262144) hT hL2 (by norm_num)
  have hd2 := dtrig _ (1257/2048) (1621/262144) (by norm_num) hx2
  have hc2 : (63586379/78125000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (8210442353/10000000000) := cos_encl2 _ (1257/2048) (isub (63586379/78125000) (8210442353/10000000000) (imul_nn (4087335643/5000000000) (8174827579/10000000000) pt23.1 hd2.1 (by norm_num)) (imul_px (-17807387/5000000000) (17807387/5000000000) pt23.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (5708870537/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (5810080779/10000000000) := sin_encl2 _ (1257/2048) (iadd (5708870537/10000000000) (5810080779/10000000000) (imul_nn (28797103/50000000) (1439882679/2500000000) pt23.2 hd2.1 (by norm_num)) (imul_px (-50550063/10000000000) (50550063/10000000000) pt23.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (5511179799/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (2840628687/5000000000) := imul_nn (5511179799/10000000000) (2840628687/5000000000) hp2 hc2 (by norm_num)
  have hi2 : (3865633803/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (2010157483/5000000000) := imul_nn (3865633803/10000000000) (2010157483/5000000000) hp2 hs2 (by norm_num)
  have hS2 : (15511179799/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (7840628687/5000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (3865633803/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (2010157483/5000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9043553/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9359429/16777216) := rpow_mid 3 (by norm_num) rp38 rp39 h1 h2
  have hx3 : (1009781/1048576) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (1030027/1048576) := imul_nn (1009781/1048576) (1030027/1048576) hT hL3 (by norm_num)
  have hd3 := dtrig _ (249/256) (10123/1048576) (by norm_num) hx3
  have hc3 : (1387755609/2500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (5710843889/10000000000) := cos_encl2 _ (249/256) (isub (1387755609/2500000000) (5710843889/10000000000) (imul_nn (5630801957/10000000000) (351941523/625000000) pt24.1 hd3.1 (by norm_num)) (imul_px (-79779521/10000000000) (79779521/10000000000) pt24.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (1641819227/2000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (4159103167/5000000000) := sin_encl2 _ (249/256) (iadd (1641819227/2000000000) (4159103167/5000000000) (imul_nn (1652691737/2000000000) (1032980473/1250000000) pt24.2 hd3.1 (by norm_num)) (imul_px (-1087251/200000000) (1087251/200000000) pt24.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (1496105361/5000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (796470611/2500000000) := imul_nn (1496105361/5000000000) (796470611/2500000000) hp3 hc3 (by norm_num)
  have hi3 : (177000513/400000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (1160109961/2500000000) := imul_nn (177000513/400000000) (1160109961/2500000000) hp3 hs3 (by norm_num)
  have hS3 : (18503390521/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (9433569909/5000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (2072661657/2500000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (866075481/1000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (7692385/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (8032961/16777216) := rpow_mid 4 (by norm_num) rp40 rp41 h1 h2
  have hx4 : (1274125/1048576) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1299187/1048576) := imul_nn (1274125/1048576) (1299187/1048576) hT hL4 (by norm_num)
  have hd4 := dtrig _ (2513/2048) (12531/1048576) (by norm_num) hx4
  have hc4 : (325740433/1000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (3482672519/10000000000) := cos_encl2 _ (2513/2048) (isub (325740433/1000000000) (3482672519/10000000000) (imul_nn (3369918097/10000000000) (105317461/312500000) pt25.1 hd4.1 (by norm_num)) (imul_px (-112513767/10000000000) (112513767/10000000000) pt25.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (4687021143/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (9455264703/10000000000) := sin_encl2 _ (2513/2048) (iadd (4687021143/5000000000) (9455264703/10000000000) (imul_nn (1882863469/2000000000) (2353747411/2500000000) pt25.2 hd4.1 (by norm_num)) (imul_px (-40275059/10000000000) (40275059/10000000000) pt25.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (746762997/5000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (833754913/5000000000) := imul_nn (746762997/5000000000) (833754913/5000000000) hp4 hc4 (by norm_num)
  have hi4 : (134312999/312500000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (1131799409/2500000000) := imul_nn (134312999/312500000) (1131799409/2500000000) hp4 hs4 (by norm_num)
  have hS4 : (3999383303/2000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (5133662411/2500000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (3147165649/2500000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (6593976223/5000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (1696247/4194304) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (7134971/16777216) := rpow_mid 5 (by norm_num) rp42 rp43 h1 h2
  have hx5 : (739651/524288) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (754365/524288) := imul_nn (739651/524288) (754365/524288) hT hL5 (by norm_num)
  have hd5 := dtrig _ (1459/1024) (7357/524288) (by norm_num) hx5
  have hc5 : (1315761793/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (1593566811/10000000000) := cos_encl2 _ (1459/1024) (isub (1315761793/10000000000) (1593566811/10000000000) (imul_nn (1454592689/10000000000) (290947183/2000000000) pt26.1 hd5.1 (by norm_num)) (imul_px (-8676931/625000000) (8676931/625000000) pt26.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (9872233903/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (1982806947/2000000000) := sin_encl2 _ (1459/1024) (iadd (9872233903/10000000000) (1982806947/2000000000) (imul_nn (9892647287/10000000000) (9893621351/10000000000) pt26.2 hd5.1 (by norm_num)) (imul_px (-2551673/1250000000) (2551673/1250000000) pt26.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (532116173/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (67770797/1000000000) := imul_nn (532116173/10000000000) (67770797/1000000000) hp5 hc5 (by norm_num)
  have hi5 : (3992497239/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (2108107517/5000000000) := imul_nn (3992497239/10000000000) (2108107517/5000000000) hp5 hs5 (by norm_num)
  have hS5 : (1283064543/625000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (10606178807/5000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (3316231967/2000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (435104187/250000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (765455/2097152) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (404769/1048576) := rpow_mid 6 (by norm_num) rp44 rp45 h1 h2
  have hx6 : (823389/524288) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (839587/524288) := imul_nn (823389/524288) (839587/524288) hT hL6 (by norm_num)
  have hd6 := dtrig _ (203/128) (8099/524288) (by norm_num) hx6
  have hc6 : (-152932203/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (1535289/5000000000) := cos_encl2 _ (203/128) (isub (-152932203/5000000000) (1535289/5000000000) (imul_py (-151405947/10000000000) (-151387881/10000000000) pt27.1 hd6.1 (by norm_num)) (imul_px (-154458459/10000000000) (154458459/10000000000) pt27.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (2498830469/2500000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (10001192609/10000000000) := sin_encl2 _ (203/128) (iadd (2498830469/2500000000) (10001192609/10000000000) (imul_nn (4998830369/5000000000) (9998853747/10000000000) pt27.2 hd6.1 (by norm_num)) (imul_nx (-1169431/5000000000) (1169431/5000000000) pt27.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-23613821/2000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (592649/5000000000) := imul_px (-23613821/2000000000) (592649/5000000000) hp6 hc6 (by norm_num)
  have hi6 : (1824133183/5000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (3860638363/10000000000) := imul_nn (1824133183/5000000000) (3860638363/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (20410963583/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (41432701/19531250) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (20229426201/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (21264805843/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have e1 := imul_py (-124298103/125000000) (-8929796567/10000000000) hM hS6 (by norm_num)
  have e2 := imul_nn (4433089101/2500000000) (19005420223/10000000000) hT hI6 (by norm_num)
  have e3 := icmul (-70841463/1000000000) (1777947/2500000000) (((6:ℕ)):ℝ) (by positivity) hr6 (by norm_num)
  have hPR : (3540046767/5000000000) ≤ PRe 6 σ t ∧ PRe 6 σ t ≤ (2520683861/2500000000) := iadd (3540046767/5000000000) (2520683861/2500000000) (iadd (1947127041/2500000000) (1259452957/1250000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (3578297053/2000000000) (9479801989/5000000000) hT hS6 (by norm_num)
  have f2 := imul_py (-9967877739/10000000000) (-4425186981/5000000000) hM hI6 (by norm_num)
  have f3 := icmul (5472399549/2500000000) (11581915089/5000000000) (((6:ℕ)):ℝ) (by positivity) hi6 (by norm_num)
  have hPI : (3578029049/10000000000) ≤ PIm 6 σ t ∧ PIm 6 σ t ≤ (7037883521/10000000000) := isub (3578029049/10000000000) (7037883521/10000000000) (isub (26741859227/10000000000) (28927481717/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (3540046767/5000000000)^2 ≤ PRe 6 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (3578029049/10000000000)^2 ≤ PIm 6 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 6 σ t (17/32) (9/16) (143/160) (404769/1048576) (3540046767/5000000000) (3578029049/10000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp6.2 hdR hdI (by norm_num)

theorem cover (σ t : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (9/16)) (h3 : (55/64) ≤ t) (h4 : t ≤ (143/160)) : ZC σ t := by
  rcases le_total σ (17/32) with g1 | g1
  · 
    rcases le_total t (561/640) with g2 | g2
    · 
      rcases le_total σ (33/64) with g3 | g3
      · 
        exact bx0 σ t h1 g3 h3 g2
      · 
        exact bx1 σ t g3 g1 h3 g2
    · 
      rcases le_total σ (33/64) with g4 | g4
      · 
        exact bx2 σ t h1 g4 g2 h4
      · 
        exact bx3 σ t g4 g1 g2 h4
  · 
    rcases le_total t (561/640) with g5 | g5
    · 
      exact bx4 σ t g1 h2 h3 g5
    · 
      exact bx5 σ t g1 h2 g5 h4

theorem zeta_ne_zero_rect (s : ℂ) : (1/2) ≤ s.re → s.re ≤ (9/16) → (55/64) ≤ |s.im| → |s.im| ≤ (143/160) → riemannZeta s ≠ 0 := by
  intro h1 h2 h0 h3
  exact zeta_of_ZC s (by linarith) (by linarith) (cover s.re |s.im| h1 h2 h0 h3)

end RB_T110_c15
end EM

#print axioms EM.RB_T110_c15.zeta_ne_zero_rect
