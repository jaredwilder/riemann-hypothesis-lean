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

namespace RB_T110_c23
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

theorem pt0 : ((3881161581/5000000000) ≤ Real.cos (1397/2048) ∧ Real.cos (1397/2048) ≤ (7762323163/10000000000)) ∧ ((1576117443/2500000000) ≤ Real.sin (1397/2048) ∧ Real.sin (1397/2048) ≤ (6304469773/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp1 : (2949803/4194304) ≤ (((2:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 2 (by norm_num) (65/128) 65 128 (2949803/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp2 : (((2:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (5931643/8388608) :=
  rpow_hi 2 (by norm_num) (1/2) 64 128 (5931643/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt3 : ((4703979123/10000000000) ≤ Real.cos (1107/1024) ∧ Real.cos (1107/1024) ≤ (1175994781/2500000000)) ∧ ((8824544203/10000000000) ≤ Real.sin (1107/1024) ∧ Real.sin (1107/1024) ≤ (2206136051/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp4 : (9603547/16777216) ≤ (((3:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 3 (by norm_num) (65/128) 65 128 (9603547/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp5 : (((3:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (9686333/16777216) :=
  rpow_hi 3 (by norm_num) (1/2) 64 128 (9686333/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt6 : ((2050732177/10000000000) ≤ Real.cos (1397/1024) ∧ Real.cos (1397/1024) ≤ (1025366089/5000000000)) ∧ ((9787466349/10000000000) ≤ Real.sin (1397/1024) ∧ Real.sin (1397/1024) ≤ (195749327/200000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp7 : (2074561/4194304) ≤ (((4:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 4 (by norm_num) (65/128) 65 128 (2074561/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp8 : (((4:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (4194305/8388608) :=
  rpow_hi 4 (by norm_num) (1/2) 64 128 (4194305/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt9 : ((-7937141/625000000) ≤ Real.cos (3243/2048) ∧ Real.cos (3243/2048) ≤ (-25398851/2000000000)) ∧ ((999919359/1000000000) ≤ Real.sin (3243/2048) ∧ Real.sin (3243/2048) ≤ (9999193591/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp10 : (7409247/16777216) ≤ (((5:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 5 (by norm_num) (65/128) 65 128 (7409247/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp11 : (((5:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (3751501/8388608) :=
  rpow_hi 5 (by norm_num) (1/2) 64 128 (3751501/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt12 : ((-1912026609/10000000000) ≤ Real.cos (3611/2048) ∧ Real.cos (3611/2048) ≤ (-119501663/625000000)) ∧ ((9815505807/10000000000) ≤ Real.sin (3611/2048) ∧ Real.sin (3611/2048) ≤ (613469113/625000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp13 : (3377029/8388608) ≤ (((6:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 6 (by norm_num) (65/128) 65 128 (3377029/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp14 : (((6:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (856159/2097152) :=
  rpow_hi 6 (by norm_num) (1/2) 64 128 (856159/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt15 : ((-3370242629/10000000000) ≤ Real.cos (3921/2048) ∧ Real.cos (3921/2048) ≤ (-842560657/2500000000)) ∧ ((4707479809/5000000000) ≤ Real.sin (3921/2048) ∧ Real.sin (3921/2048) ≤ (9414959619/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp16 : (6245517/16777216) ≤ (((7:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 7 (by norm_num) (65/128) 65 128 (6245517/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp17 : (((7:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (3170597/8388608) :=
  rpow_hi 7 (by norm_num) (1/2) 64 128 (3170597/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt18 : ((-142946641/312500000) ≤ Real.cos (2095/1024) ∧ Real.cos (2095/1024) ≤ (-4574292511/10000000000)) ∧ ((4446230089/5000000000) ≤ Real.sin (2095/1024) ∧ Real.sin (2095/1024) ≤ (8892460179/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp19 : (2918027/8388608) ≤ (((8:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 8 (by norm_num) (65/128) 65 128 (2918027/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp20 : (((8:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (1482911/4194304) :=
  rpow_hi 8 (by norm_num) (1/2) 64 128 (1482911/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt21 : ((-2787258041/5000000000) ≤ Real.cos (1107/512) ∧ Real.cos (1107/512) ≤ (-5574516081/10000000000)) ∧ ((8302094341/10000000000) ≤ Real.sin (1107/512) ∧ Real.sin (1107/512) ≤ (4151047171/5000000000)) :=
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

theorem pt38 : ((482828117/625000000) ≤ Real.cos (1409/2048) ∧ Real.cos (1409/2048) ≤ (7725249873/10000000000)) ∧ ((6349843651/10000000000) ≤ Real.sin (1409/2048) ∧ Real.sin (1409/2048) ≤ (1587460913/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt39 : ((924381907/2000000000) ≤ Real.cos (2233/2048) ∧ Real.cos (2233/2048) ≤ (144434673/312500000)) ∧ ((8867804251/10000000000) ≤ Real.sin (2233/2048) ∧ Real.sin (2233/2048) ≤ (2216951063/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt40 : ((1935897119/10000000000) ≤ Real.cos (1409/1024) ∧ Real.cos (1409/1024) ≤ (12099357/62500000)) ∧ ((2452706443/2500000000) ≤ Real.sin (1409/1024) ∧ Real.sin (1409/1024) ≤ (9810825773/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt41 : ((-268566937/10000000000) ≤ Real.cos (409/256) ∧ Real.cos (409/256) ≤ (-33570867/1250000000)) ∧ ((9996392939/10000000000) ≤ Real.sin (409/256) ∧ Real.sin (409/256) ≤ (499819647/500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt42 : ((-16096691/78125000) ≤ Real.cos (1821/1024) ∧ Real.cos (1821/1024) ≤ (-2060376447/10000000000)) ∧ ((9785440659/10000000000) ≤ Real.sin (1821/1024) ∧ Real.sin (1821/1024) ≤ (489272033/500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt43 : ((-3530642837/10000000000) ≤ Real.cos (989/512) ∧ Real.cos (989/512) ≤ (-882660709/2500000000)) ∧ ((73093677/78125000) ≤ Real.sin (989/512) ∧ Real.sin (989/512) ≤ (9355990657/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt44 : ((-4734192077/10000000000) ≤ Real.cos (4227/2048) ∧ Real.cos (4227/2048) ≤ (-1183548019/2500000000)) ∧ ((8808372459/10000000000) ≤ Real.sin (4227/2048) ∧ Real.sin (4227/2048) ≤ (440418623/500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt45 : ((-1432898081/2500000000) ≤ Real.cos (4467/2048) ∧ Real.cos (4467/2048) ≤ (-5731592323/10000000000)) ∧ ((8194440153/10000000000) ≤ Real.sin (4467/2048) ∧ Real.sin (4467/2048) ≤ (4097220077/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt46 : ((-3277513947/5000000000) ≤ Real.cos (4681/2048) ∧ Real.cos (4681/2048) ≤ (-6555027893/10000000000)) ∧ ((7551927523/10000000000) ≤ Real.sin (4681/2048) ∧ Real.sin (4681/2048) ≤ (1887981881/2500000000)) :=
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
theorem bx0 (σ t : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (65/128)) (h3 : (627/640) ≤ t) (h4 : t ≤ (253/256)) : ZC σ t := by
  refine ⟨9, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (627/640) ≤ t ∧ t ≤ (253/256) := ⟨h3, h4⟩
  have hM : (-1/2) ≤ σ - 1 ∧ σ - 1 ≤ (-63/128) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2949803/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5931643/8388608) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2 : (356027/524288) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (359237/524288) := imul_nn (356027/524288) (359237/524288) hT hL2 (by norm_num)
  have hd2 := dtrig _ (1397/2048) (1605/524288) (by norm_num) hx2
  have hc2 : (154859739/200000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (3890811501/5000000000) := cos_encl2 _ (1397/2048) (isub (154859739/200000000) (3890811501/5000000000) (imul_nn (7762286789/10000000000) (7762323163/10000000000) pt0.1 hd2.1 (by norm_num)) (imul_px (-19299839/10000000000) (19299839/10000000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (196271171/312500000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (6328232531/10000000000) := sin_encl2 _ (1397/2048) (iadd (196271171/312500000) (6328232531/10000000000) (imul_nn (630444023/1000000000) (6304469773/10000000000) pt0.2 hd2.1 (by norm_num)) (imul_px (-11881379/5000000000) (11881379/5000000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (2722774283/5000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (5502439691/10000000000) := imul_nn (2722774283/5000000000) (5502439691/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (1104281023/2500000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (4474737191/10000000000) := imul_nn (1104281023/2500000000) (4474737191/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (7722774283/5000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (15502439691/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (1104281023/2500000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (4474737191/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9603547/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9686333/16777216) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3 : (564289/524288) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (569279/524288) := imul_nn (564289/524288) (569279/524288) hT hL3 (by norm_num)
  have hd3 := dtrig _ (1107/1024) (2495/524288) (by norm_num) hx3
  have hc3 : (4661931309/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (4745973673/10000000000) := cos_encl2 _ (1107/1024) (isub (4661931309/10000000000) (4745973673/10000000000) (imul_nn (2351962929/5000000000) (1175994781/2500000000) pt3.1 hd3.1 (by norm_num)) (imul_px (-41994549/10000000000) (41994549/10000000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (440102941/500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (34558319/39062500) := sin_encl2 _ (1107/1024) (iadd (440102941/500000000) (34558319/39062500) (imul_nn (220611107/250000000) (2206136051/2500000000) pt3.2 hd3.1 (by norm_num)) (imul_px (-1119273/500000000) (1119273/500000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (2668564107/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (1370044989/5000000000) := imul_nn (2668564107/10000000000) (1370044989/5000000000) hp3 hc3 (by norm_num)
  have hi3 : (5038439367/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (2553889357/5000000000) := imul_nn (5038439367/10000000000) (2553889357/5000000000) hp3 hs3 (by norm_num)
  have hS3 : (18114112673/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (18242529669/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (9455563459/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (1916503181/2000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (2074561/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (4194305/8388608) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4 : (356027/262144) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (359237/262144) := imul_nn (356027/262144) (359237/262144) hT hL4 (by norm_num)
  have hd4 := dtrig _ (1397/1024) (1605/262144) (by norm_num) hx4
  have hc4 : (398153821/2000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (2110656813/10000000000) := cos_encl2 _ (1397/1024) (isub (398153821/2000000000) (2110656813/10000000000) (imul_nn (102534687/500000000) (1025366089/5000000000) pt6.1 hd4.1 (by norm_num)) (imul_px (-11984927/2000000000) (11984927/2000000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (9774727111/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (9800022141/10000000000) := sin_encl2 _ (1397/1024) (iadd (9774727111/10000000000) (9800022141/10000000000) (imul_nn (4893641451/5000000000) (195749327/200000000) pt6.2 hd4.1 (by norm_num)) (imul_px (-12555791/10000000000) (12555791/10000000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (492331021/5000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (1055328659/10000000000) := imul_nn (492331021/5000000000) (1055328659/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (4834715759/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (4900012239/10000000000) := imul_nn (4834715759/10000000000) (4900012239/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (3819754943/2000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (2412232291/1250000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (7145139609/5000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (905158009/625000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (7409247/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3751501/8388608) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5 : (826495/524288) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (833921/524288) := imul_nn (826495/524288) (833921/524288) hT hL5 (by norm_num)
  have hd5 := dtrig _ (3243/2048) (3713/524288) (by norm_num) hx5
  have hc5 : (-494521/25000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-28088463/5000000000) := cos_encl2 _ (3243/2048) (isub (-494521/25000000) (-28088463/5000000000) (imul_py (-7937141/625000000) (-12699107/1000000000) pt9.1 hd5.1 (by norm_num)) (imul_px (-1106471/156250000) (1106471/156250000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (1999608693/2000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (10000092963/10000000000) := sin_encl2 _ (3243/2048) (iadd (1999608693/2000000000) (10000092963/10000000000) (imul_nn (9998942837/10000000000) (9999193591/10000000000) pt9.2 hd5.1 (by norm_num)) (imul_nx (-224843/2500000000) (224843/2500000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-88462641/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-4961833/2000000000) := imul_px (-88462641/10000000000) (-4961833/2000000000) hp5 hc5 (by norm_num)
  have hi5 : (4415391299/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (69877801/156250000) := imul_nn (4415391299/10000000000) (69877801/156250000) hp5 hs5 (by norm_num)
  have hS5 : (9505156037/5000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (19273049163/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (18705670517/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (1184669213/625000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (3377029/8388608) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (856159/2097152) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6 : (230079/131072) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (232129/131072) := imul_nn (230079/131072) (232129/131072) hT hL6 (by norm_num)
  have hd6 := dtrig _ (3611/2048) (1025/131072) (by norm_num) hx6
  have hc6 : (-397757027/2000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-1835209617/10000000000) := cos_encl2 _ (3611/2048) (isub (-397757027/2000000000) (-1835209617/10000000000) (imul_py (-1912026609/10000000000) (-1911968143/10000000000) pt12.1 hd6.1 (by norm_num)) (imul_px (-38379263/5000000000) (38379263/5000000000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (490012669/500000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (1228807263/1250000000) := sin_encl2 _ (3611/2048) (iadd (490012669/500000000) (1228807263/1250000000) (imul_nn (2453801419/2500000000) (613469113/625000000) pt12.2 hd6.1 (by norm_num)) (imul_nx (-1869037/1250000000) (1869037/1250000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-811918399/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-738806259/10000000000) := imul_px (-811918399/10000000000) (-738806259/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (3945319637/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (2006634517/5000000000) := imul_nn (3945319637/10000000000) (2006634517/5000000000) hp6 hs6 (by norm_num)
  have hS6 : (727935747/400000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (2316780363/1250000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (11325495077/5000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (11483988221/5000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (6245517/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (3170597/8388608) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7 : (499645/262144) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (504131/262144) := imul_nn (499645/262144) (504131/262144) hT hL7 (by norm_num)
  have hd7 := dtrig _ (3921/2048) (2243/262144) (by norm_num) hx7
  have hc7 : (-345080047/1000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-411195177/1250000000) := cos_encl2 _ (3921/2048) (isub (-345080047/1000000000) (-411195177/1250000000) (imul_py (-3370242629/10000000000) (-3370119257/10000000000) pt15.1 hd7.1 (by norm_num)) (imul_px (-80557841/10000000000) (80557841/10000000000) pt15.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (4692888973/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (9443796649/10000000000) := sin_encl2 _ (3921/2048) (iadd (4692888973/5000000000) (9443796649/10000000000) (imul_nn (147103359/156250000) (9414959619/10000000000) pt15.2 hd7.1 (by norm_num)) (imul_nx (-2883703/1000000000) (2883703/1000000000) pt15.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-652140237/5000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-1224578127/10000000000) := imul_px (-652140237/5000000000) (-1224578127/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (3493966801/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (3569420973/10000000000) := imul_nn (3493966801/10000000000) (3569420973/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (16894113201/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (17309664777/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (5228991391/2000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (5307479483/2000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (2918027/8388608) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (1482911/4194304) := rpow_mid 8 (by norm_num) rp19 rp20 h1 h2
  have hx8 : (2135659/1048576) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (2154901/1048576) := imul_nn (2135659/1048576) (2154901/1048576) hT hL8 (by norm_num)
  have hd8 := dtrig _ (2095/1024) (9621/1048576) (by norm_num) hx8
  have hc8 : (-1163970877/2500000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-561563621/1250000000) := cos_encl2 _ (2095/1024) (isub (-1163970877/2500000000) (-561563621/1250000000) (imul_py (-142946641/312500000) (-1143524991/2500000000) pt18.1 hd8.1 (by norm_num)) (imul_px (-20397749/2500000000) (20397749/2500000000) pt18.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8 : (4425057679/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (279200959/312500000) := sin_encl2 _ (2095/1024) (iadd (4425057679/5000000000) (279200959/312500000) (imul_nn (8892085867/10000000000) (8892460179/10000000000) pt18.2 hd8.1 (by norm_num)) (imul_nx (-41970509/10000000000) (41970509/10000000000) pt18.1 hd8.2 (by norm_num)) (by norm_num))
  have hr8 : (-1646104067/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-312549173/2000000000) := imul_px (-1646104067/10000000000) (-312549173/2000000000) hp8 hc8 (by norm_num)
  have hi8 : (3078565069/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (3158799541/10000000000) := imul_nn (3078565069/10000000000) (3158799541/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (7624004567/5000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (30755701/19531250) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (3652940253/1250000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (7424049239/2500000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (687153/2097152) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (699051/2097152) := rpow_mid 9 (by norm_num) rp22 rp23 h1 h2
  have hx9 : (2257157/1048576) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (2277115/1048576) := imul_nn (2257157/1048576) (2277115/1048576) hT hL9 (by norm_num)
  have hd9 := dtrig _ (1107/512) (9979/1048576) (by norm_num) hx9
  have hc9 : (-5653524757/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-5495254969/10000000000) := cos_encl2 _ (1107/512) (isub (-5653524757/10000000000) (-5495254969/10000000000) (imul_py (-2787258041/5000000000) (-1393565911/2500000000) pt21.1 hd9.1 (by norm_num)) (imul_px (-3160347/400000000) (3160347/400000000) pt21.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9 : (4124333651/5000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (8355145429/10000000000) := sin_encl2 _ (1107/512) (iadd (4124333651/5000000000) (8355145429/10000000000) (imul_nn (8301718389/10000000000) (4151047171/5000000000) pt21.2 hd9.1 (by norm_num)) (imul_nx (-53051087/10000000000) (53051087/10000000000) pt21.1 hd9.2 (by norm_num)) (by norm_num))
  have hr9 : (-1884509151/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-1800575703/10000000000) := imul_px (-1884509151/10000000000) (-1800575703/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (2702759019/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (557009961/2000000000) := imul_nn (2702759019/10000000000) (557009961/2000000000) hp9 hs9 (by norm_num)
  have hS9 : (13363499983/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (13946343209/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (31926281043/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (32481246761/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have e1 := imul_py (-1394634321/2000000000) (-6577347647/10000000000) hM hS9 (by norm_num)
  have e2 := imul_nn (31277778459/10000000000) (32100607151/10000000000) hT hI9 (by norm_num)
  have e3 := icmul (-16960582359/10000000000) (-16205181327/10000000000) (((9:ℕ)):ℝ) (by positivity) hr9 (by norm_num)
  have hPR : (1468804899/2000000000) ≤ PRe 9 σ t ∧ PRe 9 σ t ≤ (9318078177/10000000000) := iadd (1468804899/2000000000) (9318078177/10000000000) (iadd (12152303427/5000000000) (1595203719/625000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (13092053889/10000000000) (27565819/20000000) hT hS9 (by norm_num)
  have f2 := imul_py (-16240623381/10000000000) (-314274329/200000000) hM hI9 (by norm_num)
  have f3 := icmul (24324831171/10000000000) (5013089649/2000000000) (((9:ℕ)):ℝ) (by positivity) hi9 (by norm_num)
  have hPI : (1870161047/5000000000) ≤ PIm 9 σ t ∧ PIm 9 σ t ≤ (569870171/1000000000) := isub (1870161047/5000000000) (569870171/1000000000) (isub (28805770339/10000000000) (30023532881/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (1468804899/2000000000)^2 ≤ PRe 9 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (1870161047/5000000000)^2 ≤ PIm 9 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 9 σ t (1/2) (65/128) (253/256) (699051/2097152) (1468804899/2000000000) (1870161047/5000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp9.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx1 (σ t : ℝ) (h1 : (65/128) ≤ σ) (h2 : σ ≤ (33/64)) (h3 : (627/640) ≤ t) (h4 : t ≤ (253/256)) : ZC σ t := by
  refine ⟨8, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (627/640) ≤ t ∧ t ≤ (253/256) := ⟨h3, h4⟩
  have hM : (-63/128) ≤ σ - 1 ∧ σ - 1 ≤ (-31/64) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (5867745/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11799217/16777216) := rpow_mid 2 (by norm_num) rp24 rp25 h1 h2
  have hx2 : (356027/524288) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (359237/524288) := imul_nn (356027/524288) (359237/524288) hT hL2 (by norm_num)
  have hd2 := dtrig _ (1397/2048) (1605/524288) (by norm_num) hx2
  have hc2 : (154859739/200000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (3890811501/5000000000) := cos_encl2 _ (1397/2048) (isub (154859739/200000000) (3890811501/5000000000) (imul_nn (7762286789/10000000000) (7762323163/10000000000) pt0.1 hd2.1 (by norm_num)) (imul_px (-19299839/10000000000) (19299839/10000000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (196271171/312500000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (6328232531/10000000000) := sin_encl2 _ (1397/2048) (iadd (196271171/312500000) (6328232531/10000000000) (imul_nn (630444023/1000000000) (6304469773/10000000000) pt0.2 hd2.1 (by norm_num)) (imul_px (-11881379/5000000000) (11881379/5000000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (5416139717/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (342045197/625000000) := imul_nn (5416139717/10000000000) (342045197/625000000) hp2 hc2 (by norm_num)
  have hi2 : (27457933/62500000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (2225285437/5000000000) := imul_nn (27457933/62500000) (2225285437/5000000000) hp2 hs2 (by norm_num)
  have hS2 : (15416139717/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (967045197/625000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (27457933/62500000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (2225285437/5000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9521473/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (300111/524288) := rpow_mid 3 (by norm_num) rp26 rp27 h1 h2
  have hx3 : (564289/524288) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (569279/524288) := imul_nn (564289/524288) (569279/524288) hT hL3 (by norm_num)
  have hd3 := dtrig _ (1107/1024) (2495/524288) (by norm_num) hx3
  have hc3 : (4661931309/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (4745973673/10000000000) := cos_encl2 _ (1107/1024) (isub (4661931309/10000000000) (4745973673/10000000000) (imul_nn (2351962929/5000000000) (1175994781/2500000000) pt3.1 hd3.1 (by norm_num)) (imul_px (-41994549/10000000000) (41994549/10000000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (440102941/500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (34558319/39062500) := sin_encl2 _ (1107/1024) (iadd (440102941/500000000) (34558319/39062500) (imul_nn (220611107/250000000) (2206136051/2500000000) pt3.2 hd3.1 (by norm_num)) (imul_px (-1119273/500000000) (1119273/500000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (1322878989/5000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (2716672717/10000000000) := imul_nn (1322878989/5000000000) (2716672717/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (4995379769/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (2532063397/5000000000) := imul_nn (4995379769/10000000000) (2532063397/5000000000) hp3 hs3 (by norm_num)
  have hS3 : (3612379539/2000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (18189395869/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (9388649049/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (2378674417/2500000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (8208855/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (8298249/16777216) := rpow_mid 4 (by norm_num) rp28 rp29 h1 h2
  have hx4 : (356027/262144) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (359237/262144) := imul_nn (356027/262144) (359237/262144) hT hL4 (by norm_num)
  have hd4 := dtrig _ (1397/1024) (1605/262144) (by norm_num) hx4
  have hc4 : (398153821/2000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (2110656813/10000000000) := cos_encl2 _ (1397/1024) (isub (398153821/2000000000) (2110656813/10000000000) (imul_nn (102534687/500000000) (1025366089/5000000000) pt6.1 hd4.1 (by norm_num)) (imul_px (-11984927/2000000000) (11984927/2000000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (9774727111/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (9800022141/10000000000) := sin_encl2 _ (1397/1024) (iadd (9774727111/10000000000) (9800022141/10000000000) (imul_nn (4893641451/5000000000) (195749327/200000000) pt6.2 hd4.1 (by norm_num)) (imul_px (-12555791/10000000000) (12555791/10000000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (38962209/400000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (521980399/5000000000) := imul_nn (38962209/400000000) (521980399/5000000000) hp4 hc4 (by norm_num)
  have hi4 : (4782636017/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (2423614977/5000000000) := imul_nn (4782636017/10000000000) (2423614977/5000000000) hp4 hs4 (by norm_num)
  have hS4 : (475898823/250000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (19233356667/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (7085642533/5000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (7180963811/5000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (1829167/4194304) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (1852313/4194304) := rpow_mid 5 (by norm_num) rp30 rp31 h1 h2
  have hx5 : (826495/524288) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (833921/524288) := imul_nn (826495/524288) (833921/524288) hT hL5 (by norm_num)
  have hd5 := dtrig _ (3243/2048) (3713/524288) (by norm_num) hx5
  have hc5 : (-494521/25000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-28088463/5000000000) := cos_encl2 _ (3243/2048) (isub (-494521/25000000) (-28088463/5000000000) (imul_py (-7937141/625000000) (-12699107/1000000000) pt9.1 hd5.1 (by norm_num)) (imul_px (-1106471/156250000) (1106471/156250000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (1999608693/2000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (10000092963/10000000000) := sin_encl2 _ (3243/2048) (iadd (1999608693/2000000000) (10000092963/10000000000) (imul_nn (9998942837/10000000000) (9999193591/10000000000) pt9.2 hd5.1 (by norm_num)) (imul_nx (-224843/2500000000) (224843/2500000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-873573/100000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-6124793/2500000000) := imul_px (-873573/100000000) (-6124793/2500000000) hp5 hc5 (by norm_num)
  have hi5 : (4360220711/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (441629939/1000000000) := imul_nn (4360220711/10000000000) (441629939/1000000000) hp5 hs5 (by norm_num)
  have hS5 : (947429781/500000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (3841771499/2000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (18531505777/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (4694556753/2500000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (6660173/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6754063/16777216) := rpow_mid 6 (by norm_num) rp32 rp33 h1 h2
  have hx6 : (230079/131072) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (232129/131072) := imul_nn (230079/131072) (232129/131072) hT hL6 (by norm_num)
  have hd6 := dtrig _ (3611/2048) (1025/131072) (by norm_num) hx6
  have hc6 : (-397757027/2000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-1835209617/10000000000) := cos_encl2 _ (3611/2048) (isub (-397757027/2000000000) (-1835209617/10000000000) (imul_py (-1912026609/10000000000) (-1911968143/10000000000) pt12.1 hd6.1 (by norm_num)) (imul_px (-38379263/5000000000) (38379263/5000000000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (490012669/500000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (1228807263/1250000000) := sin_encl2 _ (3611/2048) (iadd (490012669/500000000) (1228807263/1250000000) (imul_nn (2453801419/2500000000) (613469113/625000000) pt12.2 hd6.1 (by norm_num)) (imul_nx (-1869037/1250000000) (1869037/1250000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-160126449/2000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-728536459/10000000000) := imul_px (-160126449/2000000000) (-728536459/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (778095519/2000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (3957482181/10000000000) := imul_nn (778095519/2000000000) (3957482181/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (145183707/80000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (4620080259/2500000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (5605495843/2500000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (22735709193/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (768911/2097152) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (3122761/8388608) := rpow_mid 7 (by norm_num) rp34 rp35 h1 h2
  have hx7 : (499645/262144) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (504131/262144) := imul_nn (499645/262144) (504131/262144) hT hL7 (by norm_num)
  have hd7 := dtrig _ (3921/2048) (2243/262144) (by norm_num) hx7
  have hc7 : (-345080047/1000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-411195177/1250000000) := cos_encl2 _ (3921/2048) (isub (-345080047/1000000000) (-411195177/1250000000) (imul_py (-3370242629/10000000000) (-3370119257/10000000000) pt15.1 hd7.1 (by norm_num)) (imul_px (-80557841/10000000000) (80557841/10000000000) pt15.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (4692888973/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (9443796649/10000000000) := sin_encl2 _ (3921/2048) (iadd (4692888973/5000000000) (9443796649/10000000000) (imul_nn (147103359/156250000) (9414959619/10000000000) pt15.2 hd7.1 (by norm_num)) (imul_nx (-2883703/1000000000) (2883703/1000000000) pt15.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-12846023/100000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-1206102351/10000000000) := imul_px (-12846023/100000000) (-1206102351/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (344125171/1000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (878891941/2500000000) := imul_nn (344125171/1000000000) (878891941/2500000000) hp7 hs7 (by norm_num)
  have hS7 : (674534443/400000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (3454843737/2000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (12931617541/5000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (26251276957/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (2871005/8388608) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (5836059/16777216) := rpow_mid 8 (by norm_num) rp36 rp37 h1 h2
  have hx8 : (2135659/1048576) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (2154901/1048576) := imul_nn (2135659/1048576) (2154901/1048576) hT hL8 (by norm_num)
  have hd8 := dtrig _ (2095/1024) (9621/1048576) (by norm_num) hx8
  have hc8 : (-1163970877/2500000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-561563621/1250000000) := cos_encl2 _ (2095/1024) (isub (-1163970877/2500000000) (-561563621/1250000000) (imul_py (-142946641/312500000) (-1143524991/2500000000) pt18.1 hd8.1 (by norm_num)) (imul_px (-20397749/2500000000) (20397749/2500000000) pt18.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8 : (4425057679/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (279200959/312500000) := sin_encl2 _ (2095/1024) (iadd (4425057679/5000000000) (279200959/312500000) (imul_nn (8892085867/10000000000) (8892460179/10000000000) pt18.2 hd8.1 (by norm_num)) (imul_nx (-41970509/10000000000) (41970509/10000000000) pt18.1 hd8.2 (by norm_num)) (by norm_num))
  have hr8 : (-323915611/2000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-1537563289/10000000000) := imul_px (-323915611/2000000000) (-1537563289/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (757239027/2500000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (3107897319/10000000000) := imul_nn (757239027/2500000000) (3107897319/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (762189151/500000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (3934163849/2500000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (2889219119/1000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (7339793569/2500000000) := SI_step 7 hI7 hi8 (by norm_num)
  have e1 := imul_py (-3872692539/5000000000) (-36918537/50000000) hM hS8 (by norm_num)
  have e2 := imul_nn (7076329639/2500000000) (29015121453/10000000000) hT hI8 (by norm_num)
  have e3 := icmul (-323915611/250000000) (-1537563289/1250000000) (((8:ℕ)):ℝ) (by positivity) hr8 (by norm_num)
  have hPR : (3801654519/5000000000) ≤ PRe 8 σ t ∧ PRe 8 σ t ≤ (9330907741/10000000000) := iadd (3801654519/5000000000) (9330907741/10000000000) (iadd (10279966739/5000000000) (21631414053/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (14934143677/10000000000) (7776120733/5000000000) hT hS8 (by norm_num)
  have f2 := imul_py (-14450218589/10000000000) (-13994655107/10000000000) hM hI8 (by norm_num)
  have f3 := icmul (757239027/312500000) (3107897319/1250000000) (((8:ℕ)):ℝ) (by positivity) hi8 (by norm_num)
  have hPI : (508202529/1250000000) ≤ PIm 8 σ t ∧ PIm 8 σ t ≤ (5770811191/10000000000) := isub (508202529/1250000000) (5770811191/10000000000) (isub (452012481/156250000) (6000492011/2000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (3801654519/5000000000)^2 ≤ PRe 8 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (508202529/1250000000)^2 ≤ PIm 8 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 8 σ t (65/128) (33/64) (253/256) (5836059/16777216) (3801654519/5000000000) (508202529/1250000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp8.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx2 (σ t : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (65/128)) (h3 : (253/256) ≤ t) (h4 : t ≤ (319/320)) : ZC σ t := by
  refine ⟨10, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (253/256) ≤ t ∧ t ≤ (319/320) := ⟨h3, h4⟩
  have hM : (-1/2) ≤ σ - 1 ∧ σ - 1 ≤ (-63/128) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2949803/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5931643/8388608) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2 : (718269/1048576) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (724547/1048576) := imul_nn (718269/1048576) (724547/1048576) hT hL2 (by norm_num)
  have hd2 := dtrig _ (1409/2048) (3139/1048576) (by norm_num) hx2
  have hc2 : (7706206467/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (3872129331/5000000000) := cos_encl2 _ (1409/2048) (isub (7706206467/10000000000) (3872129331/5000000000) (imul_nn (965651907/1250000000) (7725249873/10000000000) pt38.1 hd2.1 (by norm_num)) (imul_px (-19008789/10000000000) (19008789/10000000000) pt38.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (790836127/1250000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (3186484917/5000000000) := sin_encl2 _ (1409/2048) (iadd (790836127/1250000000) (3186484917/5000000000) (imul_nn (3174907599/5000000000) (1587460913/2500000000) pt38.2 hd2.1 (by norm_num)) (imul_px (-11563091/5000000000) (11563091/5000000000) pt38.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (5419681299/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (5476019107/10000000000) := imul_nn (5419681299/10000000000) (5476019107/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (4449483451/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (4506371249/10000000000) := imul_nn (4449483451/10000000000) (4506371249/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (15419681299/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (15476019107/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (4449483451/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (4506371249/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9603547/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9686333/16777216) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3 : (1138213/1048576) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (1148379/1048576) := imul_nn (1138213/1048576) (1148379/1048576) hT hL3 (by norm_num)
  have hd3 := dtrig _ (2233/2048) (5083/1048576) (by norm_num) hx3
  have hc3 : (4578868313/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (4664896453/10000000000) := cos_encl2 _ (2233/2048) (isub (4578868313/10000000000) (4664896453/10000000000) (imul_nn (462185523/1000000000) (144434673/312500000) pt39.1 hd3.1 (by norm_num)) (imul_px (-42986917/10000000000) (42986917/10000000000) pt39.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (884529523/1000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (4445104541/5000000000) := sin_encl2 _ (2233/2048) (iadd (884529523/1000000000) (4445104541/5000000000) (imul_nn (443385003/500000000) (2216951063/2500000000) pt39.2 hd3.1 (by norm_num)) (imul_px (-2240483/1000000000) (2240483/1000000000) pt39.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (1310508759/5000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (2693280009/10000000000) := imul_nn (1310508759/5000000000) (2693280009/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (253159429/500000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (1026553221/2000000000) := imul_nn (253159429/500000000) (1026553221/2000000000) hp3 hs3 (by norm_num)
  have hS3 : (18040698817/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (4542324779/2500000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (9512672031/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (4819568677/5000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (2074561/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (4194305/8388608) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4 : (1436539/1048576) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1449093/1048576) := imul_nn (1436539/1048576) (1449093/1048576) hT hL4 (by norm_num)
  have hd4 := dtrig _ (1409/1024) (6277/1048576) (by norm_num) hx4
  have hc4 : (469283183/2500000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (99731341/500000000) := cos_encl2 _ (1409/1024) (isub (469283183/2500000000) (99731341/500000000) (imul_nn (60495701/312500000) (12099357/62500000) pt40.1 hd4.1 (by norm_num)) (imul_px (-587297/100000000) (587297/100000000) pt40.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (9799061293/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (9822414467/10000000000) := sin_encl2 _ (1409/1024) (iadd (9799061293/10000000000) (9822414467/10000000000) (imul_nn (9810649987/10000000000) (9810825773/10000000000) pt40.2 hd4.1 (by norm_num)) (imul_px (-5794347/5000000000) (5794347/5000000000) pt40.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (464227957/5000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (62332103/625000000) := imul_nn (464227957/5000000000) (62332103/625000000) hp4 hc4 (by norm_num)
  have hi4 : (605843973/1250000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (982241681/2000000000) := imul_nn (605843973/1250000000) (982241681/2000000000) hp4 hs4 (by norm_num)
  have hS4 : (18969154731/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (4791653191/2500000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (2871884763/2000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (14550345759/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (7409247/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3751501/8388608) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5 : (1667841/1048576) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1682687/1048576) := imul_nn (1667841/1048576) (1682687/1048576) hT hL5 (by norm_num)
  have hd5 := dtrig _ (409/256) (7423/1048576) (by norm_num) hx5
  have hc5 : (-339332647/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-3090539/156250000) := cos_encl2 _ (409/256) (isub (-339332647/10000000000) (-3090539/156250000) (imul_py (-268566937/10000000000) (-134280103/5000000000) pt41.1 hd5.1 (by norm_num)) (imul_px (-7076571/1000000000) (7076571/1000000000) pt41.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (249856031/250000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (9998294159/10000000000) := sin_encl2 _ (409/256) (iadd (249856031/250000000) (9998294159/10000000000) (imul_nn (9996142459/10000000000) (499819647/500000000) pt41.2 hd5.1 (by norm_num)) (imul_nx (-1901219/10000000000) (1901219/10000000000) pt41.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-18969279/1250000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-873511/100000000) := imul_px (-18969279/1250000000) (-873511/100000000) hp5 hc5 (by norm_num)
  have hi5 : (4413712139/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (894274963/2000000000) := imul_nn (4413712139/10000000000) (894274963/2000000000) hp5 hs5 (by norm_num)
  have hS5 : (18817400499/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (596226927/312500000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (9386567977/5000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (9510860287/5000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (3377029/8388608) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (856159/2097152) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6 : (1856483/1048576) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (1872925/1048576) := imul_nn (1856483/1048576) (1872925/1048576) hT hL6 (by norm_num)
  have hd6 := dtrig _ (1821/1024) (8221/1048576) (by norm_num) hx6
  have hc6 : (-427419167/2000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-247949217/1250000000) := cos_encl2 _ (1821/1024) (isub (-427419167/2000000000) (-247949217/1250000000) (imul_py (-16096691/78125000) (-2060313123/10000000000) pt42.1 hd6.1 (by norm_num)) (imul_px (-76719387/10000000000) (76719387/10000000000) pt42.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (4884493119/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (4900797167/5000000000) := sin_encl2 _ (1821/1024) (iadd (4884493119/5000000000) (4900797167/5000000000) (imul_nn (1223142489/1250000000) (489272033/500000000) pt42.2 hd6.1 (by norm_num)) (imul_nx (-8076837/5000000000) (8076837/5000000000) pt42.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-109058251/1250000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-798541733/10000000000) := imul_px (-109058251/1250000000) (-798541733/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (1966366161/5000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (800297089/2000000000) := imul_nn (1966366161/5000000000) (800297089/2000000000) hp6 hs6 (by norm_num)
  have hS6 : (17944934491/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (18280719931/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (5676467069/2500000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (23023206019/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (6245517/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (3170597/8388608) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7 : (2016523/1048576) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (2034421/1048576) := imul_nn (2016523/1048576) (2034421/1048576) hT hL7 (by norm_num)
  have hd7 := dtrig _ (989/512) (8949/1048576) (by norm_num) hx7
  have hc7 : (-1805245449/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-690133239/2000000000) := cos_encl2 _ (989/512) (isub (-1805245449/5000000000) (-690133239/2000000000) (imul_py (-3530642837/10000000000) (-220657141/625000000) pt43.1 hd7.1 (by norm_num)) (imul_px (-79848061/10000000000) (79848061/10000000000) pt43.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (9325517897/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (9386122687/10000000000) := sin_encl2 _ (989/512) (iadd (9325517897/10000000000) (9386122687/10000000000) (imul_nn (9355649927/10000000000) (9355990657/10000000000) pt43.2 hd7.1 (by norm_num)) (imul_nx (-3013203/1000000000) (3013203/1000000000) pt43.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-682318903/5000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-256910257/2000000000) := imul_px (-682318903/5000000000) (-256910257/2000000000) hp7 hc7 (by norm_num)
  have hi7 : (694306857/2000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (221726391/625000000) := imul_nn (694306857/2000000000) (221726391/625000000) hp7 hs7 (by norm_num)
  have hS7 : (3316059337/2000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (8498084323/5000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (26177402561/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (1062833131/400000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (2918027/8388608) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (1482911/4194304) := rpow_mid 8 (by norm_num) rp19 rp20 h1 h2
  have hx8 : (2154809/1048576) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (2173639/1048576) := imul_nn (2154809/1048576) (2173639/1048576) hT hL8 (by norm_num)
  have hd8 := dtrig _ (4227/2048) (9415/1048576) (by norm_num) hx8
  have hc8 : (-4813281077/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-4654912241/10000000000) := cos_encl2 _ (4227/2048) (isub (-4813281077/10000000000) (-4654912241/10000000000) (imul_py (-4734192077/10000000000) (-4734001241/10000000000) pt44.1 hd8.1 (by norm_num)) (imul_px (-79089/10000000) (79089/10000000) pt44.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8 : (136961091/156250000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (8850880031/10000000000) := sin_encl2 _ (4227/2048) (iadd (136961091/156250000) (8850880031/10000000000) (imul_nn (1761603479/2000000000) (440418623/500000000) pt44.2 hd8.1 (by norm_num)) (imul_nx (-42507571/10000000000) (42507571/10000000000) pt44.1 hd8.2 (by norm_num)) (by norm_num))
  have hr8 : (-1701752533/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-323847761/2000000000) := imul_px (-1701752533/10000000000) (-323847761/2000000000) hp8 hc8 (by norm_num)
  have hi8 : (762283633/2500000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (3129259911/10000000000) := imul_nn (762283633/2500000000) (3129259911/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (1859818019/1250000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (15376929841/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (29226537093/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (14850044093/5000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (687153/2097152) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (699051/2097152) := rpow_mid 9 (by norm_num) rp22 rp23 h1 h2
  have hx9 : (2276957/1048576) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (2297251/1048576) := imul_nn (2276957/1048576) (2297251/1048576) hT hL9 (by norm_num)
  have hd9 := dtrig _ (4467/2048) (10147/1048576) (by norm_num) hx9
  have hc9 : (-9297423/16000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-565202691/1000000000) := cos_encl2 _ (4467/2048) (isub (-9297423/16000000) (-565202691/1000000000) (imul_py (-1432898081/2500000000) (-5731323961/10000000000) pt45.1 hd9.1 (by norm_num)) (imul_px (-79297051/10000000000) (79297051/10000000000) pt45.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9 : (8138592239/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (8249904391/10000000000) := sin_encl2 _ (4467/2048) (iadd (8138592239/10000000000) (8249904391/10000000000) (imul_nn (2048514119/2500000000) (4097220077/5000000000) pt45.2 hd9.1 (by norm_num)) (imul_nx (-55464237/10000000000) (55464237/10000000000) pt45.1 hd9.2 (by norm_num)) (by norm_num))
  have hr9 : (-1936964049/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-185194361/1000000000) := imul_px (-1936964049/10000000000) (-185194361/1000000000) hp9 hc9 (by norm_num)
  have hi9 : (1333345907/5000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (1374984721/5000000000) := imul_nn (1333345907/5000000000) (1374984721/5000000000) hp9 hs9 (by norm_num)
  have hS9 : (12941580103/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (13524986231/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (31893228907/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (8112514407/2500000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (5210833/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (331589/1048576) := rpow_mid 10 (by norm_num) rp47 rp48 h1 h2
  have hx10 : (2386141/1048576) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (2407203/1048576) := imul_nn (2386141/1048576) (2407203/1048576) hT hL10 (by norm_num)
  have hd10 := dtrig _ (4681/2048) (10531/1048576) (by norm_num) hx10
  have hc10 : (-207214781/312500000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (-6478852209/10000000000) := cos_encl2 _ (4681/2048) (isub (-207214781/312500000) (-6478852209/10000000000) (imul_py (-3277513947/5000000000) (-6554697307/10000000000) pt46.1 hd10.1 (by norm_num)) (imul_px (-37922549/5000000000) (37922549/5000000000) pt46.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10 : (748571357/1000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (1523552123/2000000000) := sin_encl2 _ (4681/2048) (iadd (748571357/1000000000) (1523552123/2000000000) (imul_nn (7551546661/10000000000) (1887981881/2500000000) pt46.2 hd10.1 (by norm_num)) (imul_nx (-65833091/10000000000) (65833091/10000000000) pt46.1 hd10.2 (by norm_num)) (by norm_num))
  have hr10 : (-2096867127/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (-402453147/2000000000) := imul_px (-2096867127/10000000000) (-402453147/2000000000) hp10 hc10 (by norm_num)
  have hi10 : (1162493327/5000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (2408948541/10000000000) := imul_nn (1162493327/5000000000) (2408948541/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (677794561/625000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (719545031/625000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (34218215561/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (34859006169/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have e1 := imul_py (-719545031/1250000000) (-5337632167/10000000000) hM hS10 (by norm_num)
  have e2 := imul_nn (33817220847/10000000000) (1390002871/400000000) hT hI10 (by norm_num)
  have e3 := icmul (-2096867127/1000000000) (-402453147/200000000) (((10:ℕ)):ℝ) (by positivity) hr10 (by norm_num)
  have hPR : (7092189329/10000000000) ≤ PRe 10 σ t ∧ PRe 10 σ t ≤ (4644891129/5000000000) := iadd (7092189329/10000000000) (4644891129/5000000000) (iadd (28060860599/10000000000) (3676554951/1250000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (2143525299/2000000000) (2295348649/2000000000) hT hS10 (by norm_num)
  have f2 := imul_py (-3485900617/2000000000) (-16841777971/10000000000) hM hI10 (by norm_num)
  have f3 := icmul (1162493327/500000000) (2408948541/1000000000) (((10:ℕ)):ℝ) (by positivity) hi10 (by norm_num)
  have hPI : (216869941/625000000) ≤ PIm 10 σ t ∧ PIm 10 σ t ≤ (565637979/1000000000) := isub (216869941/625000000) (565637979/1000000000) (isub (13779702233/5000000000) (2890624633/1000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (7092189329/10000000000)^2 ≤ PRe 10 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (216869941/625000000)^2 ≤ PIm 10 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 10 σ t (1/2) (65/128) (319/320) (331589/1048576) (7092189329/10000000000) (216869941/625000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp10.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx3 (σ t : ℝ) (h1 : (65/128) ≤ σ) (h2 : σ ≤ (33/64)) (h3 : (253/256) ≤ t) (h4 : t ≤ (319/320)) : ZC σ t := by
  refine ⟨8, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (253/256) ≤ t ∧ t ≤ (319/320) := ⟨h3, h4⟩
  have hM : (-63/128) ≤ σ - 1 ∧ σ - 1 ≤ (-31/64) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (5867745/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11799217/16777216) := rpow_mid 2 (by norm_num) rp24 rp25 h1 h2
  have hx2 : (718269/1048576) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (724547/1048576) := imul_nn (718269/1048576) (724547/1048576) hT hL2 (by norm_num)
  have hd2 := dtrig _ (1409/2048) (3139/1048576) (by norm_num) hx2
  have hc2 : (7706206467/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (3872129331/5000000000) := cos_encl2 _ (1409/2048) (isub (7706206467/10000000000) (3872129331/5000000000) (imul_nn (965651907/1250000000) (7725249873/10000000000) pt38.1 hd2.1 (by norm_num)) (imul_px (-19008789/10000000000) (19008789/10000000000) pt38.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (790836127/1250000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (3186484917/5000000000) := sin_encl2 _ (1409/2048) (iadd (790836127/1250000000) (3186484917/5000000000) (imul_nn (3174907599/5000000000) (1587460913/2500000000) pt38.2 hd2.1 (by norm_num)) (imul_px (-11563091/5000000000) (11563091/5000000000) pt38.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (5390412147/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (2723222627/5000000000) := imul_nn (5390412147/10000000000) (2723222627/5000000000) hp2 hc2 (by norm_num)
  have hi2 : (2212726941/5000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (560254261/1250000000) := imul_nn (2212726941/5000000000) (560254261/1250000000) hp2 hs2 (by norm_num)
  have hS2 : (15390412147/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (7723222627/5000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (2212726941/5000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (560254261/1250000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9521473/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (300111/524288) := rpow_mid 3 (by norm_num) rp26 rp27 h1 h2
  have hx3 : (1138213/1048576) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (1148379/1048576) := imul_nn (1138213/1048576) (1148379/1048576) hT hL3 (by norm_num)
  have hd3 := dtrig _ (2233/2048) (5083/1048576) (by norm_num) hx3
  have hc3 : (4578868313/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (4664896453/10000000000) := cos_encl2 _ (2233/2048) (isub (4578868313/10000000000) (4664896453/10000000000) (imul_nn (462185523/1000000000) (144434673/312500000) pt39.1 hd3.1 (by norm_num)) (imul_px (-42986917/10000000000) (42986917/10000000000) pt39.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (884529523/1000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (4445104541/5000000000) := sin_encl2 _ (2233/2048) (iadd (884529523/1000000000) (4445104541/5000000000) (imul_nn (443385003/500000000) (2216951063/2500000000) pt39.2 hd3.1 (by norm_num)) (imul_px (-2240483/1000000000) (2240483/1000000000) pt39.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (2598617733/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (1335131397/5000000000) := imul_nn (2598617733/10000000000) (1335131397/5000000000) hp3 hc3 (by norm_num)
  have hi3 : (501991747/1000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (5088900639/10000000000) := imul_nn (501991747/1000000000) (5088900639/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (449725747/250000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (1132294253/625000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (1180671419/1250000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (9570934727/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (8208855/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (8298249/16777216) := rpow_mid 4 (by norm_num) rp28 rp29 h1 h2
  have hx4 : (1436539/1048576) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1449093/1048576) := imul_nn (1436539/1048576) (1449093/1048576) hT hL4 (by norm_num)
  have hd4 := dtrig _ (1409/1024) (6277/1048576) (by norm_num) hx4
  have hc4 : (469283183/2500000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (99731341/500000000) := cos_encl2 _ (1409/1024) (isub (469283183/2500000000) (99731341/500000000) (imul_nn (60495701/312500000) (12099357/62500000) pt40.1 hd4.1 (by norm_num)) (imul_px (-587297/100000000) (587297/100000000) pt40.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (9799061293/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (9822414467/10000000000) := sin_encl2 _ (1409/1024) (iadd (9799061293/10000000000) (9822414467/10000000000) (imul_nn (9810649987/10000000000) (9810825773/10000000000) pt40.2 hd4.1 (by norm_num)) (imul_px (-5794347/5000000000) (5794347/5000000000) pt40.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (114806819/1250000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (986570717/10000000000) := imul_nn (114806819/1250000000) (986570717/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (4794542389/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (1214576379/2500000000) := imul_nn (4794542389/10000000000) (1214576379/2500000000) hp4 hs4 (by norm_num)
  have hS4 : (1181717777/625000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (3820655753/2000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (14239913741/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (14429240243/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (1829167/4194304) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (1852313/4194304) := rpow_mid 5 (by norm_num) rp30 rp31 h1 h2
  have hx5 : (1667841/1048576) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1682687/1048576) := imul_nn (1667841/1048576) (1682687/1048576) hT hL5 (by norm_num)
  have hd5 := dtrig _ (409/256) (7423/1048576) (by norm_num) hx5
  have hc5 : (-339332647/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-3090539/156250000) := cos_encl2 _ (409/256) (isub (-339332647/10000000000) (-3090539/156250000) (imul_py (-268566937/10000000000) (-134280103/5000000000) pt41.1 hd5.1 (by norm_num)) (imul_px (-7076571/1000000000) (7076571/1000000000) pt41.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (249856031/250000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (9998294159/10000000000) := sin_encl2 _ (409/256) (iadd (249856031/250000000) (9998294159/10000000000) (imul_nn (9996142459/10000000000) (499819647/500000000) pt41.2 hd5.1 (by norm_num)) (imul_nx (-1901219/10000000000) (1901219/10000000000) pt41.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-9366129/625000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-43129821/5000000000) := imul_px (-9366129/625000000) (-43129821/5000000000) hp5 hc5 (by norm_num)
  have hi5 : (1089640633/2500000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (137984531/312500000) := imul_nn (1089640633/2500000000) (137984531/312500000) hp5 hs5 (by norm_num)
  have hS5 : (36635989/19531250) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (19017019123/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (18598476273/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (3768949047/2000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (6660173/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6754063/16777216) := rpow_mid 6 (by norm_num) rp32 rp33 h1 h2
  have hx6 : (1856483/1048576) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (1872925/1048576) := imul_nn (1856483/1048576) (1872925/1048576) hT hL6 (by norm_num)
  have hd6 := dtrig _ (1821/1024) (8221/1048576) (by norm_num) hx6
  have hc6 : (-427419167/2000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-247949217/1250000000) := cos_encl2 _ (1821/1024) (isub (-427419167/2000000000) (-247949217/1250000000) (imul_py (-16096691/78125000) (-2060313123/10000000000) pt42.1 hd6.1 (by norm_num)) (imul_px (-76719387/10000000000) (76719387/10000000000) pt42.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (4884493119/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (4900797167/5000000000) := sin_encl2 _ (1821/1024) (iadd (4884493119/5000000000) (4900797167/5000000000) (imul_nn (1223142489/1250000000) (489272033/500000000) pt42.2 hd6.1 (by norm_num)) (imul_nx (-8076837/5000000000) (8076837/5000000000) pt42.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-430169103/5000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-393720789/5000000000) := imul_px (-430169103/5000000000) (-393720789/5000000000) hp6 hc6 (by norm_num)
  have hi6 : (3878065251/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (3945862391/10000000000) := imul_nn (3878065251/10000000000) (3945862391/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (8948644081/5000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (3645915509/2000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (5619135381/2500000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (11395303813/5000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (768911/2097152) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (3122761/8388608) := rpow_mid 7 (by norm_num) rp34 rp35 h1 h2
  have hx7 : (2016523/1048576) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (2034421/1048576) := imul_nn (2016523/1048576) (2034421/1048576) hT hL7 (by norm_num)
  have hd7 := dtrig _ (989/512) (8949/1048576) (by norm_num) hx7
  have hc7 : (-1805245449/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-690133239/2000000000) := cos_encl2 _ (989/512) (isub (-1805245449/5000000000) (-690133239/2000000000) (imul_py (-3530642837/10000000000) (-220657141/625000000) pt43.1 hd7.1 (by norm_num)) (imul_px (-79848061/10000000000) (79848061/10000000000) pt43.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (9325517897/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (9386122687/10000000000) := sin_encl2 _ (989/512) (iadd (9325517897/10000000000) (9386122687/10000000000) (imul_nn (9355649927/10000000000) (9355990657/10000000000) pt43.2 hd7.1 (by norm_num)) (imul_nx (-3013203/1000000000) (3013203/1000000000) pt43.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-1344048997/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-1265170667/10000000000) := imul_px (-1344048997/10000000000) (-1265170667/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (854789411/2500000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (3494097933/10000000000) := imul_nn (854789411/2500000000) (3494097933/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (3310647833/2000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (8482203439/5000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (809240599/312500000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (26284705559/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (2871005/8388608) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (5836059/16777216) := rpow_mid 8 (by norm_num) rp36 rp37 h1 h2
  have hx8 : (2154809/1048576) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (2173639/1048576) := imul_nn (2154809/1048576) (2173639/1048576) hT hL8 (by norm_num)
  have hd8 := dtrig _ (4227/2048) (9415/1048576) (by norm_num) hx8
  have hc8 : (-4813281077/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-4654912241/10000000000) := cos_encl2 _ (4227/2048) (isub (-4813281077/10000000000) (-4654912241/10000000000) (imul_py (-4734192077/10000000000) (-4734001241/10000000000) pt44.1 hd8.1 (by norm_num)) (imul_px (-79089/10000000) (79089/10000000) pt44.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8 : (136961091/156250000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (8850880031/10000000000) := sin_encl2 _ (4227/2048) (iadd (136961091/156250000) (8850880031/10000000000) (imul_nn (1761603479/2000000000) (440418623/500000000) pt44.2 hd8.1 (by norm_num)) (imul_nx (-42507571/10000000000) (42507571/10000000000) pt44.1 hd8.2 (by norm_num)) (by norm_num))
  have hr8 : (-1674329779/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-318629177/2000000000) := imul_px (-1674329779/10000000000) (-318629177/2000000000) hp8 hc8 (by norm_num)
  have hi8 : (119999993/400000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (3078833703/10000000000) := imul_nn (119999993/400000000) (3078833703/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (7439454693/5000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (15371260993/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (28895698993/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (14681769631/5000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have e1 := imul_py (-189138563/250000000) (-7206971733/10000000000) hM hS8 (by norm_num)
  have e2 := imul_nn (356963469/125000000) (14635889101/5000000000) hT hI8 (by norm_num)
  have e3 := icmul (-1674329779/1250000000) (-318629177/250000000) (((8:ℕ)):ℝ) (by positivity) hr8 (by norm_num)
  have hPR : (14837689/19531250) ≤ PRe 8 σ t ∧ PRe 8 σ t ≤ (9319639389/10000000000) := iadd (14837689/19531250) (9319639389/10000000000) (iadd (4198307/2000000) (22064806469/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (7352273583/5000000000) (15323225803/10000000000) hT hS8 (by norm_num)
  have f2 := imul_py (-14452366981/10000000000) (-13996354199/10000000000) hM hI8 (by norm_num)
  have f3 := icmul (119999993/50000000) (3078833703/1250000000) (((8:ℕ)):ℝ) (by positivity) hi8 (by norm_num)
  have hPI : (4070231741/10000000000) ≤ PIm 8 σ t ∧ PIm 8 σ t ≤ (721949273/1250000000) := isub (4070231741/10000000000) (721949273/1250000000) (isub (5740180273/2000000000) (1860974549/625000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (14837689/19531250)^2 ≤ PRe 8 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (4070231741/10000000000)^2 ≤ PIm 8 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 8 σ t (65/128) (33/64) (319/320) (5836059/16777216) (14837689/19531250) (4070231741/10000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp8.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx4 (σ t : ℝ) (h1 : (33/64) ≤ σ) (h2 : σ ≤ (17/32)) (h3 : (627/640) ≤ t) (h4 : t ≤ (253/256)) : ZC σ t := by
  refine ⟨9, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (627/640) ≤ t ∧ t ≤ (253/256) := ⟨h3, h4⟩
  have hM : (-31/64) ≤ σ - 1 ∧ σ - 1 ≤ (-15/32) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11609075/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11735495/16777216) := rpow_mid 2 (by norm_num) rp49 rp50 h1 h2
  have hx2 : (356027/524288) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (359237/524288) := imul_nn (356027/524288) (359237/524288) hT hL2 (by norm_num)
  have hd2 := dtrig _ (1397/2048) (1605/524288) (by norm_num) hx2
  have hc2 : (154859739/200000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (3890811501/5000000000) := cos_encl2 _ (1397/2048) (isub (154859739/200000000) (3890811501/5000000000) (imul_nn (7762286789/10000000000) (7762323163/10000000000) pt0.1 hd2.1 (by norm_num)) (imul_px (-19299839/10000000000) (19299839/10000000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (196271171/312500000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (6328232531/10000000000) := sin_encl2 _ (1397/2048) (iadd (196271171/312500000) (6328232531/10000000000) (imul_nn (630444023/1000000000) (6304469773/10000000000) pt0.2 hd2.1 (by norm_num)) (imul_px (-11881379/5000000000) (11881379/5000000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (133944923/250000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (2721583779/5000000000) := imul_nn (133944923/250000000) (2721583779/5000000000) hp2 hc2 (by norm_num)
  have hi2 : (434594487/1000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (2213267721/5000000000) := imul_nn (434594487/1000000000) (2213267721/5000000000) hp2 hs2 (by norm_num)
  have hS2 : (383944923/250000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (7721583779/5000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (434594487/1000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (2213267721/5000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (146241/262144) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4760739/8388608) := rpow_mid 3 (by norm_num) rp51 rp52 h1 h2
  have hx3 : (564289/524288) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (569279/524288) := imul_nn (564289/524288) (569279/524288) hT hL3 (by norm_num)
  have hd3 := dtrig _ (1107/1024) (2495/524288) (by norm_num) hx3
  have hc3 : (4661931309/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (4745973673/10000000000) := cos_encl2 _ (1107/1024) (isub (4661931309/10000000000) (4745973673/10000000000) (imul_nn (2351962929/5000000000) (1175994781/2500000000) pt3.1 hd3.1 (by norm_num)) (imul_px (-41994549/10000000000) (41994549/10000000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (440102941/500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (34558319/39062500) := sin_encl2 _ (1107/1024) (iadd (440102941/500000000) (34558319/39062500) (imul_nn (220611107/250000000) (2206136051/2500000000) pt3.2 hd3.1 (by norm_num)) (imul_px (-1119273/500000000) (1119273/500000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (104029159/400000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (2693455453/10000000000) := imul_nn (104029159/400000000) (2693455453/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (24551809/50000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (627605961/1250000000) := imul_nn (24551809/50000000) (627605961/1250000000) hp3 hs3 (by norm_num)
  have hS3 : (3591705179/2000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (18136623011/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (925630667/1000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (944738313/1000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (2008239/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (2052215/4194304) := rpow_mid 4 (by norm_num) rp53 rp54 h1 h2
  have hx4 : (356027/262144) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (359237/262144) := imul_nn (356027/262144) (359237/262144) hT hL4 (by norm_num)
  have hd4 := dtrig _ (1397/1024) (1605/262144) (by norm_num) hx4
  have hc4 : (398153821/2000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (2110656813/10000000000) := cos_encl2 _ (1397/1024) (isub (398153821/2000000000) (2110656813/10000000000) (imul_nn (102534687/500000000) (1025366089/5000000000) pt6.1 hd4.1 (by norm_num)) (imul_px (-11984927/2000000000) (11984927/2000000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (9774727111/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (9800022141/10000000000) := sin_encl2 _ (1397/1024) (iadd (9774727111/10000000000) (9800022141/10000000000) (imul_nn (4893641451/5000000000) (195749327/200000000) pt6.2 hd4.1 (by norm_num)) (imul_px (-12555791/10000000000) (12555791/10000000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (953183211/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (1032715219/10000000000) := imul_nn (953183211/10000000000) (1032715219/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (2340076947/5000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (59937693/125000000) := imul_nn (2340076947/5000000000) (59937693/125000000) hp4 hs4 (by norm_num)
  have hS4 : (9455854553/5000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (1916933823/1000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (3484115141/2500000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (1424239857/1000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (3567483/8388608) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (7316673/16777216) := rpow_mid 5 (by norm_num) rp55 rp56 h1 h2
  have hx5 : (826495/524288) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (833921/524288) := imul_nn (826495/524288) (833921/524288) hT hL5 (by norm_num)
  have hd5 := dtrig _ (3243/2048) (3713/524288) (by norm_num) hx5
  have hc5 : (-494521/25000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-28088463/5000000000) := cos_encl2 _ (3243/2048) (isub (-494521/25000000) (-28088463/5000000000) (imul_py (-7937141/625000000) (-12699107/1000000000) pt9.1 hd5.1 (by norm_num)) (imul_px (-1106471/156250000) (1106471/156250000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (1999608693/2000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (10000092963/10000000000) := sin_encl2 _ (3243/2048) (iadd (1999608693/2000000000) (10000092963/10000000000) (imul_nn (9998942837/10000000000) (9999193591/10000000000) pt9.2 hd5.1 (by norm_num)) (imul_nx (-224843/2500000000) (224843/2500000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-43132883/5000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-597269/250000000) := imul_px (-43132883/5000000000) (-597269/250000000) hp5 hc5 (by norm_num)
  have hi5 : (4251939069/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (4361117493/10000000000) := imul_nn (4251939069/10000000000) (4361117493/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (941272167/500000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (1914544747/1000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (18188399633/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (18603516063/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (6476299/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (3330089/8388608) := rpow_mid 6 (by norm_num) rp57 rp58 h1 h2
  have hx6 : (230079/131072) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (232129/131072) := imul_nn (230079/131072) (232129/131072) hT hL6 (by norm_num)
  have hd6 := dtrig _ (3611/2048) (1025/131072) (by norm_num) hx6
  have hc6 : (-397757027/2000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-1835209617/10000000000) := cos_encl2 _ (3611/2048) (isub (-397757027/2000000000) (-1835209617/10000000000) (imul_py (-1912026609/10000000000) (-1911968143/10000000000) pt12.1 hd6.1 (by norm_num)) (imul_px (-38379263/5000000000) (38379263/5000000000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (490012669/500000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (1228807263/1250000000) := sin_encl2 _ (3611/2048) (iadd (490012669/500000000) (1228807263/1250000000) (imul_nn (2453801419/2500000000) (613469113/625000000) pt12.2 hd6.1 (by norm_num)) (imul_nx (-1869037/1250000000) (1869037/1250000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-789503039/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-70842303/1000000000) := imul_px (-789503039/10000000000) (-70842303/1000000000) hp6 hc6 (by norm_num)
  have hi6 : (1891534661/5000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (3902471113/10000000000) := imul_nn (1891534661/5000000000) (3902471113/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (18035940301/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (460925611/250000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (4394293791/2000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (2813248397/1250000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (5967073/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (6151293/16777216) := rpow_mid 7 (by norm_num) rp59 rp60 h1 h2
  have hx7 : (499645/262144) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (504131/262144) := imul_nn (499645/262144) (504131/262144) hT hL7 (by norm_num)
  have hd7 := dtrig _ (3921/2048) (2243/262144) (by norm_num) hx7
  have hc7 : (-345080047/1000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-411195177/1250000000) := cos_encl2 _ (3921/2048) (isub (-345080047/1000000000) (-411195177/1250000000) (imul_py (-3370242629/10000000000) (-3370119257/10000000000) pt15.1 hd7.1 (by norm_num)) (imul_px (-80557841/10000000000) (80557841/10000000000) pt15.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (4692888973/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (9443796649/10000000000) := sin_encl2 _ (3921/2048) (iadd (4692888973/5000000000) (9443796649/10000000000) (imul_nn (147103359/156250000) (9414959619/10000000000) pt15.2 hd7.1 (by norm_num)) (imul_nx (-2883703/1000000000) (2883703/1000000000) pt15.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-1265220927/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-1169982737/10000000000) := imul_px (-1265220927/10000000000) (-1169982737/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (1669097607/5000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (865631703/2500000000) := imul_nn (1669097607/5000000000) (865631703/2500000000) hp7 hs7 (by norm_num)
  have hS7 : (8385359687/5000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (17267041703/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (25309664169/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (6492128497/2500000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5558443/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (5742015/16777216) := rpow_mid 8 (by norm_num) rp61 rp62 h1 h2
  have hx8 : (2135659/1048576) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (2154901/1048576) := imul_nn (2135659/1048576) (2154901/1048576) hT hL8 (by norm_num)
  have hd8 := dtrig _ (2095/1024) (9621/1048576) (by norm_num) hx8
  have hc8 : (-1163970877/2500000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-561563621/1250000000) := cos_encl2 _ (2095/1024) (isub (-1163970877/2500000000) (-561563621/1250000000) (imul_py (-142946641/312500000) (-1143524991/2500000000) pt18.1 hd8.1 (by norm_num)) (imul_px (-20397749/2500000000) (20397749/2500000000) pt18.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8 : (4425057679/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (279200959/312500000) := sin_encl2 _ (2095/1024) (iadd (4425057679/5000000000) (279200959/312500000) (imul_nn (8892085867/10000000000) (8892460179/10000000000) pt18.2 hd8.1 (by norm_num)) (imul_nx (-41970509/10000000000) (41970509/10000000000) pt18.1 hd8.2 (by norm_num)) (by norm_num))
  have hr8 : (-159347969/1000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-297681749/2000000000) := imul_px (-159347969/1000000000) (-297681749/2000000000) hp8 hc8 (by norm_num)
  have hi8 : (58642461/200000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (3057815733/10000000000) := imul_nn (58642461/200000000) (3057815733/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (3794309921/2500000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (7889316479/5000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (28241787219/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (29026329721/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (326331/1048576) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (2701835/8388608) := rpow_mid 9 (by norm_num) rp63 rp64 h1 h2
  have hx9 : (2257157/1048576) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (2277115/1048576) := imul_nn (2257157/1048576) (2277115/1048576) hT hL9 (by norm_num)
  have hd9 := dtrig _ (1107/512) (9979/1048576) (by norm_num) hx9
  have hc9 : (-5653524757/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-5495254969/10000000000) := cos_encl2 _ (1107/512) (isub (-5653524757/10000000000) (-5495254969/10000000000) (imul_py (-2787258041/5000000000) (-1393565911/2500000000) pt21.1 hd9.1 (by norm_num)) (imul_px (-3160347/400000000) (3160347/400000000) pt21.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9 : (4124333651/5000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (8355145429/10000000000) := sin_encl2 _ (1107/512) (iadd (4124333651/5000000000) (8355145429/10000000000) (imul_nn (8301718389/10000000000) (4151047171/5000000000) pt21.2 hd9.1 (by norm_num)) (imul_nx (-53051087/10000000000) (53051087/10000000000) pt21.1 hd9.2 (by norm_num)) (by norm_num))
  have hr9 : (-113806807/625000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-342039499/2000000000) := imul_px (-113806807/625000000) (-342039499/2000000000) hp9 hc9 (by norm_num)
  have hi9 : (1283548283/5000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (2691057247/10000000000) := imul_nn (1283548283/5000000000) (2691057247/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (3339082693/2500000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (14068435463/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (6161776757/2000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (3964673371/1250000000) := SI_step 8 hI8 hi9 (by norm_num)
  have e1 := imul_py (-1703599607/2500000000) (-6260780049/10000000000) hM hS9 (by norm_num)
  have e2 := imul_nn (30183078333/10000000000) (783642471/250000000) hT hI9 (by norm_num)
  have e3 := icmul (-1024261263/625000000) (-3078355491/2000000000) (((9:ℕ)):ℝ) (by positivity) hr9 (by norm_num)
  have hPR : (6980499697/10000000000) ≤ PRe 9 σ t ∧ PRe 9 σ t ≤ (1211642667/1250000000) := iadd (6980499697/10000000000) (1211642667/1250000000) (iadd (4673735981/2000000000) (25084918791/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (13085030303/10000000000) (2780714197/2000000000) hT hS9 (by norm_num)
  have f2 := imul_py (-15363109313/10000000000) (-7220832137/5000000000) hM hI9 (by norm_num)
  have f3 := icmul (11551934547/5000000000) (24219515223/10000000000) (((9:ℕ)):ℝ) (by positivity) hi9 (by norm_num)
  have hPI : (1653589677/5000000000) ≤ PIm 9 σ t ∧ PIm 9 σ t ≤ (1540702801/2500000000) := isub (1653589677/5000000000) (1540702801/2500000000) (isub (27526694577/10000000000) (14633340149/5000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (6980499697/10000000000)^2 ≤ PRe 9 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (1653589677/5000000000)^2 ≤ PIm 9 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 9 σ t (33/64) (17/32) (253/256) (2701835/8388608) (6980499697/10000000000) (1653589677/5000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp9.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx5 (σ t : ℝ) (h1 : (33/64) ≤ σ) (h2 : σ ≤ (67/128)) (h3 : (253/256) ≤ t) (h4 : t ≤ (319/320)) : ZC σ t := by
  refine ⟨7, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (253/256) ≤ t ∧ t ≤ (319/320) := ⟨h3, h4⟩
  have hM : (-31/64) ≤ σ - 1 ∧ σ - 1 ≤ (-61/128) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11672111/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11735495/16777216) := rpow_mid 2 (by norm_num) rp65 rp66 h1 h2
  have hx2 : (718269/1048576) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (724547/1048576) := imul_nn (718269/1048576) (724547/1048576) hT hL2 (by norm_num)
  have hd2 := dtrig _ (1409/2048) (3139/1048576) (by norm_num) hx2
  have hc2 : (7706206467/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (3872129331/5000000000) := cos_encl2 _ (1409/2048) (isub (7706206467/10000000000) (3872129331/5000000000) (imul_nn (965651907/1250000000) (7725249873/10000000000) pt38.1 hd2.1 (by norm_num)) (imul_px (-19008789/10000000000) (19008789/10000000000) pt38.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (790836127/1250000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (3186484917/5000000000) := sin_encl2 _ (1409/2048) (iadd (790836127/1250000000) (3186484917/5000000000) (imul_nn (3174907599/5000000000) (1587460913/2500000000) pt38.2 hd2.1 (by norm_num)) (imul_px (-11563091/5000000000) (11563091/5000000000) pt38.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (83770321/156250000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (216681263/400000000) := imul_nn (83770321/156250000) (216681263/400000000) hp2 hc2 (by norm_num)
  have hi2 : (2200776829/5000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (2228914369/5000000000) := imul_nn (2200776829/5000000000) (2228914369/5000000000) hp2 hs2 (by norm_num)
  have hS2 : (240020321/156250000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (616681263/400000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (2200776829/5000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (2228914369/5000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9440101/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4760739/8388608) := rpow_mid 3 (by norm_num) rp67 rp68 h1 h2
  have hx3 : (1138213/1048576) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (1148379/1048576) := imul_nn (1138213/1048576) (1148379/1048576) hT hL3 (by norm_num)
  have hd3 := dtrig _ (2233/2048) (5083/1048576) (by norm_num) hx3
  have hc3 : (4578868313/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (4664896453/10000000000) := cos_encl2 _ (2233/2048) (isub (4578868313/10000000000) (4664896453/10000000000) (imul_nn (462185523/1000000000) (144434673/312500000) pt39.1 hd3.1 (by norm_num)) (imul_px (-42986917/10000000000) (42986917/10000000000) pt39.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (884529523/1000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (4445104541/5000000000) := sin_encl2 _ (2233/2048) (iadd (884529523/1000000000) (4445104541/5000000000) (imul_nn (443385003/500000000) (2216951063/2500000000) pt39.2 hd3.1 (by norm_num)) (imul_px (-2240483/1000000000) (2240483/1000000000) pt39.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (2576409539/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (33093027/125000000) := imul_nn (2576409539/10000000000) (33093027/125000000) hp3 hc3 (by norm_num)
  have hi3 : (4977016469/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (504540981/1000000000) := imul_nn (4977016469/10000000000) (504540981/1000000000) hp3 hs3 (by norm_num)
  have hS3 : (17937710083/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (3612894747/2000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (9378570127/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (2375809637/2500000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (8120429/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (2052215/4194304) := rpow_mid 4 (by norm_num) rp69 rp70 h1 h2
  have hx4 : (1436539/1048576) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1449093/1048576) := imul_nn (1436539/1048576) (1449093/1048576) hT hL4 (by norm_num)
  have hd4 := dtrig _ (1409/1024) (6277/1048576) (by norm_num) hx4
  have hc4 : (469283183/2500000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (99731341/500000000) := cos_encl2 _ (1409/1024) (isub (469283183/2500000000) (99731341/500000000) (imul_nn (60495701/312500000) (12099357/62500000) pt40.1 hd4.1 (by norm_num)) (imul_px (-587297/100000000) (587297/100000000) pt40.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (9799061293/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (9822414467/10000000000) := sin_encl2 _ (1409/1024) (iadd (9799061293/10000000000) (9822414467/10000000000) (imul_nn (9810649987/10000000000) (9810825773/10000000000) pt40.2 hd4.1 (by norm_num)) (imul_px (-5794347/5000000000) (5794347/5000000000) pt40.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (113570117/1250000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (487971673/5000000000) := imul_nn (113570117/1250000000) (487971673/5000000000) hp4 hc4 (by norm_num)
  have hi4 : (4742895453/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (300373231/625000000) := imul_nn (4742895453/10000000000) (300373231/625000000) hp4 hs4 (by norm_num)
  have hS4 : (18846271019/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (19040417081/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (706073279/500000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (3577302561/2500000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (3612623/8388608) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (7316673/16777216) := rpow_mid 5 (by norm_num) rp71 rp72 h1 h2
  have hx5 : (1667841/1048576) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1682687/1048576) := imul_nn (1667841/1048576) (1682687/1048576) hT hL5 (by norm_num)
  have hd5 := dtrig _ (409/256) (7423/1048576) (by norm_num) hx5
  have hc5 : (-339332647/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-3090539/156250000) := cos_encl2 _ (409/256) (isub (-339332647/10000000000) (-3090539/156250000) (imul_py (-268566937/10000000000) (-134280103/5000000000) pt41.1 hd5.1 (by norm_num)) (imul_px (-7076571/1000000000) (7076571/1000000000) pt41.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (249856031/250000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (9998294159/10000000000) := sin_encl2 _ (409/256) (iadd (249856031/250000000) (9998294159/10000000000) (imul_nn (9996142459/10000000000) (499819647/500000000) pt41.2 hd5.1 (by norm_num)) (imul_nx (-1901219/10000000000) (1901219/10000000000) pt41.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-147985579/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-3407273/400000000) := imul_px (-147985579/10000000000) (-3407273/400000000) hp5 hc5 (by norm_num)
  have hi5 : (860820431/2000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (4360333021/10000000000) := imul_nn (860820431/2000000000) (4360333021/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (29216071/15625000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (2369404407/1250000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (3685113547/2000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (3733908653/2000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (820949/2097152) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (3330089/8388608) := rpow_mid 6 (by norm_num) rp73 rp74 h1 h2
  have hx6 : (1856483/1048576) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (1872925/1048576) := imul_nn (1856483/1048576) (1872925/1048576) hT hL6 (by norm_num)
  have hd6 := dtrig _ (1821/1024) (8221/1048576) (by norm_num) hx6
  have hc6 : (-427419167/2000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-247949217/1250000000) := cos_encl2 _ (1821/1024) (isub (-427419167/2000000000) (-247949217/1250000000) (imul_py (-16096691/78125000) (-2060313123/10000000000) pt42.1 hd6.1 (by norm_num)) (imul_px (-76719387/10000000000) (76719387/10000000000) pt42.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (4884493119/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (4900797167/5000000000) := sin_encl2 _ (1821/1024) (iadd (4884493119/5000000000) (4900797167/5000000000) (imul_nn (1223142489/1250000000) (489272033/500000000) pt42.2 hd6.1 (by norm_num)) (imul_nx (-8076837/5000000000) (8076837/5000000000) pt42.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-53023691/625000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-194123899/2500000000) := imul_px (-53023691/625000000) (-194123899/2500000000) hp6 hc6 (by norm_num)
  have hi6 : (956039367/2500000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (778202569/2000000000) := imul_nn (956039367/2500000000) (778202569/2000000000) hp6 hs6 (by norm_num)
  have hS6 : (1115619149/625000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (908936983/500000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (22249725203/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (2256055611/1000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (378655/1048576) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (6151293/16777216) := rpow_mid 7 (by norm_num) rp75 rp76 h1 h2
  have hx7 : (2016523/1048576) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (2034421/1048576) := imul_nn (2016523/1048576) (2034421/1048576) hT hL7 (by norm_num)
  have hd7 := dtrig _ (989/512) (8949/1048576) (by norm_num) hx7
  have hc7 : (-1805245449/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-690133239/2000000000) := cos_encl2 _ (989/512) (isub (-1805245449/5000000000) (-690133239/2000000000) (imul_py (-3530642837/10000000000) (-220657141/625000000) pt43.1 hd7.1 (by norm_num)) (imul_px (-79848061/10000000000) (79848061/10000000000) pt43.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (9325517897/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (9386122687/10000000000) := sin_encl2 _ (989/512) (iadd (9325517897/10000000000) (9386122687/10000000000) (imul_nn (9355649927/10000000000) (9355990657/10000000000) pt43.2 hd7.1 (by norm_num)) (imul_nx (-3013203/1000000000) (3013203/1000000000) pt43.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-52950829/400000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-1246082313/10000000000) := imul_px (-52950829/400000000) (-1246082313/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (3367570857/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (1720690453/5000000000) := imul_nn (3367570857/10000000000) (1720690453/5000000000) hp7 hs7 (by norm_num)
  have hS7 : (16526135659/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (16932657347/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (1280864803/500000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (3250242127/1250000000) := SI_step 6 hI6 hi7 (by norm_num)
  have e1 := imul_py (-8201755903/10000000000) (-1968934131/2500000000) hM hS7 (by norm_num)
  have e2 := imul_nn (25317093371/10000000000) (25920680963/10000000000) hT hI7 (by norm_num)
  have e3 := icmul (-370655803/400000000) (-8722576191/10000000000) (((7:ℕ)):ℝ) (by positivity) hr7 (by norm_num)
  have hPR : (7848942393/10000000000) ≤ PRe 7 σ t ∧ PRe 7 σ t ≤ (1165296031/1250000000) := iadd (7848942393/10000000000) (1165296031/1250000000) (iadd (4278834367/2500000000) (18044944439/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (8166235003/5000000000) (16879742793/10000000000) hT hS7 (by norm_num)
  have f2 := imul_py (-12594688243/10000000000) (-12208242653/10000000000) hM hI7 (by norm_num)
  have f3 := icmul (23572995999/10000000000) (12044833171/5000000000) (((7:ℕ)):ℝ) (by positivity) hi7 (by norm_num)
  have hPI : (4451046317/10000000000) ≤ PIm 7 σ t ∧ PIm 7 σ t ≤ (5901435037/10000000000) := isub (4451046317/10000000000) (5901435037/10000000000) (isub (28540712659/10000000000) (7368607759/2500000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (7848942393/10000000000)^2 ≤ PRe 7 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (4451046317/10000000000)^2 ≤ PIm 7 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 7 σ t (33/64) (67/128) (319/320) (6151293/16777216) (7848942393/10000000000) (4451046317/10000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp7.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx6 (σ t : ℝ) (h1 : (67/128) ≤ σ) (h2 : σ ≤ (17/32)) (h3 : (253/256) ≤ t) (h4 : t ≤ (319/320)) : ZC σ t := by
  refine ⟨6, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (253/256) ≤ t ∧ t ≤ (319/320) := ⟨h3, h4⟩
  have hM : (-61/128) ≤ σ - 1 ∧ σ - 1 ≤ (-15/32) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11609075/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (2918029/4194304) := rpow_mid 2 (by norm_num) rp77 rp78 h1 h2
  have hx2 : (718269/1048576) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (724547/1048576) := imul_nn (718269/1048576) (724547/1048576) hT hL2 (by norm_num)
  have hd2 := dtrig _ (1409/2048) (3139/1048576) (by norm_num) hx2
  have hc2 : (7706206467/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (3872129331/5000000000) := cos_encl2 _ (1409/2048) (isub (7706206467/10000000000) (3872129331/5000000000) (imul_nn (965651907/1250000000) (7725249873/10000000000) pt38.1 hd2.1 (by norm_num)) (imul_px (-19008789/10000000000) (19008789/10000000000) pt38.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (790836127/1250000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (3186484917/5000000000) := sin_encl2 _ (1409/2048) (iadd (790836127/1250000000) (3186484917/5000000000) (imul_nn (3174907599/5000000000) (1587460913/2500000000) pt38.2 hd2.1 (by norm_num)) (imul_px (-11563091/5000000000) (11563091/5000000000) pt38.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (5332346489/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (5387776223/10000000000) := imul_nn (5332346489/10000000000) (5387776223/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (4377782779/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (55421921/125000000) := imul_nn (4377782779/10000000000) (55421921/125000000) hp2 hs2 (by norm_num)
  have hS2 : (15332346489/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (15387776223/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (4377782779/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (55421921/125000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (146241/262144) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4720053/8388608) := rpow_mid 3 (by norm_num) rp79 rp80 h1 h2
  have hx3 : (1138213/1048576) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (1148379/1048576) := imul_nn (1138213/1048576) (1148379/1048576) hT hL3 (by norm_num)
  have hd3 := dtrig _ (2233/2048) (5083/1048576) (by norm_num) hx3
  have hc3 : (4578868313/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (4664896453/10000000000) := cos_encl2 _ (2233/2048) (isub (4578868313/10000000000) (4664896453/10000000000) (imul_nn (462185523/1000000000) (144434673/312500000) pt39.1 hd3.1 (by norm_num)) (imul_px (-42986917/10000000000) (42986917/10000000000) pt39.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (884529523/1000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (4445104541/5000000000) := sin_encl2 _ (2233/2048) (iadd (884529523/1000000000) (4445104541/5000000000) (imul_nn (443385003/500000000) (2216951063/2500000000) pt39.2 hd3.1 (by norm_num)) (imul_px (-2240483/1000000000) (2240483/1000000000) pt39.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (102175641/400000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (656204179/2500000000) := imul_nn (102175641/400000000) (656204179/2500000000) hp3 hc3 (by norm_num)
  have hi3 : (2467240943/5000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (500229097/1000000000) := imul_nn (2467240943/5000000000) (500229097/1000000000) hp3 hs3 (by norm_num)
  have hS3 : (8943368757/5000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (18012592939/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (1862452933/2000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (188720893/200000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (2008239/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (4060217/8388608) := rpow_mid 4 (by norm_num) rp81 rp82 h1 h2
  have hx4 : (1436539/1048576) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1449093/1048576) := imul_nn (1436539/1048576) (1449093/1048576) hT hL4 (by norm_num)
  have hd4 := dtrig _ (1409/1024) (6277/1048576) (by norm_num) hx4
  have hc4 : (469283183/2500000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (99731341/500000000) := cos_encl2 _ (1409/1024) (isub (469283183/2500000000) (99731341/500000000) (imul_nn (60495701/312500000) (12099357/62500000) pt40.1 hd4.1 (by norm_num)) (imul_px (-587297/100000000) (587297/100000000) pt40.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (9799061293/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (9822414467/10000000000) := sin_encl2 _ (1409/1024) (iadd (9799061293/10000000000) (9822414467/10000000000) (imul_nn (9810649987/10000000000) (9810825773/10000000000) pt40.2 hd4.1 (by norm_num)) (imul_px (-5794347/5000000000) (5794347/5000000000) pt40.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (449386973/5000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (482715233/5000000000) := imul_nn (449386973/5000000000) (482715233/5000000000) hp4 hc4 (by norm_num)
  have hi4 : (293237821/625000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (190168067/400000000) := imul_nn (293237821/625000000) (190168067/400000000) hp4 hs4 (by norm_num)
  have hS4 : (939275573/500000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (3795604681/2000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (14004069801/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (567609853/400000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (3567483/8388608) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (7225251/16777216) := rpow_mid 5 (by norm_num) rp83 rp84 h1 h2
  have hx5 : (1667841/1048576) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1682687/1048576) := imul_nn (1667841/1048576) (1682687/1048576) hT hL5 (by norm_num)
  have hd5 := dtrig _ (409/256) (7423/1048576) (by norm_num) hx5
  have hc5 : (-339332647/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-3090539/156250000) := cos_encl2 _ (409/256) (isub (-339332647/10000000000) (-3090539/156250000) (imul_py (-268566937/10000000000) (-134280103/5000000000) pt41.1 hd5.1 (by norm_num)) (imul_px (-7076571/1000000000) (7076571/1000000000) pt41.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (249856031/250000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (9998294159/10000000000) := sin_encl2 _ (409/256) (iadd (249856031/250000000) (9998294159/10000000000) (imul_nn (9996142459/10000000000) (499819647/500000000) pt41.2 hd5.1 (by norm_num)) (imul_nx (-1901219/10000000000) (1901219/10000000000) pt41.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-9133531/625000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-2628671/312500000) := imul_px (-9133531/625000000) (-2628671/312500000) hp5 hc5 (by norm_num)
  have hi5 : (425032207/1000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (2152925279/5000000000) := imul_nn (425032207/1000000000) (2152925279/5000000000) hp5 hs5 (by norm_num)
  have hS5 : (4659843741/2500000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (18893905933/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (18254391871/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (18496096883/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (6476299/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6567597/16777216) := rpow_mid 6 (by norm_num) rp85 rp86 h1 h2
  have hx6 : (1856483/1048576) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (1872925/1048576) := imul_nn (1856483/1048576) (1872925/1048576) hT hL6 (by norm_num)
  have hd6 := dtrig _ (1821/1024) (8221/1048576) (by norm_num) hx6
  have hc6 : (-427419167/2000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-247949217/1250000000) := cos_encl2 _ (1821/1024) (isub (-427419167/2000000000) (-247949217/1250000000) (imul_py (-16096691/78125000) (-2060313123/10000000000) pt42.1 hd6.1 (by norm_num)) (imul_px (-76719387/10000000000) (76719387/10000000000) pt42.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (4884493119/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (4900797167/5000000000) := sin_encl2 _ (1821/1024) (iadd (4884493119/5000000000) (4900797167/5000000000) (imul_nn (1223142489/1250000000) (489272033/500000000) pt42.2 hd6.1 (by norm_num)) (imul_nx (-8076837/5000000000) (8076837/5000000000) pt42.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-836586011/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-765701897/10000000000) := imul_px (-836586011/10000000000) (-765701897/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (1885499829/5000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (1918462561/5000000000) := imul_nn (1885499829/5000000000) (1918462561/5000000000) hp6 hs6 (by norm_num)
  have hS6 : (17802788953/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (4532051009/2500000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (22025391529/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (4466604401/2000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have e1 := imul_py (-2159805559/2500000000) (-8345057321/10000000000) hM hS6 (by norm_num)
  have e2 := imul_nn (340113773/156250000) (1391451957/625000000) hT hI6 (by norm_num)
  have e3 := icmul (-2509758033/5000000000) (-2297105691/5000000000) (((6:ℕ)):ℝ) (by positivity) hr6 (by norm_num)
  have hPR : (810854317/1000000000) ≤ PRe 6 σ t ∧ PRe 6 σ t ≤ (9323962609/10000000000) := iadd (810854317/1000000000) (9323962609/10000000000) (iadd (3282014809/2500000000) (13918173991/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (17594162519/10000000000) (18071553399/10000000000) hT hS6 (by norm_num)
  have f2 := imul_py (-13303851/12500000) (-10324402279/10000000000) hM hI6 (by norm_num)
  have f3 := icmul (5656499487/2500000000) (5755387683/2500000000) (((6:ℕ)):ℝ) (by positivity) hi6 (by norm_num)
  have hPI : (2448507033/5000000000) ≤ PIm 6 σ t ∧ PIm 6 σ t ≤ (6088636251/10000000000) := isub (2448507033/5000000000) (6088636251/10000000000) (isub (13959282399/5000000000) (28714634199/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (810854317/1000000000)^2 ≤ PRe 6 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (2448507033/5000000000)^2 ≤ PIm 6 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 6 σ t (67/128) (17/32) (319/320) (6567597/16777216) (810854317/1000000000) (2448507033/5000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp6.2 hdR hdI (by norm_num)

theorem cover (σ t : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (17/32)) (h3 : (627/640) ≤ t) (h4 : t ≤ (319/320)) : ZC σ t := by
  rcases le_total σ (33/64) with g1 | g1
  · 
    rcases le_total t (253/256) with g2 | g2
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
    rcases le_total t (253/256) with g5 | g5
    · 
      exact bx4 σ t g1 h2 h3 g5
    · 
      rcases le_total σ (67/128) with g6 | g6
      · 
        exact bx5 σ t g1 g6 g5 h4
      · 
        exact bx6 σ t g6 h2 g5 h4

theorem zeta_ne_zero_rect (s : ℂ) : (1/2) ≤ s.re → s.re ≤ (17/32) → (627/640) ≤ |s.im| → |s.im| ≤ (319/320) → riemannZeta s ≠ 0 := by
  intro h1 h2 h0 h3
  exact zeta_of_ZC s (by linarith) (by linarith) (cover s.re |s.im| h1 h2 h0 h3)

end RB_T110_c23
end EM

#print axioms EM.RB_T110_c23.zeta_ne_zero_rect
