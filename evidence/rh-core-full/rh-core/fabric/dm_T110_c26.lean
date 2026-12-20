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

namespace RB_T110_c26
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

theorem pt0 : ((1904693207/2500000000) ≤ Real.cos (1443/2048) ∧ Real.cos (1443/2048) ≤ (7618772829/10000000000)) ∧ ((25301617/39062500) ≤ Real.sin (1443/2048) ∧ Real.sin (1443/2048) ≤ (6477213953/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp1 : (2949803/4194304) ≤ (((2:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 2 (by norm_num) (65/128) 65 128 (2949803/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp2 : (((2:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (5931643/8388608) :=
  rpow_hi 2 (by norm_num) (1/2) 64 128 (5931643/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt3 : ((2195449237/5000000000) ≤ Real.cos (1143/1024) ∧ Real.cos (1143/1024) ≤ (175635939/400000000)) ∧ ((8984431567/10000000000) ≤ Real.sin (1143/1024) ∧ Real.sin (1143/1024) ≤ (561526973/625000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp4 : (9603547/16777216) ≤ (((3:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 3 (by norm_num) (65/128) 65 128 (9603547/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp5 : (((3:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (9686333/16777216) :=
  rpow_hi 3 (by norm_num) (1/2) 64 128 (9686333/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt6 : ((1613958871/10000000000) ≤ Real.cos (2885/2048) ∧ Real.cos (2885/2048) ≤ (201744859/1250000000)) ∧ ((2467224361/2500000000) ≤ Real.sin (2885/2048) ∧ Real.sin (2885/2048) ≤ (1973779489/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp7 : (2074561/4194304) ≤ (((4:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 4 (by norm_num) (65/128) 65 128 (2074561/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp8 : (((4:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (4194305/8388608) :=
  rpow_hi 4 (by norm_num) (1/2) 64 128 (4194305/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt9 : ((-324501069/5000000000) ≤ Real.cos (1675/1024) ∧ Real.cos (1675/1024) ≤ (-649002137/10000000000)) ∧ ((9978917587/10000000000) ≤ Real.sin (1675/1024) ∧ Real.sin (1675/1024) ≤ (2494729397/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp10 : (7409247/16777216) ≤ (((5:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 5 (by norm_num) (65/128) 65 128 (7409247/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp11 : (((5:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (3751501/8388608) :=
  rpow_hi 5 (by norm_num) (1/2) 64 128 (3751501/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt12 : ((-2474082753/10000000000) ≤ Real.cos (3729/2048) ∧ Real.cos (3729/2048) ≤ (-38657543/156250000)) ∧ ((2422278299/2500000000) ≤ Real.sin (3729/2048) ∧ Real.sin (3729/2048) ≤ (9689113197/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp13 : (3377029/8388608) ≤ (((6:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 6 (by norm_num) (65/128) 65 128 (3377029/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp14 : (((6:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (856159/2097152) :=
  rpow_hi 6 (by norm_num) (1/2) 64 128 (856159/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt15 : ((-1978099569/5000000000) ≤ Real.cos (2025/1024) ∧ Real.cos (2025/1024) ≤ (-3956199137/10000000000)) ∧ ((574008957/625000000) ≤ Real.sin (2025/1024) ∧ Real.sin (2025/1024) ≤ (9184143313/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp16 : (6245517/16777216) ≤ (((7:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 7 (by norm_num) (65/128) 65 128 (6245517/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp17 : (((7:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (3170597/8388608) :=
  rpow_hi 7 (by norm_num) (1/2) 64 128 (3170597/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt18 : ((-322666089/625000000) ≤ Real.cos (541/256) ∧ Real.cos (541/256) ≤ (-5162657423/10000000000)) ∧ ((8564284461/10000000000) ≤ Real.sin (541/256) ∧ Real.sin (541/256) ≤ (4282142231/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp19 : (2918027/8388608) ≤ (((8:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 8 (by norm_num) (65/128) 65 128 (2918027/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp20 : (((8:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (1482911/4194304) :=
  rpow_hi 8 (by norm_num) (1/2) 64 128 (1482911/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt21 : ((-3073926949/5000000000) ≤ Real.cos (4573/2048) ∧ Real.cos (4573/2048) ≤ (-6147853897/10000000000)) ∧ ((788694443/1000000000) ≤ Real.sin (4573/2048) ∧ Real.sin (4573/2048) ≤ (7886944431/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp22 : (687153/2097152) ≤ (((9:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 9 (by norm_num) (65/128) 65 128 (687153/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp23 : (((9:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (699051/2097152) :=
  rpow_hi 9 (by norm_num) (1/2) 64 128 (699051/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt24 : ((-6954510579/10000000000) ≤ Real.cos (599/256) ∧ Real.cos (599/256) ≤ (-3477255289/5000000000)) ∧ ((359286733/500000000) ≤ Real.sin (599/256) ∧ Real.sin (599/256) ≤ (7185734661/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp25 : (5210833/16777216) ≤ (((10:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 10 (by norm_num) (65/128) 65 128 (5210833/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp26 : (((10:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (331589/1048576) :=
  rpow_hi 10 (by norm_num) (1/2) 64 128 (331589/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt27 : ((3799881973/5000000000) ≤ Real.cos (1449/2048) ∧ Real.cos (1449/2048) ≤ (7599763947/10000000000)) ∧ ((6499506747/10000000000) ≤ Real.sin (1449/2048) ∧ Real.sin (1449/2048) ≤ (1624876687/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt28 : ((434697701/1000000000) ≤ Real.cos (287/256) ∧ Real.cos (287/256) ≤ (4346977011/10000000000)) ∧ ((9005764313/10000000000) ≤ Real.sin (287/256) ∧ Real.sin (287/256) ≤ (4502882157/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt29 : ((62244237/400000000) ≤ Real.cos (2897/2048) ∧ Real.cos (2897/2048) ≤ (778052963/5000000000)) ∧ ((9878184769/10000000000) ≤ Real.sin (2897/2048) ∧ Real.sin (2897/2048) ≤ (987818477/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt30 : ((-7172017/100000000) ≤ Real.cos (841/512) ∧ Real.cos (841/512) ≤ (-717201699/10000000000)) ∧ ((9974247927/10000000000) ≤ Real.sin (841/512) ∧ Real.sin (841/512) ≤ (1246780991/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt31 : ((-2549702677/10000000000) ≤ Real.cos (3745/2048) ∧ Real.cos (3745/2048) ≤ (-637425669/2500000000)) ∧ ((4834744467/5000000000) ≤ Real.sin (3745/2048) ∧ Real.sin (3745/2048) ≤ (1933897787/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt32 : ((-4032297531/10000000000) ≤ Real.cos (4067/2048) ∧ Real.cos (4067/2048) ≤ (-403229753/1000000000)) ∧ ((457549387/500000000) ≤ Real.sin (4067/2048) ∧ Real.sin (4067/2048) ≤ (9150987741/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt33 : ((-2618864543/5000000000) ≤ Real.cos (2173/1024) ∧ Real.cos (2173/1024) ≤ (-1047545817/2000000000)) ∧ ((8518579343/10000000000) ≤ Real.sin (2173/1024) ∧ Real.sin (2173/1024) ≤ (532411209/625000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt34 : ((-248830327/400000000) ≤ Real.cos (287/128) ∧ Real.cos (287/128) ≤ (-3110379087/5000000000)) ∧ ((3914785043/5000000000) ≤ Real.sin (287/128) ∧ Real.sin (287/128) ≤ (7829570087/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt35 : ((-7024351039/10000000000) ≤ Real.cos (1203/512) ∧ Real.cos (1203/512) ≤ (-3512175519/5000000000)) ∧ ((7117477957/10000000000) ≤ Real.sin (1203/512) ∧ Real.sin (1203/512) ≤ (3558738979/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt36 : ((7609276551/10000000000) ≤ Real.cos (723/1024) ∧ Real.cos (723/1024) ≤ (951159569/1250000000)) ∧ ((6488367311/10000000000) ≤ Real.sin (723/1024) ∧ Real.sin (723/1024) ≤ (405522957/625000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp37 : (5867745/8388608) ≤ (((2:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 2 (by norm_num) (33/64) 66 128 (5867745/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp38 : (((2:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (11799217/16777216) :=
  rpow_hi 2 (by norm_num) (65/128) 65 128 (11799217/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt39 : ((2184475381/5000000000) ≤ Real.cos (2291/2048) ∧ Real.cos (2291/2048) ≤ (4368950763/10000000000)) ∧ ((2248781187/2500000000) ≤ Real.sin (2291/2048) ∧ Real.sin (2291/2048) ≤ (8995124749/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp40 : (9521473/16777216) ≤ (((3:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 3 (by norm_num) (33/64) 66 128 (9521473/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp41 : (((3:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (300111/524288) :=
  rpow_hi 3 (by norm_num) (65/128) 65 128 (300111/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt42 : ((1981299/12500000) ≤ Real.cos (2891/2048) ∧ Real.cos (2891/2048) ≤ (1585039201/10000000000)) ∧ ((9873583479/10000000000) ≤ Real.sin (2891/2048) ∧ Real.sin (2891/2048) ≤ (246839587/250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp43 : (8208855/16777216) ≤ (((4:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 4 (by norm_num) (33/64) 66 128 (8208855/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp44 : (((4:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (8298249/16777216) :=
  rpow_hi 4 (by norm_num) (65/128) 65 128 (8298249/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt45 : ((-683105909/10000000000) ≤ Real.cos (3357/2048) ∧ Real.cos (3357/2048) ≤ (-170776477/2500000000)) ∧ ((9976641033/10000000000) ≤ Real.sin (3357/2048) ∧ Real.sin (3357/2048) ≤ (4988320517/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp46 : (1829167/4194304) ≤ (((5:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 5 (by norm_num) (33/64) 66 128 (1829167/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp47 : (((5:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (1852313/4194304) :=
  rpow_hi 5 (by norm_num) (65/128) 65 128 (1852313/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt48 : ((-2511911879/10000000000) ≤ Real.cos (3737/2048) ∧ Real.cos (3737/2048) ≤ (-1255955939/5000000000)) ∧ ((9679374913/10000000000) ≤ Real.sin (3737/2048) ∧ Real.sin (3737/2048) ≤ (4839687457/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp49 : (6660173/16777216) ≤ (((6:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 6 (by norm_num) (33/64) 66 128 (6660173/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp50 : (((6:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (6754063/16777216) :=
  rpow_hi 6 (by norm_num) (65/128) 65 128 (6754063/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt51 : ((-499005553/1250000000) ≤ Real.cos (2029/1024) ∧ Real.cos (2029/1024) ≤ (-3992044423/10000000000)) ∧ ((9168619379/10000000000) ≤ Real.sin (2029/1024) ∧ Real.sin (2029/1024) ≤ (458430969/500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp52 : (768911/2097152) ≤ (((7:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 7 (by norm_num) (33/64) 66 128 (768911/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp53 : (((7:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (3122761/8388608) :=
  rpow_hi 7 (by norm_num) (65/128) 65 128 (3122761/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt54 : ((-1300060867/2500000000) ≤ Real.cos (4337/2048) ∧ Real.cos (4337/2048) ≤ (-5200243467/10000000000)) ∧ ((4270757189/5000000000) ≤ Real.sin (4337/2048) ∧ Real.sin (4337/2048) ≤ (8541514379/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp55 : (2871005/8388608) ≤ (((8:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 8 (by norm_num) (33/64) 66 128 (2871005/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp56 : (((8:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (5836059/16777216) :=
  rpow_hi 8 (by norm_num) (65/128) 65 128 (5836059/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt57 : ((-386643183/625000000) ≤ Real.cos (4583/2048) ∧ Real.cos (4583/2048) ≤ (-6186290927/10000000000)) ∧ ((245525991/312500000) ≤ Real.sin (4583/2048) ∧ Real.sin (4583/2048) ≤ (7856831713/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp58 : (5403665/16777216) ≤ (((9:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 9 (by norm_num) (33/64) 66 128 (5403665/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp59 : (((9:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (5497229/16777216) :=
  rpow_hi 9 (by norm_num) (65/128) 65 128 (5497229/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt60 : ((-6989514131/10000000000) ≤ Real.cos (2401/1024) ∧ Real.cos (2401/1024) ≤ (-698951413/1000000000)) ∧ ((7151691563/10000000000) ≤ Real.sin (2401/1024) ∧ Real.sin (2401/1024) ≤ (1787922891/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp61 : (2558967/8388608) ≤ (((10:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 10 (by norm_num) (33/64) 66 128 (2558967/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp62 : (((10:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (2605419/8388608) :=
  rpow_hi 10 (by norm_num) (65/128) 65 128 (2605419/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt63 : ((-3825183137/5000000000) ≤ Real.cos (5001/2048) ∧ Real.cos (5001/2048) ≤ (-7650366273/10000000000)) ∧ ((6439867691/10000000000) ≤ Real.sin (5001/2048) ∧ Real.sin (5001/2048) ≤ (1609966923/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp64 : (4872497/16777216) ≤ (((11:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 11 (by norm_num) (33/64) 66 128 (4872497/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp65 : (((11:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (4964641/16777216) :=
  rpow_hi 11 (by norm_num) (65/128) 65 128 (4964641/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt66 : ((1516137967/2000000000) ≤ Real.cos (1455/2048) ∧ Real.cos (1455/2048) ≤ (1895172459/2500000000)) ∧ ((1630435939/2500000000) ≤ Real.sin (1455/2048) ∧ Real.sin (1455/2048) ≤ (6521743757/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt67 : ((2151475953/5000000000) ≤ Real.cos (1153/1024) ∧ Real.cos (1153/1024) ≤ (4302951907/10000000000)) ∧ ((4513441173/5000000000) ≤ Real.sin (1153/1024) ∧ Real.sin (1153/1024) ≤ (9026882347/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt68 : ((59734867/400000000) ≤ Real.cos (1455/1024) ∧ Real.cos (1455/1024) ≤ (373342919/2500000000)) ∧ ((247196583/250000000) ≤ Real.sin (1455/1024) ∧ Real.sin (1455/1024) ≤ (9887863321/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt69 : ((-785367747/10000000000) ≤ Real.cos (1689/1024) ∧ Real.cos (1689/1024) ≤ (-392683873/5000000000)) ∧ ((2492278043/2500000000) ≤ Real.sin (1689/1024) ∧ Real.sin (1689/1024) ≤ (9969112173/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt70 : ((-131258349/500000000) ≤ Real.cos (3761/2048) ∧ Real.cos (3761/2048) ≤ (-2625166979/10000000000)) ∧ ((9649274497/10000000000) ≤ Real.sin (3761/2048) ∧ Real.sin (3761/2048) ≤ (4824637249/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt71 : ((-4108118089/10000000000) ≤ Real.cos (1021/512) ∧ Real.cos (1021/512) ≤ (-513514761/1250000000)) ∧ ((9117201641/10000000000) ≤ Real.sin (1021/512) ∧ Real.sin (1021/512) ≤ (4558600821/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt72 : ((-1328099037/2500000000) ≤ Real.cos (1091/512) ∧ Real.cos (1091/512) ≤ (-5312396147/10000000000)) ∧ ((8472216189/10000000000) ≤ Real.sin (1091/512) ∧ Real.sin (1091/512) ≤ (847221619/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt73 : ((-6296920979/10000000000) ≤ Real.cos (1153/512) ∧ Real.cos (1153/512) ≤ (-3148460489/5000000000)) ∧ ((194211203/250000000) ≤ Real.sin (1153/512) ∧ Real.sin (1153/512) ≤ (7768448121/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt74 : ((-1774240609/2500000000) ≤ Real.cos (4833/2048) ∧ Real.cos (4833/2048) ≤ (-1419392487/2000000000)) ∧ ((7045078011/10000000000) ≤ Real.sin (4833/2048) ∧ Real.sin (4833/2048) ≤ (1761269503/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt75 : ((-7750051249/10000000000) ≤ Real.cos (5033/2048) ∧ Real.cos (5033/2048) ≤ (-484378203/625000000)) ∧ ((6319549481/10000000000) ≤ Real.sin (5033/2048) ∧ Real.sin (5033/2048) ≤ (3159774741/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp76 : (1241159/4194304) ≤ (((11:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 11 (by norm_num) (65/128) 65 128 (1241159/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp77 : (((11:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (5058523/16777216) :=
  rpow_hi 11 (by norm_num) (1/2) 64 128 (5058523/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt78 : ((3780775329/5000000000) ≤ Real.cos (1461/2048) ∧ Real.cos (1461/2048) ≤ (7561550659/10000000000)) ∧ ((1635981197/2500000000) ≤ Real.sin (1461/2048) ∧ Real.sin (1461/2048) ≤ (6543924789/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt79 : ((133226299/312500000) ≤ Real.cos (2315/2048) ∧ Real.cos (2315/2048) ≤ (4263241569/10000000000)) ∧ ((4522852289/5000000000) ≤ Real.sin (2315/2048) ∧ Real.sin (2315/2048) ≤ (9045704579/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt80 : ((179426209/1250000000) ≤ Real.cos (1461/1024) ∧ Real.cos (1461/1024) ≤ (1435409673/10000000000)) ∧ ((4948221879/5000000000) ≤ Real.sin (1461/1024) ∧ Real.sin (1461/1024) ≤ (9896443759/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt81 : ((-426748547/5000000000) ≤ Real.cos (53/32) ∧ Real.cos (53/32) ≤ (-853497093/10000000000)) ∧ ((9963510561/10000000000) ≤ Real.sin (53/32) ∧ Real.sin (53/32) ≤ (4981755281/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt82 : ((-1347884667/5000000000) ≤ Real.cos (59/32) ∧ Real.cos (59/32) ≤ (-2695769333/10000000000)) ∧ ((9629788559/10000000000) ≤ Real.sin (59/32) ∧ Real.sin (59/32) ≤ (120372357/125000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt83 : ((-2091827793/5000000000) ≤ Real.cos (4101/2048) ∧ Real.cos (4101/2048) ≤ (-836731117/2000000000)) ∧ ((567674209/625000000) ≤ Real.sin (4101/2048) ∧ Real.sin (4101/2048) ≤ (1816557469/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt84 : ((-1347691517/2500000000) ≤ Real.cos (4383/2048) ∧ Real.cos (4383/2048) ≤ (-5390766067/10000000000)) ∧ ((526410461/625000000) ≤ Real.sin (4383/2048) ∧ Real.sin (4383/2048) ≤ (8422567377/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt85 : ((-254748781/400000000) ≤ Real.cos (4631/2048) ∧ Real.cos (4631/2048) ≤ (-1592179881/2500000000)) ∧ ((1927423987/2500000000) ≤ Real.sin (4631/2048) ∧ Real.sin (4631/2048) ≤ (7709695949/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt86 : ((-3582711263/5000000000) ≤ Real.cos (4853/2048) ∧ Real.cos (4853/2048) ≤ (-286616901/400000000)) ∧ ((3487718453/5000000000) ≤ Real.sin (4853/2048) ∧ Real.sin (4853/2048) ≤ (6975436907/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt87 : ((-1562888551/2000000000) ≤ Real.cos (2527/1024) ∧ Real.cos (2527/1024) ≤ (-3907221377/5000000000)) ∧ ((6239750351/10000000000) ≤ Real.sin (2527/1024) ∧ Real.sin (2527/1024) ≤ (389984397/625000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt88 : ((-2085020211/2500000000) ≤ Real.cos (5237/2048) ∧ Real.cos (5237/2048) ≤ (-8340080843/10000000000)) ∧ ((2758761113/5000000000) ≤ Real.sin (5237/2048) ∧ Real.sin (5237/2048) ≤ (5517522227/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp89 : (4750047/16777216) ≤ (((12:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 12 (by norm_num) (65/128) 65 128 (4750047/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp90 : (((12:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (151349/524288) :=
  rpow_hi 12 (by norm_num) (1/2) 64 128 (151349/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt91 : ((7571128369/10000000000) ≤ Real.cos (729/1024) ∧ Real.cos (729/1024) ≤ (757112837/1000000000)) ∧ ((6532841281/10000000000) ≤ Real.sin (729/1024) ∧ Real.sin (729/1024) ≤ (3266420641/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt92 : ((4280900817/10000000000) ≤ Real.cos (2311/2048) ∧ Real.cos (2311/2048) ≤ (2140450409/5000000000)) ∧ ((9037360687/10000000000) ≤ Real.sin (2311/2048) ∧ Real.sin (2311/2048) ≤ (564835043/625000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt93 : ((732198479/5000000000) ≤ Real.cos (729/512) ∧ Real.cos (729/512) ≤ (1464396959/10000000000)) ∧ ((1236524499/1250000000) ≤ Real.sin (729/512) ∧ Real.sin (729/512) ≤ (9892195993/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt94 : ((-819437207/10000000000) ≤ Real.cos (3385/2048) ∧ Real.cos (3385/2048) ≤ (-409718603/5000000000)) ∧ ((4983184791/5000000000) ≤ Real.sin (3385/2048) ∧ Real.sin (3385/2048) ≤ (9966369583/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt95 : ((-2658132501/10000000000) ≤ Real.cos (471/256) ∧ Real.cos (471/256) ≤ (-1063253/4000000)) ∧ ((2410061353/2500000000) ≤ Real.sin (471/256) ∧ Real.sin (471/256) ≤ (9640245413/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt96 : ((-4148144119/10000000000) ≤ Real.cos (4093/2048) ∧ Real.cos (4093/2048) ≤ (-2074072059/5000000000)) ∧ ((9099060411/10000000000) ≤ Real.sin (4093/2048) ∧ Real.sin (4093/2048) ≤ (2274765103/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt97 : ((-5349576151/10000000000) ≤ Real.cos (4373/2048) ∧ Real.cos (4373/2048) ≤ (-106991523/200000000)) ∧ ((8448788967/10000000000) ≤ Real.sin (4373/2048) ∧ Real.sin (4373/2048) ≤ (1056098621/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt98 : ((-3165499377/5000000000) ≤ Real.cos (4621/2048) ∧ Real.cos (4621/2048) ≤ (-6330998753/10000000000)) ∧ ((7740701181/10000000000) ≤ Real.sin (4621/2048) ∧ Real.sin (4621/2048) ≤ (3870350591/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt99 : ((-1782819373/2500000000) ≤ Real.cos (4843/2048) ∧ Real.cos (4843/2048) ≤ (-7131277491/10000000000)) ∧ ((1752585257/2500000000) ≤ Real.sin (4843/2048) ∧ Real.sin (4843/2048) ≤ (7010341029/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt100 : ((-3890407957/5000000000) ≤ Real.cos (5043/2048) ∧ Real.cos (5043/2048) ≤ (-7780815913/10000000000)) ∧ ((6281632249/10000000000) ≤ Real.sin (5043/2048) ∧ Real.sin (5043/2048) ≤ (25126529/40000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt101 : ((-4155162779/5000000000) ≤ Real.cos (2613/1024) ∧ Real.cos (2613/1024) ≤ (-8310325557/10000000000)) ∧ ((278111889/500000000) ≤ Real.sin (2613/1024) ∧ Real.sin (2613/1024) ≤ (5562237781/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp102 : (2329361/8388608) ≤ (((12:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 12 (by norm_num) (33/64) 66 128 (2329361/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp103 : (((12:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (1187513/4194304) :=
  rpow_hi 12 (by norm_num) (65/128) 65 128 (1187513/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt104 : ((-1092564957/1250000000) ≤ Real.cos (5395/2048) ∧ Real.cos (5395/2048) ≤ (-1748103931/2000000000)) ∧ ((2429162209/5000000000) ≤ Real.sin (5395/2048) ∧ Real.sin (5395/2048) ≤ (4858324419/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp105 : (4470361/16777216) ≤ (((13:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 13 (by norm_num) (33/64) 66 128 (4470361/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp106 : (((13:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (2280425/8388608) :=
  rpow_hi 13 (by norm_num) (65/128) 65 128 (2280425/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt107 : ((-2270710813/2500000000) ≤ Real.cos (2775/1024) ∧ Real.cos (2775/1024) ≤ (-9082843251/10000000000)) ∧ ((32683861/78125000) ≤ Real.sin (2775/1024) ∧ Real.sin (2775/1024) ≤ (4183534209/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp108 : (4302763/16777216) ≤ (((14:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 14 (by norm_num) (33/64) 66 128 (4302763/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp109 : (((14:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (4392401/16777216) :=
  rpow_hi 14 (by norm_num) (65/128) 65 128 (4392401/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp110 : (11672111/16777216) ≤ (((2:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 2 (by norm_num) (67/128) 67 128 (11672111/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp111 : (((2:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (11735495/16777216) :=
  rpow_hi 2 (by norm_num) (33/64) 66 128 (11735495/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp112 : (9440101/16777216) ≤ (((3:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 3 (by norm_num) (67/128) 67 128 (9440101/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp113 : (((3:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (4760739/8388608) :=
  rpow_hi 3 (by norm_num) (33/64) 66 128 (4760739/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp114 : (8120429/16777216) ≤ (((4:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 4 (by norm_num) (67/128) 67 128 (8120429/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp115 : (((4:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (2052215/4194304) :=
  rpow_hi 4 (by norm_num) (33/64) 66 128 (2052215/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp116 : (3612623/8388608) ≤ (((5:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 5 (by norm_num) (67/128) 67 128 (3612623/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp117 : (((5:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (7316673/16777216) :=
  rpow_hi 5 (by norm_num) (33/64) 66 128 (7316673/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp118 : (820949/2097152) ≤ (((6:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 6 (by norm_num) (67/128) 67 128 (820949/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp119 : (((6:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (3330089/8388608) :=
  rpow_hi 6 (by norm_num) (33/64) 66 128 (3330089/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp120 : (378655/1048576) ≤ (((7:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 7 (by norm_num) (67/128) 67 128 (378655/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp121 : (((7:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (6151293/16777216) :=
  rpow_hi 7 (by norm_num) (33/64) 66 128 (6151293/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp122 : (5649481/16777216) ≤ (((8:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 8 (by norm_num) (67/128) 67 128 (5649481/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp123 : (((8:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (5742015/16777216) :=
  rpow_hi 8 (by norm_num) (33/64) 66 128 (5742015/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp124 : (2655849/8388608) ≤ (((9:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 9 (by norm_num) (67/128) 67 128 (2655849/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp125 : (((9:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (2701835/8388608) :=
  rpow_hi 9 (by norm_num) (33/64) 66 128 (2701835/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp126 : (11609075/16777216) ≤ (((2:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 2 (by norm_num) (17/32) 68 128 (11609075/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp127 : (((2:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (2918029/4194304) :=
  rpow_hi 2 (by norm_num) (67/128) 67 128 (2918029/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp128 : (146241/262144) ≤ (((3:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 3 (by norm_num) (17/32) 68 128 (146241/262144) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp129 : (((3:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (4720053/8388608) :=
  rpow_hi 3 (by norm_num) (67/128) 67 128 (4720053/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp130 : (2008239/4194304) ≤ (((4:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 4 (by norm_num) (17/32) 68 128 (2008239/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp131 : (((4:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (4060217/8388608) :=
  rpow_hi 4 (by norm_num) (67/128) 67 128 (4060217/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp132 : (3567483/8388608) ≤ (((5:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 5 (by norm_num) (17/32) 68 128 (3567483/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp133 : (((5:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (7225251/16777216) :=
  rpow_hi 5 (by norm_num) (67/128) 67 128 (7225251/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp134 : (6476299/16777216) ≤ (((6:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 6 (by norm_num) (17/32) 68 128 (6476299/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp135 : (((6:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (6567597/16777216) :=
  rpow_hi 6 (by norm_num) (67/128) 67 128 (6567597/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp136 : (5967073/16777216) ≤ (((7:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 7 (by norm_num) (17/32) 68 128 (5967073/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp137 : (((7:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (6058485/16777216) :=
  rpow_hi 7 (by norm_num) (67/128) 67 128 (6058485/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp138 : (5558443/16777216) ≤ (((8:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 8 (by norm_num) (17/32) 68 128 (5558443/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp139 : (((8:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (2824743/8388608) :=
  rpow_hi 8 (by norm_num) (67/128) 67 128 (2824743/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx0 (σ t : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (65/128)) (h3 : (649/640) ≤ t) (h4 : t ≤ (2607/2560)) : ZC σ t := by
  refine ⟨10, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (649/640) ≤ t ∧ t ≤ (2607/2560) := ⟨h3, h4⟩
  have hM : (-1/2) ≤ σ - 1 ∧ σ - 1 ≤ (-63/128) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2949803/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5931643/8388608) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2 : (368519/524288) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (370297/524288) := imul_nn (368519/524288) (370297/524288) hT hL2 (by norm_num)
  have hd2 := dtrig _ (1443/2048) (889/524288) (by norm_num) hx2
  have hc2 : (7607778897/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (7629755807/10000000000) := cos_encl2 _ (1443/2048) (isub (7607778897/10000000000) (7629755807/10000000000) (imul_nn (12190019/16000000) (7618772829/10000000000) pt0.1 hd2.1 (by norm_num)) (imul_px (-5491489/5000000000) (5491489/5000000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (6464285997/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (1622533149/2500000000) := sin_encl2 _ (1443/2048) (iadd (6464285997/10000000000) (1622533149/2500000000) (imul_nn (40482529/62500000) (6477213953/10000000000) pt0.2 hd2.1 (by norm_num)) (imul_px (-12918643/10000000000) (12918643/10000000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (2675229193/5000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (2697526671/5000000000) := imul_nn (2675229193/5000000000) (2697526671/5000000000) hp2 hc2 (by norm_num)
  have hi2 : (909250747/2000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (1147304463/2500000000) := imul_nn (909250747/2000000000) (1147304463/2500000000) hp2 hs2 (by norm_num)
  have hS2 : (7675229193/5000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (7697526671/5000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (909250747/2000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (1147304463/2500000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9603547/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9686333/16777216) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3 : (1167735/1048576) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (1173129/1048576) := imul_nn (1167735/1048576) (1173129/1048576) hT hL3 (by norm_num)
  have hd3 := dtrig _ (1143/1024) (2697/1048576) (by norm_num) hx3
  have hc3 : (136492983/312500000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (4414006969/10000000000) := cos_encl2 _ (1143/1024) (isub (136492983/312500000) (4414006969/10000000000) (imul_nn (87817679/200000000) (175635939/400000000) pt3.1 hd3.1 (by norm_num)) (imul_px (-11554247/5000000000) (11554247/5000000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (1794621639/2000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (8995725221/10000000000) := sin_encl2 _ (1143/1024) (iadd (1794621639/2000000000) (8995725221/10000000000) (imul_nn (1123050231/1250000000) (561526973/625000000) pt3.2 hd3.1 (by norm_num)) (imul_px (-11293653/10000000000) (11293653/10000000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (625046147/2500000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (318553607/1250000000) := imul_nn (625046147/2500000000) (318553607/1250000000) hp3 hc3 (by norm_num)
  have hi3 : (321021923/625000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (2596842947/5000000000) := imul_nn (321021923/625000000) (2596842947/5000000000) hp3 hs3 (by norm_num)
  have hS3 : (8925321487/5000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (8971741099/5000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (9682604503/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (4891451873/5000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (2074561/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (4194305/8388608) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4 : (1473917/1048576) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1480323/1048576) := imul_nn (1473917/1048576) (1480323/1048576) hT hL4 (by norm_num)
  have hd4 := dtrig _ (2885/2048) (3203/1048576) (by norm_num) hx4
  have hc4 : (79190281/500000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (1644104593/10000000000) := cos_encl2 _ (2885/2048) (isub (79190281/500000000) (1644104593/10000000000) (imul_nn (1613951341/10000000000) (201744859/1250000000) pt6.1 hd4.1 (by norm_num)) (imul_px (-30145721/10000000000) (30145721/10000000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (2465980343/2500000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (394953099/400000000) := sin_encl2 _ (2885/2048) (iadd (2465980343/2500000000) (394953099/400000000) (imul_nn (4934425701/5000000000) (1973779489/2000000000) pt6.2 hd4.1 (by norm_num)) (imul_px (-493003/1000000000) (493003/1000000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (195843063/2500000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (822052493/10000000000) := imul_nn (195843063/2500000000) (822052493/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (4878832479/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (987382983/2000000000) := imul_nn (4878832479/10000000000) (987382983/2000000000) hp4 hs4 (by norm_num)
  have hS4 : (9317007613/5000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (18765534691/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (7280718491/5000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (14719818661/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (7409247/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3751501/8388608) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5 : (855675/524288) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (859525/524288) := imul_nn (855675/524288) (859525/524288) hT hL5 (by norm_num)
  have hd5 := dtrig _ (1675/1024) (1925/524288) (by norm_num) hx5
  have hc5 : (-685641193/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-612358707/10000000000) := cos_encl2 _ (1675/1024) (isub (-685641193/10000000000) (-612358707/10000000000) (imul_py (-324501069/5000000000) (-324498881/5000000000) pt9.1 hd5.1 (by norm_num)) (imul_px (-7327811/2000000000) (7327811/2000000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (9976467417/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (1996260099/2000000000) := sin_encl2 _ (1675/1024) (iadd (9976467417/10000000000) (1996260099/2000000000) (imul_nn (2494712581/2500000000) (2494729397/2500000000) pt9.2 hd5.1 (by norm_num)) (imul_nx (-2382907/10000000000) (2382907/10000000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-306628183/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-270433241/10000000000) := imul_px (-306628183/10000000000) (-270433241/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (881172553/2000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (2231887507/5000000000) := imul_nn (881172553/2000000000) (2231887507/5000000000) hp5 hs5 (by norm_num)
  have hS5 : (18327387043/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (369902029/200000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (18967299747/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (767343747/400000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (3377029/8388608) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (856159/2097152) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6 : (952603/524288) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (956645/524288) := imul_nn (952603/524288) (956645/524288) hT hL6 (by norm_num)
  have hd6 := dtrig _ (3729/2048) (2021/524288) (by norm_num) hx6
  have hc6 : (-1255715939/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-487343049/2000000000) := cos_encl2 _ (3729/2048) (isub (-1255715939/5000000000) (-487343049/2000000000) (imul_py (-2474082753/10000000000) (-247406437/1000000000) pt12.1 hd6.1 (by norm_num)) (imul_px (-298793/80000000) (298793/80000000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (1935900847/2000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (2424662543/2500000000) := sin_encl2 _ (3729/2048) (iadd (1935900847/2000000000) (2424662543/2500000000) (imul_nn (968904121/1000000000) (9689113197/10000000000) pt12.2 hd6.1 (by norm_num)) (imul_nx (-381479/400000000) (381479/400000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-256322027/2500000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-980956321/10000000000) := imul_px (-256322027/2500000000) (-980956321/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (243544329/625000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (3959458653/10000000000) := imul_nn (243544329/625000000) (3959458653/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (3460419787/2000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (17514145129/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (22864009011/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (2892881541/1250000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (6245517/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (3170597/8388608) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7 : (258641/131072) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (259759/131072) := imul_nn (258641/131072) (259759/131072) hT hL7 (by norm_num)
  have hd7 := dtrig _ (2025/1024) (559/131072) (by norm_num) hx7
  have hc7 : (-3995367963/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-979248583/2500000000) := cos_encl2 _ (2025/1024) (isub (-3995367963/10000000000) (-979248583/2500000000) (imul_py (-1978099569/5000000000) (-3956163157/10000000000) pt15.1 hd7.1 (by norm_num)) (imul_px (-1566753/400000000) (1566753/400000000) pt15.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (143237301/156250000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (2300253959/2500000000) := sin_encl2 _ (2025/1024) (iadd (143237301/156250000) (2300253959/2500000000) (imul_nn (9184059787/10000000000) (9184143313/10000000000) pt15.2 hd7.1 (by norm_num)) (imul_nx (-16872523/10000000000) (16872523/10000000000) pt15.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-755053859/5000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-1458147447/10000000000) := imul_px (-755053859/5000000000) (-1458147447/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (682518767/2000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (217353651/625000000) := imul_nn (682518767/2000000000) (217353651/625000000) hp7 hs7 (by norm_num)
  have hS7 : (15791991217/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (8027998841/5000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (13138301423/5000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (3327588843/1250000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (2918027/8388608) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (1482911/4194304) := rpow_mid 8 (by norm_num) rp19 rp20 h1 h2
  have hx8 : (2211115/1048576) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (2220757/1048576) := imul_nn (2211115/1048576) (2220757/1048576) hT hL8 (by norm_num)
  have hd8 := dtrig _ (541/256) (4821/1048576) (by norm_num) hx8
  have hc8 : (-2601016563/5000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-1024645431/2000000000) := cos_encl2 _ (541/256) (isub (-2601016563/5000000000) (-1024645431/2000000000) (imul_py (-322666089/625000000) (-5162602857/10000000000) pt18.1 hd8.1 (by norm_num)) (imul_px (-19687851/5000000000) (19687851/5000000000) pt18.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8 : (4270228889/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (4294010313/5000000000) := sin_encl2 _ (541/256) (iadd (4270228889/5000000000) (4294010313/5000000000) (imul_nn (4282096971/5000000000) (4282142231/5000000000) pt18.2 hd8.1 (by norm_num)) (imul_nx (-5934041/2500000000) (5934041/2500000000) pt18.1 hd8.2 (by norm_num)) (by norm_num))
  have hr8 : (-919598597/5000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-1782144923/10000000000) := imul_px (-919598597/5000000000) (-1782144923/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (594169769/2000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (3036325039/10000000000) := imul_nn (594169769/2000000000) (3036325039/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (13952794023/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (14273852759/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (29247451691/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (29657035783/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (687153/2097152) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (699051/2097152) := rpow_mid 9 (by norm_num) rp22 rp23 h1 h2
  have hx9 : (584089/262144) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (586599/262144) := imul_nn (584089/262144) (586599/262144) hT hL9 (by norm_num)
  have hd9 := dtrig _ (4573/2048) (1255/262144) (by norm_num) hx9
  have hc9 : (-1546403053/2500000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-6110025129/10000000000) := cos_encl2 _ (4573/2048) (isub (-1546403053/2500000000) (-6110025129/10000000000) (imul_py (-3073926949/5000000000) (-6147783443/10000000000) pt21.1 hd9.1 (by norm_num)) (imul_px (-18879157/5000000000) (18879157/5000000000) pt21.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9 : (3928710767/5000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (494773559/625000000) := sin_encl2 _ (4573/2048) (iadd (3928710767/5000000000) (494773559/625000000) (imul_nn (7886854047/10000000000) (7886944431/10000000000) pt21.2 hd9.1 (by norm_num)) (imul_nx (-29432513/10000000000) (29432513/10000000000) pt21.1 hd9.2 (by norm_num)) (by norm_num))
  have hr9 : (-2061871721/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-400402269/2000000000) := imul_px (-2061871721/10000000000) (-400402269/2000000000) hp9 hc9 (by norm_num)
  have hi9 : (1287281699/5000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (2638793573/10000000000) := imul_nn (1287281699/5000000000) (2638793573/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (5945461151/5000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (6135920707/5000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (31822015089/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (8073957339/2500000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (5210833/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (331589/1048576) := rpow_mid 10 (by norm_num) rp25 rp26 h1 h2
  have hx10 : (2448245/1048576) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (2458763/1048576) := imul_nn (2448245/1048576) (2458763/1048576) hT hL10 (by norm_num)
  have hd10 := dtrig _ (599/256) (5259/1048576) (by norm_num) hx10
  have hc10 : (-6990549721/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (-6918383969/10000000000) := cos_encl2 _ (599/256) (isub (-6990549721/10000000000) (-6918383969/10000000000) (imul_py (-6954510579/10000000000) (-6954423111/10000000000) pt24.1 hd10.1 (by norm_num)) (imul_px (-18019571/5000000000) (18019571/5000000000) pt24.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10 : (3575382409/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (451288383/625000000) := sin_encl2 _ (599/256) (iadd (3575382409/5000000000) (451288383/625000000) (imul_nn (1437128857/2000000000) (7185734661/10000000000) pt24.2 hd10.1 (by norm_num)) (imul_nx (-34879467/10000000000) (34879467/10000000000) pt24.1 hd10.2 (by norm_num)) (by norm_num))
  have hr10 : (-2210606949/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (-1074389919/5000000000) := imul_px (-2210606949/10000000000) (-1074389919/5000000000) hp10 hc10 (by norm_num)
  have hi10 : (2220954971/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (285419967/1250000000) := imul_nn (2220954971/10000000000) (285419967/1250000000) hp10 hs10 (by norm_num)
  have hS10 : (9680315353/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (1265382697/1250000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (1702148503/500000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (8644797273/2500000000) := SI_step 9 hI9 hi10 (by norm_num)
  have e1 := imul_py (-1265382697/2500000000) (-1191132553/2500000000) hM hS10 (by norm_num)
  have e2 := imul_nn (17260849663/5000000000) (2200877587/625000000) hT hI10 (by norm_num)
  have e3 := icmul (-2210606949/1000000000) (-1074389919/500000000) (((10:ℕ)):ℝ) (by positivity) hr10 (by norm_num)
  have hPR : (919262381/1250000000) ≤ PRe 10 σ t ∧ PRe 10 σ t ≤ (11202141/12500000) := iadd (919262381/1250000000) (11202141/12500000) (iadd (14730084269/5000000000) (1522475559/500000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (9816444787/10000000000) (515445733/500000000) hT hS10 (by norm_num)
  have f2 := imul_py (-8644797273/5000000000) (-8377762163/5000000000) hM hI10 (by norm_num)
  have f3 := icmul (2220954971/1000000000) (285419967/125000000) (((10:ℕ)):ℝ) (by positivity) hi10 (by norm_num)
  have hPI : (3738371753/10000000000) ≤ PIm 10 σ t ∧ PIm 10 σ t ≤ (673619937/1250000000) := isub (3738371753/10000000000) (673619937/1250000000) (isub (26571969113/10000000000) (13799254603/5000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (919262381/1250000000)^2 ≤ PRe 10 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (3738371753/10000000000)^2 ≤ PIm 10 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 10 σ t (1/2) (65/128) (2607/2560) (331589/1048576) (919262381/1250000000) (3738371753/10000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp10.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx1 (σ t : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (65/128)) (h3 : (2607/2560) ≤ t) (h4 : t ≤ (1309/1280)) : ZC σ t := by
  refine ⟨10, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (2607/2560) ≤ t ∧ t ≤ (1309/1280) := ⟨h3, h4⟩
  have hM : (-1/2) ≤ σ - 1 ∧ σ - 1 ≤ (-63/128) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2949803/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5931643/8388608) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2 : (740161/1048576) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (743615/1048576) := imul_nn (740161/1048576) (743615/1048576) hT hL2 (by norm_num)
  have hd2 := dtrig _ (1449/2048) (1727/1048576) (by norm_num) hx2
  have hc2 : (7589048979/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (3805234303/5000000000) := cos_encl2 _ (1449/2048) (isub (7589048979/10000000000) (3805234303/5000000000) (imul_nn (3799876819/5000000000) (7599763947/10000000000) pt27.1 hd2.1 (by norm_num)) (imul_px (-10704659/10000000000) (10704659/10000000000) pt27.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (6486981153/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (3256011763/5000000000) := sin_encl2 _ (1449/2048) (iadd (6486981153/10000000000) (3256011763/5000000000) (imul_nn (6499497931/10000000000) (1624876687/2500000000) pt27.2 hd2.1 (by norm_num)) (imul_px (-6258389/5000000000) (6258389/5000000000) pt27.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (5337285863/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (5381415229/10000000000) := imul_nn (5337285863/10000000000) (5381415229/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (2281107481/5000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (4604697081/10000000000) := imul_nn (2281107481/5000000000) (4604697081/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (15337285863/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (15381415229/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (2281107481/5000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (4604697081/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9603547/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9686333/16777216) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3 : (586513/524288) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (589039/524288) := imul_nn (586513/524288) (589039/524288) hT hL3 (by norm_num)
  have hd3 := dtrig _ (287/256) (1263/524288) (by norm_num) hx3
  have hc3 : (4325269677/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (436867173/1000000000) := cos_encl2 _ (287/256) (isub (4325269677/10000000000) (436867173/1000000000) (imul_nn (1086741099/2500000000) (4346977011/10000000000) pt28.1 hd3.1 (by norm_num)) (imul_px (-21694719/10000000000) (21694719/10000000000) pt28.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (4497633197/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (9016236101/10000000000) := sin_encl2 _ (287/256) (iadd (4497633197/5000000000) (9016236101/10000000000) (imul_nn (9005738181/10000000000) (4502882157/5000000000) pt28.2 hd3.1 (by norm_num)) (imul_px (-10471787/10000000000) (10471787/10000000000) pt28.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (2475853599/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (315281817/1250000000) := imul_nn (2475853599/10000000000) (315281817/1250000000) hp3 hc3 (by norm_num)
  have hi3 : (205961379/400000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (5205527859/10000000000) := imul_nn (205961379/400000000) (5205527859/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (8906569731/5000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (3580733953/2000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (9711249437/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (490511247/500000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (2074561/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (4194305/8388608) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4 : (1479959/1048576) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1486569/1048576) := imul_nn (1479959/1048576) (1486569/1048576) hT hL4 (by norm_num)
  have hd4 := dtrig _ (2897/2048) (3305/1048576) (by norm_num) hx4
  have hc4 : (1524963207/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (793620457/5000000000) := cos_encl2 _ (2897/2048) (isub (1524963207/10000000000) (793620457/5000000000) (imul_nn (311219639/2000000000) (778052963/5000000000) pt29.1 hd4.1 (by norm_num)) (imul_px (-7783747/2500000000) (7783747/2500000000) pt29.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (493661551/500000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (9883089451/10000000000) := sin_encl2 _ (2897/2048) (iadd (493661551/500000000) (9883089451/10000000000) (imul_nn (9878135701/10000000000) (987818477/1000000000) pt29.2 hd4.1 (by norm_num)) (imul_px (-4904681/10000000000) (4904681/10000000000) pt29.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (754267977/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (793620647/10000000000) := imul_nn (754267977/10000000000) (793620647/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (122085929/250000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (308846619/625000000) := imul_nn (122085929/250000000) (308846619/625000000) hp4 hs4 (by norm_num)
  have hS4 : (18567407439/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (4674322603/2500000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (14594686597/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (3687942711/2500000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (7409247/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3751501/8388608) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5 : (1718601/1048576) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1726135/1048576) := imul_nn (1718601/1048576) (1726135/1048576) hT hL5 (by norm_num)
  have hd5 := dtrig _ (841/512) (3767/1048576) (by norm_num) hx5
  have hc5 : (-376517049/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-10646323/156250000) := cos_encl2 _ (841/512) (isub (-376517049/5000000000) (-10646323/156250000) (imul_py (-7172017/100000000) (-71719707/1000000000) pt30.1 hd5.1 (by norm_num)) (imul_px (-17916199/5000000000) (17916199/5000000000) pt30.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (4985803511/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (9976824469/10000000000) := sin_encl2 _ (841/512) (iadd (4985803511/5000000000) (9976824469/10000000000) (imul_nn (9974183563/10000000000) (1246780991/1250000000) pt30.2 hd5.1 (by norm_num)) (imul_nx (-2576541/10000000000) (2576541/10000000000) pt30.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-168383609/5000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-150454019/5000000000) := imul_px (-168383609/5000000000) (-150454019/5000000000) hp5 hc5 (by norm_num)
  have hi5 : (440371629/1000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (2230886637/5000000000) := imul_nn (440371629/1000000000) (2230886637/5000000000) hp5 hs5 (by norm_num)
  have hS5 : (18230640221/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (9198191187/5000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (18998402887/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (9606772059/5000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (3377029/8388608) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (856159/2097152) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6 : (1913289/1048576) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (1921591/1048576) := imul_nn (1913289/1048576) (1921591/1048576) hT hL6 (by norm_num)
  have hd6 := dtrig _ (3745/2048) (4151/1048576) (by norm_num) hx6
  have hc6 : (-323497663/1250000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-251140407/1000000000) := cos_encl2 _ (3745/2048) (isub (-323497663/1250000000) (-251140407/1000000000) (imul_py (-2549702677/10000000000) (-2549682697/10000000000) pt31.1 hd6.1 (by norm_num)) (imul_px (-38278627/10000000000) (38278627/10000000000) pt31.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (9659319653/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (9679582449/10000000000) := sin_encl2 _ (3745/2048) (iadd (9659319653/10000000000) (9679582449/10000000000) (imul_nn (9669413167/10000000000) (1933897787/2000000000) pt31.2 hd6.1 (by norm_num)) (imul_nx (-5046757/5000000000) (5046757/5000000000) pt31.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-1056539291/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-505512021/5000000000) := imul_px (-1056539291/10000000000) (-505512021/5000000000) hp6 hc6 (by norm_num)
  have hi6 : (3888583491/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (790334857/2000000000) := imul_nn (3888583491/10000000000) (790334857/2000000000) hp6 hs6 (by norm_num)
  have hS6 : (1717410093/1000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (4346339583/2500000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (11443493189/5000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (23165218403/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (6245517/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (3170597/8388608) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7 : (2077895/1048576) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (2086713/1048576) := imul_nn (2077895/1048576) (2086713/1048576) hT hL7 (by norm_num)
  have hd7 := dtrig _ (4067/2048) (4409/1048576) (by norm_num) hx7
  have hc7 : (-1017693787/2500000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-3993784267/10000000000) := cos_encl2 _ (4067/2048) (isub (-1017693787/2500000000) (-3993784267/10000000000) (imul_py (-4032297531/10000000000) (-1008065471/2500000000) pt32.1 hd7.1 (by norm_num)) (imul_px (-38477617/10000000000) (38477617/10000000000) pt32.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (9133952041/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (1833588509/2000000000) := sin_encl2 _ (4067/2048) (iadd (9133952041/10000000000) (1833588509/2000000000) (imul_nn (1830181369/2000000000) (9150987741/10000000000) pt32.2 hd7.1 (by norm_num)) (imul_nx (-4238701/2500000000) (4238701/2500000000) pt32.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-307721793/2000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-46460419/312500000) := imul_px (-307721793/2000000000) (-46460419/312500000) hp7 hc7 (by norm_num)
  have hi7 : (340022163/1000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (1732578941/5000000000) := imul_nn (340022163/1000000000) (1732578941/5000000000) hp7 hs7 (by norm_num)
  have hS7 : (3127098393/2000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (3974656231/2500000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (3285901001/1250000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (5326075257/2000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (2918027/8388608) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (1482911/4194304) := rpow_mid 8 (by norm_num) rp19 rp20 h1 h2
  have hx8 : (1110225/524288) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (1114927/524288) := imul_nn (1110225/524288) (1114927/524288) hT hL8 (by norm_num)
  have hd8 := dtrig _ (2173/1024) (2351/524288) (by norm_num) hx8
  have hc8 : (-5275927901/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-519947761/1000000000) := cos_encl2 _ (2173/1024) (isub (-5275927901/10000000000) (-519947761/1000000000) (imul_py (-2618864543/5000000000) (-209507057/400000000) pt33.1 hd8.1 (by norm_num)) (imul_px (-7639763/2000000000) (7639763/2000000000) pt33.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8 : (4247503397/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (8542066247/10000000000) := sin_encl2 _ (2173/1024) (iadd (4247503397/5000000000) (8542066247/10000000000) (imul_nn (8518493697/10000000000) (532411209/625000000) pt33.2 hd8.1 (by norm_num)) (imul_nx (-23486903/10000000000) (23486903/10000000000) pt33.1 hd8.2 (by norm_num)) (by norm_num))
  have hr8 : (-1865322953/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-226083637/1250000000) := imul_px (-1865322953/10000000000) (-226083637/1250000000) hp8 hc8 (by norm_num)
  have hi8 : (59100769/200000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (1510038853/5000000000) := imul_nn (59100769/200000000) (1510038853/5000000000) hp8 hs8 (by norm_num)
  have hS8 : (3442542253/2500000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (3522488957/2500000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (14621123229/5000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (29650453991/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (687153/2097152) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (699051/2097152) := rpow_mid 9 (by norm_num) rp22 rp23 h1 h2
  have hx9 : (586513/262144) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (589039/262144) := imul_nn (586513/262144) (589039/262144) hT hL9 (by norm_num)
  have hd9 := dtrig _ (287/128) (1263/262144) (by norm_num) hx9
  have hc9 : (-391155047/625000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-1545740849/2500000000) := cos_encl2 _ (287/128) (isub (-391155047/625000000) (-1545740849/2500000000) (imul_py (-248830327/400000000) (-6220685973/10000000000) pt34.1 hd9.1 (by norm_num)) (imul_px (-37722577/10000000000) (37722577/10000000000) pt34.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9 : (974938479/1250000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (1964885367/2500000000) := sin_encl2 _ (287/128) (iadd (974938479/1250000000) (1964885367/2500000000) (imul_nn (7829479213/10000000000) (7829570087/10000000000) pt34.2 hd9.1 (by norm_num)) (imul_nx (-29971381/10000000000) (29971381/10000000000) pt34.1 hd9.2 (by norm_num)) (by norm_num))
  have hr9 : (-1043080623/5000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-63309697/312500000) := imul_px (-1043080623/5000000000) (-63309697/312500000) hp9 hc9 (by norm_num)
  have hi9 : (2555587389/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (1309924203/5000000000) := imul_nn (2555587389/10000000000) (1309924203/5000000000) hp9 hs9 (by norm_num)
  have hS9 : (5842003883/5000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (3016011381/2500000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (31797833847/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (32270302397/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (5210833/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (331589/1048576) := rpow_mid 10 (by norm_num) rp25 rp26 h1 h2
  have hx10 : (1229175/524288) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (1234569/524288) := imul_nn (1229175/524288) (1234569/524288) hT hL10 (by norm_num)
  have hd10 := dtrig _ (1203/512) (2697/524288) (by norm_num) hx10
  have hc10 : (-1412192839/2000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (-3493822471/5000000000) := cos_encl2 _ (1203/512) (isub (-1412192839/2000000000) (-3493822471/5000000000) (imul_py (-7024351039/10000000000) (-3512129049/5000000000) pt35.1 hd10.1 (by norm_num)) (imul_px (-9153289/2500000000) (9153289/2500000000) pt35.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10 : (1416249937/2000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (3576806029/5000000000) := sin_encl2 _ (1203/512) (iadd (1416249937/2000000000) (3576806029/5000000000) (imul_nn (1423476757/2000000000) (3558738979/5000000000) pt35.2 hd10.1 (by norm_num)) (imul_nx (-361341/100000000) (361341/100000000) pt35.1 hd10.2 (by norm_num)) (by norm_num))
  have hr10 : (-2232873971/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (-1085145797/5000000000) := imul_px (-2232873971/10000000000) (-1085145797/5000000000) hp10 hc10 (by norm_num)
  have hi10 : (2199364277/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (2262171811/10000000000) := imul_nn (2199364277/10000000000) (2262171811/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (1890226759/2000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (989375393/1000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (8499299531/2500000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (1079139819/312500000) := SI_step 9 hI9 hi10 (by norm_num)
  have e1 := imul_py (-989375393/2000000000) (-2325864957/5000000000) hM hS10 (by norm_num)
  have e2 := imul_nn (34621365433/10000000000) (35314850577/10000000000) hT hI10 (by norm_num)
  have e3 := icmul (-2232873971/1000000000) (-1085145797/500000000) (((10:ℕ)):ℝ) (by positivity) hr10 (by norm_num)
  have hPR : (3672874379/5000000000) ≤ PRe 10 σ t ∧ PRe 10 σ t ≤ (8960204723/10000000000) := iadd (3672874379/5000000000) (8960204723/10000000000) (iadd (7418622117/2500000000) (30663120663/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (601540669/625000000) (10117909293/10000000000) hT hS10 (by norm_num)
  have f2 := imul_py (-1079139819/625000000) (-16732995951/10000000000) hM hI10 (by norm_num)
  have f3 := icmul (2199364277/1000000000) (2262171811/1000000000) (((10:ℕ)):ℝ) (by positivity) hi10 (by norm_num)
  have hPI : (747185709/2000000000) ≤ PIm 10 σ t ∧ PIm 10 σ t ≤ (5390503627/10000000000) := isub (747185709/2000000000) (5390503627/10000000000) (isub (5271529331/2000000000) (27384146397/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (3672874379/5000000000)^2 ≤ PRe 10 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (747185709/2000000000)^2 ≤ PIm 10 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 10 σ t (1/2) (65/128) (1309/1280) (331589/1048576) (3672874379/5000000000) (747185709/2000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp10.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx2 (σ t : ℝ) (h1 : (65/128) ≤ σ) (h2 : σ ≤ (33/64)) (h3 : (649/640) ≤ t) (h4 : t ≤ (1309/1280)) : ZC σ t := by
  refine ⟨11, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (649/640) ≤ t ∧ t ≤ (1309/1280) := ⟨h3, h4⟩
  have hM : (-63/128) ≤ σ - 1 ∧ σ - 1 ≤ (-31/64) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (5867745/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11799217/16777216) := rpow_mid 2 (by norm_num) rp37 rp38 h1 h2
  have hx2 : (368519/524288) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (371833/524288) := imul_nn (368519/524288) (371833/524288) hT hL2 (by norm_num)
  have hd2 := dtrig _ (723/1024) (1657/524288) (by norm_num) hx2
  have hc2 : (7588732213/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (3814891443/5000000000) := cos_encl2 _ (723/1024) (isub (7588732213/10000000000) (3814891443/5000000000) (imul_nn (7609238547/10000000000) (951159569/1250000000) pt36.1 hd2.1 (by norm_num)) (imul_px (-10253167/5000000000) (10253167/5000000000) pt36.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (1616071491/2500000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (3256208127/5000000000) := sin_encl2 _ (723/1024) (iadd (1616071491/2500000000) (3256208127/5000000000) (imul_nn (3244167453/5000000000) (405522957/625000000) pt36.2 hd2.1 (by norm_num)) (imul_px (-12024471/5000000000) (12024471/5000000000) pt36.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (1061648023/2000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (5365935799/10000000000) := imul_nn (1061648023/2000000000) (5365935799/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (4521701531/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (4580105101/10000000000) := imul_nn (4521701531/10000000000) (4580105101/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (3061648023/2000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (15365935799/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (4521701531/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (4580105101/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9521473/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (300111/524288) := rpow_mid 3 (by norm_num) rp40 rp41 h1 h2
  have hx3 : (583953/524288) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (589039/524288) := imul_nn (583953/524288) (589039/524288) hT hL3 (by norm_num)
  have hd3 := dtrig _ (2291/2048) (2543/524288) (by norm_num) hx3
  have hc3 : (4325269527/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (882516121/2000000000) := cos_encl2 _ (2291/2048) (isub (4325269527/10000000000) (882516121/2000000000) (imul_nn (4368899369/10000000000) (4368950763/10000000000) pt39.1 hd3.1 (by norm_num)) (imul_px (-21814921/5000000000) (21814921/5000000000) pt39.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (1121728479/1250000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (4508157927/5000000000) := sin_encl2 _ (2291/2048) (iadd (1121728479/1250000000) (4508157927/5000000000) (imul_nn (8995018937/10000000000) (8995124749/10000000000) pt39.2 hd3.1 (by norm_num)) (imul_px (-4238221/2000000000) (4238221/2000000000) pt39.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (2454694331/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (19733071/78125000) := imul_nn (2454694331/10000000000) (19733071/78125000) hp3 hc3 (by norm_num)
  have hi3 : (5092862809/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (5161086211/10000000000) := imul_nn (5092862809/10000000000) (5161086211/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (8881467223/5000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (17891768887/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (480728217/500000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (608824457/625000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (8208855/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (8298249/16777216) := rpow_mid 4 (by norm_num) rp43 rp44 h1 h2
  have hx4 : (1473815/1048576) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1486569/1048576) := imul_nn (1473815/1048576) (1486569/1048576) hT hL4 (by norm_num)
  have hd4 := dtrig _ (2891/2048) (6377/1048576) (by norm_num) hx4
  have hc4 : (1524962889/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (8225431/50000000) := cos_encl2 _ (2891/2048) (isub (1524962889/10000000000) (8225431/50000000) (imul_nn (49531559/312500000) (1585039201/10000000000) pt42.1 hd4.1 (by norm_num)) (imul_px (-60046999/10000000000) (60046999/10000000000) pt42.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (9863761343/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (395328921/400000000) := sin_encl2 _ (2891/2048) (iadd (9863761343/10000000000) (395328921/400000000) (imul_nn (1234175111/1250000000) (246839587/250000000) pt42.2 hd4.1 (by norm_num)) (imul_px (-1927909/2000000000) (1927909/2000000000) pt42.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (373071409/5000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (813682969/10000000000) := imul_nn (373071409/5000000000) (813682969/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (482619921/1000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (4888382291/10000000000) := imul_nn (482619921/1000000000) (4888382291/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (1156817329/625000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (1169090741/625000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (288815271/200000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (14629573603/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (1829167/4194304) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (1852313/4194304) := rpow_mid 5 (by norm_num) rp46 rp47 h1 h2
  have hx5 : (855675/524288) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (863109/524288) := imul_nn (855675/524288) (863109/524288) hT hL5 (by norm_num)
  have hd5 := dtrig _ (3357/2048) (3717/524288) (by norm_num) hx5
  have hc5 : (-188459113/2500000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-612358197/10000000000) := cos_encl2 _ (3357/2048) (isub (-188459113/2500000000) (-612358197/10000000000) (imul_py (-683105909/10000000000) (-34154437/500000000) pt45.1 hd5.1 (by norm_num)) (imul_px (-70730543/10000000000) (70730543/10000000000) pt45.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (2492886837/2500000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (1247685499/1250000000) := sin_encl2 _ (3357/2048) (iadd (2492886837/2500000000) (1247685499/1250000000) (imul_nn (4988195153/5000000000) (4988320517/5000000000) pt45.2 hd5.1 (by norm_num)) (imul_nx (-2421479/5000000000) (2421479/5000000000) pt45.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-83228413/2500000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-267053939/10000000000) := imul_px (-83228413/2500000000) (-267053939/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (2174332779/5000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (1102020297/2500000000) := imul_nn (2174332779/5000000000) (1102020297/2500000000) hp5 hs5 (by norm_num)
  have hS5 : (4544040903/2500000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (18438397917/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (4697357277/2500000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (19037654791/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (6660173/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6754063/16777216) := rpow_mid 6 (by norm_num) rp49 rp50 h1 h2
  have hx6 : (29769/16384) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (30023/16384) := imul_nn (29769/16384) (30023/16384) hT hL6 (by norm_num)
  have hd6 := dtrig _ (3737/2048) (127/16384) (by norm_num) hx6
  have hc6 : (-1293470607/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-1218403539/5000000000) := cos_encl2 _ (3737/2048) (isub (-1293470607/5000000000) (-1218403539/5000000000) (imul_py (-2511911879/10000000000) (-2511836413/10000000000) pt48.1 hd6.1 (by norm_num)) (imul_px (-15005867/2000000000) (15005867/2000000000) pt48.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (4829806561/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (9698845911/10000000000) := sin_encl2 _ (3737/2048) (iadd (4829806561/5000000000) (9698845911/10000000000) (imul_nn (9679084119/10000000000) (4839687457/5000000000) pt48.2 hd6.1 (by norm_num)) (imul_nx (-19470997/10000000000) (19470997/10000000000) pt48.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-520717023/5000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-483678481/5000000000) := imul_px (-520717023/5000000000) (-483678481/5000000000) hp6 hc6 (by norm_num)
  have hi6 : (958661653/2500000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (976124649/2500000000) := imul_nn (958661653/2500000000) (976124649/2500000000) hp6 hs6 (by norm_num)
  have hS6 : (8567364783/5000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (3494208191/2000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (565601893/250000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (22942153387/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (768911/2097152) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (3122761/8388608) := rpow_mid 7 (by norm_num) rp52 rp53 h1 h2
  have hx7 : (258591/131072) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (260833/131072) := imul_nn (258591/131072) (260833/131072) hT hL7 (by norm_num)
  have hd7 := dtrig _ (2029/1024) (1121/131072) (by norm_num) hx7
  have hc7 : (-508807439/1250000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-3913483333/10000000000) := cos_encl2 _ (2029/1024) (isub (-508807439/1250000000) (-3913483333/10000000000) (imul_py (-499005553/1250000000) (-3991898421/10000000000) pt51.1 hd7.1 (by norm_num)) (imul_px (-4900943/625000000) (4900943/625000000) pt51.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (9134141889/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (1840552309/2000000000) := sin_encl2 _ (2029/1024) (iadd (9134141889/10000000000) (1840552309/2000000000) (imul_nn (4584142027/5000000000) (458430969/500000000) pt51.2 hd7.1 (by norm_num)) (imul_nx (-6828433/2000000000) (6828433/2000000000) pt51.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-1515277889/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-358715103/2500000000) := imul_px (-1515277889/10000000000) (-358715103/2500000000) hp7 hc7 (by norm_num)
  have hi7 : (3348990523/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (137033581/400000000) := imul_nn (3348990523/10000000000) (137033581/400000000) hp7 hs7 (by norm_num)
  have hS7 : (15619451677/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (16036180543/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (25973066243/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (1647999557/625000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (2871005/8388608) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (5836059/16777216) := rpow_mid 8 (by norm_num) rp55 rp56 h1 h2
  have hx8 : (2211115/1048576) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (2229973/1048576) := imul_nn (2211115/1048576) (2229973/1048576) hT hL8 (by norm_num)
  have hd8 := dtrig _ (4337/2048) (9429/1048576) (by norm_num) hx8
  have hc8 : (-82453913/156250000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-2561613129/5000000000) := cos_encl2 _ (4337/2048) (isub (-82453913/156250000) (-2561613129/5000000000) (imul_py (-1300060867/2500000000) (-2600016611/5000000000) pt54.1 hd8.1 (by norm_num)) (imul_px (-19201741/2500000000) (19201741/2500000000) pt54.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8 : (4247203721/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (8588275983/10000000000) := sin_encl2 _ (4337/2048) (iadd (4247203721/5000000000) (8588275983/10000000000) (imul_nn (4270584523/5000000000) (8541514379/10000000000) pt54.2 hd8.1 (by norm_num)) (imul_nx (-11690401/2500000000) (11690401/2500000000) pt54.1 hd8.2 (by norm_num)) (by norm_num))
  have hr8 : (-367130967/2000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-109589161/625000000) := imul_px (-367130967/2000000000) (-109589161/625000000) hp8 hc8 (by norm_num)
  have hi8 : (726803727/2500000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (2987485251/10000000000) := imul_nn (726803727/2500000000) (2987485251/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (6891898421/5000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (14282753967/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (28880281151/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (29355478163/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (5403665/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (5497229/16777216) := rpow_mid 9 (by norm_num) rp58 rp59 h1 h2
  have hx9 : (584089/262144) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (589159/262144) := imul_nn (584089/262144) (589159/262144) hT hL9 (by norm_num)
  have hd9 := dtrig _ (4583/2048) (2535/262144) (by norm_num) hx9
  have hc9 : (-1252453703/2000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-6110024087/10000000000) := cos_encl2 _ (4583/2048) (isub (-1252453703/2000000000) (-6110024087/10000000000) (imul_py (-386643183/625000000) (-3093000837/5000000000) pt57.1 hd9.1 (by norm_num)) (imul_px (-75977587/10000000000) (75977587/10000000000) pt57.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9 : (7796641323/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (395832737/500000000) := sin_encl2 _ (4583/2048) (iadd (7796641323/10000000000) (395832737/500000000) (imul_nn (157129287/200000000) (7856831713/10000000000) pt57.2 hd9.1 (by norm_num)) (imul_nx (-59823027/10000000000) (59823027/10000000000) pt57.1 hd9.2 (by norm_num)) (by norm_num))
  have hr9 : (-2051897293/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-1967938143/10000000000) := imul_px (-2051897293/10000000000) (-1967938143/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (2511169781/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (518794823/2000000000) := imul_nn (2511169781/10000000000) (518794823/2000000000) hp9 hs9 (by norm_num)
  have hS9 : (11731899549/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (769675989/625000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (7847862733/2500000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (15974726139/5000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2558967/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (2605419/8388608) := rpow_mid 10 (by norm_num) rp61 rp62 h1 h2
  have hx10 : (1224055/524288) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (1234569/524288) := imul_nn (1224055/524288) (1234569/524288) hT hL10 (by norm_num)
  have hd10 := dtrig _ (2401/1024) (5257/524288) (by norm_num) hx10
  have hc10 : (-1412244731/2000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (-1383490649/2000000000) := cos_encl2 _ (2401/1024) (isub (-1412244731/2000000000) (-1383490649/2000000000) (imul_py (-6989514131/10000000000) (-6989162769/10000000000) pt60.1 hd10.1 (by norm_num)) (imul_px (-17927381/2500000000) (17927381/2500000000) pt60.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10 : (7081248667/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (3610887473/5000000000) := sin_encl2 _ (2401/1024) (iadd (7081248667/10000000000) (3610887473/5000000000) (imul_nn (7151332049/10000000000) (1787922891/2500000000) pt60.2 hd10.1 (by norm_num)) (imul_nx (-35041691/5000000000) (35041691/5000000000) pt60.1 hd10.2 (by norm_num)) (by norm_num))
  have hr10 : (-4386293/20000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (-2110187361/10000000000) := imul_px (-4386293/20000000) (-2110187361/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (1080076793/5000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (44860243/200000000) := imul_nn (1080076793/5000000000) (44860243/200000000) hp10 hs10 (by norm_num)
  have hS10 : (9538753049/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (10204628463/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (16775802259/5000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (8548116107/2500000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (4872497/16777216) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4964641/16777216) := rpow_mid 11 (by norm_num) rp64 rp65 h1 h2
  have hx11 : (1274841/524288) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (1285671/524288) := imul_nn (1274841/524288) (1285671/524288) hT hL11 (by norm_num)
  have hd11 := dtrig _ (5001/2048) (5415/524288) (by norm_num) hx11
  have hc11 : (-3858439557/5000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-3791722693/5000000000) := cos_encl2 _ (5001/2048) (isub (-3858439557/5000000000) (-3791722693/5000000000) (imul_py (-3825183137/5000000000) (-3824979113/5000000000) pt63.1 hd11.1 (by norm_num)) (imul_px (-1662821/250000000) (1662821/250000000) pt63.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11 : (795063623/1250000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (1629720729/2500000000) := sin_encl2 _ (5001/2048) (iadd (795063623/1250000000) (1629720729/2500000000) (imul_nn (402470263/625000000) (1609966923/2500000000) pt63.2 hd11.1 (by norm_num)) (imul_nx (-9876903/1250000000) (9876903/1250000000) pt63.1 hd11.2 (by norm_num)) (by norm_num))
  have hr11 : (-1141772701/5000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-2202410393/10000000000) := imul_px (-1141772701/5000000000) (-2202410393/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (1847240981/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (964519781/5000000000) := imul_nn (1847240981/10000000000) (964519781/5000000000) hp11 hs11 (by norm_num)
  have hS11 : (7255207647/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (800221807/1000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (35398845499/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (3612150399/1000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have e1 := imul_py (-3938591707/10000000000) (-878560301/2500000000) hM hS11 (by norm_num)
  have e2 := imul_nn (35896641763/10000000000) (7387976363/2000000000) hT hI11 (by norm_num)
  have e3 := icmul (-12559499711/5000000000) (-24226514323/10000000000) (((11:ℕ)):ℝ) (by positivity) hr11 (by norm_num)
  have hPR : (3419525317/5000000000) ≤ PRe 11 σ t ∧ PRe 11 σ t ≤ (574945393/625000000) := iadd (3419525317/5000000000) (574945393/625000000) (iadd (3994756257/1250000000) (33425640611/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (1839308501/2500000000) (2045879581/2500000000) hT hS11 (by norm_num)
  have f2 := imul_py (-8889276373/5000000000) (-4286578947/2500000000) hM hI11 (by norm_num)
  have f3 := icmul (20319650791/10000000000) (10609717591/5000000000) (((11:ℕ)):ℝ) (by positivity) hi11 (by norm_num)
  have hPI : (328411461/1000000000) ≤ PIm 11 σ t ∧ PIm 11 σ t ≤ (5642420279/10000000000) := isub (328411461/1000000000) (5642420279/10000000000) (isub (765735931/312500000) (2596207107/1000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (3419525317/5000000000)^2 ≤ PRe 11 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (328411461/1000000000)^2 ≤ PIm 11 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 11 σ t (65/128) (33/64) (1309/1280) (4964641/16777216) (3419525317/5000000000) (328411461/1000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp11.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx3 (σ t : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (65/128)) (h3 : (1309/1280) ≤ t) (h4 : t ≤ (2629/2560)) : ZC σ t := by
  refine ⟨11, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (1309/1280) ≤ t ∧ t ≤ (2629/2560) := ⟨h3, h4⟩
  have hM : (-1/2) ≤ σ - 1 ∧ σ - 1 ≤ (-63/128) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2949803/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5931643/8388608) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2 : (185821/262144) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (186659/262144) := imul_nn (185821/262144) (186659/262144) hT hL2 (by norm_num)
  have hd2 := dtrig _ (1455/2048) (419/262144) (by norm_num) hx2
  have hc2 : (1892564017/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (7591113919/10000000000) := cos_encl2 _ (1455/2048) (isub (1892564017/2500000000) (7591113919/10000000000) (imul_nn (7580680151/10000000000) (1895172459/2500000000) pt66.1 hd2.1 (by norm_num)) (imul_px (-10424083/10000000000) (10424083/10000000000) pt66.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (6509618767/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (1306772083/2000000000) := sin_encl2 _ (1455/2048) (iadd (6509618767/10000000000) (1306772083/2000000000) (imul_nn (260869417/400000000) (6521743757/10000000000) pt66.2 hd2.1 (by norm_num)) (imul_px (-6058329/5000000000) (6058329/5000000000) pt66.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (5324069037/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (1073545879/2000000000) := imul_nn (5324069037/10000000000) (1073545879/2000000000) hp2 hc2 (by norm_num)
  have hi2 : (4578135721/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (4620138097/10000000000) := imul_nn (4578135721/10000000000) (4620138097/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (15324069037/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (3073545879/2000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (4578135721/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (4620138097/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9603547/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9686333/16777216) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3 : (1178077/1048576) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (1183267/1048576) := imul_nn (1178077/1048576) (1183267/1048576) hT hL3 (by norm_num)
  have hd3 := dtrig _ (1153/1024) (2595/1048576) (by norm_num) hx3
  have hc3 : (4280599137/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (4325291499/10000000000) := cos_encl2 _ (1153/1024) (isub (4280599137/10000000000) (4325291499/10000000000) (imul_nn (4302938729/10000000000) (4302951907/10000000000) pt67.1 hd3.1 (by norm_num)) (imul_px (-2792449/1250000000) (2792449/1250000000) pt67.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (4508102911/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (2259382807/2500000000) := sin_encl2 _ (1153/1024) (iadd (4508102911/5000000000) (2259382807/2500000000) (imul_nn (9026854703/10000000000) (9026882347/10000000000) pt67.2 hd3.1 (by norm_num)) (imul_px (-10648881/10000000000) (10648881/10000000000) pt67.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (2450283467/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (124860447/500000000) := imul_nn (2450283467/10000000000) (124860447/500000000) hp3 hc3 (by norm_num)
  have hi3 : (5161020539/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (521782261/1000000000) := imul_nn (5161020539/10000000000) (521782261/1000000000) hp3 hs3 (by norm_num)
  have hS3 : (2221794063/1250000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (3572987667/2000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (486957813/500000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (9837960707/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (2074561/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (4194305/8388608) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4 : (185821/131072) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (186659/131072) := imul_nn (185821/131072) (186659/131072) hT hL4 (by norm_num)
  have hd4 := dtrig _ (1455/1024) (419/131072) (by norm_num) hx4
  have hc4 : (29235107/200000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (152498037/1000000000) := cos_encl2 _ (1455/1024) (isub (29235107/200000000) (152498037/1000000000) (imul_nn (373341011/2500000000) (373342919/2500000000) pt68.1 hd4.1 (by norm_num)) (imul_px (-15804347/5000000000) (15804347/5000000000) pt68.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (9883038911/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (9892637207/10000000000) := sin_encl2 _ (1455/1024) (iadd (9883038911/10000000000) (9892637207/10000000000) (imul_nn (9887812797/10000000000) (9887863321/10000000000) pt68.2 hd4.1 (by norm_num)) (imul_px (-2386943/5000000000) (2386943/5000000000) pt68.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (723004493/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (762490367/10000000000) := imul_nn (723004493/10000000000) (762490367/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (122207207/250000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (4946319783/10000000000) := imul_nn (122207207/250000000) (4946319783/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (18497356997/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (9313714351/5000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (731372227/500000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (1478428049/1000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (7409247/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3751501/8388608) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5 : (1725853/1048576) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1733219/1048576) := imul_nn (1725853/1048576) (1733219/1048576) hT hL5 (by norm_num)
  have hd5 := dtrig _ (1689/1024) (3683/1048576) (by norm_num) hx5
  have hc5 : (-820383083/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-150069513/2000000000) := cos_encl2 _ (1689/1024) (isub (-820383083/10000000000) (-150069513/2000000000) (imul_py (-785367747/10000000000) (-785362901/10000000000) pt69.1 hd5.1 (by norm_num)) (imul_px (-4376917/1250000000) (4376917/1250000000) pt69.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (4983146083/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (1994374137/2000000000) := sin_encl2 _ (1689/1024) (iadd (4983146083/5000000000) (1994374137/2000000000) (imul_nn (4984525339/5000000000) (9969112173/10000000000) pt69.2 hd5.1 (by norm_num)) (imul_nx (-172407/625000000) (172407/625000000) pt69.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-366886611/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-66274529/2000000000) := imul_px (-366886611/10000000000) (-66274529/2000000000) hp5 hc5 (by norm_num)
  have hi5 : (2200684557/5000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (4459557873/10000000000) := imul_nn (2200684557/5000000000) (4459557873/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (9065235193/5000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (18296056057/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (9514406827/5000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (19243838363/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (3377029/8388608) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (856159/2097152) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6 : (960681/524288) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (964951/524288) := imul_nn (960681/524288) (964951/524288) hT hL6 (by norm_num)
  have hd6 := dtrig _ (3761/2048) (2135/524288) (by norm_num) hx6
  have hc6 : (-2664460653/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-2585851539/10000000000) := cos_encl2 _ (3761/2048) (isub (-2664460653/10000000000) (-2585851539/10000000000) (imul_py (-131258349/500000000) (-656286303/2500000000) pt70.1 hd6.1 (by norm_num)) (imul_px (-39293673/10000000000) (39293673/10000000000) pt70.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (4819252157/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (386398587/400000000) := sin_encl2 _ (3761/2048) (iadd (4819252157/5000000000) (386398587/400000000) (imul_nn (9649194491/10000000000) (4824637249/5000000000) pt70.2 hd6.1 (by norm_num)) (imul_nx (-10690177/10000000000) (10690177/10000000000) pt70.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-135970233/1250000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-5204973/50000000) := imul_px (-135970233/1250000000) (-5204973/50000000) hp6 hc6 (by norm_num)
  have hi6 : (3880203793/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (49295817/125000000) := imul_nn (3880203793/10000000000) (49295817/125000000) hp6 hs6 (by norm_num)
  have hS6 : (8521354261/5000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (17255061457/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (22909017447/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (23187503723/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (6245517/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (3170597/8388608) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7 : (2086585/1048576) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (2095431/1048576) := imul_nn (2086585/1048576) (2095431/1048576) hT hL7 (by norm_num)
  have hd7 := dtrig _ (1021/512) (4423/1048576) (by norm_num) hx7
  have hc7 : (-4146575371/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-4069624259/10000000000) := cos_encl2 _ (1021/512) (isub (-4146575371/10000000000) (-4069624259/10000000000) (imul_py (-4108118089/10000000000) (-4108081541/10000000000) pt71.1 hd7.1 (by norm_num)) (imul_px (-19228641/5000000000) (19228641/5000000000) pt71.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (1137474009/1250000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (4567265051/5000000000) := sin_encl2 _ (1021/512) (iadd (1137474009/1250000000) (4567265051/5000000000) (imul_nn (2279280133/2500000000) (4558600821/5000000000) pt71.2 hd7.1 (by norm_num)) (imul_nx (-866423/500000000) (866423/500000000) pt71.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-97953673/625000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-757482871/5000000000) := imul_px (-97953673/625000000) (-757482871/5000000000) hp7 hc7 (by norm_num)
  have hi7 : (1693752589/5000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (3452529161/10000000000) := imul_nn (1693752589/5000000000) (3452529161/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (7737724877/5000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (3148019143/2000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (210372181/80000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (6660008221/2500000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (2918027/8388608) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (1482911/4194304) := rpow_mid 8 (by norm_num) rp19 rp20 h1 h2
  have hx8 : (2229513/1048576) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (2239223/1048576) := imul_nn (2229513/1048576) (2239223/1048576) hT hL8 (by norm_num)
  have hd8 := dtrig _ (1091/512) (4855/1048576) (by norm_num) hx8
  have hc8 : (-2675811631/5000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-527311209/1000000000) := cos_encl2 _ (1091/512) (isub (-2675811631/5000000000) (-527311209/1000000000) (imul_py (-1328099037/2500000000) (-1328084801/2500000000) pt72.1 hd8.1 (by norm_num)) (imul_px (-19613557/5000000000) (19613557/5000000000) pt72.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8 : (844752851/1000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (8297669/9765625) := sin_encl2 _ (1091/512) (iadd (844752851/1000000000) (8297669/9765625) (imul_nn (132376959/156250000) (847221619/1000000000) pt72.2 hd8.1 (by norm_num)) (imul_nx (-12298433/5000000000) (12298433/5000000000) pt72.1 hd8.2 (by norm_num)) (by norm_num))
  have hr8 : (-378417063/2000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-917141643/5000000000) := imul_px (-378417063/2000000000) (-917141643/5000000000) hp8 hc8 (by norm_num)
  have hi8 : (91828839/312500000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (75101957/250000000) := imul_nn (91828839/312500000) (75101957/250000000) hp8 hs8 (by norm_num)
  have hS8 : (13583364439/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (13905812429/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (29235045473/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (7411027791/2500000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (687153/2097152) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (699051/2097152) := rpow_mid 9 (by norm_num) rp22 rp23 h1 h2
  have hx9 : (2356155/1048576) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (2366533/1048576) := imul_nn (2356155/1048576) (2366533/1048576) hT hL9 (by norm_num)
  have hd9 := dtrig _ (1153/512) (5189/1048576) (by norm_num) hx9
  have hc9 : (-3167682023/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-782300101/1250000000) := cos_encl2 _ (1153/512) (isub (-3167682023/5000000000) (-782300101/1250000000) (imul_py (-6296920979/10000000000) (-50374751/80000000) pt73.1 hd9.1 (by norm_num)) (imul_px (-38443067/10000000000) (38443067/10000000000) pt73.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9 : (1547438391/2000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (3899804583/5000000000) := sin_encl2 _ (1153/512) (iadd (1547438391/2000000000) (3899804583/5000000000) (imul_nn (7768353/10000000) (7768448121/10000000000) pt73.2 hd9.1 (by norm_num)) (imul_nx (-6232209/2000000000) (6232209/2000000000) pt73.1 hd9.2 (by norm_num)) (by norm_num))
  have hr9 : (-2111789023/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-2050628133/10000000000) := imul_px (-2111789023/10000000000) (-2050628133/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (633792241/2500000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (1299935481/5000000000) := imul_nn (633792241/2500000000) (1299935481/5000000000) hp9 hs9 (by norm_num)
  have hS9 : (1433946927/1250000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (1481898037/1250000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (31770214437/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (16121991063/5000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (5210833/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (331589/1048576) := rpow_mid 10 (by norm_num) rp25 rp26 h1 h2
  have hx10 : (2469137/1048576) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (2479855/1048576) := imul_nn (2469137/1048576) (2479855/1048576) hT hL10 (by norm_num)
  have hd10 := dtrig _ (4833/2048) (5359/1048576) (by norm_num) hx10
  have hc10 : (-7132968003/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (-3530432091/5000000000) := cos_encl2 _ (4833/2048) (isub (-7132968003/10000000000) (-3530432091/5000000000) (imul_py (-1774240609/2500000000) (-7096869749/10000000000) pt74.1 hd10.1 (by norm_num)) (imul_px (-36005567/10000000000) (36005567/10000000000) pt74.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10 : (1752178817/2500000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (7081348747/10000000000) := sin_encl2 _ (4833/2048) (iadd (1752178817/2500000000) (7081348747/10000000000) (imul_nn (7044986003/10000000000) (1761269503/2500000000) pt74.2 hd10.1 (by norm_num)) (imul_nx (-7254147/2000000000) (7254147/2000000000) pt74.1 hd10.2 (by norm_num)) (by norm_num))
  have hr10 : (-451128717/2000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (-1096516373/5000000000) := imul_px (-451128717/2000000000) (-1096516373/5000000000) hp10 hc10 (by norm_num)
  have hi10 : (2176835823/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (447864027/2000000000) := imul_nn (2176835823/10000000000) (447864027/2000000000) hp10 hs10 (by norm_num)
  have hS10 : (9215931831/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (193243031/200000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (1697352513/500000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (34483302261/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1241159/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (5058523/16777216) := rpow_mid 11 (by norm_num) rp76 rp77 h1 h2
  have hx11 : (2571341/1048576) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (2582451/1048576) := imul_nn (2571341/1048576) (2582451/1048576) hT hL11 (by norm_num)
  have hd11 := dtrig _ (5033/2048) (5555/1048576) (by norm_num) hx11
  have hc11 : (-7783530079/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-482278979/625000000) := cos_encl2 _ (5033/2048) (isub (-7783530079/10000000000) (-482278979/625000000) (imul_py (-7750051249/10000000000) (-3874971247/5000000000) pt75.1 hd11.1 (by norm_num)) (imul_px (-3347883/1000000000) (3347883/1000000000) pt75.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11 : (3139201829/5000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (50884853/80000000) := sin_encl2 _ (5033/2048) (iadd (3139201829/5000000000) (50884853/80000000) (imul_nn (6319460801/10000000000) (3159774741/5000000000) pt75.2 hd11.1 (by norm_num)) (imul_nx (-41057143/10000000000) (41057143/10000000000) pt75.1 hd11.2 (by norm_num)) (by norm_num))
  have hr11 : (-2346823569/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-2283420163/10000000000) := imul_px (-2346823569/10000000000) (-2283420163/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (1857876111/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (239724479/1250000000) := imul_nn (1857876111/10000000000) (239724479/1250000000) hp11 hs11 (by norm_num)
  have hS11 : (3434554131/5000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (7378731387/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (35804926371/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (36401098093/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have e1 := imul_py (-1844682847/5000000000) (-1690444611/5000000000) hM hS11 (by norm_num)
  have e2 := imul_nn (18308065867/5000000000) (37382221441/10000000000) hT hI11 (by norm_num)
  have e3 := icmul (-25815059259/10000000000) (-25117621793/10000000000) (((11:ℕ)):ℝ) (by positivity) hr11 (by norm_num)
  have hPR : (7111706781/10000000000) ≤ PRe 11 σ t ∧ PRe 11 σ t ≤ (4441855213/5000000000) := iadd (7111706781/10000000000) (4441855213/5000000000) (iadd (823169151/250000000) (34001332219/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (439046031/625000000) (7577611257/10000000000) hT hS11 (by norm_num)
  have f2 := imul_py (-18200549047/10000000000) (-8811368599/5000000000) hM hI11 (by norm_num)
  have f3 := icmul (20436637221/10000000000) (2636969269/1250000000) (((11:ℕ)):ℝ) (by positivity) hi11 (by norm_num)
  have hPI : (1775859771/5000000000) ≤ PIm 11 σ t ∧ PIm 11 σ t ≤ (5341523083/10000000000) := isub (1775859771/5000000000) (5341523083/10000000000) (isub (12323736847/5000000000) (1611135019/625000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (7111706781/10000000000)^2 ≤ PRe 11 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (1775859771/5000000000)^2 ≤ PIm 11 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 11 σ t (1/2) (65/128) (2629/2560) (5058523/16777216) (7111706781/10000000000) (1775859771/5000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp11.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx4 (σ t : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (65/128)) (h3 : (2629/2560) ≤ t) (h4 : t ≤ (33/32)) : ZC σ t := by
  refine ⟨12, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (2629/2560) ≤ t ∧ t ≤ (33/32) := ⟨h3, h4⟩
  have hM : (-1/2) ≤ σ - 1 ∧ σ - 1 ≤ (-63/128) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2949803/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5931643/8388608) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2 : (746407/1048576) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (749657/1048576) := imul_nn (746407/1048576) (749657/1048576) hT hL2 (by norm_num)
  have hd2 := dtrig _ (1461/2048) (1625/1048576) (by norm_num) hx2
  have hc2 : (11799063/15625000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (1892922979/2500000000) := cos_encl2 _ (1461/2048) (isub (11799063/15625000) (1892922979/2500000000) (imul_nn (7561541577/10000000000) (7561550659/10000000000) pt78.1 hd2.1 (by norm_num)) (imul_px (-10141257/10000000000) (10141257/10000000000) pt78.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (1633049659/2500000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (3277821541/5000000000) := sin_encl2 _ (1461/2048) (iadd (1633049659/2500000000) (3277821541/5000000000) (imul_nn (6543916929/10000000000) (6543924789/10000000000) pt78.2 hd2.1 (by norm_num)) (imul_px (-11718293/10000000000) (11718293/10000000000) pt78.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (5310808019/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (2676997981/5000000000) := imul_nn (5310808019/10000000000) (2676997981/5000000000) hp2 hc2 (by norm_num)
  have hi2 : (1148503967/2500000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (1158885193/2500000000) := imul_nn (1148503967/2500000000) (1158885193/2500000000) hp2 hs2 (by norm_num)
  have hS2 : (15310808019/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (7676997981/5000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (1148503967/2500000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (1158885193/2500000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9603547/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9686333/16777216) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3 : (591291/524288) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (593989/524288) := imul_nn (591291/524288) (593989/524288) hT hL3 (by norm_num)
  have hd3 := dtrig _ (2315/2048) (1349/524288) (by norm_num) hx3
  have hc3 : (132498523/312500000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (66976817/156250000) := cos_encl2 _ (2315/2048) (isub (132498523/312500000) (66976817/156250000) (imul_nn (852645491/2000000000) (4263241569/10000000000) pt79.1 hd3.1 (by norm_num)) (imul_px (-23274719/10000000000) (23274719/10000000000) pt79.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (1129338157/1250000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (9056673957/10000000000) := sin_encl2 _ (2315/2048) (iadd (1129338157/1250000000) (9056673957/10000000000) (imul_nn (4522837317/5000000000) (9045704579/10000000000) pt79.2 hd3.1 (by norm_num)) (imul_px (-5484689/5000000000) (5484689/5000000000) pt79.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (2427016817/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (494964411/2000000000) := imul_nn (2427016817/10000000000) (494964411/2000000000) hp3 hc3 (by norm_num)
  have hi3 : (5171609911/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (5228874673/10000000000) := imul_nn (5171609911/10000000000) (5228874673/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (4434456209/2500000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (17828818017/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (9765625779/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (1972883089/2000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (2074561/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (4194305/8388608) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4 : (1492815/1048576) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1499313/1048576) := imul_nn (1492815/1048576) (1499313/1048576) hT hL4 (by norm_num)
  have hd4 := dtrig _ (1461/1024) (3249/1048576) (by norm_num) hx4
  have hc4 : (140473877/1000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (366518421/2500000000) := cos_encl2 _ (1461/1024) (isub (140473877/1000000000) (366518421/2500000000) (imul_nn (1435402781/10000000000) (1435409673/10000000000) pt80.1 hd4.1 (by norm_num)) (imul_px (-30664011/10000000000) (30664011/10000000000) pt80.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (9891948651/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (9900891359/10000000000) := sin_encl2 _ (1461/1024) (iadd (9891948651/10000000000) (9900891359/10000000000) (imul_nn (9896396251/10000000000) (9896443759/10000000000) pt80.2 hd4.1 (by norm_num)) (imul_px (-11119/25000000) (11119/25000000) pt80.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (694803301/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (733037017/10000000000) := imul_nn (694803301/10000000000) (733037017/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (4892695161/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (247522343/500000000) := imul_nn (4892695161/10000000000) (247522343/500000000) hp4 hs4 (by norm_num)
  have hS4 : (18432628137/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (9280927517/5000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (732916047/500000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (2962972461/2000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (7409247/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3751501/8388608) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5 : (1733051/1048576) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1740357/1048576) := imul_nn (1733051/1048576) (1740357/1048576) hT hL5 (by norm_num)
  have hd5 := dtrig _ (53/32) (3653/1048576) (by norm_num) hx5
  have hc5 : (-55512981/625000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-818781311/10000000000) := cos_encl2 _ (53/32) (isub (-55512981/625000000) (-818781311/10000000000) (imul_py (-426748547/5000000000) (-853491913/10000000000) pt81.1 hd5.1 (by norm_num)) (imul_px (-17355301/5000000000) (17355301/5000000000) pt81.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (9960476709/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (622905247/625000000) := sin_encl2 _ (53/32) (iadd (9960476709/10000000000) (622905247/625000000) (imul_nn (9963450099/10000000000) (4981755281/5000000000) pt81.2 hd5.1 (by norm_num)) (imul_nx (-297339/1000000000) (297339/1000000000) pt81.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-49652339/1250000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-180797367/5000000000) := imul_px (-49652339/1250000000) (-180797367/5000000000) hp5 hc5 (by norm_num)
  have hi5 : (219940043/500000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (1114287213/2500000000) := imul_nn (219940043/500000000) (1114287213/2500000000) hp5 hs5 (by norm_num)
  have hS5 : (721416377/400000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (182002603/100000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (95285609/50000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (19272011157/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (3377029/8388608) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (856159/2097152) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6 : (1929115/1048576) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (1937509/1048576) := imul_nn (1929115/1048576) (1937509/1048576) hT hL6 (by norm_num)
  have hd6 := dtrig _ (59/32) (4197/1048576) (by norm_num) hx6
  have hc6 : (-85447289/312500000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-106288153/400000000) := cos_encl2 _ (59/32) (isub (-85447289/312500000) (-106288153/400000000) (imul_py (-1347884667/5000000000) (-2695747739/10000000000) pt82.1 hd6.1 (by norm_num)) (imul_px (-19271957/5000000000) (19271957/5000000000) pt82.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (2404730353/2500000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (9640578569/10000000000) := sin_encl2 _ (59/32) (iadd (2404730353/2500000000) (9640578569/10000000000) (imul_nn (9629711421/10000000000) (120372357/125000000) pt82.2 hd6.1 (by norm_num)) (imul_nx (-10790009/10000000000) (10790009/10000000000) pt82.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-279069769/2500000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-13371489/125000000) := imul_px (-279069769/2500000000) (-13371489/125000000) hp6 hc6 (by norm_num)
  have hi6 : (3872320241/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (3935751013/10000000000) := imul_nn (3872320241/10000000000) (3935751013/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (16919130349/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (856527059/500000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (22929442041/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (2320776217/1000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (6245517/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (3170597/8388608) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7 : (2095225/1048576) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (2104199/1048576) := imul_nn (2095225/1048576) (2104199/1048576) hT hL7 (by norm_num)
  have hd7 := dtrig _ (4101/2048) (4487/1048576) (by norm_num) hx7
  have hc7 : (-168900883/400000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-518093849/1250000000) := cos_encl2 _ (4101/2048) (isub (-168900883/400000000) (-518093849/1250000000) (imul_py (-2091827793/5000000000) (-4183617281/10000000000) pt83.1 hd7.1 (by norm_num)) (imul_px (-38866489/10000000000) (38866489/10000000000) pt83.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (1133100219/1250000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (9100689779/10000000000) := sin_encl2 _ (4101/2048) (iadd (1133100219/1250000000) (9100689779/10000000000) (imul_nn (4541352093/5000000000) (1816557469/2000000000) pt83.2 hd7.1 (by norm_num)) (imul_nx (-8951217/5000000000) (8951217/5000000000) pt83.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-797981967/5000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-771466241/5000000000) := imul_px (-797981967/5000000000) (-771466241/5000000000) hp7 hc7 (by norm_num)
  have hi7 : (1687239809/5000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (3439738717/10000000000) := imul_nn (1687239809/5000000000) (3439738717/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (3064633283/2000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (7793804349/5000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (26303921659/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (26647500887/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (2918027/8388608) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (1482911/4194304) := rpow_mid 8 (by norm_num) rp19 rp20 h1 h2
  have hx8 : (1119611/524288) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (1124485/524288) := imul_nn (1119611/524288) (1124485/524288) hT hL8 (by norm_num)
  have hd8 := dtrig _ (4383/2048) (2437/524288) (by norm_num) hx8
  have hc8 : (-5429915919/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-5351557979/10000000000) := cos_encl2 _ (4383/2048) (isub (-5429915919/10000000000) (-5351557979/10000000000) (imul_py (-1347691517/2500000000) (-539070783/1000000000) pt84.1 hd8.1 (by norm_num)) (imul_px (-39149851/10000000000) (39149851/10000000000) pt84.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8 : (8397418981/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (8447624783/10000000000) := sin_encl2 _ (4383/2048) (iadd (8397418981/10000000000) (8447624783/10000000000) (imul_nn (8422476387/10000000000) (8422567377/10000000000) pt84.2 hd8.1 (by norm_num)) (imul_nx (-12528703/5000000000) (12528703/5000000000) pt84.1 hd8.2 (by norm_num)) (by norm_num))
  have hr8 : (-1919765961/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-1861571153/10000000000) := imul_px (-1919765961/10000000000) (-1861571153/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (2921091951/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (2986687593/10000000000) := imul_nn (2921091951/10000000000) (2986687593/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (6701700227/5000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (2745207509/2000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (2922501361/1000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (92606839/31250000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (687153/2097152) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (699051/2097152) := rpow_mid 9 (by norm_num) rp22 rp23 h1 h2
  have hx9 : (2366055/1048576) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (2376089/1048576) := imul_nn (2366055/1048576) (2376089/1048576) hT hL9 (by norm_num)
  have hd9 := dtrig _ (4631/2048) (5017/1048576) (by norm_num) hx9
  have hc9 : (-3202803607/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-6331758937/10000000000) := cos_encl2 _ (4631/2048) (isub (-3202803607/5000000000) (-6331758937/10000000000) (imul_py (-254748781/400000000) (-3184323313/5000000000) pt85.1 hd9.1 (by norm_num)) (imul_px (-36887689/10000000000) (36887689/10000000000) pt85.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9 : (7679136027/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (7740167623/10000000000) := sin_encl2 _ (4631/2048) (iadd (7679136027/10000000000) (7740167623/10000000000) (imul_nn (7709607701/10000000000) (7709695949/10000000000) pt85.2 hd9.1 (by norm_num)) (imul_nx (-15235837/5000000000) (15235837/5000000000) pt85.1 hd9.2 (by norm_num)) (by norm_num))
  have hr9 : (-2135203423/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-2074664663/10000000000) := imul_px (-2135203423/10000000000) (-2074664663/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (2516146353/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (516011421/2000000000) := imul_nn (2516146353/10000000000) (516011421/2000000000) hp9 hs9 (by norm_num)
  have hS9 : (11268197031/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (5825686441/5000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (31741159963/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (6442849117/2000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (5210833/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (331589/1048576) := rpow_mid 10 (by norm_num) rp25 rp26 h1 h2
  have hx10 : (309939/131072) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (311245/131072) := imul_nn (309939/131072) (311245/131072) hT hL10 (by norm_num)
  have hd10 := dtrig _ (4853/2048) (653/131072) (by norm_num) hx10
  have hc10 : (-1800043529/2500000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (-7130582011/10000000000) := cos_encl2 _ (4853/2048) (isub (-1800043529/2500000000) (-7130582011/10000000000) (imul_py (-3582711263/5000000000) (-7165333601/10000000000) pt86.1 hd10.1 (by norm_num)) (imul_px (-3475159/1000000000) (3475159/1000000000) pt86.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10 : (3469826121/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (1752783751/2500000000) := sin_encl2 _ (4853/2048) (iadd (3469826121/5000000000) (1752783751/2500000000) (imul_nn (6975350339/10000000000) (6975436907/10000000000) pt86.2 hd10.1 (by norm_num)) (imul_nx (-35698097/10000000000) (35698097/10000000000) pt86.1 hd10.2 (by norm_num)) (by norm_num))
  have hr10 : (-1138448017/5000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (-553671599/2500000000) := imul_px (-1138448017/5000000000) (-553671599/2500000000) hp10 hc10 (by norm_num)
  have hi10 : (538846387/2500000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (221711659/1000000000) := imul_nn (538846387/2500000000) (221711659/1000000000) hp10 hs10 (by norm_num)
  have hS10 : (8991300997/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (4718343243/5000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (33896545511/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (1377254487/400000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1241159/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (5058523/16777216) := rpow_mid 11 (by norm_num) rp76 rp77 h1 h2
  have hx11 : (2582145/1048576) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (2593151/1048576) := imul_nn (2582145/1048576) (2593151/1048576) hT hL11 (by norm_num)
  have hd11 := dtrig _ (2527/1024) (5503/1048576) (by norm_num) hx11
  have hc11 : (-7847189401/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-3890794247/5000000000) := cos_encl2 _ (2527/1024) (isub (-7847189401/10000000000) (-3890794247/5000000000) (imul_py (-1562888551/2000000000) (-390716757/500000000) pt87.1 hd11.1 (by norm_num)) (imul_px (-16373323/5000000000) (16373323/5000000000) pt87.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11 : (6198653681/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (6280761093/10000000000) := sin_encl2 _ (2527/1024) (iadd (6198653681/10000000000) (6280761093/10000000000) (imul_nn (3119832211/5000000000) (389984397/625000000) pt87.2 hd11.1 (by norm_num)) (imul_nx (-41010741/10000000000) (41010741/10000000000) pt87.1 hd11.2 (by norm_num)) (by norm_num))
  have hr11 : (-473203517/2000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-2302691601/10000000000) := imul_px (-473203517/2000000000) (-2302691601/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (1834276867/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (118357593/625000000) := imul_nn (1834276867/10000000000) (118357593/625000000) hp11 hs11 (by norm_num)
  have hS11 : (1656320853/2500000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (1426798977/2000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (17865411189/5000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (36325083663/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (4750047/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (151349/524288) := rpow_mid 12 (by norm_num) rp89 rp90 h1 h2
  have hx12 : (2675649/1048576) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (2687039/1048576) := imul_nn (2675649/1048576) (2687039/1048576) hT hL12 (by norm_num)
  have hd12 := dtrig _ (5237/2048) (5695/1048576) (by norm_num) hx12
  have hc12 : (-334801899/400000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-1661998241/2000000000) := cos_encl2 _ (5237/2048) (isub (-334801899/400000000) (-1661998241/2000000000) (imul_py (-2085020211/2500000000) (-2084989459/2500000000) pt88.1 hd12.1 (by norm_num)) (imul_px (-29966631/10000000000) (29966631/10000000000) pt88.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12 : (5472144407/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (1390704667/2500000000) := sin_encl2 _ (5237/2048) (iadd (5472144407/10000000000) (1390704667/2500000000) (imul_nn (344840053/625000000) (5517522227/10000000000) pt88.2 hd12.1 (by norm_num)) (imul_nx (-45296441/10000000000) (45296441/10000000000) pt88.1 hd12.2 (by norm_num)) (by norm_num))
  have hr12 : (-483245207/2000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-235276513/1000000000) := imul_px (-483245207/2000000000) (-235276513/1000000000) hp12 hc12 (by norm_num)
  have hi12 : (1549300141/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (802924197/5000000000) := imul_nn (1549300141/10000000000) (802924197/5000000000) hp12 hs12 (by norm_num)
  have hS12 : (4209057377/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (956245951/2000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (37280122519/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (37930932057/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have e1 := imul_py (-1195307439/5000000000) (-2071645427/10000000000) hM hS12 (by norm_num)
  have e2 := imul_nn (38284938321/10000000000) (9779068421/2500000000) hT hI12 (by norm_num)
  have e3 := icmul (-1449735621/500000000) (-705829539/250000000) (((12:ℕ)):ℝ) (by positivity) hr12 (by norm_num)
  have hPR : (6899611023/10000000000) ≤ PRe 12 σ t ∧ PRe 12 σ t ≤ (8811446697/10000000000) := iadd (6899611023/10000000000) (8811446697/10000000000) (iadd (35894323443/10000000000) (37044628257/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (2161252313/5000000000) (986128637/2000000000) hT hS12 (by norm_num)
  have f2 := imul_py (-18965466029/10000000000) (-9174405151/5000000000) hM hI12 (by norm_num)
  have f3 := icmul (4647900423/2500000000) (2408772591/1250000000) (((12:ℕ)):ℝ) (by positivity) hi12 (by norm_num)
  have hPI : (17005671/50000000) ≤ PIm 12 σ t ∧ PIm 12 σ t ≤ (2652253761/5000000000) := isub (17005671/50000000) (2652253761/5000000000) (isub (1416957183/625000000) (11948054607/5000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (6899611023/10000000000)^2 ≤ PRe 12 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (17005671/50000000)^2 ≤ PIm 12 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 12 σ t (1/2) (65/128) (33/32) (151349/524288) (6899611023/10000000000) (17005671/50000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp12.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx5 (σ t : ℝ) (h1 : (65/128) ≤ σ) (h2 : σ ≤ (33/64)) (h3 : (1309/1280) ≤ t) (h4 : t ≤ (33/32)) : ZC σ t := by
  refine ⟨14, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (1309/1280) ≤ t ∧ t ≤ (33/32) := ⟨h3, h4⟩
  have hM : (-63/128) ≤ σ - 1 ∧ σ - 1 ≤ (-31/64) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (5867745/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11799217/16777216) := rpow_mid 2 (by norm_num) rp37 rp38 h1 h2
  have hx2 : (185821/262144) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (187427/262144) := imul_nn (185821/262144) (187427/262144) hT hL2 (by norm_num)
  have hd2 := dtrig _ (729/1024) (803/262144) (by norm_num) hx2
  have hc2 : (1887770359/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (3795569891/5000000000) := cos_encl2 _ (729/1024) (isub (1887770359/2500000000) (3795569891/5000000000) (imul_nn (473193303/625000000) (757112837/1000000000) pt91.1 hd2.1 (by norm_num)) (imul_px (-5002853/2500000000) (5002853/2500000000) pt91.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (406851171/625000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (6556033177/10000000000) := sin_encl2 _ (729/1024) (iadd (406851171/625000000) (6556033177/10000000000) (imul_nn (6532810631/10000000000) (3266420641/5000000000) pt91.2 hd2.1 (by norm_num)) (imul_px (-4638379/2000000000) (4638379/2000000000) pt91.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (660237973/1250000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (2669379281/5000000000) := imul_nn (660237973/1250000000) (2669379281/5000000000) hp2 hc2 (by norm_num)
  have hi2 : (4553411339/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (2305390183/5000000000) := imul_nn (4553411339/10000000000) (2305390183/5000000000) hp2 hs2 (by norm_num)
  have hS2 : (1910237973/1250000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (7669379281/5000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (4553411339/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (2305390183/5000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9521473/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (300111/524288) := rpow_mid 3 (by norm_num) rp40 rp41 h1 h2
  have hx3 : (1178077/1048576) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (1188387/1048576) := imul_nn (1178077/1048576) (1188387/1048576) hT hL3 (by norm_num)
  have hd3 := dtrig _ (2311/2048) (5155/1048576) (by norm_num) hx3
  have hc3 : (4236419691/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (4325330211/10000000000) := cos_encl2 _ (2311/2048) (isub (4236419691/10000000000) (4325330211/10000000000) (imul_nn (1070212271/2500000000) (2140450409/5000000000) pt92.1 hd3.1 (by norm_num)) (imul_px (-44429393/10000000000) (44429393/10000000000) pt92.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (2254051437/2500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (1811681283/2000000000) := sin_encl2 _ (2311/2048) (iadd (2254051437/2500000000) (1811681283/2000000000) (imul_nn (361490059/400000000) (564835043/625000000) pt92.2 hd3.1 (by norm_num)) (imul_px (-21045727/10000000000) (21045727/10000000000) pt92.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (601067479/2500000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (123794477/500000000) := imul_nn (601067479/2500000000) (123794477/500000000) hp3 hc3 (by norm_num)
  have hi3 : (2558456647/5000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (1037035907/2000000000) := imul_nn (2558456647/5000000000) (1037035907/2000000000) hp3 hs3 (by norm_num)
  have hS3 : (176861737/100000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (8907324051/5000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (9670324633/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (9795959901/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (8208855/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (8298249/16777216) := rpow_mid 4 (by norm_num) rp43 rp44 h1 h2
  have hx4 : (185821/131072) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (187427/131072) := imul_nn (185821/131072) (187427/131072) hT hL4 (by norm_num)
  have hd4 := dtrig _ (729/512) (803/131072) (by norm_num) hx4
  have hc4 : (10966921/78125000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (1525000547/10000000000) := cos_encl2 _ (729/512) (isub (10966921/78125000) (1525000547/10000000000) (imul_nn (366092369/2500000000) (1464396959/10000000000) pt93.1 hd4.1 (by norm_num)) (imul_px (-15150897/2500000000) (15150897/2500000000) pt93.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (4941519431/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (9901167481/10000000000) := sin_encl2 _ (729/512) (iadd (4941519431/5000000000) (9901167481/10000000000) (imul_nn (197840207/200000000) (9892195993/10000000000) pt93.2 hd4.1 (by norm_num)) (imul_px (-280359/312500000) (280359/312500000) pt93.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (171710709/2500000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (377143451/5000000000) := imul_nn (171710709/2500000000) (377143451/5000000000) hp4 hc4 (by norm_num)
  have hi4 : (1208907857/2500000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (2448628937/5000000000) := imul_nn (1208907857/2500000000) (2448628937/5000000000) hp4 hs4 (by norm_num)
  have hS4 : (2296627067/1250000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (4642233751/2500000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (14505956061/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (587728711/400000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (1829167/4194304) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (1852313/4194304) := rpow_mid 5 (by norm_num) rp46 rp47 h1 h2
  have hx5 : (1725853/1048576) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1740387/1048576) := imul_nn (1725853/1048576) (1740387/1048576) hT hL5 (by norm_num)
  have hd5 := dtrig _ (3385/2048) (7267/1048576) (by norm_num) hx5
  have hc5 : (-888507649/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-150069417/2000000000) := cos_encl2 _ (3385/2048) (isub (-888507649/10000000000) (-150069417/2000000000) (imul_py (-819437207/10000000000) (-819417527/10000000000) pt94.1 hd5.1 (by norm_num)) (imul_px (-34535221/5000000000) (34535221/5000000000) pt94.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (2490112813/2500000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (9972048571/10000000000) := sin_encl2 _ (3385/2048) (iadd (2490112813/2500000000) (9972048571/10000000000) (imul_nn (31144157/31250000) (9966369583/10000000000) pt94.2 hd5.1 (by norm_num)) (imul_nx (-1419747/2500000000) (1419747/2500000000) pt94.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-98096983/2500000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-163615957/5000000000) := imul_px (-98096983/2500000000) (-163615957/5000000000) hp5 hc5 (by norm_num)
  have hi5 : (4343826469/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (2201957131/5000000000) := imul_nn (4343826469/10000000000) (2201957131/5000000000) hp5 hs5 (by norm_num)
  have hS5 : (4495157151/2500000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (1824170309/1000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (1884978253/1000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (19097132037/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (6660173/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6754063/16777216) := rpow_mid 6 (by norm_num) rp49 rp50 h1 h2
  have hx6 : (1920923/1048576) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (1937509/1048576) := imul_nn (1920923/1048576) (1937509/1048576) hT hL6 (by norm_num)
  have hd6 := dtrig _ (471/256) (8293/1048576) (by norm_num) hx6
  have hc6 : (-1367187739/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-258180639/1000000000) := cos_encl2 _ (471/256) (isub (-1367187739/5000000000) (-258180639/1000000000) (imul_py (-2658132501/10000000000) (-2658049367/10000000000) pt95.1 hd6.1 (by norm_num)) (imul_px (-76242977/10000000000) (76242977/10000000000) pt95.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (480946061/500000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (2415317027/2500000000) := sin_encl2 _ (471/256) (iadd (480946061/500000000) (2415317027/2500000000) (imul_nn (1927988783/2000000000) (9640245413/10000000000) pt95.2 hd6.1 (by norm_num)) (imul_nx (-4204539/2000000000) (4204539/2000000000) pt95.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-550393589/5000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-1024918389/10000000000) := imul_px (-550393589/5000000000) (-1024918389/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (3818492853/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (3889370767/10000000000) := imul_nn (3818492853/10000000000) (3889370767/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (8439920713/5000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (17216784701/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (22668275383/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (5746625701/2500000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (768911/2097152) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (3122761/8388608) := rpow_mid 7 (by norm_num) rp52 rp53 h1 h2
  have hx7 : (2086663/1048576) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (2104569/1048576) := imul_nn (2086663/1048576) (2104569/1048576) hT hL7 (by norm_num)
  have hd7 := dtrig _ (4093/2048) (8953/1048576) (by norm_num) hx7
  have hc7 : (-4225834137/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-254393931/625000000) := cos_encl2 _ (4093/2048) (isub (-4225834137/10000000000) (-254393931/625000000) (imul_py (-4148144119/10000000000) (-2073996457/5000000000) pt96.1 hd7.1 (by norm_num)) (imul_px (-38845009/5000000000) (38845009/5000000000) pt96.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (4531655433/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (570904893/625000000) := sin_encl2 _ (4093/2048) (iadd (4531655433/5000000000) (570904893/625000000) (imul_nn (4549364371/5000000000) (2274765103/2500000000) pt96.2 hd7.1 (by norm_num)) (imul_nx (-8854469/2500000000) (8854469/2500000000) pt96.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-196639747/1250000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-1492357573/10000000000) := imul_px (-196639747/1250000000) (-1492357573/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (3323020659/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (680084051/2000000000) := imul_nn (3323020659/10000000000) (680084051/2000000000) hp7 hs7 (by norm_num)
  have hS7 : (306134469/200000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (1965553391/1250000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (12995648021/5000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (26386923059/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (2871005/8388608) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (5836059/16777216) := rpow_mid 8 (by norm_num) rp55 rp56 h1 h2
  have hx8 : (139335/65536) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (140537/65536) := imul_nn (139335/65536) (140537/65536) hT hL8 (by norm_num)
  have hd8 := dtrig _ (4373/2048) (601/65536) (by norm_num) hx8
  have hc8 : (-5427056043/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-5271871311/10000000000) := cos_encl2 _ (4373/2048) (isub (-5427056043/10000000000) (-5271871311/10000000000) (imul_py (-5349576151/10000000000) (-5349351203/10000000000) pt97.1 hd8.1 (by norm_num)) (imul_px (-19369973/2500000000) (19369973/2500000000) pt97.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8 : (209984381/250000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (8497847429/10000000000) := sin_encl2 _ (4373/2048) (iadd (209984381/250000000) (8497847429/10000000000) (imul_nn (8448433701/10000000000) (1056098621/1250000000) pt97.2 hd8.1 (by norm_num)) (imul_nx (-49058461/10000000000) (49058461/10000000000) pt97.1 hd8.2 (by norm_num)) (by norm_num))
  have hr8 : (-1887835221/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-902150207/5000000000) := imul_px (-1887835221/10000000000) (-902150207/5000000000) hp8 hc8 (by norm_num)
  have hi8 : (718672523/2500000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (739007279/2500000000) := imul_nn (718672523/2500000000) (739007279/2500000000) hp8 hs8 (by norm_num)
  have hS8 : (13418888229/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (6960063357/5000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (14432993067/5000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (1173718087/400000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (5403665/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (5497229/16777216) := rpow_mid 9 (by norm_num) rp58 rp59 h1 h2
  have hx9 : (588987/262144) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (593989/262144) := imul_nn (588987/262144) (593989/262144) hT hL9 (by norm_num)
  have hd9 := dtrig _ (4621/2048) (2501/262144) (by norm_num) hx9
  have hc9 : (-3202424681/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-3128430007/5000000000) := cos_encl2 _ (4621/2048) (isub (-3202424681/5000000000) (-3128430007/5000000000) (imul_py (-3165499377/5000000000) (-3165355311/5000000000) pt98.1 hd9.1 (by norm_num)) (imul_px (-4615663/625000000) (4615663/625000000) pt98.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9 : (7679947633/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (3900551221/5000000000) := sin_encl2 _ (4621/2048) (iadd (7679947633/10000000000) (3900551221/5000000000) (imul_nn (7740348893/10000000000) (3870350591/5000000000) pt98.2 hd9.1 (by norm_num)) (imul_nx (-3020063/500000000) (3020063/500000000) pt98.1 hd9.2 (by norm_num)) (by norm_num))
  have hr9 : (-524653847/2500000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-2015231577/10000000000) := imul_px (-524653847/2500000000) (-2015231577/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (494716933/2000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (511222441/2000000000) := imul_nn (494716933/2000000000) (511222441/2000000000) hp9 hs9 (by norm_num)
  have hS9 : (11320272841/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (11904895137/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (31339570799/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (1594953219/500000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2558967/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (2605419/8388608) := rpow_mid 10 (by norm_num) rp61 rp62 h1 h2
  have hx10 : (2469137/1048576) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (2490095/1048576) := imul_nn (2469137/1048576) (2490095/1048576) hT hL10 (by norm_num)
  have hd10 := dtrig _ (4843/2048) (10479/1048576) (by norm_num) hx10
  have hc10 : (-1800333927/2500000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (-706086317/1000000000) := cos_encl2 _ (4843/2048) (isub (-1800333927/2500000000) (-706086317/1000000000) (imul_py (-1782819373/2500000000) (-3565460693/5000000000) pt99.1 hd10.1 (by norm_num)) (imul_px (-8757277/1250000000) (8757277/1250000000) pt99.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10 : (6938724161/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (708160783/1000000000) := sin_encl2 _ (4843/2048) (iadd (6938724161/10000000000) (708160783/1000000000) (imul_nn (3504995481/5000000000) (7010341029/10000000000) pt99.2 hd10.1 (by norm_num)) (imul_nx (-71266801/10000000000) (71266801/10000000000) pt99.1 hd10.2 (by norm_num)) (by norm_num))
  have hr10 : (-559165981/2500000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (-269241867/1250000000) := imul_px (-559165981/2500000000) (-269241867/1250000000) hp10 hc10 (by norm_num)
  have hi10 : (211667611/1000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (274934703/1250000000) := imul_nn (211667611/1000000000) (274934703/1250000000) hp10 hs10 (by norm_num)
  have hS10 : (9083608917/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (9750960201/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (33456246909/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (8524635501/2500000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (4872497/16777216) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4964641/16777216) := rpow_mid 11 (by norm_num) rp64 rp65 h1 h2
  have hx11 : (1285541/524288) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (1296475/524288) := imul_nn (1285541/524288) (1296475/524288) hT hL11 (by norm_num)
  have hd11 := dtrig _ (5043/2048) (5467/524288) (by norm_num) hx11
  have hc11 : (-3923158739/5000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-964361417/1250000000) := cos_encl2 _ (5043/2048) (isub (-3923158739/5000000000) (-964361417/1250000000) (imul_py (-3890407957/5000000000) (-77803929/100000000) pt100.1 hd11.1 (by norm_num)) (imul_px (-16375391/2500000000) (16375391/2500000000) pt100.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11 : (6200156477/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (3181383257/5000000000) := sin_encl2 _ (5043/2048) (iadd (6200156477/10000000000) (3181383257/5000000000) (imul_nn (6281290741/10000000000) (25126529/40000000) pt100.2 hd11.1 (by norm_num)) (imul_nx (-10141783/1250000000) (10141783/1250000000) pt100.1 hd11.2 (by norm_num)) (by norm_num))
  have hr11 : (-2321848241/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-112029269/500000000) := imul_px (-2321848241/10000000000) (-112029269/500000000) hp11 hc11 (by norm_num)
  have hi11 : (450167713/2500000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (941421137/5000000000) := imul_nn (450167713/2500000000) (941421137/5000000000) hp11 hs11 (by norm_num)
  have hS11 : (1690440169/2500000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (7510374821/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (35256917761/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (17990692139/5000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (2329361/8388608) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (1187513/4194304) := rpow_mid 12 (by norm_num) rp102 rp103 h1 h2
  have hx12 : (2664385/1048576) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (2687039/1048576) := imul_nn (2664385/1048576) (2687039/1048576) hT hL12 (by norm_num)
  have hd12 := dtrig _ (2613/1024) (11327/1048576) (by norm_num) hx12
  have hc12 : (-8370410347/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-4124877953/5000000000) := cos_encl2 _ (2613/1024) (isub (-8370410347/10000000000) (-4124877953/5000000000) (imul_py (-4155162779/5000000000) (-1661968139/2000000000) pt101.1 hd12.1 (by norm_num)) (imul_px (-60084789/10000000000) (60084789/10000000000) pt101.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12 : (34200893/62500000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (2826004077/5000000000) := sin_encl2 _ (2613/1024) (iadd (34200893/62500000) (2826004077/5000000000) (imul_nn (5561913253/10000000000) (5562237781/10000000000) pt101.2 hd12.1 (by norm_num)) (imul_nx (-89770373/10000000000) (89770373/10000000000) pt101.1 hd12.2 (by norm_num)) (by norm_num))
  have hr12 : (-2369873787/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-1145402173/5000000000) := imul_px (-2369873787/10000000000) (-1145402173/5000000000) hp12 hc12 (by norm_num)
  have hi12 : (759756339/5000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (64009029/400000000) := imul_nn (759756339/5000000000) (64009029/400000000) hp12 hs12 (by norm_num)
  have hS12 : (4391886889/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (208782819/400000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (36776430439/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (37581610003/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (4470361/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (2280425/8388608) := rpow_mid 13 (by norm_num) rp105 rp106 h1 h2
  have hx13 : (2750479/1048576) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (2774001/1048576) := imul_nn (2750479/1048576) (2774001/1048576) hT hL13 (by norm_num)
  have hd13 := dtrig _ (5395/2048) (11761/1048576) (by norm_num) hx13
  have hc13 : (-4397505709/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-1085684763/1250000000) := cos_encl2 _ (5395/2048) (isub (-4397505709/5000000000) (-1085684763/1250000000) (imul_py (-1092564957/1250000000) (-4369984933/5000000000) pt104.1 hd13.1 (by norm_num)) (imul_px (-27245881/5000000000) (27245881/5000000000) pt104.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13 : (1189995931/2500000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (2478179759/5000000000) := sin_encl2 _ (5395/2048) (iadd (1189995931/2500000000) (2478179759/5000000000) (imul_nn (4858018823/10000000000) (4858324419/10000000000) pt104.2 hd13.1 (by norm_num)) (imul_nx (-98035099/10000000000) (98035099/10000000000) pt104.1 hd13.2 (by norm_num)) (by norm_num))
  have hr13 : (-1195452447/5000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-2314282809/10000000000) := imul_px (-1195452447/5000000000) (-2314282809/10000000000) hp13 hc13 (by norm_num)
  have hi13 : (1268318033/10000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (26947513/200000000) := imul_nn (1268318033/10000000000) (26947513/200000000) hp13 hs13 (by norm_num)
  have hS13 : (400196399/2000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (1452643833/5000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (4755593559/1250000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (38928985653/10000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (4302763/16777216) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (4392401/16777216) := rpow_mid 14 (by norm_num) rp108 rp109 h1 h2
  have hx14 : (2829471/1048576) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (2853729/1048576) := imul_nn (2829471/1048576) (2853729/1048576) hT hL14 (by norm_num)
  have hd14 := dtrig _ (2775/1024) (12129/1048576) (by norm_num) hx14
  have hc14 : (-9131234677/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (-282307631/312500000) := cos_encl2 _ (2775/1024) (isub (-9131234677/10000000000) (-282307631/312500000) (imul_py (-2270710813/2500000000) (-9082235617/10000000000) pt107.1 hd14.1 (by norm_num)) (imul_px (-1935657/400000000) (1935657/400000000) pt107.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14 : (4078192033/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (4288596509/10000000000) := sin_encl2 _ (2775/1024) (iadd (4078192033/10000000000) (4288596509/10000000000) (imul_nn (4183254333/10000000000) (4183534209/10000000000) pt107.2 hd14.1 (by norm_num)) (imul_nx (-1050623/100000000) (1050623/100000000) pt107.1 hd14.2 (by norm_num)) (by norm_num))
  have hr14 : (-478125147/2000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (-115843089/500000000) := imul_px (-478125147/2000000000) (-115843089/500000000) hp14 hc14 (by norm_num)
  have hi14 : (1045912133/10000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (1122786737/10000000000) := imul_nn (1045912133/10000000000) (1122786737/10000000000) hp14 hs14 (by norm_num)
  have hS14 : (-19482187/500000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (294212943/5000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (7818132121/2000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (4005177239/1000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have e1 := imul_nx (-144807933/5000000000) (191777779/10000000000) hM hS14 (by norm_num)
  have e2 := imul_nn (1249259637/312500000) (20651695139/5000000000) hT hI14 (by norm_num)
  have e3 := icmul (-3346876029/1000000000) (-810901623/250000000) (((14:ℕ)):ℝ) (by positivity) hr14 (by norm_num)
  have hPR : (1554483057/2500000000) ≤ PRe 14 σ t ∧ PRe 14 σ t ≤ (9059103137/10000000000) := iadd (1554483057/2500000000) (9059103137/10000000000) (iadd (19843346259/5000000000) (41495168057/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-401820107/10000000000) (121362839/2000000000) hT hS14 (by norm_num)
  have f2 := imul_py (-4928245431/2500000000) (-1893453873/1000000000) hM hI14 (by norm_num)
  have f3 := icmul (7321384931/5000000000) (7859507159/5000000000) (((14:ℕ)):ℝ) (by positivity) hi14 (by norm_num)
  have hPI : (562740861/2000000000) ≤ PIm 14 σ t ∧ PIm 14 σ t ≤ (5677026057/10000000000) := isub (562740861/2000000000) (5677026057/10000000000) (isub (18532718623/10000000000) (20319795919/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (1554483057/2500000000)^2 ≤ PRe 14 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (562740861/2000000000)^2 ≤ PIm 14 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 14 σ t (65/128) (33/64) (33/32) (4392401/16777216) (1554483057/2500000000) (562740861/2000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp14.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx6 (σ t : ℝ) (h1 : (33/64) ≤ σ) (h2 : σ ≤ (67/128)) (h3 : (649/640) ≤ t) (h4 : t ≤ (1309/1280)) : ZC σ t := by
  refine ⟨9, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (649/640) ≤ t ∧ t ≤ (1309/1280) := ⟨h3, h4⟩
  have hM : (-31/64) ≤ σ - 1 ∧ σ - 1 ≤ (-61/128) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11672111/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11735495/16777216) := rpow_mid 2 (by norm_num) rp110 rp111 h1 h2
  have hx2 : (368519/524288) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (371833/524288) := imul_nn (368519/524288) (371833/524288) hT hL2 (by norm_num)
  have hd2 := dtrig _ (723/1024) (1657/524288) (by norm_num) hx2
  have hc2 : (7588732213/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (3814891443/5000000000) := cos_encl2 _ (723/1024) (isub (7588732213/10000000000) (3814891443/5000000000) (imul_nn (7609238547/10000000000) (951159569/1250000000) pt36.1 hd2.1 (by norm_num)) (imul_px (-10253167/5000000000) (10253167/5000000000) pt36.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (1616071491/2500000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (3256208127/5000000000) := sin_encl2 _ (723/1024) (iadd (1616071491/2500000000) (3256208127/5000000000) (imul_nn (3244167453/5000000000) (405522957/625000000) pt36.2 hd2.1 (by norm_num)) (imul_px (-12024471/5000000000) (12024471/5000000000) pt36.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (1319893073/2500000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (5336956913/10000000000) := imul_nn (1319893073/2500000000) (5336956913/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (449728151/1000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (1138842529/2500000000) := imul_nn (449728151/1000000000) (1138842529/2500000000) hp2 hs2 (by norm_num)
  have hS2 : (3819893073/2500000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (15336956913/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (449728151/1000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (1138842529/2500000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9440101/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4760739/8388608) := rpow_mid 3 (by norm_num) rp112 rp113 h1 h2
  have hx3 : (583953/524288) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (589039/524288) := imul_nn (583953/524288) (589039/524288) hT hL3 (by norm_num)
  have hd3 := dtrig _ (2291/2048) (2543/524288) (by norm_num) hx3
  have hc3 : (4325269527/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (882516121/2000000000) := cos_encl2 _ (2291/2048) (isub (4325269527/10000000000) (882516121/2000000000) (imul_nn (4368899369/10000000000) (4368950763/10000000000) pt39.1 hd3.1 (by norm_num)) (imul_px (-21814921/5000000000) (21814921/5000000000) pt39.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (1121728479/1250000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (4508157927/5000000000) := sin_encl2 _ (2291/2048) (iadd (1121728479/1250000000) (4508157927/5000000000) (imul_nn (8995018937/10000000000) (8995124749/10000000000) pt39.2 hd3.1 (by norm_num)) (imul_px (-4238221/2000000000) (4238221/2000000000) pt39.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (2433716129/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (2504246781/10000000000) := imul_nn (2433716129/10000000000) (2504246781/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (1009867681/2000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (511697847/1000000000) := imul_nn (1009867681/2000000000) (511697847/1000000000) hp3 hs3 (by norm_num)
  have hS3 : (17713288421/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (8920601847/5000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (1909323983/2000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (4836174293/5000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (8120429/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (2052215/4194304) := rpow_mid 4 (by norm_num) rp114 rp115 h1 h2
  have hx4 : (1473815/1048576) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1486569/1048576) := imul_nn (1473815/1048576) (1486569/1048576) hT hL4 (by norm_num)
  have hd4 := dtrig _ (2891/2048) (6377/1048576) (by norm_num) hx4
  have hc4 : (1524962889/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (8225431/50000000) := cos_encl2 _ (2891/2048) (isub (1524962889/10000000000) (8225431/50000000) (imul_nn (49531559/312500000) (1585039201/10000000000) pt42.1 hd4.1 (by norm_num)) (imul_px (-60046999/10000000000) (60046999/10000000000) pt42.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (9863761343/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (395328921/400000000) := sin_encl2 _ (2891/2048) (iadd (9863761343/10000000000) (395328921/400000000) (imul_nn (1234175111/1250000000) (246839587/250000000) pt42.2 hd4.1 (by norm_num)) (imul_px (-1927909/2000000000) (1927909/2000000000) pt42.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (184526337/2500000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (16098359/200000000) := imul_nn (184526337/2500000000) (16098359/200000000) hp4 hc4 (by norm_num)
  have hi4 : (4774211267/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (4835724483/10000000000) := imul_nn (4774211267/10000000000) (4835724483/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (18451393769/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (4661530411/2500000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (7160415591/5000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (14508073069/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (3612623/8388608) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (7316673/16777216) := rpow_mid 5 (by norm_num) rp116 rp117 h1 h2
  have hx5 : (855675/524288) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (863109/524288) := imul_nn (855675/524288) (863109/524288) hT hL5 (by norm_num)
  have hd5 := dtrig _ (3357/2048) (3717/524288) (by norm_num) hx5
  have hc5 : (-188459113/2500000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-612358197/10000000000) := cos_encl2 _ (3357/2048) (isub (-188459113/2500000000) (-612358197/10000000000) (imul_py (-683105909/10000000000) (-34154437/500000000) pt45.1 hd5.1 (by norm_num)) (imul_px (-70730543/10000000000) (70730543/10000000000) pt45.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (2492886837/2500000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (1247685499/1250000000) := sin_encl2 _ (3357/2048) (iadd (2492886837/2500000000) (1247685499/1250000000) (imul_nn (4988195153/5000000000) (4988320517/5000000000) pt45.2 hd5.1 (by norm_num)) (imul_nx (-2421479/5000000000) (2421479/5000000000) pt45.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-164376939/5000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-263717091/10000000000) := imul_px (-164376939/5000000000) (-263717091/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (4294328843/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (2176500989/5000000000) := imul_nn (4294328843/10000000000) (2176500989/5000000000) hp5 hs5 (by norm_num)
  have hS5 : (18122639891/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (18382404553/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (744606401/400000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (18861075047/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (820949/2097152) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (3330089/8388608) := rpow_mid 6 (by norm_num) rp118 rp119 h1 h2
  have hx6 : (29769/16384) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (30023/16384) := imul_nn (29769/16384) (30023/16384) hT hL6 (by norm_num)
  have hd6 := dtrig _ (3737/2048) (127/16384) (by norm_num) hx6
  have hc6 : (-1293470607/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-1218403539/5000000000) := cos_encl2 _ (3737/2048) (isub (-1293470607/5000000000) (-1218403539/5000000000) (imul_py (-2511911879/10000000000) (-2511836413/10000000000) pt48.1 hd6.1 (by norm_num)) (imul_px (-15005867/2000000000) (15005867/2000000000) pt48.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (4829806561/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (9698845911/10000000000) := sin_encl2 _ (3737/2048) (iadd (4829806561/5000000000) (9698845911/10000000000) (imul_nn (9679084119/10000000000) (4839687457/5000000000) pt48.2 hd6.1 (by norm_num)) (imul_nx (-19470997/10000000000) (19470997/10000000000) pt48.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-102695757/1000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-953910033/10000000000) := imul_px (-102695757/1000000000) (-953910033/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (3781342379/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (962556007/2500000000) := imul_nn (3781342379/10000000000) (962556007/2500000000) hp6 hs6 (by norm_num)
  have hS6 : (17095682321/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (435712363/250000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (5599125601/2500000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (908451963/400000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (378655/1048576) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (6151293/16777216) := rpow_mid 7 (by norm_num) rp120 rp121 h1 h2
  have hx7 : (258591/131072) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (260833/131072) := imul_nn (258591/131072) (260833/131072) hT hL7 (by norm_num)
  have hd7 := dtrig _ (2029/1024) (1121/131072) (by norm_num) hx7
  have hc7 : (-508807439/1250000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-3913483333/10000000000) := cos_encl2 _ (2029/1024) (isub (-508807439/1250000000) (-3913483333/10000000000) (imul_py (-499005553/1250000000) (-3991898421/10000000000) pt51.1 hd7.1 (by norm_num)) (imul_px (-4900943/625000000) (4900943/625000000) pt51.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (9134141889/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (1840552309/2000000000) := sin_encl2 _ (2029/1024) (iadd (9134141889/10000000000) (1840552309/2000000000) (imul_nn (4584142027/5000000000) (458430969/500000000) pt51.2 hd7.1 (by norm_num)) (imul_nx (-6828433/2000000000) (6828433/2000000000) pt51.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-149241621/1000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-353302963/2500000000) := imul_px (-149241621/1000000000) (-353302963/2500000000) hp7 hc7 (by norm_num)
  have hi7 : (824615597/2500000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (3374152343/10000000000) := imul_nn (824615597/2500000000) (3374152343/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (15603266111/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (4003820667/2500000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (3211870599/1250000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (13042725709/5000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5649481/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (5742015/16777216) := rpow_mid 8 (by norm_num) rp122 rp123 h1 h2
  have hx8 : (2211115/1048576) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (2229973/1048576) := imul_nn (2211115/1048576) (2229973/1048576) hT hL8 (by norm_num)
  have hd8 := dtrig _ (4337/2048) (9429/1048576) (by norm_num) hx8
  have hc8 : (-82453913/156250000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-2561613129/5000000000) := cos_encl2 _ (4337/2048) (isub (-82453913/156250000) (-2561613129/5000000000) (imul_py (-1300060867/2500000000) (-2600016611/5000000000) pt54.1 hd8.1 (by norm_num)) (imul_px (-19201741/2500000000) (19201741/2500000000) pt54.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8 : (4247203721/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (8588275983/10000000000) := sin_encl2 _ (4337/2048) (iadd (4247203721/5000000000) (8588275983/10000000000) (imul_nn (4270584523/5000000000) (8541514379/10000000000) pt54.2 hd8.1 (by norm_num)) (imul_nx (-11690401/2500000000) (11690401/2500000000) pt54.1 hd8.2 (by norm_num)) (by norm_num))
  have hr8 : (-112879659/625000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-431292793/2500000000) := imul_px (-112879659/625000000) (-431292793/2500000000) hp8 hc8 (by norm_num)
  have hi8 : (2860366907/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (146967201/500000000) := imul_nn (2860366907/10000000000) (146967201/500000000) hp8 hs8 (by norm_num)
  have hS8 : (13797191567/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (1786263937/1250000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (28555331699/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (14512397719/5000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (2655849/8388608) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (2701835/8388608) := rpow_mid 9 (by norm_num) rp124 rp125 h1 h2
  have hx9 : (584089/262144) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (589159/262144) := imul_nn (584089/262144) (589159/262144) hT hL9 (by norm_num)
  have hd9 := dtrig _ (4583/2048) (2535/262144) (by norm_num) hx9
  have hc9 : (-1252453703/2000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-6110024087/10000000000) := cos_encl2 _ (4583/2048) (isub (-1252453703/2000000000) (-6110024087/10000000000) (imul_py (-386643183/625000000) (-3093000837/5000000000) pt57.1 hd9.1 (by norm_num)) (imul_px (-75977587/10000000000) (75977587/10000000000) pt57.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9 : (7796641323/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (395832737/500000000) := sin_encl2 _ (4583/2048) (iadd (7796641323/10000000000) (395832737/500000000) (imul_nn (157129287/200000000) (7856831713/10000000000) pt57.2 hd9.1 (by norm_num)) (imul_nx (-59823027/10000000000) (59823027/10000000000) pt57.1 hd9.2 (by norm_num)) (by norm_num))
  have hr9 : (-1008487717/5000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-967222533/5000000000) := imul_px (-1008487717/5000000000) (-967222533/5000000000) hp9 hc9 (by norm_num)
  have hi9 : (2468431241/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (2549826487/10000000000) := imul_nn (2468431241/10000000000) (2549826487/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (11780216133/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (1235566643/1000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (1551188147/500000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (1262984877/400000000) := SI_step 8 hI8 hi9 (by norm_num)
  have e1 := imul_py (-748096991/1250000000) (-22456037/40000000) hM hS9 (by norm_num)
  have e2 := imul_nn (15730017303/5000000000) (32289984453/10000000000) hT hI9 (by norm_num)
  have e3 := icmul (-9076389453/5000000000) (-8705002797/5000000000) (((9:ℕ)):ℝ) (by positivity) hr9 (by norm_num)
  have hPR : (1830619943/2500000000) ≤ PRe 9 σ t ∧ PRe 9 σ t ≤ (9265969609/10000000000) := iadd (1830619943/2500000000) (9265969609/10000000000) (iadd (12737629339/5000000000) (26675975203/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (5972937711/5000000000) (6317799749/5000000000) hT hS9 (by norm_num)
  have f2 := imul_py (-3058791499/2000000000) (-7392381013/5000000000) hM hI9 (by norm_num)
  have f3 := icmul (22215881169/10000000000) (22948438383/10000000000) (((9:ℕ)):ℝ) (by positivity) hi9 (by norm_num)
  have hPI : (756439813/2000000000) ≤ PIm 9 σ t ∧ PIm 9 σ t ≤ (357104739/625000000) := isub (756439813/2000000000) (357104739/625000000) (isub (3341329681/1250000000) (27929556993/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (1830619943/2500000000)^2 ≤ PRe 9 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (756439813/2000000000)^2 ≤ PIm 9 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 9 σ t (33/64) (67/128) (1309/1280) (2701835/8388608) (1830619943/2500000000) (756439813/2000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp9.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx7 (σ t : ℝ) (h1 : (67/128) ≤ σ) (h2 : σ ≤ (17/32)) (h3 : (649/640) ≤ t) (h4 : t ≤ (1309/1280)) : ZC σ t := by
  refine ⟨7, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (649/640) ≤ t ∧ t ≤ (1309/1280) := ⟨h3, h4⟩
  have hM : (-61/128) ≤ σ - 1 ∧ σ - 1 ≤ (-15/32) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11609075/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (2918029/4194304) := rpow_mid 2 (by norm_num) rp126 rp127 h1 h2
  have hx2 : (368519/524288) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (371833/524288) := imul_nn (368519/524288) (371833/524288) hT hL2 (by norm_num)
  have hd2 := dtrig _ (723/1024) (1657/524288) (by norm_num) hx2
  have hc2 : (7588732213/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (3814891443/5000000000) := cos_encl2 _ (723/1024) (isub (7588732213/10000000000) (3814891443/5000000000) (imul_nn (7609238547/10000000000) (951159569/1250000000) pt36.1 hd2.1 (by norm_num)) (imul_px (-10253167/5000000000) (10253167/5000000000) pt36.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (1616071491/2500000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (3256208127/5000000000) := sin_encl2 _ (723/1024) (iadd (1616071491/2500000000) (3256208127/5000000000) (imul_nn (3244167453/5000000000) (405522957/625000000) pt36.2 hd2.1 (by norm_num)) (imul_px (-12024471/5000000000) (12024471/5000000000) pt36.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (164095613/312500000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (2654067007/5000000000) := imul_nn (164095613/312500000) (2654067007/5000000000) hp2 hc2 (by norm_num)
  have hi2 : (2236496823/5000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (4530768273/10000000000) := imul_nn (2236496823/5000000000) (4530768273/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (476595613/312500000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (7654067007/5000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (2236496823/5000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (4530768273/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (146241/262144) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4720053/8388608) := rpow_mid 3 (by norm_num) rp128 rp129 h1 h2
  have hx3 : (583953/524288) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (589039/524288) := imul_nn (583953/524288) (589039/524288) hT hL3 (by norm_num)
  have hd3 := dtrig _ (2291/2048) (2543/524288) (by norm_num) hx3
  have hc3 : (4325269527/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (882516121/2000000000) := cos_encl2 _ (2291/2048) (isub (4325269527/10000000000) (882516121/2000000000) (imul_nn (4368899369/10000000000) (4368950763/10000000000) pt39.1 hd3.1 (by norm_num)) (imul_px (-21814921/5000000000) (21814921/5000000000) pt39.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (1121728479/1250000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (4508157927/5000000000) := sin_encl2 _ (2291/2048) (iadd (1121728479/1250000000) (4508157927/5000000000) (imul_nn (8995018937/10000000000) (8995124749/10000000000) pt39.2 hd3.1 (by norm_num)) (imul_px (-4238221/2000000000) (4238221/2000000000) pt39.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (1206458551/5000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (2482845107/10000000000) := imul_nn (1206458551/5000000000) (2482845107/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (1001237149/2000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (5073247993/10000000000) := imul_nn (1001237149/2000000000) (5073247993/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (8831988359/5000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (17790979121/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (9479179391/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (4802008133/5000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (2008239/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (4060217/8388608) := rpow_mid 4 (by norm_num) rp130 rp131 h1 h2
  have hx4 : (1473815/1048576) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1486569/1048576) := imul_nn (1473815/1048576) (1486569/1048576) hT hL4 (by norm_num)
  have hd4 := dtrig _ (2891/2048) (6377/1048576) (by norm_num) hx4
  have hc4 : (1524962889/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (8225431/50000000) := cos_encl2 _ (2891/2048) (isub (1524962889/10000000000) (8225431/50000000) (imul_nn (49531559/312500000) (1585039201/10000000000) pt42.1 hd4.1 (by norm_num)) (imul_px (-60046999/10000000000) (60046999/10000000000) pt42.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (9863761343/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (395328921/400000000) := sin_encl2 _ (2891/2048) (iadd (9863761343/10000000000) (395328921/400000000) (imul_nn (1234175111/1250000000) (246839587/250000000) pt42.2 hd4.1 (by norm_num)) (imul_px (-1927909/2000000000) (1927909/2000000000) pt42.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (730154501/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (398123679/5000000000) := imul_nn (730154501/10000000000) (398123679/5000000000) hp4 hc4 (by norm_num)
  have hi4 : (36896747/78125000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (956726793/2000000000) := imul_nn (36896747/78125000) (956726793/2000000000) hp4 hs4 (by norm_num)
  have hS4 : (18394131219/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (18587226479/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (14201963007/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (14387650231/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (3567483/8388608) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (7225251/16777216) := rpow_mid 5 (by norm_num) rp132 rp133 h1 h2
  have hx5 : (855675/524288) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (863109/524288) := imul_nn (855675/524288) (863109/524288) hT hL5 (by norm_num)
  have hd5 := dtrig _ (3357/2048) (3717/524288) (by norm_num) hx5
  have hc5 : (-188459113/2500000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-612358197/10000000000) := cos_encl2 _ (3357/2048) (isub (-188459113/2500000000) (-612358197/10000000000) (imul_py (-683105909/10000000000) (-34154437/500000000) pt45.1 hd5.1 (by norm_num)) (imul_px (-70730543/10000000000) (70730543/10000000000) pt45.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (2492886837/2500000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (1247685499/1250000000) := sin_encl2 _ (3357/2048) (iadd (2492886837/2500000000) (1247685499/1250000000) (imul_nn (4988195153/5000000000) (4988320517/5000000000) pt45.2 hd5.1 (by norm_num)) (imul_nx (-2421479/5000000000) (2421479/5000000000) pt45.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-324646091/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-130210963/5000000000) := imul_px (-324646091/10000000000) (-130210963/5000000000) hp5 hc5 (by norm_num)
  have hi5 : (4240670877/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (4298611117/10000000000) := imul_nn (4240670877/10000000000) (4298611117/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (2258685641/1250000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (18326804553/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (4610658471/2500000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (4671565337/2500000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (6476299/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6567597/16777216) := rpow_mid 6 (by norm_num) rp134 rp135 h1 h2
  have hx6 : (29769/16384) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (30023/16384) := imul_nn (29769/16384) (30023/16384) hT hL6 (by norm_num)
  have hd6 := dtrig _ (3737/2048) (127/16384) (by norm_num) hx6
  have hc6 : (-1293470607/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-1218403539/5000000000) := cos_encl2 _ (3737/2048) (isub (-1293470607/5000000000) (-1218403539/5000000000) (imul_py (-2511911879/10000000000) (-2511836413/10000000000) pt48.1 hd6.1 (by norm_num)) (imul_px (-15005867/2000000000) (15005867/2000000000) pt48.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (4829806561/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (9698845911/10000000000) := sin_encl2 _ (3737/2048) (iadd (4829806561/5000000000) (9698845911/10000000000) (imul_nn (9679084119/10000000000) (4839687457/5000000000) pt48.2 hd6.1 (by norm_num)) (imul_nx (-19470997/10000000000) (19470997/10000000000) pt48.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-506341081/5000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-940650179/10000000000) := imul_px (-506341081/5000000000) (-940650179/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (3728779721/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (1898351649/5000000000) := imul_nn (3728779721/10000000000) (1898351649/5000000000) hp6 hs6 (by norm_num)
  have hS6 : (8528401483/5000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (8693077187/5000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (4434282721/2000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (11241482323/5000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (5967073/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (6058485/16777216) := rpow_mid 7 (by norm_num) rp136 rp137 h1 h2
  have hx7 : (258591/131072) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (260833/131072) := imul_nn (258591/131072) (260833/131072) hT hL7 (by norm_num)
  have hd7 := dtrig _ (2029/1024) (1121/131072) (by norm_num) hx7
  have hc7 : (-508807439/1250000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-3913483333/10000000000) := cos_encl2 _ (2029/1024) (isub (-508807439/1250000000) (-3913483333/10000000000) (imul_py (-499005553/1250000000) (-3991898421/10000000000) pt51.1 hd7.1 (by norm_num)) (imul_px (-4900943/625000000) (4900943/625000000) pt51.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (9134141889/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (1840552309/2000000000) := sin_encl2 _ (2029/1024) (iadd (9134141889/10000000000) (1840552309/2000000000) (imul_nn (4584142027/5000000000) (458430969/500000000) pt51.2 hd7.1 (by norm_num)) (imul_nx (-6828433/2000000000) (6828433/2000000000) pt51.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-1469899291/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-347972523/2500000000) := imul_px (-1469899291/10000000000) (-347972523/2500000000) hp7 hc7 (by norm_num)
  have hi7 : (3248697009/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (3323244619/10000000000) := imul_nn (3248697009/10000000000) (3323244619/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (623476147/400000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (7997132141/5000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (12710055307/5000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (5161241853/2000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have e1 := imul_py (-1905566643/2500000000) (-7306361097/10000000000) hM hS7 (by norm_num)
  have e2 := imul_nn (25777580919/10000000000) (13195440597/5000000000) hT hI7 (by norm_num)
  have e3 := icmul (-10289295037/10000000000) (-2435807661/2500000000) (((7:ℕ)):ℝ) (by positivity) hr7 (by norm_num)
  have hPR : (786601931/1000000000) ≤ PRe 7 σ t ∧ PRe 7 σ t ≤ (9341289453/10000000000) := iadd (786601931/1000000000) (9341289453/10000000000) (iadd (18155314347/10000000000) (19084520097/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (15806094507/10000000000) (16356634333/10000000000) hT hS7 (by norm_num)
  have f2 := imul_py (-12298271603/10000000000) (-238313537/200000000) hM hI7 (by norm_num)
  have f3 := icmul (22740879063/10000000000) (23262712333/10000000000) (((7:ℕ)):ℝ) (by positivity) hi7 (by norm_num)
  have hPI : (278691189/625000000) ≤ PIm 7 σ t ∧ PIm 7 σ t ≤ (5914026873/10000000000) := isub (278691189/625000000) (5914026873/10000000000) (isub (27721771357/10000000000) (1790931621/625000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (786601931/1000000000)^2 ≤ PRe 7 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (278691189/625000000)^2 ≤ PIm 7 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 7 σ t (67/128) (17/32) (1309/1280) (6058485/16777216) (786601931/1000000000) (278691189/625000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp7.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx8 (σ t : ℝ) (h1 : (33/64) ≤ σ) (h2 : σ ≤ (67/128)) (h3 : (1309/1280) ≤ t) (h4 : t ≤ (33/32)) : ZC σ t := by
  refine ⟨9, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (1309/1280) ≤ t ∧ t ≤ (33/32) := ⟨h3, h4⟩
  have hM : (-31/64) ≤ σ - 1 ∧ σ - 1 ≤ (-61/128) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11672111/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11735495/16777216) := rpow_mid 2 (by norm_num) rp110 rp111 h1 h2
  have hx2 : (185821/262144) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (187427/262144) := imul_nn (185821/262144) (187427/262144) hT hL2 (by norm_num)
  have hd2 := dtrig _ (729/1024) (803/262144) (by norm_num) hx2
  have hc2 : (1887770359/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (3795569891/5000000000) := cos_encl2 _ (729/1024) (isub (1887770359/2500000000) (3795569891/5000000000) (imul_nn (473193303/625000000) (757112837/1000000000) pt91.1 hd2.1 (by norm_num)) (imul_px (-5002853/2500000000) (5002853/2500000000) pt91.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (406851171/625000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (6556033177/10000000000) := sin_encl2 _ (729/1024) (iadd (406851171/625000000) (6556033177/10000000000) (imul_nn (6532810631/10000000000) (3266420641/5000000000) pt91.2 hd2.1 (by norm_num)) (imul_px (-4638379/2000000000) (4638379/2000000000) pt91.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (2626689097/5000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (331870403/625000000) := imul_nn (2626689097/5000000000) (331870403/625000000) hp2 hc2 (by norm_num)
  have hi2 : (141525627/312500000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (2292939859/5000000000) := imul_nn (141525627/312500000) (2292939859/5000000000) hp2 hs2 (by norm_num)
  have hS2 : (7626689097/5000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (956870403/625000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (141525627/312500000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (2292939859/5000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9440101/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4760739/8388608) := rpow_mid 3 (by norm_num) rp112 rp113 h1 h2
  have hx3 : (1178077/1048576) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (1188387/1048576) := imul_nn (1178077/1048576) (1188387/1048576) hT hL3 (by norm_num)
  have hd3 := dtrig _ (2311/2048) (5155/1048576) (by norm_num) hx3
  have hc3 : (4236419691/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (4325330211/10000000000) := cos_encl2 _ (2311/2048) (isub (4236419691/10000000000) (4325330211/10000000000) (imul_nn (1070212271/2500000000) (2140450409/5000000000) pt92.1 hd3.1 (by norm_num)) (imul_px (-44429393/10000000000) (44429393/10000000000) pt92.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (2254051437/2500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (1811681283/2000000000) := sin_encl2 _ (2311/2048) (iadd (2254051437/2500000000) (1811681283/2000000000) (imul_nn (361490059/400000000) (564835043/625000000) pt92.2 hd3.1 (by norm_num)) (imul_px (-21045727/10000000000) (21045727/10000000000) pt92.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (297965331/1250000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (2454730061/10000000000) := imul_nn (297965331/1250000000) (2454730061/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (5073183351/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (2570432943/5000000000) := imul_nn (5073183351/10000000000) (2570432943/5000000000) hp3 hs3 (by norm_num)
  have hS3 : (8818550421/5000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (17764656509/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (1920400683/2000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (2431686401/2500000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (8120429/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (2052215/4194304) := rpow_mid 4 (by norm_num) rp114 rp115 h1 h2
  have hx4 : (185821/131072) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (187427/131072) := imul_nn (185821/131072) (187427/131072) hT hL4 (by norm_num)
  have hd4 := dtrig _ (729/512) (803/131072) (by norm_num) hx4
  have hc4 : (10966921/78125000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (1525000547/10000000000) := cos_encl2 _ (729/512) (isub (10966921/78125000) (1525000547/10000000000) (imul_nn (366092369/2500000000) (1464396959/10000000000) pt93.1 hd4.1 (by norm_num)) (imul_px (-15150897/2500000000) (15150897/2500000000) pt93.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (4941519431/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (9901167481/10000000000) := sin_encl2 _ (729/512) (iadd (4941519431/5000000000) (9901167481/10000000000) (imul_nn (197840207/200000000) (9892195993/10000000000) pt93.2 hd4.1 (by norm_num)) (imul_px (-280359/312500000) (280359/312500000) pt93.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (679444147/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (746161699/10000000000) := imul_nn (679444147/10000000000) (746161699/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (4783541881/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (2422252229/5000000000) := imul_nn (4783541881/10000000000) (2422252229/5000000000) hp4 hs4 (by norm_num)
  have hS4 : (18316544989/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (578463069/312500000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (899096581/625000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (7285625031/5000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (3612623/8388608) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (7316673/16777216) := rpow_mid 5 (by norm_num) rp116 rp117 h1 h2
  have hx5 : (1725853/1048576) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1740387/1048576) := imul_nn (1725853/1048576) (1740387/1048576) hT hL5 (by norm_num)
  have hd5 := dtrig _ (3385/2048) (7267/1048576) (by norm_num) hx5
  have hc5 : (-888507649/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-150069417/2000000000) := cos_encl2 _ (3385/2048) (isub (-888507649/10000000000) (-150069417/2000000000) (imul_py (-819437207/10000000000) (-819417527/10000000000) pt94.1 hd5.1 (by norm_num)) (imul_px (-34535221/5000000000) (34535221/5000000000) pt94.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (2490112813/2500000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (9972048571/10000000000) := sin_encl2 _ (3385/2048) (iadd (2490112813/2500000000) (9972048571/10000000000) (imul_nn (31144157/31250000) (9966369583/10000000000) pt94.2 hd5.1 (by norm_num)) (imul_nx (-1419747/2500000000) (1419747/2500000000) pt94.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-387485023/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-16157157/500000000) := imul_px (-387485023/10000000000) (-16157157/500000000) hp5 hc5 (by norm_num)
  have hi5 : (2144775109/5000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (2174443559/5000000000) := imul_nn (2144775109/5000000000) (2174443559/5000000000) hp5 hs5 (by norm_num)
  have hS5 : (8964529983/5000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (4546918767/2500000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (9337547757/5000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (946006859/500000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (820949/2097152) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (3330089/8388608) := rpow_mid 6 (by norm_num) rp118 rp119 h1 h2
  have hx6 : (1920923/1048576) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (1937509/1048576) := imul_nn (1920923/1048576) (1937509/1048576) hT hL6 (by norm_num)
  have hd6 := dtrig _ (471/256) (8293/1048576) (by norm_num) hx6
  have hc6 : (-1367187739/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-258180639/1000000000) := cos_encl2 _ (471/256) (isub (-1367187739/5000000000) (-258180639/1000000000) (imul_py (-2658132501/10000000000) (-2658049367/10000000000) pt95.1 hd6.1 (by norm_num)) (imul_px (-76242977/10000000000) (76242977/10000000000) pt95.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (480946061/500000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (2415317027/2500000000) := sin_encl2 _ (471/256) (iadd (480946061/500000000) (2415317027/2500000000) (imul_nn (1927988783/2000000000) (9640245413/10000000000) pt95.2 hd6.1 (by norm_num)) (imul_nx (-4204539/2000000000) (4204539/2000000000) pt95.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-542742831/5000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-1010671317/10000000000) := imul_px (-542742831/5000000000) (-1010671317/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (235338323/625000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (958826621/2500000000) := imul_nn (235338323/625000000) (958826621/2500000000) hp6 hs6 (by norm_num)
  have hS6 : (526361697/312500000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (17177003751/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (11220254341/5000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (1422215229/625000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (378655/1048576) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (6151293/16777216) := rpow_mid 7 (by norm_num) rp120 rp121 h1 h2
  have hx7 : (2086663/1048576) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (2104569/1048576) := imul_nn (2086663/1048576) (2104569/1048576) hT hL7 (by norm_num)
  have hd7 := dtrig _ (4093/2048) (8953/1048576) (by norm_num) hx7
  have hc7 : (-4225834137/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-254393931/625000000) := cos_encl2 _ (4093/2048) (isub (-4225834137/10000000000) (-254393931/625000000) (imul_py (-4148144119/10000000000) (-2073996457/5000000000) pt96.1 hd7.1 (by norm_num)) (imul_px (-38845009/5000000000) (38845009/5000000000) pt96.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (4531655433/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (570904893/625000000) := sin_encl2 _ (4093/2048) (iadd (4531655433/5000000000) (570904893/625000000) (imul_nn (4549364371/5000000000) (2274765103/2500000000) pt96.2 hd7.1 (by norm_num)) (imul_nx (-8854469/2500000000) (8854469/2500000000) pt96.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-774691819/5000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-1469841521/10000000000) := imul_px (-774691819/5000000000) (-1469841521/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (654576869/2000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (669823317/2000000000) := imul_nn (654576869/2000000000) (669823317/2000000000) hp7 hs7 (by norm_num)
  have hS7 : (7647095333/5000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (1570716223/1000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (25713393027/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (26104560249/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5649481/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (5742015/16777216) := rpow_mid 8 (by norm_num) rp122 rp123 h1 h2
  have hx8 : (139335/65536) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (140537/65536) := imul_nn (139335/65536) (140537/65536) hT hL8 (by norm_num)
  have hd8 := dtrig _ (4373/2048) (601/65536) (by norm_num) hx8
  have hc8 : (-5427056043/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-5271871311/10000000000) := cos_encl2 _ (4373/2048) (isub (-5427056043/10000000000) (-5271871311/10000000000) (imul_py (-5349576151/10000000000) (-5349351203/10000000000) pt97.1 hd8.1 (by norm_num)) (imul_px (-19369973/2500000000) (19369973/2500000000) pt97.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8 : (209984381/250000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (8497847429/10000000000) := sin_encl2 _ (4373/2048) (iadd (209984381/250000000) (8497847429/10000000000) (imul_nn (8448433701/10000000000) (1056098621/1250000000) pt97.2 hd8.1 (by norm_num)) (imul_nx (-49058461/10000000000) (49058461/10000000000) pt97.1 hd8.2 (by norm_num)) (by norm_num))
  have hr8 : (-1857414079/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-177522521/1000000000) := imul_px (-1857414079/10000000000) (-177522521/1000000000) hp8 hc8 (by norm_num)
  have hi8 : (2828366209/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (2908394779/10000000000) := imul_nn (2828366209/10000000000) (2908394779/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (13436776587/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (696596851/500000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (7135439809/2500000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (7253238757/2500000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (2655849/8388608) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (2701835/8388608) := rpow_mid 9 (by norm_num) rp124 rp125 h1 h2
  have hx9 : (588987/262144) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (593989/262144) := imul_nn (588987/262144) (593989/262144) hT hL9 (by norm_num)
  have hd9 := dtrig _ (4621/2048) (2501/262144) (by norm_num) hx9
  have hc9 : (-3202424681/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-3128430007/5000000000) := cos_encl2 _ (4621/2048) (isub (-3202424681/5000000000) (-3128430007/5000000000) (imul_py (-3165499377/5000000000) (-3165355311/5000000000) pt98.1 hd9.1 (by norm_num)) (imul_px (-4615663/625000000) (4615663/625000000) pt98.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9 : (7679947633/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (3900551221/5000000000) := sin_encl2 _ (4621/2048) (iadd (7679947633/10000000000) (3900551221/5000000000) (imul_nn (7740348893/10000000000) (3870350591/5000000000) pt98.2 hd9.1 (by norm_num)) (imul_nx (-3020063/500000000) (3020063/500000000) pt98.1 hd9.2 (by norm_num)) (by norm_num))
  have hr9 : (-2062898419/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-495233399/2500000000) := imul_px (-2062898419/10000000000) (-495233399/2500000000) hp9 hc9 (by norm_num)
  have hi9 : (12157429/50000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (7851903/31250000) := imul_nn (12157429/50000000) (7851903/31250000) hp9 hs9 (by norm_num)
  have hS9 : (1421734771/1250000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (373468857/312500000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (7743311259/2500000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (7881390997/2500000000) := SI_step 8 hI8 hi9 (by norm_num)
  have e1 := imul_py (-1447191821/2500000000) (-2710181907/5000000000) hM hS9 (by norm_num)
  have e2 := imul_nn (15837491309/5000000000) (32510737863/10000000000) hT hI9 (by norm_num)
  have e3 := icmul (-18566085771/10000000000) (-4457100591/2500000000) (((9:ℕ)):ℝ) (by positivity) hr9 (by norm_num)
  have hPR : (7320129563/10000000000) ≤ PRe 9 σ t ∧ PRe 9 σ t ≤ (1852394337/2000000000) := iadd (7320129563/10000000000) (1852394337/2000000000) (iadd (12943107667/5000000000) (27090374049/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (2326313519/2000000000) (12324472281/10000000000) hT hS9 (by norm_num)
  have f2 := imul_py (-15270195057/10000000000) (-14760687087/10000000000) hM hI9 (by norm_num)
  have f3 := icmul (109416861/50000000) (70667127/31250000) (((9:ℕ)):ℝ) (by positivity) hi9 (by norm_num)
  have hPI : (1889387021/5000000000) ≤ PIm 9 σ t ∧ PIm 9 σ t ≤ (2855647569/5000000000) := isub (1889387021/5000000000) (2855647569/5000000000) (isub (13196127341/5000000000) (13797333669/5000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (7320129563/10000000000)^2 ≤ PRe 9 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (1889387021/5000000000)^2 ≤ PIm 9 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 9 σ t (33/64) (67/128) (33/32) (2701835/8388608) (7320129563/10000000000) (1889387021/5000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp9.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx9 (σ t : ℝ) (h1 : (67/128) ≤ σ) (h2 : σ ≤ (17/32)) (h3 : (1309/1280) ≤ t) (h4 : t ≤ (33/32)) : ZC σ t := by
  refine ⟨8, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (1309/1280) ≤ t ∧ t ≤ (33/32) := ⟨h3, h4⟩
  have hM : (-61/128) ≤ σ - 1 ∧ σ - 1 ≤ (-15/32) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11609075/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (2918029/4194304) := rpow_mid 2 (by norm_num) rp126 rp127 h1 h2
  have hx2 : (185821/262144) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (187427/262144) := imul_nn (185821/262144) (187427/262144) hT hL2 (by norm_num)
  have hd2 := dtrig _ (729/1024) (803/262144) (by norm_num) hx2
  have hc2 : (1887770359/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (3795569891/5000000000) := cos_encl2 _ (729/1024) (isub (1887770359/2500000000) (3795569891/5000000000) (imul_nn (473193303/625000000) (757112837/1000000000) pt91.1 hd2.1 (by norm_num)) (imul_px (-5002853/2500000000) (5002853/2500000000) pt91.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (406851171/625000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (6556033177/10000000000) := sin_encl2 _ (729/1024) (iadd (406851171/625000000) (6556033177/10000000000) (imul_nn (6532810631/10000000000) (3266420641/5000000000) pt91.2 hd2.1 (by norm_num)) (imul_px (-4638379/2000000000) (4638379/2000000000) pt91.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (261250349/500000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (528124953/1000000000) := imul_nn (261250349/500000000) (528124953/1000000000) hp2 hc2 (by norm_num)
  have hi2 : (7206979/16000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (285069569/625000000) := imul_nn (7206979/16000000) (285069569/625000000) hp2 hs2 (by norm_num)
  have hS2 : (761250349/500000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (1528124953/1000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (7206979/16000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (285069569/625000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (146241/262144) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4720053/8388608) := rpow_mid 3 (by norm_num) rp128 rp129 h1 h2
  have hx3 : (1178077/1048576) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (1188387/1048576) := imul_nn (1178077/1048576) (1188387/1048576) hT hL3 (by norm_num)
  have hd3 := dtrig _ (2311/2048) (5155/1048576) (by norm_num) hx3
  have hc3 : (4236419691/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (4325330211/10000000000) := cos_encl2 _ (2311/2048) (isub (4236419691/10000000000) (4325330211/10000000000) (imul_nn (1070212271/2500000000) (2140450409/5000000000) pt92.1 hd3.1 (by norm_num)) (imul_px (-44429393/10000000000) (44429393/10000000000) pt92.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (2254051437/2500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (1811681283/2000000000) := sin_encl2 _ (2311/2048) (iadd (2254051437/2500000000) (1811681283/2000000000) (imul_nn (361490059/400000000) (564835043/625000000) pt92.2 hd3.1 (by norm_num)) (imul_px (-21045727/10000000000) (21045727/10000000000) pt92.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (18906807/80000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (608437891/2500000000) := imul_nn (18906807/80000000) (608437891/2500000000) hp3 hc3 (by norm_num)
  have hi3 : (5029826907/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (79639551/156250000) := imul_nn (5029826907/10000000000) (79639551/156250000) hp3 hs3 (by norm_num)
  have hS3 : (3517671571/2000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (8857500547/5000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (4767094391/5000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (603627773/625000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (2008239/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (4060217/8388608) := rpow_mid 4 (by norm_num) rp130 rp131 h1 h2
  have hx4 : (185821/131072) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (187427/131072) := imul_nn (185821/131072) (187427/131072) hT hL4 (by norm_num)
  have hd4 := dtrig _ (729/512) (803/131072) (by norm_num) hx4
  have hc4 : (10966921/78125000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (1525000547/10000000000) := cos_encl2 _ (729/512) (isub (10966921/78125000) (1525000547/10000000000) (imul_nn (366092369/2500000000) (1464396959/10000000000) pt93.1 hd4.1 (by norm_num)) (imul_px (-15150897/2500000000) (15150897/2500000000) pt93.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (4941519431/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (9901167481/10000000000) := sin_encl2 _ (729/512) (iadd (4941519431/5000000000) (9901167481/10000000000) (imul_nn (197840207/200000000) (9892195993/10000000000) pt93.2 hd4.1 (by norm_num)) (imul_px (-280359/312500000) (280359/312500000) pt93.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (672125197/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (738124031/10000000000) := imul_nn (672125197/10000000000) (738124031/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (4732013721/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (4792319361/10000000000) := imul_nn (4732013721/10000000000) (4792319361/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (4565120763/2500000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (147625001/80000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (14266202503/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (14450363729/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (3567483/8388608) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (7225251/16777216) := rpow_mid 5 (by norm_num) rp132 rp133 h1 h2
  have hx5 : (1725853/1048576) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1740387/1048576) := imul_nn (1725853/1048576) (1740387/1048576) hT hL5 (by norm_num)
  have hd5 := dtrig _ (3385/2048) (7267/1048576) (by norm_num) hx5
  have hc5 : (-888507649/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-150069417/2000000000) := cos_encl2 _ (3385/2048) (isub (-888507649/10000000000) (-150069417/2000000000) (imul_py (-819437207/10000000000) (-819417527/10000000000) pt94.1 hd5.1 (by norm_num)) (imul_px (-34535221/5000000000) (34535221/5000000000) pt94.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (2490112813/2500000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (9972048571/10000000000) := sin_encl2 _ (3385/2048) (iadd (2490112813/2500000000) (9972048571/10000000000) (imul_nn (31144157/31250000) (9966369583/10000000000) pt94.2 hd5.1 (by norm_num)) (imul_nx (-1419747/2500000000) (1419747/2500000000) pt94.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-382643389/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-159552721/5000000000) := imul_px (-382643389/10000000000) (-159552721/5000000000) hp5 hc5 (by norm_num)
  have hi5 : (4235951961/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (536818459/1250000000) := imul_nn (4235951961/10000000000) (536818459/1250000000) hp5 hs5 (by norm_num)
  have hS5 : (17877839663/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (18134019683/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (578192327/312500000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (18744911401/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (6476299/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6567597/16777216) := rpow_mid 6 (by norm_num) rp134 rp135 h1 h2
  have hx6 : (1920923/1048576) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (1937509/1048576) := imul_nn (1920923/1048576) (1937509/1048576) hT hL6 (by norm_num)
  have hd6 := dtrig _ (471/256) (8293/1048576) (by norm_num) hx6
  have hc6 : (-1367187739/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-258180639/1000000000) := cos_encl2 _ (471/256) (isub (-1367187739/5000000000) (-258180639/1000000000) (imul_py (-2658132501/10000000000) (-2658049367/10000000000) pt95.1 hd6.1 (by norm_num)) (imul_px (-76242977/10000000000) (76242977/10000000000) pt95.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (480946061/500000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (2415317027/2500000000) := sin_encl2 _ (471/256) (iadd (480946061/500000000) (2415317027/2500000000) (imul_nn (1927988783/2000000000) (9640245413/10000000000) pt95.2 hd6.1 (by norm_num)) (imul_nx (-4204539/2000000000) (4204539/2000000000) pt95.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-1070396673/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-996622451/10000000000) := imul_px (-1070396673/10000000000) (-996622451/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (742614387/2000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (1890996559/5000000000) := imul_nn (742614387/2000000000) (1890996559/5000000000) hp6 hs6 (by norm_num)
  have hS6 : (1680744299/1000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (1071087327/625000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (22215226399/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (22526904519/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (5967073/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (6058485/16777216) := rpow_mid 7 (by norm_num) rp136 rp137 h1 h2
  have hx7 : (2086663/1048576) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (2104569/1048576) := imul_nn (2086663/1048576) (2104569/1048576) hT hL7 (by norm_num)
  have hd7 := dtrig _ (4093/2048) (8953/1048576) (by norm_num) hx7
  have hc7 : (-4225834137/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-254393931/625000000) := cos_encl2 _ (4093/2048) (isub (-4225834137/10000000000) (-254393931/625000000) (imul_py (-4148144119/10000000000) (-2073996457/5000000000) pt96.1 hd7.1 (by norm_num)) (imul_px (-38845009/5000000000) (38845009/5000000000) pt96.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (4531655433/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (570904893/625000000) := sin_encl2 _ (4093/2048) (iadd (4531655433/5000000000) (570904893/625000000) (imul_nn (4549364371/5000000000) (2274765103/2500000000) pt96.2 hd7.1 (by norm_num)) (imul_nx (-8854469/2500000000) (8854469/2500000000) pt96.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-76300361/500000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-361916341/2500000000) := imul_px (-76300361/500000000) (-361916341/2500000000) hp7 hc7 (by norm_num)
  have hi7 : (1611752437/5000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (3298586589/10000000000) := imul_nn (1611752437/5000000000) (3298586589/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (1528143577/1000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (3922432967/2500000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (25438731273/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (6456372777/2500000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5558443/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (2824743/8388608) := rpow_mid 8 (by norm_num) rp138 rp139 h1 h2
  have hx8 : (139335/65536) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (140537/65536) := imul_nn (139335/65536) (140537/65536) hT hL8 (by norm_num)
  have hd8 := dtrig _ (4373/2048) (601/65536) (by norm_num) hx8
  have hc8 : (-5427056043/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-5271871311/10000000000) := cos_encl2 _ (4373/2048) (isub (-5427056043/10000000000) (-5271871311/10000000000) (imul_py (-5349576151/10000000000) (-5349351203/10000000000) pt97.1 hd8.1 (by norm_num)) (imul_px (-19369973/2500000000) (19369973/2500000000) pt97.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8 : (209984381/250000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (8497847429/10000000000) := sin_encl2 _ (4373/2048) (iadd (209984381/250000000) (8497847429/10000000000) (imul_nn (8448433701/10000000000) (1056098621/1250000000) pt97.2 hd8.1 (by norm_num)) (imul_nx (-49058461/10000000000) (49058461/10000000000) pt97.1 hd8.2 (by norm_num)) (by norm_num))
  have hr8 : (-1827483007/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-43665463/250000000) := imul_px (-1827483007/10000000000) (-43665463/250000000) hp8 hc8 (by norm_num)
  have hi8 : (2782788783/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (1430763903/5000000000) := imul_nn (2782788783/10000000000) (1430763903/5000000000) hp8 hs8 (by norm_num)
  have hS8 : (13453952763/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (3485778337/2500000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (3527690007/1250000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (14343509457/5000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have e1 := imul_py (-1328952991/2000000000) (-6306540357/10000000000) hM hS8 (by norm_num)
  have e2 := imul_nn (28860913869/10000000000) (115560501/39062500) hT hI8 (by norm_num)
  have e3 := icmul (-1827483007/1250000000) (-43665463/31250000) (((8:ℕ)):ℝ) (by positivity) hr8 (by norm_num)
  have hPR : (3798142429/5000000000) ≤ PRe 8 σ t ∧ PRe 8 σ t ≤ (9303999739/10000000000) := iadd (3798142429/5000000000) (9303999739/10000000000) (iadd (11108074457/5000000000) (23276947899/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (171984611/125000000) (14378835641/10000000000) hT hS8 (by norm_num)
  have f2 := imul_py (-3417789363/2500000000) (-6614418763/5000000000) hM hI8 (by norm_num)
  have f3 := icmul (2782788783/1250000000) (1430763903/625000000) (((8:ℕ)):ℝ) (by positivity) hi8 (by norm_num)
  have hPI : (2047691979/5000000000) ≤ PIm 8 σ t ∧ PIm 8 σ t ≤ (5787682829/10000000000) := isub (2047691979/5000000000) (5787682829/10000000000) (isub (13493803203/5000000000) (28049993093/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (3798142429/5000000000)^2 ≤ PRe 8 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (2047691979/5000000000)^2 ≤ PIm 8 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 8 σ t (67/128) (17/32) (33/32) (2824743/8388608) (3798142429/5000000000) (2047691979/5000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp8.2 hdR hdI (by norm_num)

theorem cover (σ t : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (17/32)) (h3 : (649/640) ≤ t) (h4 : t ≤ (33/32)) : ZC σ t := by
  rcases le_total σ (33/64) with g1 | g1
  · 
    rcases le_total t (1309/1280) with g2 | g2
    · 
      rcases le_total σ (65/128) with g3 | g3
      · 
        rcases le_total t (2607/2560) with g4 | g4
        · 
          exact bx0 σ t h1 g3 h3 g4
        · 
          exact bx1 σ t h1 g3 g4 g2
      · 
        exact bx2 σ t g3 g1 h3 g2
    · 
      rcases le_total σ (65/128) with g5 | g5
      · 
        rcases le_total t (2629/2560) with g6 | g6
        · 
          exact bx3 σ t h1 g5 g2 g6
        · 
          exact bx4 σ t h1 g5 g6 h4
      · 
        exact bx5 σ t g5 g1 g2 h4
  · 
    rcases le_total t (1309/1280) with g7 | g7
    · 
      rcases le_total σ (67/128) with g8 | g8
      · 
        exact bx6 σ t g1 g8 h3 g7
      · 
        exact bx7 σ t g8 h2 h3 g7
    · 
      rcases le_total σ (67/128) with g9 | g9
      · 
        exact bx8 σ t g1 g9 g7 h4
      · 
        exact bx9 σ t g9 h2 g7 h4

theorem zeta_ne_zero_rect (s : ℂ) : (1/2) ≤ s.re → s.re ≤ (17/32) → (649/640) ≤ |s.im| → |s.im| ≤ (33/32) → riemannZeta s ≠ 0 := by
  intro h1 h2 h0 h3
  exact zeta_of_ZC s (by linarith) (by linarith) (cover s.re |s.im| h1 h2 h0 h3)

end RB_T110_c26
end EM

#print axioms EM.RB_T110_c26.zeta_ne_zero_rect
