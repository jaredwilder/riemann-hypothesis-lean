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

namespace RB_T110_c29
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

theorem pt0 : ((377117329/500000000) ≤ Real.cos (1467/2048) ∧ Real.cos (1467/2048) ≤ (7542346581/10000000000)) ∧ ((6566049653/10000000000) ≤ Real.sin (1467/2048) ∧ Real.sin (1467/2048) ≤ (3283024827/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp1 : (2949803/4194304) ≤ (((2:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 2 (by norm_num) (65/128) 65 128 (2949803/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp2 : (((2:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (5931643/8388608) :=
  rpow_hi 2 (by norm_num) (1/2) 64 128 (5931643/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt3 : ((2109511221/5000000000) ≤ Real.cos (2325/2048) ∧ Real.cos (2325/2048) ≤ (4219022443/10000000000)) ∧ ((1133301659/1250000000) ≤ Real.sin (2325/2048) ∧ Real.sin (2325/2048) ≤ (9066413273/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp4 : (9603547/16777216) ≤ (((3:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 3 (by norm_num) (65/128) 65 128 (9603547/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp5 : (((3:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (9686333/16777216) :=
  rpow_hi 3 (by norm_num) (1/2) 64 128 (9686333/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt6 : ((1377398389/10000000000) ≤ Real.cos (1467/1024) ∧ Real.cos (1467/1024) ≤ (137739839/1000000000)) ∧ ((990468443/1000000000) ≤ Real.sin (1467/1024) ∧ Real.sin (1467/1024) ≤ (9904684431/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp7 : (2074561/4194304) ≤ (((4:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 4 (by norm_num) (65/128) 65 128 (2074561/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp8 : (((4:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (4194305/8388608) :=
  rpow_hi 4 (by norm_num) (1/2) 64 128 (4194305/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt9 : ((-921586557/10000000000) ≤ Real.cos (1703/1024) ∧ Real.cos (1703/1024) ≤ (-230396639/2500000000)) ∧ ((9957443357/10000000000) ≤ Real.sin (1703/1024) ∧ Real.sin (1703/1024) ≤ (4978721679/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp10 : (7409247/16777216) ≤ (((5:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 5 (by norm_num) (65/128) 65 128 (7409247/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp11 : (((5:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (3751501/8388608) :=
  rpow_hi 5 (by norm_num) (1/2) 64 128 (3751501/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt12 : ((-173182439/625000000) ≤ Real.cos (237/128) ∧ Real.cos (237/128) ≤ (-2770919023/10000000000)) ∧ ((9608434199/10000000000) ≤ Real.sin (237/128) ∧ Real.sin (237/128) ≤ (48042171/50000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp13 : (3377029/8388608) ≤ (((6:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 6 (by norm_num) (65/128) 65 128 (3377029/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp14 : (((6:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (856159/2097152) :=
  rpow_hi 6 (by norm_num) (1/2) 64 128 (856159/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt15 : ((-4258904819/10000000000) ≤ Real.cos (2059/1024) ∧ Real.cos (2059/1024) ≤ (-2129452409/5000000000)) ∧ ((9047747219/10000000000) ≤ Real.sin (2059/1024) ∧ Real.sin (2059/1024) ≤ (452387361/500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp16 : (6245517/16777216) ≤ (((7:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 7 (by norm_num) (65/128) 65 128 (6245517/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp17 : (((7:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (3170597/8388608) :=
  rpow_hi 7 (by norm_num) (1/2) 64 128 (3170597/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt18 : ((-43716667/80000000) ≤ Real.cos (4401/2048) ∧ Real.cos (4401/2048) ≤ (-2732291687/5000000000)) ∧ ((523428931/625000000) ≤ Real.sin (4401/2048) ∧ Real.sin (4401/2048) ≤ (8374862897/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp19 : (2918027/8388608) ≤ (((8:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 8 (by norm_num) (65/128) 65 128 (2918027/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp20 : (((8:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (1482911/4194304) :=
  rpow_hi 8 (by norm_num) (1/2) 64 128 (1482911/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt21 : ((-3219984963/5000000000) ≤ Real.cos (2325/1024) ∧ Real.cos (2325/1024) ≤ (-257598797/400000000)) ∧ ((3825140107/5000000000) ≤ Real.sin (2325/1024) ∧ Real.sin (2325/1024) ≤ (1530056043/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp22 : (687153/2097152) ≤ (((9:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 9 (by norm_num) (65/128) 65 128 (687153/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp23 : (((9:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (699051/2097152) :=
  rpow_hi 9 (by norm_num) (1/2) 64 128 (699051/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt24 : ((-7233199273/10000000000) ≤ Real.cos (4873/2048) ∧ Real.cos (4873/2048) ≤ (-904149909/1250000000)) ∧ ((6905130577/10000000000) ≤ Real.sin (4873/2048) ∧ Real.sin (4873/2048) ≤ (3452565289/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp25 : (5210833/16777216) ≤ (((10:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 10 (by norm_num) (65/128) 65 128 (5210833/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp26 : (((10:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (331589/1048576) :=
  rpow_hi 10 (by norm_num) (1/2) 64 128 (331589/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt27 : ((-7878012637/10000000000) ≤ Real.cos (5075/2048) ∧ Real.cos (5075/2048) ≤ (-1969503159/2500000000)) ∧ ((3079647581/5000000000) ≤ Real.sin (5075/2048) ∧ Real.sin (5075/2048) ≤ (6159295163/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp28 : (1241159/4194304) ≤ (((11:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 11 (by norm_num) (65/128) 65 128 (1241159/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp29 : (((11:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (5058523/16777216) :=
  rpow_hi 11 (by norm_num) (1/2) 64 128 (5058523/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt30 : ((-8398868767/10000000000) ≤ Real.cos (5259/2048) ∧ Real.cos (5259/2048) ≤ (-4199434383/5000000000)) ∧ ((2713807447/5000000000) ≤ Real.sin (5259/2048) ∧ Real.sin (5259/2048) ≤ (1085522979/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp31 : (4750047/16777216) ≤ (((12:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 12 (by norm_num) (65/128) 65 128 (4750047/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp32 : (((12:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (151349/524288) :=
  rpow_hi 12 (by norm_num) (1/2) 64 128 (151349/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt33 : ((3761538883/5000000000) ≤ Real.cos (1473/2048) ∧ Real.cos (1473/2048) ≤ (7523077767/10000000000)) ∧ ((3294059081/5000000000) ≤ Real.sin (1473/2048) ∧ Real.sin (1473/2048) ≤ (6588118163/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt34 : ((521837841/1250000000) ≤ Real.cos (2335/2048) ∧ Real.cos (2335/2048) ≤ (4174702729/10000000000)) ∧ ((4543452903/5000000000) ≤ Real.sin (2335/2048) ∧ Real.sin (2335/2048) ≤ (9086905807/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt35 : ((164917477/1250000000) ≤ Real.cos (1473/1024) ∧ Real.cos (1473/1024) ≤ (1319339817/10000000000)) ∧ ((9912585053/10000000000) ≤ Real.sin (1473/1024) ∧ Real.sin (1473/1024) ≤ (4956292527/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt36 : ((-197926591/2000000000) ≤ Real.cos (855/512) ∧ Real.cos (855/512) ≤ (-494816477/5000000000)) ∧ ((9950910843/10000000000) ≤ Real.sin (855/512) ∧ Real.sin (855/512) ≤ (2487727711/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt37 : ((-2845899591/10000000000) ≤ Real.cos (119/64) ∧ Real.cos (119/64) ≤ (-284589959/1000000000)) ∧ ((958649339/1000000000) ≤ Real.sin (119/64) ∧ Real.sin (119/64) ≤ (9586493391/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt38 : ((-2166930301/5000000000) ≤ Real.cos (4135/2048) ∧ Real.cos (4135/2048) ≤ (-4333860601/10000000000)) ∧ ((9012083681/10000000000) ≤ Real.sin (4135/2048) ∧ Real.sin (4135/2048) ≤ (4506041841/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt39 : ((-5537978559/10000000000) ≤ Real.cos (4419/2048) ∧ Real.cos (4419/2048) ≤ (-2768989279/5000000000)) ∧ ((8326511483/10000000000) ≤ Real.sin (4419/2048) ∧ Real.sin (4419/2048) ≤ (2081627871/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt40 : ((-6514371427/10000000000) ≤ Real.cos (2335/1024) ∧ Real.cos (2335/1024) ≤ (-3257185713/5000000000)) ∧ ((1896756523/2500000000) ≤ Real.sin (2335/1024) ∧ Real.sin (2335/1024) ≤ (7587026093/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt41 : ((-3650143107/5000000000) ≤ Real.cos (4893/2048) ∧ Real.cos (4893/2048) ≤ (-7300286213/10000000000)) ∧ ((213567679/312500000) ≤ Real.sin (4893/2048) ∧ Real.sin (4893/2048) ≤ (6834165729/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt42 : ((-7940754211/10000000000) ≤ Real.cos (637/256) ∧ Real.cos (637/256) ≤ (-794075421/1000000000)) ∧ ((759774047/1250000000) ≤ Real.sin (637/256) ∧ Real.sin (637/256) ≤ (6078192377/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt43 : ((-1691337503/2000000000) ≤ Real.cos (5281/2048) ∧ Real.cos (5281/2048) ≤ (-4228343757/5000000000)) ∧ ((853933/1600000) ≤ Real.sin (5281/2048) ∧ Real.sin (5281/2048) ≤ (5337081251/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt44 : ((-1774016111/2000000000) ≤ Real.cos (5451/2048) ∧ Real.cos (5451/2048) ≤ (-4435040277/5000000000)) ∧ ((461753949/1000000000) ≤ Real.sin (5451/2048) ∧ Real.sin (5451/2048) ≤ (4617539491/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp45 : (4560845/16777216) ≤ (((13:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 13 (by norm_num) (65/128) 65 128 (4560845/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp46 : (((13:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (4653165/16777216) :=
  rpow_hi 13 (by norm_num) (1/2) 64 128 (4653165/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt47 : ((1506544051/2000000000) ≤ Real.cos (735/1024) ∧ Real.cos (735/1024) ≤ (58849377/78125000)) ∧ ((1644272741/2500000000) ≤ Real.sin (735/1024) ∧ Real.sin (735/1024) ≤ (1315418193/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp48 : (5867745/8388608) ≤ (((2:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 2 (by norm_num) (33/64) 66 128 (5867745/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp49 : (((2:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (11799217/16777216) :=
  rpow_hi 2 (by norm_num) (65/128) 65 128 (11799217/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt50 : ((4196875093/10000000000) ≤ Real.cos (1165/1024) ∧ Real.cos (1165/1024) ≤ (2098437547/5000000000)) ∧ ((9076686589/10000000000) ≤ Real.sin (1165/1024) ∧ Real.sin (1165/1024) ≤ (907668659/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp51 : (9521473/16777216) ≤ (((3:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 3 (by norm_num) (33/64) 66 128 (9521473/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp52 : (((3:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (300111/524288) :=
  rpow_hi 3 (by norm_num) (65/128) 65 128 (300111/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt53 : ((1348374889/10000000000) ≤ Real.cos (735/512) ∧ Real.cos (735/512) ≤ (134837489/1000000000)) ∧ ((1981735453/2000000000) ≤ Real.sin (735/512) ∧ Real.sin (735/512) ≤ (4954338633/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp54 : (8208855/16777216) ≤ (((4:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 4 (by norm_num) (33/64) 66 128 (8208855/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp55 : (((4:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (8298249/16777216) :=
  rpow_hi 4 (by norm_num) (65/128) 65 128 (8298249/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt56 : ((-477807669/5000000000) ≤ Real.cos (3413/2048) ∧ Real.cos (3413/2048) ≤ (-955615337/10000000000)) ∧ ((1990847049/2000000000) ≤ Real.sin (3413/2048) ∧ Real.sin (3413/2048) ≤ (4977117623/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp57 : (1829167/4194304) ≤ (((5:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 5 (by norm_num) (33/64) 66 128 (1829167/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp58 : (((5:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (1852313/4194304) :=
  rpow_hi 5 (by norm_num) (65/128) 65 128 (1852313/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt59 : ((-1404215367/5000000000) ≤ Real.cos (475/256) ∧ Real.cos (475/256) ≤ (-2808430733/10000000000)) ∧ ((4798768509/5000000000) ≤ Real.sin (475/256) ∧ Real.sin (475/256) ≤ (9597537019/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp60 : (6660173/16777216) ≤ (((6:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 6 (by norm_num) (33/64) 66 128 (6660173/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp61 : (((6:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (6754063/16777216) :=
  rpow_hi 6 (by norm_num) (65/128) 65 128 (6754063/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt62 : ((-171944967/400000000) ≤ Real.cos (4127/2048) ∧ Real.cos (4127/2048) ≤ (-2149312087/5000000000)) ∧ ((361157761/400000000) ≤ Real.sin (4127/2048) ∧ Real.sin (4127/2048) ≤ (4514472013/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp63 : (768911/2097152) ≤ (((7:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 7 (by norm_num) (33/64) 66 128 (768911/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp64 : (((7:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (3122761/8388608) :=
  rpow_hi 7 (by norm_num) (65/128) 65 128 (3122761/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt65 : ((-687666761/1250000000) ≤ Real.cos (2205/1024) ∧ Real.cos (2205/1024) ≤ (-5501334087/10000000000)) ∧ ((521922989/625000000) ≤ Real.sin (2205/1024) ∧ Real.sin (2205/1024) ≤ (334030713/400000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp66 : (2871005/8388608) ≤ (((8:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 8 (by norm_num) (33/64) 66 128 (2871005/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp67 : (((8:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (5836059/16777216) :=
  rpow_hi 8 (by norm_num) (65/128) 65 128 (5836059/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt68 : ((-6477247891/10000000000) ≤ Real.cos (1165/512) ∧ Real.cos (1165/512) ≤ (-647724789/1000000000)) ∧ ((304749759/400000000) ≤ Real.sin (1165/512) ∧ Real.sin (1165/512) ≤ (952342997/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp69 : (5403665/16777216) ≤ (((9:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 9 (by norm_num) (33/64) 66 128 (5403665/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp70 : (((9:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (5497229/16777216) :=
  rpow_hi 9 (by norm_num) (65/128) 65 128 (5497229/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt71 : ((-726682937/1000000000) ≤ Real.cos (4883/2048) ∧ Real.cos (4883/2048) ≤ (-7266829369/10000000000)) ∧ ((3434865023/5000000000) ≤ Real.sin (4883/2048) ∧ Real.sin (4883/2048) ≤ (6869730047/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp72 : (2558967/8388608) ≤ (((10:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 10 (by norm_num) (33/64) 66 128 (2558967/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp73 : (((10:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (2605419/8388608) :=
  rpow_hi 10 (by norm_num) (65/128) 65 128 (2605419/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt74 : ((-988499161/1250000000) ≤ Real.cos (5085/2048) ∧ Real.cos (5085/2048) ≤ (-7907993287/10000000000)) ∧ ((765094379/1250000000) ≤ Real.sin (5085/2048) ∧ Real.sin (5085/2048) ≤ (6120755033/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp75 : (4872497/16777216) ≤ (((11:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 11 (by norm_num) (33/64) 66 128 (4872497/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp76 : (((11:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (4964641/16777216) :=
  rpow_hi 11 (by norm_num) (65/128) 65 128 (4964641/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt77 : ((-2106974927/2500000000) ≤ Real.cos (2635/1024) ∧ Real.cos (2635/1024) ≤ (-8427899707/10000000000)) ∧ ((5382425709/10000000000) ≤ Real.sin (2635/1024) ∧ Real.sin (2635/1024) ≤ (538242571/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp78 : (2329361/8388608) ≤ (((12:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 12 (by norm_num) (33/64) 66 128 (2329361/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp79 : (((12:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (1187513/4194304) :=
  rpow_hi 12 (by norm_num) (65/128) 65 128 (1187513/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt80 : ((-8845151493/10000000000) ≤ Real.cos (85/32) ∧ Real.cos (85/32) ≤ (-2211287873/2500000000)) ∧ ((4665114691/10000000000) ≤ Real.sin (85/32) ∧ Real.sin (85/32) ≤ (1166278673/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp81 : (4470361/16777216) ≤ (((13:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 13 (by norm_num) (33/64) 66 128 (4470361/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp82 : (((13:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (2280425/8388608) :=
  rpow_hi 13 (by norm_num) (65/128) 65 128 (2280425/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt83 : ((-2294112989/2500000000) ≤ Real.cos (5597/2048) ∧ Real.cos (5597/2048) ≤ (-1835290391/2000000000)) ∧ ((993501683/2500000000) ≤ Real.sin (5597/2048) ∧ Real.sin (5597/2048) ≤ (3974006733/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp84 : (4302763/16777216) ≤ (((14:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 14 (by norm_num) (33/64) 66 128 (4302763/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp85 : (((14:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (4392401/16777216) :=
  rpow_hi 14 (by norm_num) (65/128) 65 128 (4392401/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt86 : ((-4718103589/5000000000) ≤ Real.cos (5743/2048) ∧ Real.cos (5743/2048) ≤ (-9436207177/10000000000)) ∧ ((662057221/2000000000) ≤ Real.sin (5743/2048) ∧ Real.sin (5743/2048) ≤ (1655143053/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp87 : (4152385/16777216) ≤ (((15:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 15 (by norm_num) (33/64) 66 128 (4152385/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp88 : (((15:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (530147/2097152) :=
  rpow_hi 15 (by norm_num) (65/128) 65 128 (530147/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt89 : ((-1204547129/1250000000) ≤ Real.cos (735/256) ∧ Real.cos (735/256) ≤ (-9636377031/10000000000)) ∧ ((1336061161/5000000000) ≤ Real.sin (735/256) ∧ Real.sin (735/256) ≤ (2672122323/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp90 : (4016477/16777216) ≤ (((16:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 16 (by norm_num) (33/64) 66 128 (4016477/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp91 : (((16:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (4104431/16777216) :=
  rpow_hi 16 (by norm_num) (65/128) 65 128 (4104431/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt92 : ((-305795881/312500000) ≤ Real.cos (6009/2048) ∧ Real.cos (6009/2048) ≤ (-9785468191/10000000000)) ∧ ((2060245681/10000000000) ≤ Real.sin (6009/2048) ∧ Real.sin (6009/2048) ≤ (1030122841/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp93 : (3892865/16777216) ≤ (((17:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 17 (by norm_num) (33/64) 66 128 (3892865/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp94 : (((17:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (1989999/8388608) :=
  rpow_hi 17 (by norm_num) (65/128) 65 128 (1989999/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt95 : ((-1978009371/2000000000) ≤ Real.cos (3065/1024) ∧ Real.cos (3065/1024) ≤ (-4945023427/5000000000)) ∧ ((1478841849/10000000000) ≤ Real.sin (3065/1024) ∧ Real.sin (3065/1024) ≤ (29576837/200000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp96 : (118119/524288) ≤ (((18:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 18 (by norm_num) (33/64) 66 128 (118119/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp97 : (((18:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (483267/2097152) :=
  rpow_hi 18 (by norm_num) (65/128) 65 128 (483267/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt98 : ((-9957455673/10000000000) ≤ Real.cos (6245/2048) ∧ Real.cos (6245/2048) ≤ (-1244681959/1250000000)) ∧ ((921453491/10000000000) ≤ Real.sin (6245/2048) ∧ Real.sin (6245/2048) ≤ (230363373/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp99 : (229743/1048576) ≤ (((19:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 19 (by norm_num) (33/64) 66 128 (229743/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp100 : (((19:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (3761431/16777216) :=
  rpow_hi 19 (by norm_num) (65/128) 65 128 (3761431/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt101 : ((7503744381/10000000000) ≤ Real.cos (1479/2048) ∧ Real.cos (1479/2048) ≤ (3751872191/5000000000)) ∧ ((1652532531/2500000000) ≤ Real.sin (1479/2048) ∧ Real.sin (1479/2048) ≤ (52881041/80000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt102 : ((2067364927/5000000000) ≤ Real.cos (293/256) ∧ Real.cos (293/256) ≤ (826945971/2000000000)) ∧ ((4552581933/5000000000) ≤ Real.sin (293/256) ∧ Real.sin (293/256) ≤ (9105163867/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt103 : ((1261235947/10000000000) ≤ Real.cos (1479/1024) ∧ Real.cos (1479/1024) ≤ (315308987/2500000000)) ∧ ((1984029071/2000000000) ≤ Real.sin (1479/1024) ∧ Real.sin (1479/1024) ≤ (2480036339/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt104 : ((-1062488407/10000000000) ≤ Real.cos (3435/2048) ∧ Real.cos (3435/2048) ≤ (-531244203/5000000000)) ∧ ((9943395717/10000000000) ≤ Real.sin (3435/2048) ∧ Real.sin (3435/2048) ≤ (4971697859/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt105 : ((-2920706459/10000000000) ≤ Real.cos (239/128) ∧ Real.cos (239/128) ≤ (-1460353229/5000000000)) ∧ ((956396747/1000000000) ≤ Real.sin (239/128) ∧ Real.sin (239/128) ≤ (9563967471/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt106 : ((-110322499/250000000) ≤ Real.cos (4153/2048) ∧ Real.cos (4153/2048) ≤ (-4412899959/10000000000)) ∧ ((8973645521/10000000000) ≤ Real.sin (4153/2048) ∧ Real.sin (4153/2048) ≤ (4486822761/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt107 : ((-2807493519/5000000000) ≤ Real.cos (2219/1024) ∧ Real.cos (2219/1024) ≤ (-5614987037/10000000000)) ∧ ((2068694041/2500000000) ≤ Real.sin (2219/1024) ∧ Real.sin (2219/1024) ≤ (1654955233/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt108 : ((-263379101/400000000) ≤ Real.cos (4689/2048) ∧ Real.cos (4689/2048) ≤ (-1646119381/2500000000)) ∧ ((7526264393/10000000000) ≤ Real.sin (4689/2048) ∧ Real.sin (4689/2048) ≤ (3763132197/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt109 : ((-3684989049/5000000000) ≤ Real.cos (2457/1024) ∧ Real.cos (2457/1024) ≤ (-7369978097/10000000000)) ∧ ((422434457/625000000) ≤ Real.sin (2457/1024) ∧ Real.sin (2457/1024) ≤ (6758951313/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt110 : ((-4001330441/5000000000) ≤ Real.cos (5117/2048) ∧ Real.cos (5117/2048) ≤ (-8002660881/10000000000)) ∧ ((2998225259/5000000000) ≤ Real.sin (5117/2048) ∧ Real.sin (5117/2048) ≤ (5996450519/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt111 : ((-8513530417/10000000000) ≤ Real.cos (5303/2048) ∧ Real.cos (5303/2048) ≤ (-532095651/625000000)) ∧ ((2622965871/5000000000) ≤ Real.sin (5303/2048) ∧ Real.sin (5303/2048) ≤ (5245931743/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt112 : ((-4460688621/5000000000) ≤ Real.cos (2737/1024) ∧ Real.cos (2737/1024) ≤ (-8921377241/10000000000)) ∧ ((903527047/2000000000) ≤ Real.sin (2737/1024) ∧ Real.sin (2737/1024) ≤ (1129408809/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt113 : ((-9243023787/10000000000) ≤ Real.cos (11/4) ∧ Real.cos (11/4) ≤ (-4621511893/5000000000)) ∧ ((5963453/15625000) ≤ Real.sin (11/4) ∧ Real.sin (11/4) ≤ (3816609921/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp114 : (1098099/4194304) ≤ (((14:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 14 (by norm_num) (65/128) 65 128 (1098099/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp115 : (((14:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (2241951/8388608) :=
  rpow_hi 14 (by norm_num) (1/2) 64 128 (2241951/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt116 : ((748434659/1000000000) ≤ Real.cos (1485/2048) ∧ Real.cos (1485/2048) ≤ (7484346591/10000000000)) ∧ ((6632085351/10000000000) ≤ Real.sin (1485/2048) ∧ Real.sin (1485/2048) ≤ (829010669/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt117 : ((4090221933/10000000000) ≤ Real.cos (1177/1024) ∧ Real.cos (1177/1024) ≤ (2045110967/5000000000)) ∧ ((4562622177/5000000000) ≤ Real.sin (1177/1024) ∧ Real.sin (1177/1024) ≤ (1825048871/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt118 : ((149780161/1250000000) ≤ Real.cos (2971/2048) ∧ Real.cos (2971/2048) ≤ (1198241289/10000000000)) ∧ ((496397567/500000000) ≤ Real.sin (2971/2048) ∧ Real.sin (2971/2048) ≤ (9927951341/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt119 : ((-282608871/2500000000) ≤ Real.cos (3449/2048) ∧ Real.cos (3449/2048) ≤ (-1130435483/10000000000)) ∧ ((4967950171/5000000000) ≤ Real.sin (3449/2048) ∧ Real.sin (3449/2048) ≤ (9935900343/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt120 : ((-747669021/2500000000) ≤ Real.cos (3839/2048) ∧ Real.cos (3839/2048) ≤ (-2990676083/10000000000)) ∧ ((2385579811/2500000000) ≤ Real.sin (3839/2048) ∧ Real.sin (3839/2048) ≤ (1908463849/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt121 : ((-4487235343/10000000000) ≤ Real.cos (2085/1024) ∧ Real.cos (2085/1024) ≤ (-2243617671/5000000000)) ∧ ((8936706271/10000000000) ≤ Real.sin (2085/1024) ∧ Real.sin (2085/1024) ≤ (279272071/312500000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt122 : ((-1137499351/2000000000) ≤ Real.cos (557/256) ∧ Real.cos (557/256) ≤ (-2843748377/5000000000)) ∧ ((4112553363/5000000000) ≤ Real.sin (557/256) ∧ Real.sin (557/256) ≤ (8225106727/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt123 : ((-6654016907/10000000000) ≤ Real.cos (1177/512) ∧ Real.cos (1177/512) ≤ (-3327008453/5000000000)) ∧ ((7464854921/10000000000) ≤ Real.sin (1177/512) ∧ Real.sin (1177/512) ≤ (3732427461/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt124 : ((-232363469/312500000) ≤ Real.cos (2467/1024) ∧ Real.cos (2467/1024) ≤ (-7435631007/10000000000)) ∧ ((1671664431/2500000000) ≤ Real.sin (2467/1024) ∧ Real.sin (2467/1024) ≤ (267466309/400000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt125 : ((-8063726139/10000000000) ≤ Real.cos (2569/1024) ∧ Real.cos (2569/1024) ≤ (-4031863069/5000000000)) ∧ ((5914078183/10000000000) ≤ Real.sin (2569/1024) ∧ Real.sin (2569/1024) ≤ (739259773/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt126 : ((-8569390913/10000000000) ≤ Real.cos (5325/2048) ∧ Real.cos (5325/2048) ≤ (-133896733/156250000)) ∧ ((644272111/1250000000) ≤ Real.sin (5325/2048) ∧ Real.sin (5325/2048) ≤ (5154176889/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt127 : ((-8969390859/10000000000) ≤ Real.cos (687/256) ∧ Real.cos (687/256) ≤ (-4484695429/5000000000)) ∧ ((2210770659/5000000000) ≤ Real.sin (687/256) ∧ Real.sin (687/256) ≤ (4421541319/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt128 : ((-9285302329/10000000000) ≤ Real.cos (5655/2048) ∧ Real.cos (5655/2048) ≤ (-1160662791/1250000000)) ∧ ((3712567933/10000000000) ≤ Real.sin (5655/2048) ∧ Real.sin (5655/2048) ≤ (1856283967/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt129 : ((-9529125053/10000000000) ≤ Real.cos (5803/2048) ∧ Real.cos (5803/2048) ≤ (-2382281263/2500000000)) ∧ ((3032453749/10000000000) ≤ Real.sin (5803/2048) ∧ Real.sin (5803/2048) ≤ (2425963/8000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp130 : (4241171/16777216) ≤ (((15:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 15 (by norm_num) (65/128) 65 128 (4241171/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp131 : (((15:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (4331861/16777216) :=
  rpow_hi 15 (by norm_num) (1/2) 64 128 (4331861/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx0 (σ t : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (65/128)) (h3 : (33/32) ≤ t) (h4 : t ≤ (2651/2560)) : ZC σ t := by
  refine ⟨12, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (33/32) ≤ t ∧ t ≤ (2651/2560) := ⟨h3, h4⟩
  have hM : (-1/2) ≤ σ - 1 ∧ σ - 1 ≤ (-63/128) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2949803/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5931643/8388608) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2 : (374765/524288) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (376339/524288) := imul_nn (374765/524288) (376339/524288) hT hL2 (by norm_num)
  have hd2 := dtrig _ (1467/2048) (787/524288) (by norm_num) hx2
  have hc2 : (3766240947/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (7552202769/10000000000) := cos_encl2 _ (1467/2048) (isub (3766240947/5000000000) (7552202769/10000000000) (imul_nn (3771169041/5000000000) (7542346581/10000000000) pt0.1 hd2.1 (by norm_num)) (imul_px (-2464047/2500000000) (2464047/2500000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (6554720563/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (3288685673/5000000000) := sin_encl2 _ (1467/2048) (iadd (6554720563/10000000000) (3288685673/5000000000) (imul_nn (1313208451/2000000000) (3283024827/5000000000) pt0.2 hd2.1 (by norm_num)) (imul_px (-2830423/2500000000) (2830423/2500000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (132437573/250000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (106804301/200000000) := imul_nn (132437573/250000000) (106804301/200000000) hp2 hc2 (by norm_num)
  have hi2 : (921971053/2000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (2325452489/5000000000) := imul_nn (921971053/2000000000) (2325452489/5000000000) hp2 hs2 (by norm_num)
  have hS2 : (382437573/250000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (306804301/200000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (921971053/2000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (2325452489/5000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9603547/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9686333/16777216) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3 : (37121/32768) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (37279/32768) := imul_nn (37121/32768) (37279/32768) hT hL3 (by norm_num)
  have hd3 := dtrig _ (2325/2048) (79/32768) (by norm_num) hx3
  have hc3 : (2098576033/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (4240880557/10000000000) := cos_encl2 _ (2325/2048) (isub (2098576033/5000000000) (4240880557/10000000000) (imul_nn (210950509/500000000) (4219022443/10000000000) pt3.1 hd3.1 (by norm_num)) (imul_px (-10929057/5000000000) (10929057/5000000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (9056215329/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (9076584867/10000000000) := sin_encl2 _ (2325/2048) (iadd (9056215329/10000000000) (9076584867/10000000000) (imul_nn (9066386923/10000000000) (9066413273/10000000000) pt3.2 hd3.1 (by norm_num)) (imul_px (-5085797/5000000000) (5085797/5000000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (600629257/2500000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (1224237123/5000000000) := imul_nn (600629257/2500000000) (1224237123/5000000000) hp3 hc3 (by norm_num)
  have hi3 : (5183922621/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (2620185123/5000000000) := imul_nn (5183922621/10000000000) (2620185123/5000000000) hp3 hs3 (by norm_num)
  have hS3 : (4425004987/2500000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (1111793081/625000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (4896888943/5000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (1236409403/1250000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (2074561/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (4194305/8388608) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4 : (1499061/1048576) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1505355/1048576) := imul_nn (1499061/1048576) (1505355/1048576) hT hL4 (by norm_num)
  have hd4 := dtrig _ (1467/1024) (3147/1048576) (by norm_num) hx4
  have hc4 : (336916529/2500000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (1407124459/10000000000) := cos_encl2 _ (1467/1024) (isub (336916529/2500000000) (1407124459/10000000000) (imul_nn (275478437/2000000000) (137739839/1000000000) pt6.1 hd4.1 (by norm_num)) (imul_px (-29726069/10000000000) (29726069/10000000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (1980101191/2000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (4954409149/5000000000) := sin_encl2 _ (1467/1024) (iadd (1980101191/2000000000) (4954409149/5000000000) (imul_nn (4952319911/5000000000) (9904684431/10000000000) pt6.2 hd4.1 (by norm_num)) (imul_px (-4133867/10000000000) (4133867/10000000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (333287187/5000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (351781199/5000000000) := imul_nn (333287187/5000000000) (351781199/5000000000) hp4 hc4 (by norm_num)
  have hi4 : (2448463861/5000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (4954410331/10000000000) := imul_nn (2448463861/5000000000) (4954410331/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (9183297161/5000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (9246125847/5000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (1836338201/1250000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (2969137111/2000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (7409247/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3751501/8388608) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5 : (217517/131072) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (218451/131072) := imul_nn (217517/131072) (218451/131072) hT hL5 (by norm_num)
  have hd5 := dtrig _ (1703/1024) (467/131072) (by norm_num) hx5
  have hc5 : (-239266051/2500000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-886103059/10000000000) := cos_encl2 _ (1703/1024) (isub (-239266051/2500000000) (-886103059/10000000000) (imul_py (-921586557/10000000000) (-460790353/5000000000) pt9.1 hd5.1 (by norm_num)) (imul_px (-35477647/10000000000) (35477647/10000000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (311065519/312500000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (1245090863/1250000000) := sin_encl2 _ (1703/1024) (iadd (311065519/312500000) (1245090863/1250000000) (imul_nn (4978690077/5000000000) (4978721679/5000000000) pt9.2 hd5.1 (by norm_num)) (imul_nx (-1641773/5000000000) (1641773/5000000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-42801229/1000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-391325737/10000000000) := imul_px (-42801229/1000000000) (-391325737/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (1098995811/2500000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (4454574221/10000000000) := imul_nn (1098995811/2500000000) (4454574221/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (1121161377/625000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (18100925957/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (4771672213/2500000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (301566559/156250000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (3377029/8388608) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (856159/2097152) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6 : (968713/524288) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (972791/524288) := imul_nn (968713/524288) (972791/524288) hT hL6 (by norm_num)
  have hd6 := dtrig _ (237/128) (2039/524288) (by norm_num) hx6
  have hc6 : (-2808287031/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-136676503/500000000) := cos_encl2 _ (237/128) (isub (-2808287031/10000000000) (-136676503/500000000) (imul_py (-173182439/625000000) (-2770898067/10000000000) pt12.1 hd6.1 (by norm_num)) (imul_px (-37368007/10000000000) (37368007/10000000000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (4798792599/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (9619210537/10000000000) := sin_encl2 _ (237/128) (iadd (4798792599/5000000000) (9619210537/10000000000) (imul_nn (1921672307/2000000000) (48042171/50000000) pt12.2 hd6.1 (by norm_num)) (imul_nx (-10776337/10000000000) (10776337/10000000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-1146478757/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-1100446019/10000000000) := imul_px (-1146478757/10000000000) (-1100446019/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (3863730853/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (3927027547/10000000000) := imul_nn (3863730853/10000000000) (3927027547/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (671684131/400000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (8500239969/5000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (4590083941/2000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (23227287323/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (6245517/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (3170597/8388608) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7 : (1051933/524288) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (1056483/524288) := imul_nn (1051933/524288) (1056483/524288) hT hL7 (by norm_num)
  have hd7 := dtrig _ (2059/1024) (2275/524288) (by norm_num) hx7
  have hc7 : (-537270621/1250000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-4219604573/10000000000) := cos_encl2 _ (2059/1024) (isub (-537270621/1250000000) (-4219604573/10000000000) (imul_py (-4258904819/10000000000) (-2129432361/5000000000) pt15.1 hd7.1 (by norm_num)) (imul_px (-39260149/10000000000) (39260149/10000000000) pt15.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (9029181721/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (4533113769/5000000000) := sin_encl2 _ (2059/1024) (iadd (9029181721/10000000000) (4533113769/5000000000) (imul_nn (9047662039/10000000000) (452387361/500000000) pt15.2 hd7.1 (by norm_num)) (imul_nx (-9240159/5000000000) (9240159/5000000000) pt15.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-1624554271/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-1570797687/10000000000) := imul_px (-1624554271/10000000000) (-1570797687/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (84030491/250000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (3426713209/10000000000) := imul_nn (84030491/250000000) (3426713209/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (3791887251/2500000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (15429682251/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (5262327869/2000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (6663500133/2500000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (2918027/8388608) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (1482911/4194304) := rpow_mid 8 (by norm_num) rp19 rp20 h1 h2
  have hx8 : (2248591/1048576) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (2258033/1048576) := imul_nn (2248591/1048576) (2258033/1048576) hT hL8 (by norm_num)
  have hd8 := dtrig _ (4401/2048) (4721/1048576) (by norm_num) hx8
  have hc8 : (-5502289491/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-339176367/625000000) := cos_encl2 _ (4401/2048) (isub (-5502289491/10000000000) (-339176367/625000000) (imul_py (-43716667/80000000) (-1366131997/2500000000) pt18.1 hd8.1 (by norm_num)) (imul_px (-9426529/2500000000) (9426529/2500000000) pt18.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8 : (4175087419/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (1049933259/1250000000) := sin_encl2 _ (4401/2048) (iadd (4175087419/5000000000) (1049933259/1250000000) (imul_nn (8374778013/10000000000) (8374862897/10000000000) pt18.2 hd8.1 (by norm_num)) (imul_nx (-984127/400000000) (984127/400000000) pt18.1 hd8.2 (by norm_num)) (by norm_num))
  have hr8 : (-1945353893/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-377550429/2000000000) := imul_px (-1945353893/10000000000) (-377550429/2000000000) hp8 hc8 (by norm_num)
  have hi8 : (726164449/2500000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (296966091/1000000000) := imul_nn (726164449/2500000000) (296966091/1000000000) hp8 hs8 (by norm_num)
  have hS8 : (13222195111/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (6770965053/5000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (29216297141/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (14811830721/5000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (687153/2097152) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (699051/2097152) := rpow_mid 9 (by norm_num) rp22 rp23 h1 h2
  have hx9 : (37121/16384) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (37279/16384) := imul_nn (37121/16384) (37279/16384) hT hL9 (by norm_num)
  have hd9 := dtrig _ (2325/1024) (79/16384) (by norm_num) hx9
  have hc9 : (-3238428937/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-6403007113/10000000000) := cos_encl2 _ (2325/1024) (isub (-3238428937/5000000000) (-6403007113/10000000000) (imul_py (-3219984963/5000000000) (-6439895061/10000000000) pt21.1 hd9.1 (by norm_num)) (imul_px (-9221987/2500000000) (9221987/2500000000) pt21.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9 : (7619139179/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (7681332317/10000000000) := sin_encl2 _ (2325/1024) (iadd (7619139179/10000000000) (7681332317/10000000000) (imul_nn (7650191281/10000000000) (1530056043/2000000000) pt21.2 hd9.1 (by norm_num)) (imul_nx (-15526051/5000000000) (15526051/5000000000) pt21.1 hd9.2 (by norm_num)) (by norm_num))
  have hr9 : (-431790731/2000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-2098009847/10000000000) := imul_px (-431790731/2000000000) (-2098009847/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (2496487781/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (2560445327/10000000000) := imul_nn (2496487781/10000000000) (2560445327/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (691452591/625000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (11443920259/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (15856392461/5000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (32184106769/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (5210833/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (331589/1048576) := rpow_mid 10 (by norm_num) rp25 rp26 h1 h2
  have hx10 : (1244845/524288) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (1250131/524288) := imul_nn (1244845/524288) (1250131/524288) hT hL10 (by norm_num)
  have hd10 := dtrig _ (4873/2048) (2643/524288) (by norm_num) hx10
  have hc10 : (-3634004441/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (-3599148877/5000000000) := cos_encl2 _ (4873/2048) (isub (-3634004441/5000000000) (-3599148877/5000000000) (imul_py (-7233199273/10000000000) (-7233107363/10000000000) pt24.1 hd10.1 (by norm_num)) (imul_px (-34809609/10000000000) (34809609/10000000000) pt24.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10 : (6868579393/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (3470797011/5000000000) := sin_encl2 _ (4873/2048) (iadd (6868579393/10000000000) (3470797011/5000000000) (imul_nn (6905042837/10000000000) (3452565289/5000000000) pt24.2 hd10.1 (by norm_num)) (imul_nx (-9115861/2500000000) (9115861/2500000000) pt24.1 hd10.2 (by norm_num)) (by norm_num))
  have hr10 : (-28729341/125000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (-2235718219/10000000000) := imul_px (-28729341/125000000) (-2235718219/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (2133311043/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (219512579/1000000000) := imul_nn (2133311043/10000000000) (219512579/1000000000) hp10 hs10 (by norm_num)
  have hS10 : (273902943/312500000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (230205051/250000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (6769219193/2000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (34379232559/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1241159/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (5058523/16777216) := rpow_mid 11 (by norm_num) rp28 rp29 h1 h2
  have hx11 : (2592949/1048576) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (2603851/1048576) := imul_nn (2592949/1048576) (2603851/1048576) hT hL11 (by norm_num)
  have hd11 := dtrig _ (5075/2048) (5451/1048576) (by norm_num) hx11
  have hc11 : (-3955015801/5000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-3922943611/5000000000) := cos_encl2 _ (5075/2048) (isub (-3955015801/5000000000) (-3922943611/5000000000) (imul_py (-7878012637/10000000000) (-7877906187/10000000000) pt27.1 hd11.1 (by norm_num)) (imul_px (-6403793/2000000000) (6403793/2000000000) pt27.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11 : (382391141/625000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (1550062211/2500000000) := sin_encl2 _ (5075/2048) (iadd (382391141/625000000) (1550062211/2500000000) (imul_nn (6159211937/10000000000) (6159295163/10000000000) pt27.2 hd11.1 (by norm_num)) (imul_nx (-40953681/10000000000) (40953681/10000000000) pt27.1 hd11.2 (by norm_num)) (by norm_num))
  have hr11 : (-2384965229/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-1160859291/5000000000) := imul_px (-2384965229/10000000000) (-1160859291/5000000000) hp11 hc11 (by norm_num)
  have hi11 : (905243313/5000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (934723061/5000000000) := imul_nn (905243313/5000000000) (934723061/5000000000) hp11 hs11 (by norm_num)
  have hS11 : (6379928947/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (3443241729/5000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (35656582591/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (36248678681/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (4750047/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (151349/524288) := rpow_mid 12 (by norm_num) rp31 rp32 h1 h2
  have hx12 : (2686981/1048576) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (2698235/1048576) := imul_nn (2686981/1048576) (2698235/1048576) hT hL12 (by norm_num)
  have hd12 := dtrig _ (5259/2048) (5627/1048576) (by norm_num) hx12
  have hc12 : (-1685599023/2000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-1673924297/2000000000) := cos_encl2 _ (5259/2048) (isub (-1685599023/2000000000) (-1673924297/2000000000) (imul_py (-8398868767/10000000000) (-8398747833/10000000000) pt30.1 hd12.1 (by norm_num)) (imul_px (-7281587/2500000000) (7281587/2500000000) pt30.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12 : (67280821/125000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (2736342979/5000000000) := sin_encl2 _ (5259/2048) (iadd (67280821/125000000) (2736342979/5000000000) (imul_nn (5427536743/10000000000) (1085522979/2000000000) pt30.2 hd12.1 (by norm_num)) (imul_nx (-45071063/10000000000) (45071063/10000000000) pt30.1 hd12.2 (by norm_num)) (by norm_num))
  have hr12 : (-304119261/1250000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-473929589/2000000000) := imul_px (-304119261/1250000000) (-473929589/2000000000) hp12 hc12 (by norm_num)
  have hi12 : (190488733/1250000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (789914653/5000000000) := imul_nn (190488733/1250000000) (789914653/5000000000) hp12 hs12 (by norm_num)
  have hS12 : (3946974859/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (4516835513/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (7436098491/2000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (37828507987/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have e1 := imul_py (-2258417757/10000000000) (-242831461/1250000000) hM hS12 (by norm_num)
  have e2 := imul_nn (9585595711/2500000000) (2448324577/625000000) hT hI12 (by norm_num)
  have e3 := icmul (-912357783/312500000) (-1421788767/500000000) (((12:ℕ)):ℝ) (by positivity) hr12 (by norm_num)
  have hPR : (6888516031/10000000000) ≤ PRe 12 σ t ∧ PRe 12 σ t ≤ (2198691551/2500000000) := iadd (6888516031/10000000000) (2198691551/2500000000) (iadd (36083965087/10000000000) (4653817693/1250000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (4070317823/10000000000) (4677394901/10000000000) hT hS12 (by norm_num)
  have f2 := imul_py (-9457126997/5000000000) (-1829977363/1000000000) hM hI12 (by norm_num)
  have f3 := icmul (571466199/312500000) (2369743959/1250000000) (((12:ℕ)):ℝ) (by positivity) hi12 (by norm_num)
  have hPI : (3412139781/10000000000) ≤ PIm 12 σ t ∧ PIm 12 σ t ≤ (5304730527/10000000000) := isub (3412139781/10000000000) (5304730527/10000000000) (isub (22370091453/10000000000) (4718329779/2000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (6888516031/10000000000)^2 ≤ PRe 12 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (3412139781/10000000000)^2 ≤ PIm 12 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 12 σ t (1/2) (65/128) (2651/2560) (151349/524288) (6888516031/10000000000) (3412139781/10000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp12.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx1 (σ t : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (65/128)) (h3 : (2651/2560) ≤ t) (h4 : t ≤ (1331/1280)) : ZC σ t := by
  refine ⟨13, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (2651/2560) ≤ t ∧ t ≤ (1331/1280) := ⟨h3, h4⟩
  have hM : (-1/2) ≤ σ - 1 ∧ σ - 1 ≤ (-63/128) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2949803/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5931643/8388608) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2 : (752575/1048576) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (755777/1048576) := imul_nn (752575/1048576) (755777/1048576) hT hL2 (by norm_num)
  have hd2 := dtrig _ (1473/2048) (1601/1048576) (by norm_num) hx2
  have hc2 : (7513010043/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (7533136721/10000000000) := cos_encl2 _ (1473/2048) (isub (7513010043/10000000000) (7533136721/10000000000) (imul_nn (7523068997/10000000000) (7523077767/10000000000) pt33.1 hd2.1 (by norm_num)) (imul_px (-5029477/5000000000) (5029477/5000000000) pt33.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (6576624001/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (1649901161/2500000000) := sin_encl2 _ (1473/2048) (iadd (6576624001/10000000000) (1649901161/2500000000) (imul_nn (3294055241/5000000000) (6588118163/10000000000) pt33.2 hd2.1 (by norm_num)) (imul_px (-11486481/10000000000) (11486481/10000000000) pt33.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (1320952151/2500000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (1065346663/2000000000) := imul_nn (1320952151/2500000000) (1065346663/2000000000) hp2 hc2 (by norm_num)
  have hi2 : (4625259687/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (2333313149/5000000000) := imul_nn (4625259687/10000000000) (2333313149/5000000000) hp2 hs2 (by norm_num)
  have hS2 : (3820952151/2500000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (3065346663/2000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (4625259687/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (2333313149/5000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9603547/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9686333/16777216) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3 : (1192927/1048576) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (1198113/1048576) := imul_nn (1192927/1048576) (1198113/1048576) hT hL3 (by norm_num)
  have hd3 := dtrig _ (2335/2048) (2593/1048576) (by norm_num) hx3
  have hc3 : (2076109579/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (2098586767/5000000000) := cos_encl2 _ (2335/2048) (isub (2076109579/5000000000) (2098586767/5000000000) (imul_nn (4174689963/10000000000) (4174702729/10000000000) pt34.1 hd3.1 (by norm_num)) (imul_px (-4494161/2000000000) (4494161/2000000000) pt34.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (9076554493/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (1137153667/1250000000) := sin_encl2 _ (2335/2048) (iadd (9076554493/10000000000) (1137153667/1250000000) (imul_nn (4543439011/5000000000) (9086905807/10000000000) pt34.2 hd3.1 (by norm_num)) (imul_px (-10323529/10000000000) (10323529/10000000000) pt34.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (297099589/1250000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (2423239977/10000000000) := imul_nn (297099589/1250000000) (2423239977/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (1298891271/2500000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (5252289339/10000000000) := imul_nn (1298891271/2500000000) (5252289339/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (4415151329/2500000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (4437493323/2500000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (9820824771/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (9918915637/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (2074561/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (4194305/8388608) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4 : (752575/524288) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (755777/524288) := imul_nn (752575/524288) (755777/524288) hT hL4 (by norm_num)
  have hd4 := dtrig _ (1473/1024) (1601/524288) (by norm_num) hx4
  have hc4 : (322265987/2500000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (1349609533/10000000000) := cos_encl2 _ (1473/1024) (isub (322265987/2500000000) (1349609533/10000000000) (imul_nn (41229177/312500000) (1319339817/10000000000) pt35.1 hd4.1 (by norm_num)) (imul_px (-7567429/2500000000) (7567429/2500000000) pt35.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (9908510013/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (9916613877/10000000000) := sin_encl2 _ (1473/1024) (iadd (9908510013/10000000000) (9916613877/10000000000) (imul_nn (2478134709/2500000000) (4956292527/5000000000) pt35.2 hd4.1 (by norm_num)) (imul_px (-4028823/10000000000) (4028823/10000000000) pt35.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (9962327/156250000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (10543827/156250000) := imul_nn (9962327/156250000) (10543827/156250000) hp4 hc4 (by norm_num)
  have hi4 : (61261083/125000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (4958308121/10000000000) := imul_nn (61261083/125000000) (4958308121/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (4574548561/2500000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (921238911/500000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (14721711411/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (7438611879/5000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (7409247/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3751501/8388608) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5 : (1747221/1048576) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1754859/1048576) := imul_nn (1747221/1048576) (1754859/1048576) hT hL5 (by norm_num)
  have hd5 := dtrig _ (855/512) (3819/1048576) (by norm_num) hx5
  have hc5 : (-1025874991/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-476692177/5000000000) := cos_encl2 _ (855/512) (isub (-1025874991/10000000000) (-476692177/5000000000) (imul_py (-197926591/2000000000) (-98962639/1000000000) pt36.1 hd5.1 (by norm_num)) (imul_px (-9060509/2500000000) (9060509/2500000000) pt36.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (9947240519/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (9954515169/10000000000) := sin_encl2 _ (855/512) (iadd (9947240519/10000000000) (9954515169/10000000000) (imul_nn (2487711211/2500000000) (2487727711/2500000000) pt36.2 hd5.1 (by norm_num)) (imul_nx (-144173/400000000) (144173/400000000) pt36.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-229392711/5000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-3368311/80000000) := imul_px (-229392711/5000000000) (-3368311/80000000) hp5 hc5 (by norm_num)
  have hi5 : (219647771/500000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (4451796247/10000000000) := imul_nn (219647771/500000000) (4451796247/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (8919704411/5000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (3600747869/2000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (19114666831/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (3865804001/2000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (3377029/8388608) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (856159/2097152) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6 : (1945581/1048576) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (1953811/1048576) := imul_nn (1945581/1048576) (1953811/1048576) hT hL6 (by norm_num)
  have hd6 := dtrig _ (119/64) (4115/1048576) (by norm_num) hx6
  have hc6 : (-2883520537/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-2808256729/10000000000) := cos_encl2 _ (119/64) (isub (-2883520537/10000000000) (-2808256729/10000000000) (imul_py (-2845899591/10000000000) (-113835107/400000000) pt37.1 hd6.1 (by norm_num)) (imul_px (-18810473/5000000000) (18810473/5000000000) pt37.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (9575251207/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (4798830877/5000000000) := sin_encl2 _ (119/64) (iadd (9575251207/10000000000) (4798830877/5000000000) (imul_nn (958641957/1000000000) (9586493391/10000000000) pt37.2 hd6.1 (by norm_num)) (imul_nx (-11168363/10000000000) (11168363/10000000000) pt37.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-1177192717/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-70658061/625000000) := imul_px (-1177192717/10000000000) (-70658061/625000000) hp6 hc6 (by norm_num)
  have hi6 : (1927369893/5000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (3918230291/10000000000) := imul_nn (1927369893/5000000000) (3918230291/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (3332443221/2000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (16873210369/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (22969406617/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (2905906287/1250000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (6245517/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (3170597/8388608) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7 : (1056253/524288) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (1060867/524288) := imul_nn (1056253/524288) (1060867/524288) hT hL7 (by norm_num)
  have hd7 := dtrig _ (4135/2048) (2307/524288) (by norm_num) hx7
  have hc7 : (-4373516053/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-4294163193/10000000000) := cos_encl2 _ (4135/2048) (isub (-4373516053/10000000000) (-4294163193/10000000000) (imul_py (-2166930301/5000000000) (-1083454661/2500000000) pt38.1 hd7.1 (by norm_num)) (imul_px (-39655451/10000000000) (39655451/10000000000) pt38.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (2248231587/2500000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (9031153767/10000000000) := sin_encl2 _ (4135/2048) (iadd (2248231587/2500000000) (9031153767/10000000000) (imul_nn (9011996433/10000000000) (4506041841/5000000000) pt38.2 hd7.1 (by norm_num)) (imul_nx (-3814017/2000000000) (3814017/2000000000) pt38.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-330606863/2000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-319710603/2000000000) := imul_px (-330606863/2000000000) (-319710603/2000000000) hp7 hc7 (by norm_num)
  have hi7 : (3347723149/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (853364141/2500000000) := imul_nn (3347723149/10000000000) (853364141/2500000000) hp7 hs7 (by norm_num)
  have hS7 : (1500918179/1000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (7637328677/5000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (13158564883/5000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (1333035343/500000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (2918027/8388608) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (1482911/4194304) := rpow_mid 8 (by norm_num) rp19 rp20 h1 h2
  have hx8 : (1128863/524288) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (1133665/524288) := imul_nn (1128863/524288) (1133665/524288) hT hL8 (by norm_num)
  have hd8 := dtrig _ (4419/2048) (2401/524288) (by norm_num) hx8
  have hc8 : (-2788055093/5000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-5499788859/10000000000) := cos_encl2 _ (4419/2048) (isub (-2788055093/5000000000) (-5499788859/10000000000) (imul_py (-5537978559/10000000000) (-2768960243/5000000000) pt39.1 hd8.1 (by norm_num)) (imul_px (-38131627/10000000000) (38131627/10000000000) pt39.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8 : (8301062753/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (8351872901/10000000000) := sin_encl2 _ (4419/2048) (iadd (8301062753/10000000000) (8351872901/10000000000) (imul_nn (832642417/1000000000) (2081627871/2500000000) pt39.2 hd8.1 (by norm_num)) (imul_nx (-25361417/10000000000) (25361417/10000000000) pt39.1 hd8.2 (by norm_num)) (by norm_num))
  have hr8 : (-98572673/500000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-1913134143/10000000000) := imul_px (-98572673/500000000) (-1913134143/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (2887573867/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (23069017/78125000) := imul_nn (2887573867/10000000000) (23069017/78125000) hp8 hs8 (by norm_num)
  have hS8 : (1303772833/1000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (13361523211/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (29204703633/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (7403385259/2500000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (687153/2097152) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (699051/2097152) := rpow_mid 9 (by norm_num) rp22 rp23 h1 h2
  have hx9 : (2385855/1048576) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (2396225/1048576) := imul_nn (2385855/1048576) (2396225/1048576) hT hL9 (by norm_num)
  have hd9 := dtrig _ (2335/1024) (5185/1048576) (by norm_num) hx9
  have hc9 : (-1637971941/2500000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-6476775447/10000000000) := cos_encl2 _ (2335/1024) (isub (-1637971941/2500000000) (-6476775447/10000000000) (imul_py (-6514371427/10000000000) (-814286473/1250000000) pt40.1 hd9.1 (by norm_num)) (imul_px (-37516337/10000000000) (37516337/10000000000) pt40.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9 : (7554721063/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (3809619183/5000000000) := sin_encl2 _ (2335/1024) (iadd (7554721063/10000000000) (3809619183/5000000000) (imul_nn (948366667/1250000000) (7587026093/10000000000) pt40.2 hd9.1 (by norm_num)) (imul_nx (-32212273/10000000000) (32212273/10000000000) pt40.1 hd9.2 (by norm_num)) (by norm_num))
  have hr9 : (-218396363/1000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-424436157/2000000000) := imul_px (-218396363/1000000000) (-424436157/2000000000) hp9 hc9 (by norm_num)
  have hi9 : (309422567/1250000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (1269873667/5000000000) := imul_nn (309422567/1250000000) (1269873667/5000000000) hp9 hs9 (by norm_num)
  have hS9 : (108537647/100000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (5619671213/5000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (31680084169/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (3215328837/1000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (5210833/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (331589/1048576) := rpow_mid 10 (by norm_num) rp25 rp26 h1 h2
  have hx10 : (624949/262144) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (627659/262144) := imul_nn (624949/262144) (627659/262144) hT hL10 (by norm_num)
  have hd10 := dtrig _ (4893/2048) (1355/262144) (by norm_num) hx10
  have hc10 : (-1467122287/2000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (-1816215867/2500000000) := cos_encl2 _ (4893/2048) (isub (-1467122287/2000000000) (-1816215867/2500000000) (imul_py (-3650143107/5000000000) (-7300188689/10000000000) pt41.1 hd10.1 (by norm_num)) (imul_px (-35325221/10000000000) (35325221/10000000000) pt41.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10 : (6796339873/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (6871900287/10000000000) := sin_encl2 _ (4893/2048) (iadd (6796339873/10000000000) (6871900287/10000000000) (imul_nn (6834074431/10000000000) (6834165729/10000000000) pt41.2 hd10.1 (by norm_num)) (imul_nx (-18867279/5000000000) (18867279/5000000000) pt41.1 hd10.2 (by norm_num)) (by norm_num))
  have hr10 : (-1159862547/5000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (-1128196427/5000000000) := imul_px (-1159862547/5000000000) (-1128196427/5000000000) hp10 hc10 (by norm_num)
  have hi10 : (2110874181/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (1086543343/5000000000) := imul_nn (2110874181/10000000000) (1086543343/5000000000) hp10 hs10 (by norm_num)
  have hS10 : (4267019803/5000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (2245737393/2500000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (675819167/200000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (2145398441/625000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1241159/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (5058523/16777216) := rpow_mid 11 (by norm_num) rp28 rp29 h1 h2
  have hx11 : (1301873/524288) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (1307279/524288) := imul_nn (1301873/524288) (1307279/524288) hT hL11 (by norm_num)
  have hd11 := dtrig _ (637/256) (2703/524288) (by norm_num) hx11
  have hc11 : (-7972090717/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-1977328043/2500000000) := cos_encl2 _ (637/256) (isub (-7972090717/10000000000) (-1977328043/2500000000) (imul_py (-7940754211/10000000000) (-3970324339/5000000000) pt42.1 hd11.1 (by norm_num)) (imul_px (-15668253/5000000000) (15668253/5000000000) pt42.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11 : (1207434507/2000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (6119131439/10000000000) := sin_encl2 _ (637/256) (iadd (1207434507/2000000000) (6119131439/10000000000) (imul_nn (6078111597/10000000000) (6078192377/10000000000) pt42.2 hd11.1 (by norm_num)) (imul_nx (-20469531/5000000000) (20469531/5000000000) pt42.1 hd11.2 (by norm_num)) (by norm_num))
  have hr11 : (-600919191/2500000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-2340487/10000000) := imul_px (-600919191/2500000000) (-2340487/10000000) hp11 hc11 (by norm_num)
  have hi11 : (357298423/2000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (922494147/5000000000) := imul_nn (357298423/2000000000) (922494147/5000000000) hp11 hs11 (by norm_num)
  have hS11 : (3065181421/5000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (1660615643/2500000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (7115490093/2000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (723427267/200000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (4750047/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (151349/524288) := rpow_mid 12 (by norm_num) rp31 rp32 h1 h2
  have hx12 : (1349117/524288) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (1354755/524288) := imul_nn (1349117/524288) (1354755/524288) hT hL12 (by norm_num)
  have hd12 := dtrig _ (5281/2048) (2819/524288) (by norm_num) hx12
  have hc12 : (-4242692009/5000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-263370899/312500000) := cos_encl2 _ (5281/2048) (isub (-4242692009/5000000000) (-263370899/312500000) (imul_py (-1691337503/2000000000) (-8456565271/10000000000) pt43.1 hd12.1 (by norm_num)) (imul_px (-28696503/10000000000) (28696503/10000000000) pt43.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12 : (105830681/200000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (5382551303/10000000000) := sin_encl2 _ (5281/2048) (iadd (105830681/200000000) (5382551303/10000000000) (imul_nn (2668502051/5000000000) (5337081251/10000000000) pt43.2 hd12.1 (by norm_num)) (imul_nx (-11367513/2500000000) (11367513/2500000000) pt43.1 hd12.2 (by norm_num)) (by norm_num))
  have hr12 : (-2449520847/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-2386139199/10000000000) := imul_px (-2449520847/10000000000) (-2386139199/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (749082429/5000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (1553809657/10000000000) := imul_nn (749082429/5000000000) (1553809657/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (736168399/2000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (4256323373/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (37075615323/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (37725173007/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (4560845/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (4653165/16777216) := rpow_mid 13 (by norm_num) rp45 rp46 h1 h2
  have hx13 : (1392559/524288) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (1398353/524288) := imul_nn (1392559/524288) (1398353/524288) hT hL13 (by norm_num)
  have hd13 := dtrig _ (5451/2048) (2897/524288) (by norm_num) hx13
  have hc13 : (-8895595181/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-2211107629/2500000000) := cos_encl2 _ (5451/2048) (isub (-8895595181/10000000000) (-2211107629/2500000000) (imul_py (-1774016111/2000000000) (-4434972571/5000000000) pt44.1 hd13.1 (by norm_num)) (imul_px (-12757313/5000000000) (12757313/5000000000) pt44.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13 : (2284228289/5000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (4666551911/10000000000) := sin_encl2 _ (5451/2048) (iadd (2284228289/5000000000) (4666551911/10000000000) (imul_nn (2308734499/5000000000) (4617539491/10000000000) pt44.2 hd13.1 (by norm_num)) (imul_nx (-2450621/500000000) (2450621/500000000) pt44.1 hd13.2 (by norm_num)) (by norm_num))
  have hr13 : (-3854993/15625000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-601084183/2500000000) := imul_px (-3854993/15625000) (-601084183/2500000000) hp13 hc13 (by norm_num)
  have hi13 : (124192371/1000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (51770773/400000000) := imul_nn (124192371/1000000000) (51770773/400000000) hp13 hs13 (by norm_num)
  have hS13 : (48545859/400000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (1851986641/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (38317539033/10000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (9754860583/2500000000) := SI_step 12 hI12 hi13 (by norm_num)
  have e1 := imul_py (-925993321/10000000000) (-74667703/1250000000) hM hS13 (by norm_num)
  have e2 := imul_nn (39679607803/10000000000) (20287061619/5000000000) hT hI13 (by norm_num)
  have e3 := icmul (-50114909/15625000) (-7814094379/2500000000) (((13:ℕ)):ℝ) (by positivity) hr13 (by norm_num)
  have hPR : (3340036361/5000000000) ≤ PRe 13 σ t ∧ PRe 13 σ t ≤ (4360202049/5000000000) := iadd (3340036361/5000000000) (4360202049/5000000000) (iadd (19376807241/5000000000) (19988390807/5000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (628393907/5000000000) (962888367/5000000000) hT hS13 (by norm_num)
  have f2 := imul_py (-9754860583/5000000000) (-9429706871/5000000000) hM hI13 (by norm_num)
  have f3 := icmul (1614500823/1000000000) (673020049/400000000) (((13:ℕ)):ℝ) (by positivity) hi13 (by norm_num)
  have hPI : (3290700331/10000000000) ≤ PIm 13 σ t ∧ PIm 13 σ t ≤ (529048967/1000000000) := isub (3290700331/10000000000) (529048967/1000000000) (isub (5029050389/2500000000) (214354979/100000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (3340036361/5000000000)^2 ≤ PRe 13 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (3290700331/10000000000)^2 ≤ PIm 13 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 13 σ t (1/2) (65/128) (1331/1280) (4653165/16777216) (3340036361/5000000000) (3290700331/10000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp13.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx2 (σ t : ℝ) (h1 : (65/128) ≤ σ) (h2 : σ ≤ (33/64)) (h3 : (33/32) ≤ t) (h4 : t ≤ (1331/1280)) : ZC σ t := by
  refine ⟨19, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (33/32) ≤ t ∧ t ≤ (1331/1280) := ⟨h3, h4⟩
  have hM : (-63/128) ≤ σ - 1 ∧ σ - 1 ≤ (-31/64) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (5867745/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11799217/16777216) := rpow_mid 2 (by norm_num) rp48 rp49 h1 h2
  have hx2 : (749503/1048576) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (755777/1048576) := imul_nn (749503/1048576) (755777/1048576) hT hL2 (by norm_num)
  have hd2 := dtrig _ (735/1024) (3137/1048576) (by norm_num) hx2
  have hc2 : (7513010017/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (472024799/625000000) := cos_encl2 _ (735/1024) (isub (7513010017/10000000000) (472024799/625000000) (imul_nn (1506537309/2000000000) (58849377/78125000) pt47.1 hd2.1 (by norm_num)) (imul_px (-1229783/625000000) (1229783/625000000) pt47.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (655452607/1000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (3299813213/5000000000) := sin_encl2 _ (735/1024) (iadd (655452607/1000000000) (3299813213/5000000000) (imul_nn (6577061531/10000000000) (1315418193/2000000000) pt47.2 hd2.1 (by norm_num)) (imul_px (-22535461/10000000000) (22535461/10000000000) pt47.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (2627636609/5000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (5311511071/10000000000) := imul_nn (2627636609/5000000000) (5311511071/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (4584823557/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (4641438981/10000000000) := imul_nn (4584823557/10000000000) (4641438981/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (7627636609/5000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (15311511071/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (4584823557/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (4641438981/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9521473/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (300111/524288) := rpow_mid 3 (by norm_num) rp51 rp52 h1 h2
  have hx3 : (1187977/1048576) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (1197943/1048576) := imul_nn (1187977/1048576) (1197943/1048576) hT hL3 (by norm_num)
  have hd3 := dtrig _ (1165/1024) (4983/1048576) (by norm_num) hx3
  have hc3 : (1038423461/2500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (4240008953/10000000000) := cos_encl2 _ (1165/1024) (isub (1038423461/2500000000) (4240008953/10000000000) (imul_nn (4196827703/10000000000) (2098437547/5000000000) pt50.1 hd3.1 (by norm_num)) (imul_px (-43133859/10000000000) (43133859/10000000000) pt50.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (226415997/250000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (9096630809/10000000000) := sin_encl2 _ (1165/1024) (iadd (226415997/250000000) (9096630809/10000000000) (imul_nn (9076584099/10000000000) (907668659/1000000000) pt50.2 hd3.1 (by norm_num)) (imul_px (-19944219/10000000000) (19944219/10000000000) pt50.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (2357321011/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (2427050261/10000000000) := imul_nn (2357321011/10000000000) (2427050261/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (1027972127/2000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (5207059801/10000000000) := imul_nn (1027972127/2000000000) (5207059801/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (17612594229/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (4434640333/2500000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (303896381/312500000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (4924249391/5000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (8208855/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (8298249/16777216) := rpow_mid 4 (by norm_num) rp54 rp55 h1 h2
  have hx4 : (749503/524288) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (755777/524288) := imul_nn (749503/524288) (755777/524288) hT hL4 (by norm_num)
  have hd4 := dtrig _ (735/512) (3137/524288) (by norm_num) hx4
  have hc4 : (1289063641/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (1407662001/10000000000) := cos_encl2 _ (735/512) (isub (1289063641/10000000000) (1407662001/10000000000) (imul_nn (42135961/312500000) (134837489/1000000000) pt53.1 hd4.1 (by norm_num)) (imul_px (-59287111/10000000000) (59287111/10000000000) pt53.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (4950216047/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (9916745069/10000000000) := sin_encl2 _ (735/512) (iadd (4950216047/5000000000) (9916745069/10000000000) (imul_nn (9908499897/10000000000) (4954338633/5000000000) pt53.2 hd4.1 (by norm_num)) (imul_px (-8067803/10000000000) (8067803/10000000000) pt53.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (315360323/5000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (87031199/1250000000) := imul_nn (315360323/5000000000) (87031199/1250000000) hp4 hc4 (by norm_num)
  have hi4 : (4844141691/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (490496277/1000000000) := imul_nn (4844141691/10000000000) (490496277/1000000000) hp4 hs4 (by norm_num)
  have hS4 : (145946519/80000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (4608702731/2500000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (14568825883/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (922091347/625000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (1829167/4194304) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (1852313/4194304) := rpow_mid 5 (by norm_num) rp57 rp58 h1 h2
  have hx5 : (1740053/1048576) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1754859/1048576) := imul_nn (1740053/1048576) (1754859/1048576) hT hL5 (by norm_num)
  have hd5 := dtrig _ (3413/2048) (7403/1048576) (by norm_num) hx5
  have hc5 : (-1025892747/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-13833033/156250000) := cos_encl2 _ (3413/2048) (isub (-1025892747/10000000000) (-13833033/156250000) (imul_py (-477807669/5000000000) (-955591521/10000000000) pt56.1 hd5.1 (by norm_num)) (imul_px (-70277409/10000000000) (70277409/10000000000) pt56.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (994724047/1000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (9960981939/10000000000) := sin_encl2 _ (3413/2048) (iadd (994724047/1000000000) (9960981939/10000000000) (imul_nn (9953987163/10000000000) (4977117623/5000000000) pt56.2 hd5.1 (by norm_num)) (imul_nx (-6746693/10000000000) (6746693/10000000000) pt56.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-22653037/500000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-377043/9765625) := imul_px (-22653037/500000000) (-377043/9765625) hp5 hc5 (by norm_num)
  have hi5 : (4338065149/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (549878369/1250000000) := imul_nn (4338065149/10000000000) (549878369/1250000000) hp5 hs5 (by norm_num)
  have hS5 : (3558050827/2000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (4512179723/2500000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (2363361379/1250000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (2394061063/1250000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (6660173/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6754063/16777216) := rpow_mid 6 (by norm_num) rp60 rp61 h1 h2
  have hx6 : (484377/262144) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (488423/262144) := imul_nn (484377/262144) (488423/262144) hT hL6 (by norm_num)
  have hd6 := dtrig _ (475/256) (2023/262144) (by norm_num) hx6
  have hc6 : (-14412481/50000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-68357041/250000000) := cos_encl2 _ (475/256) (isub (-14412481/50000000) (-68357041/250000000) (imul_py (-1404215367/5000000000) (-1404173553/5000000000) pt59.1 hd6.1 (by norm_num)) (imul_px (-37032733/5000000000) (37032733/5000000000) pt59.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (4787789099/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (2404802513/2500000000) := sin_encl2 _ (475/256) (iadd (4787789099/5000000000) (2404802513/2500000000) (imul_nn (9597251231/10000000000) (9597537019/10000000000) pt59.2 hd6.1 (by norm_num)) (imul_nx (-21673033/10000000000) (21673033/10000000000) pt59.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-1160416659/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-542723797/5000000000) := imul_px (-1160416659/10000000000) (-542723797/5000000000) hp6 hc6 (by norm_num)
  have hi6 : (190064333/500000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (968109827/2500000000) := imul_nn (190064333/500000000) (968109827/2500000000) hp6 hs6 (by norm_num)
  have hS6 : (4157459369/2500000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (8481635649/5000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (5677044423/2500000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (5756231953/2500000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (768911/2097152) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (3122761/8388608) := rpow_mid 7 (by norm_num) rp63 rp64 h1 h2
  have hx7 : (1052099/524288) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (1060925/524288) := imul_nn (1052099/524288) (1060925/524288) hT hL7 (by norm_num)
  have hd7 := dtrig _ (4127/2048) (4413/524288) (by norm_num) hx7
  have hc7 : (-4374621967/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-4222474107/10000000000) := cos_encl2 _ (4127/2048) (isub (-4374621967/10000000000) (-4222474107/10000000000) (imul_py (-171944967/400000000) (-4298471899/10000000000) pt62.1 hd7.1 (by norm_num)) (imul_px (-2374931/312500000) (2374931/312500000) pt62.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (4496221053/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (9065126103/10000000000) := sin_encl2 _ (4127/2048) (iadd (4496221053/5000000000) (9065126103/10000000000) (imul_nn (9028624183/10000000000) (4514472013/5000000000) pt62.2 hd7.1 (by norm_num)) (imul_nx (-36182077/10000000000) (36182077/10000000000) pt62.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-1628506049/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-774075219/5000000000) := imul_px (-1628506049/10000000000) (-774075219/5000000000) hp7 hc7 (by norm_num)
  have hi7 : (1648518479/5000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (421825383/1250000000) := imul_nn (1648518479/5000000000) (421825383/1250000000) hp7 hs7 (by norm_num)
  have hS7 : (15001331427/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (770756043/500000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (520104293/200000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (6599882719/2500000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (2871005/8388608) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (5836059/16777216) := rpow_mid 8 (by norm_num) rp66 rp67 h1 h2
  have hx8 : (1124255/524288) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (1133665/524288) := imul_nn (1124255/524288) (1133665/524288) hT hL8 (by norm_num)
  have hd8 := dtrig _ (2205/1024) (4705/524288) (by norm_num) hx8
  have hc8 : (-1394068627/2500000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-339135759/625000000) := cos_encl2 _ (2205/1024) (isub (-1394068627/2500000000) (-339135759/625000000) (imul_py (-687666761/1250000000) (-1375278141/2500000000) pt65.1 hd8.1 (by norm_num)) (imul_px (-3747021/500000000) (3747021/500000000) pt65.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8 : (259408193/312500000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (2100034303/2500000000) := sin_encl2 _ (2205/1024) (iadd (259408193/312500000) (2100034303/2500000000) (imul_nn (8350431563/10000000000) (334030713/400000000) pt65.2 hd8.1 (by norm_num)) (imul_nx (-49369387/10000000000) (49369387/10000000000) pt65.1 hd8.2 (by norm_num)) (by norm_num))
  have hr8 : (-1939741793/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-928554973/5000000000) := imul_px (-1939741793/10000000000) (-928554973/5000000000) hp8 hc8 (by norm_num)
  have hi8 : (3551303/12500000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (2922040009/10000000000) := imul_nn (3551303/12500000) (2922040009/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (6530794817/5000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (6779005457/5000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (576925141/200000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (5864314177/2000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (5403665/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (5497229/16777216) := rpow_mid 9 (by norm_num) rp69 rp70 h1 h2
  have hx9 : (2375955/1048576) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (2395885/1048576) := imul_nn (2375955/1048576) (2395885/1048576) hT hL9 (by norm_num)
  have hd9 := dtrig _ (1165/512) (9965/1048576) (by norm_num) hx9
  have hc9 : (-6549651593/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-1280910339/2000000000) := cos_encl2 _ (1165/512) (isub (-6549651593/10000000000) (-1280910339/2000000000) (imul_py (-6477247891/10000000000) (-6476955397/10000000000) pt68.1 hd9.1 (by norm_num)) (imul_px (-36201851/5000000000) (36201851/5000000000) pt68.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9 : (3778422143/5000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (61442397/80000000) := sin_encl2 _ (1165/512) (iadd (3778422143/5000000000) (61442397/80000000) (imul_nn (1523679987/2000000000) (952342997/1250000000) pt68.2 hd9.1 (by norm_num)) (imul_nx (-61555649/10000000000) (61555649/10000000000) pt68.1 hd9.2 (by norm_num)) (by norm_num))
  have hr9 : (-1073030671/5000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-412560127/2000000000) := imul_px (-1073030671/5000000000) (-412560127/2000000000) hp9 hc9 (by norm_num)
  have hi9 : (9507559/39062500) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (629132477/2500000000) := imul_nn (9507559/39062500) (629132477/2500000000) hp9 hs9 (by norm_num)
  have hS9 : (2728882073/2500000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (11495210279/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (15640096077/5000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (31838100793/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2558967/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (2605419/8388608) := rpow_mid 10 (by norm_num) rp72 rp73 h1 h2
  have hx10 : (622389/262144) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (627659/262144) := imul_nn (622389/262144) (627659/262144) hT hL10 (by norm_num)
  have hd10 := dtrig _ (4883/2048) (2635/262144) (by norm_num) hx10
  have hc10 : (-916985253/1250000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (-1799352401/2500000000) := cos_encl2 _ (4883/2048) (isub (-916985253/1250000000) (-1799352401/2500000000) (imul_py (-726682937/1000000000) (-3633231129/5000000000) pt71.1 hd10.1 (by norm_num)) (imul_px (-34526327/5000000000) (34526327/5000000000) pt71.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10 : (849542351/1250000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (1388554847/2000000000) := sin_encl2 _ (4883/2048) (iadd (849542351/1250000000) (1388554847/2000000000) (imul_nn (1717345749/2500000000) (6869730047/10000000000) pt71.2 hd10.1 (by norm_num)) (imul_nx (-18261047/2500000000) (18261047/2500000000) pt71.1 hd10.2 (by norm_num)) (by norm_num))
  have hr10 : (-569613171/2500000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (-1097794393/5000000000) := imul_px (-569613171/2500000000) (-1097794393/5000000000) hp10 hc10 (by norm_num)
  have hi10 : (1036620541/5000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (2156357277/10000000000) := imul_nn (1036620541/5000000000) (2156357277/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (1079634451/1250000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (9299621493/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (8338358309/2500000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (3399445807/1000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (4872497/16777216) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4964641/16777216) := rpow_mid 11 (by norm_num) rp75 rp76 h1 h2
  have hx11 : (1296241/524288) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (1307279/524288) := imul_nn (1296241/524288) (1307279/524288) hT hL11 (by norm_num)
  have hd11 := dtrig _ (5085/2048) (5519/524288) (by norm_num) hx11
  have hc11 : (-3986212189/5000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-1960781013/2500000000) := cos_encl2 _ (5085/2048) (isub (-3986212189/5000000000) (-1960781013/2500000000) (imul_py (-988499161/1250000000) (-3953777571/5000000000) pt74.1 hd11.1 (by norm_num)) (imul_px (-6443109/1000000000) (6443109/1000000000) pt74.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11 : (754646397/1250000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (6203999767/10000000000) := sin_encl2 _ (5085/2048) (iadd (754646397/1250000000) (6203999767/10000000000) (imul_nn (612041591/1000000000) (6120755033/10000000000) pt74.2 hd11.1 (by norm_num)) (imul_nx (-41622367/5000000000) (41622367/5000000000) pt74.1 hd11.2 (by norm_num)) (by norm_num))
  have hr11 : (-36861957/156250000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-71182099/312500000) := imul_px (-36861957/156250000) (-71182099/312500000) hp11 hc11 (by norm_num)
  have hi11 : (876668049/5000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (917930353/5000000000) := imul_nn (876668049/5000000000) (917930353/5000000000) hp11 hs11 (by norm_num)
  have hS11 : (156947759/250000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (280871773/400000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (17553384667/5000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (4478789847/1250000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (2329361/8388608) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (1187513/4194304) := rpow_mid 12 (by norm_num) rp78 rp79 h1 h2
  have hx12 : (1343519/524288) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (1354721/524288) := imul_nn (1343519/524288) (1354721/524288) hT hL12 (by norm_num)
  have hd12 := dtrig _ (2635/1024) (5601/524288) (by norm_num) hx12
  have hc12 : (-2121350121/2500000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-4184959001/5000000000) := cos_encl2 _ (2635/1024) (isub (-2121350121/2500000000) (-4184959001/5000000000) (imul_py (-2106974927/2500000000) (-4213709389/5000000000) pt77.1 hd12.1 (by norm_num)) (imul_px (-7187597/1250000000) (7187597/1250000000) pt77.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12 : (529208281/1000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (2736230733/5000000000) := sin_encl2 _ (2635/1024) (iadd (529208281/1000000000) (2736230733/5000000000) (imul_nn (2691059283/5000000000) (538242571/1000000000) pt77.2 hd12.1 (by norm_num)) (imul_nx (-22508939/2500000000) (22508939/2500000000) pt77.1 hd12.2 (by norm_num)) (by norm_num))
  have hr12 : (-600607597/2500000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-2324171133/10000000000) := imul_px (-600607597/2500000000) (-2324171133/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (1469513333/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (77469577/500000000) := imul_nn (1469513333/10000000000) (77469577/500000000) hp12 hs12 (by norm_num)
  have hS12 : (968869993/2500000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (587202899/1250000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (36576282667/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (9344927579/2500000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (4470361/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (2280425/8388608) := rpow_mid 13 (by norm_num) rp81 rp82 h1 h2
  have hx13 : (346699/131072) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (349621/131072) := imul_nn (346699/131072) (349621/131072) hT hL13 (by norm_num)
  have hd13 := dtrig _ (85/32) (1461/131072) (by norm_num) hx13
  have hc13 : (-4448575703/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-8792602093/10000000000) := cos_encl2 _ (85/32) (isub (-4448575703/5000000000) (-8792602093/10000000000) (imul_py (-8845151493/10000000000) (-4422301003/5000000000) pt80.1 hd13.1 (by norm_num)) (imul_px (-51999913/10000000000) (51999913/10000000000) pt80.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13 : (2283115999/5000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (190548303/400000000) := sin_encl2 _ (85/32) (iadd (2283115999/5000000000) (190548303/400000000) (imul_nn (4664824881/10000000000) (1166278673/2500000000) pt80.2 hd13.1 (by norm_num)) (imul_nx (-98592883/10000000000) (98592883/10000000000) pt80.1 hd13.2 (by norm_num)) (by norm_num))
  have hr13 : (-2418671429/10000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-1171413227/5000000000) := imul_px (-2418671429/10000000000) (-1171413227/5000000000) hp13 hc13 (by norm_num)
  have hi13 : (152086507/1250000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (259000727/2000000000) := imul_nn (152086507/1250000000) (259000727/2000000000) hp13 hs13 (by norm_num)
  have hS13 : (1456808543/10000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (1177398369/5000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (37792974723/10000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (38674713951/10000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (4302763/16777216) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (4392401/16777216) := rpow_mid 14 (by norm_num) rp84 rp85 h1 h2
  have hx14 : (89179/32768) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (89925/32768) := imul_nn (89179/32768) (89925/32768) hT hL14 (by norm_num)
  have hd14 := dtrig _ (5597/2048) (373/32768) (by norm_num) hx14
  have hc14 : (-92216883/100000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (-1141327637/1250000000) := cos_encl2 _ (5597/2048) (isub (-92216883/100000000) (-1141327637/1250000000) (imul_py (-2294112989/2500000000) (-57349109/62500000) pt83.1 hd14.1 (by norm_num)) (imul_px (-5654543/1250000000) (5654543/1250000000) pt83.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14 : (773858639/2000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (2039231403/5000000000) := sin_encl2 _ (5597/2048) (iadd (773858639/2000000000) (2039231403/5000000000) (imul_nn (993437317/2500000000) (3974006733/10000000000) pt83.2 hd14.1 (by norm_num)) (imul_nx (-104456073/10000000000) (104456073/10000000000) pt83.1 hd14.2 (by norm_num)) (by norm_num))
  have hr14 : (-603576793/2500000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (-585420409/2500000000) := imul_px (-603576793/2500000000) (-585420409/2500000000) hp14 hc14 (by norm_num)
  have hi14 : (248084241/2500000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (1067772157/10000000000) := imul_nn (248084241/2500000000) (1067772157/10000000000) hp14 hs14 (by norm_num)
  have hS14 : (-957498629/10000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (6557551/5000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (38785311687/10000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (9935621527/2500000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (4152385/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (530147/2097152) := rpow_mid 15 (by norm_num) rp87 rp88 h1 h2
  have hx15 : (2928095/1048576) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (2952737/1048576) := imul_nn (2928095/1048576) (2952737/1048576) hT hL15 (by norm_num)
  have hd15 := dtrig _ (5743/2048) (12321/1048576) (by norm_num) hx15
  have hc15 : (-9475103773/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (-2349164791/2500000000) := cos_encl2 _ (5743/2048) (isub (-9475103773/10000000000) (-2349164791/2500000000) (imul_py (-4718103589/5000000000) (-9435555759/10000000000) pt86.1 hd15.1 (by norm_num)) (imul_px (-7779319/2000000000) (7779319/2000000000) pt86.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15 : (159959003/500000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (3421163629/10000000000) := sin_encl2 _ (5743/2048) (iadd (159959003/500000000) (3421163629/10000000000) (imul_nn (3310057583/10000000000) (1655143053/5000000000) pt86.2 hd15.1 (by norm_num)) (imul_nx (-110877523/10000000000) (110877523/10000000000) pt86.1 hd15.2 (by norm_num)) (by norm_num))
  have hr15 : (-299405923/1250000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (-2325686607/10000000000) := imul_px (-299405923/1250000000) (-2325686607/10000000000) hp15 hc15 (by norm_num)
  have hi15 : (49487603/625000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (864848917/10000000000) := imul_nn (49487603/625000000) (864848917/10000000000) hp15 hs15 (by norm_num)
  have hS15 : (-3352746013/10000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (-462514301/2000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (7915422667/2000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (1624293401/400000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (4016477/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (4104431/16777216) := rpow_mid 16 (by norm_num) rp90 rp91 h1 h2
  have hx16 : (2998013/1048576) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (3023107/1048576) := imul_nn (2998013/1048576) (3023107/1048576) hT hL16 (by norm_num)
  have hd16 := dtrig _ (735/256) (12547/1048576) (by norm_num) hx16
  have hc16 : (-1933670197/2000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (-9603713213/10000000000) := cos_encl2 _ (735/256) (isub (-1933670197/2000000000) (-9603713213/10000000000) (imul_py (-1204547129/1250000000) (-4817843583/5000000000) pt89.1 hd16.1 (by norm_num)) (imul_px (-31973953/10000000000) (31973953/10000000000) pt89.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16 : (255662453/1000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (1393714409/5000000000) := sin_encl2 _ (735/256) (iadd (255662453/1000000000) (1393714409/5000000000) (imul_nn (106877241/400000000) (2672122323/10000000000) pt89.2 hd16.1 (by norm_num)) (imul_nx (-23061299/2000000000) (23061299/2000000000) pt89.1 hd16.2 (by norm_num)) (by norm_num))
  have hr16 : (-1182647929/5000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (-14369597/62500000) := imul_px (-1182647929/5000000000) (-14369597/62500000) hp16 hc16 (by norm_num)
  have hi16 : (612057663/10000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (170481343/2500000000) := imul_nn (612057663/10000000000) (170481343/2500000000) hp16 hs16 (by norm_num)
  have hS16 : (-5718041871/10000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (-184468281/400000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (20094585499/5000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (41289260397/10000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (3892865/16777216) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (1989999/8388608) := rpow_mid 17 (by norm_num) rp93 rp94 h1 h2
  have hx17 : (1531839/524288) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (1544769/524288) := imul_nn (1531839/524288) (1544769/524288) hT hL17 (by norm_num)
  have hd17 := dtrig _ (6009/2048) (6465/524288) (by norm_num) hx17
  have hc17 : (-98108731/100000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-2439829831/2500000000) := cos_encl2 _ (6009/2048) (isub (-98108731/100000000) (-2439829831/2500000000) (imul_py (-305795881/312500000) (-1223090529/1250000000) pt92.1 hd17.1 (by norm_num)) (imul_px (-6351227/2500000000) (6351227/2500000000) pt92.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17 : (38788487/200000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (1090455189/5000000000) := sin_encl2 _ (6009/2048) (iadd (38788487/200000000) (1090455189/5000000000) (imul_nn (1030044523/5000000000) (1030122841/5000000000) pt92.2 hd17.1 (by norm_num)) (imul_nx (-15083087/1250000000) (15083087/1250000000) pt92.1 hd17.2 (by norm_num)) (by norm_num))
  have hr17 : (-2327397783/10000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-452896507/2000000000) := imul_px (-2327397783/10000000000) (-452896507/2000000000) hp17 hc17 (by norm_num)
  have hi17 : (450010131/10000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (258684723/5000000000) := imul_nn (450010131/10000000000) (258684723/5000000000) hp17 hs17 (by norm_num)
  have hS17 : (-4022719827/5000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (-171904739/250000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (40639181129/10000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (41806629843/10000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (118119/524288) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (483267/2097152) := rpow_mid 18 (by norm_num) rp96 rp97 h1 h2
  have hx18 : (1562743/524288) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (1575817/524288) := imul_nn (1562743/524288) (1575817/524288) hT hL18 (by norm_num)
  have hd18 := dtrig _ (3065/1024) (6537/524288) (by norm_num) hx18
  have hc18 : (-2477121389/2500000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-4935419701/5000000000) := cos_encl2 _ (3065/1024) (isub (-2477121389/2500000000) (-4935419701/5000000000) (imul_py (-1978009371/2000000000) (-9889278103/10000000000) pt95.1 hd18.1 (by norm_num)) (imul_px (-18438701/10000000000) (18438701/10000000000) pt95.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18 : (1355414451/10000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (801077149/5000000000) := sin_encl2 _ (3065/1024) (iadd (1355414451/10000000000) (801077149/5000000000) (imul_nn (1478726899/10000000000) (29576837/200000000) pt95.2 hd18.1 (by norm_num)) (imul_nx (-1926757/156250000) (1926757/156250000) pt95.1 hd18.2 (by norm_num)) (by norm_num))
  have hr18 : (-285413509/1250000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-2223842009/10000000000) := imul_px (-285413509/1250000000) (-2223842009/10000000000) hp18 hc18 (by norm_num)
  have hi18 : (19085431/625000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (369199897/10000000000) := imul_nn (19085431/625000000) (369199897/10000000000) hp18 hs18 (by norm_num)
  have hS18 : (-5164373863/5000000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (-9100031569/10000000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (1637781921/400000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (2108791487/500000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (229743/1048576) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (3761431/16777216) := rpow_mid 19 (by norm_num) rp99 rp100 h1 h2
  have hx19 : (3183951/1048576) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (3210929/1048576) := imul_nn (3183951/1048576) (3210929/1048576) hT hL19 (by norm_num)
  have hd19 := dtrig _ (6245/2048) (13489/1048576) (by norm_num) hx19
  have hc19 : (-1993861871/2000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-9944778083/10000000000) := cos_encl2 _ (6245/2048) (isub (-1993861871/2000000000) (-9944778083/10000000000) (imul_py (-9957455673/10000000000) (-1991326353/2000000000) pt98.1 hd19.1 (by norm_num)) (imul_px (-5926841/5000000000) (5926841/5000000000) pt98.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19 : (793283413/10000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (524773663/5000000000) := sin_encl2 _ (6245/2048) (iadd (793283413/10000000000) (524773663/5000000000) (imul_nn (921377247/10000000000) (230363373/2500000000) pt98.2 hd19.1 (by norm_num)) (imul_nx (-64046917/5000000000) (64046917/5000000000) pt98.1 hd19.2 (by norm_num)) (by norm_num))
  have hr19 : (-1117553391/5000000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-1089450431/5000000000) := imul_px (-1117553391/5000000000) (-1089450431/5000000000) hp19 hc19 (by norm_num)
  have hi19 : (86904197/5000000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (29413401/1250000000) := imul_nn (86904197/5000000000) (29413401/1250000000) hp19 hs19 (by norm_num)
  have hS19 : (-3140963627/2500000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (-11278932431/10000000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (41118356419/10000000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (10602784237/2500000000) := SI_step 18 hI18 hi19 (by norm_num)
  have e1 := imul_nx (42681507/78125000) (6183772141/10000000000) hM hS19 (by norm_num)
  have e2 := imul_nn (42403305057/10000000000) (22050477843/5000000000) hT hI19 (by norm_num)
  have e3 := icmul (-21233514429/5000000000) (-20699558189/5000000000) (((19:ℕ)):ℝ) (by positivity) hr19 (by norm_num)
  have hPR : (1079901819/2000000000) ≤ PRe 19 σ t ∧ PRe 19 σ t ≤ (8885611449/10000000000) := iadd (1079901819/2000000000) (8885611449/10000000000) (iadd (47866537953/10000000000) (50284727827/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-13064445587/10000000000) (-11631399069/10000000000) hT hS19 (by norm_num)
  have f2 := imul_py (-20874231467/10000000000) (-1991670389/1000000000) hM hI19 (by norm_num)
  have f3 := icmul (1651179743/5000000000) (558854619/1250000000) (((19:ℕ)):ℝ) (by positivity) hi19 (by norm_num)
  have hPI : (2381421351/10000000000) ≤ PIm 19 σ t ∧ PIm 19 σ t ≤ (371279557/625000000) := isub (2381421351/10000000000) (371279557/625000000) (isub (6852258303/10000000000) (4621416199/5000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (1079901819/2000000000)^2 ≤ PRe 19 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (2381421351/10000000000)^2 ≤ PIm 19 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 19 σ t (65/128) (33/64) (1331/1280) (3761431/16777216) (1079901819/2000000000) (2381421351/10000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp19.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx3 (σ t : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (65/128)) (h3 : (1331/1280) ≤ t) (h4 : t ≤ (2673/2560)) : ZC σ t := by
  refine ⟨14, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (1331/1280) ≤ t ∧ t ≤ (2673/2560) := ⟨h3, h4⟩
  have hM : (-1/2) ≤ σ - 1 ∧ σ - 1 ≤ (-63/128) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2949803/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5931643/8388608) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2 : (188899/262144) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (189725/262144) := imul_nn (188899/262144) (189725/262144) hT hL2 (by norm_num)
  have hd2 := dtrig _ (1479/2048) (413/262144) (by norm_num) hx2
  have hc2 : (3746660503/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (1878539611/2500000000) := cos_encl2 _ (1479/2048) (isub (3746660503/5000000000) (1878539611/2500000000) (imul_nn (1875933767/2500000000) (3751872191/5000000000) pt101.1 hd2.1 (by norm_num)) (imul_px (-5207031/5000000000) (5207031/5000000000) pt101.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (1649574999/2500000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (6621952049/10000000000) := sin_encl2 _ (1479/2048) (iadd (1649574999/2500000000) (6621952049/10000000000) (imul_nn (20656631/31250000) (52881041/80000000) pt101.2 hd2.1 (by norm_num)) (imul_px (-2955481/2500000000) (2955481/2500000000) pt101.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (5269961543/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (1328328411/2500000000) := imul_nn (5269961543/10000000000) (1328328411/2500000000) hp2 hc2 (by norm_num)
  have hi2 : (4640504151/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (4682428303/10000000000) := imul_nn (4640504151/10000000000) (4682428303/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (15269961543/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (3828328411/2500000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (4640504151/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (4682428303/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9603547/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9686333/16777216) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3 : (299357/262144) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (300707/262144) := imul_nn (299357/262144) (300707/262144) hT hL3 (by norm_num)
  have hd3 := dtrig _ (293/256) (675/262144) (by norm_num) hx3
  have hc3 : (4111271071/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (415817493/1000000000) := cos_encl2 _ (293/256) (isub (4111271071/10000000000) (415817493/1000000000) (imul_nn (2067358073/5000000000) (826945971/2000000000) pt102.1 hd3.1 (by norm_num)) (imul_px (-937803/400000000) (937803/400000000) pt102.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (9094487079/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (9115810469/10000000000) := sin_encl2 _ (293/256) (iadd (9094487079/10000000000) (9115810469/10000000000) (imul_nn (9105133681/10000000000) (9105163867/10000000000) pt102.2 hd3.1 (by norm_num)) (imul_px (-5323301/5000000000) (5323301/5000000000) pt102.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (588339343/2500000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (600181029/2500000000) := imul_nn (588339343/2500000000) (600181029/2500000000) hp3 hc3 (by norm_num)
  have hi3 : (162682187/312500000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (1315754291/2500000000) := imul_nn (162682187/312500000) (1315754291/2500000000) hp3 hs3 (by norm_num)
  have hS3 : (3524663783/2000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (3459773/1953125) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (1969266827/2000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (9945445467/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (2074561/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (4194305/8388608) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4 : (188899/131072) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (189725/131072) := imul_nn (188899/131072) (189725/131072) hT hL4 (by norm_num)
  have hd4 := dtrig _ (1479/1024) (413/131072) (by norm_num) hx4
  have hc4 : (614985951/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (1292493731/10000000000) := cos_encl2 _ (1479/1024) (isub (614985951/5000000000) (1292493731/10000000000) (imul_nn (252245937/2000000000) (315308987/2500000000) pt103.1 hd4.1 (by norm_num)) (imul_px (-31257783/10000000000) (31257783/10000000000) pt103.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (991612203/1000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (1984823887/2000000000) := sin_encl2 _ (1479/1024) (iadd (991612203/1000000000) (1984823887/2000000000) (imul_nn (9920096109/10000000000) (2480036339/2500000000) pt103.2 hd4.1 (by norm_num)) (imul_px (-3974079/10000000000) (3974079/10000000000) pt103.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (608361181/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (32312351/500000000) := imul_nn (608361181/10000000000) (32312351/500000000) hp4 hc4 (by norm_num)
  have hi4 : (98093033/200000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (4962060901/10000000000) := imul_nn (98093033/200000000) (4962060901/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (569740003/312500000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (918014239/500000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (2950197157/2000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (232929787/156250000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (7409247/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3751501/8388608) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5 : (877429/524288) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (881291/524288) := imul_nn (877429/524288) (881291/524288) hT hL5 (by norm_num)
  have hd5 := dtrig _ (3435/2048) (1931/524288) (by norm_num) hx5
  have hc5 : (-1099110831/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-41034351/400000000) := cos_encl2 _ (3435/2048) (isub (-1099110831/10000000000) (-41034351/400000000) (imul_py (-1062488407/10000000000) (-1062481199/10000000000) pt104.1 hd5.1 (by norm_num)) (imul_px (-4577803/1250000000) (4577803/1250000000) pt104.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (4969707517/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (9947308959/10000000000) := sin_encl2 _ (3435/2048) (iadd (4969707517/5000000000) (9947308959/10000000000) (imul_nn (397733131/400000000) (4971697859/5000000000) pt104.2 hd5.1 (by norm_num)) (imul_nx (-3913241/10000000000) (3913241/10000000000) pt104.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-245768749/5000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-45304543/1000000000) := imul_px (-245768749/5000000000) (-45304543/1000000000) hp5 hc5 (by norm_num)
  have hi5 : (2194749743/5000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (4448573531/10000000000) := imul_nn (2194749743/5000000000) (4448573531/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (8870071299/5000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (358144787/200000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (19140485271/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (19356079899/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (3377029/8388608) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (856159/2097152) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6 : (976827/524288) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (981061/524288) := imul_nn (976827/524288) (981061/524288) hT hL6 (by norm_num)
  have hd6 := dtrig _ (239/128) (2117/524288) (by norm_num) hx6
  have hc6 : (-2959324393/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-2882064713/10000000000) := cos_encl2 _ (239/128) (isub (-2959324393/10000000000) (-2882064713/10000000000) (imul_py (-2920706459/10000000000) (-2920682647/10000000000) pt105.1 hd6.1 (by norm_num)) (imul_px (-19308967/5000000000) (19308967/5000000000) pt105.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (9552096107/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (9575760867/10000000000) := sin_encl2 _ (239/128) (iadd (9552096107/10000000000) (9575760867/10000000000) (imul_nn (9563889503/10000000000) (9563967471/10000000000) pt105.2 hd6.1 (by norm_num)) (imul_nx (-2948349/2500000000) (2948349/2500000000) pt105.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-604069761/5000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-580121047/5000000000) := imul_px (-604069761/5000000000) (-580121047/5000000000) hp6 hc6 (by norm_num)
  have hi6 : (1922709081/5000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (488661161/1250000000) := imul_nn (1922709081/5000000000) (488661161/1250000000) hp6 hs6 (by norm_num)
  have hS6 : (4133000769/2500000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (2093374657/1250000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (22985903433/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (23265369187/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (6245517/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (3170597/8388608) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7 : (2121733/1048576) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (2130939/1048576) := imul_nn (2121733/1048576) (2130939/1048576) hT hL7 (by norm_num)
  have hd7 := dtrig _ (4153/2048) (4603/1048576) (by norm_num) hx7
  have hc7 : (-556536517/1250000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-273341579/625000000) := cos_encl2 _ (4153/2048) (isub (-556536517/1250000000) (-273341579/625000000) (imul_py (-110322499/250000000) (-27580359/62500000) pt106.1 hd7.1 (by norm_num)) (imul_px (-2462011/625000000) (2462011/625000000) pt106.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (4477093737/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (8993017107/10000000000) := sin_encl2 _ (4153/2048) (iadd (4477093737/5000000000) (8993017107/10000000000) (imul_nn (8973559059/10000000000) (4486822761/5000000000) pt106.2 hd7.1 (by norm_num)) (imul_nx (-3874317/2000000000) (3874317/2000000000) pt106.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-1682808887/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-407018537/2500000000) := imul_px (-1682808887/10000000000) (-407018537/2500000000) hp7 hc7 (by norm_num)
  have hi7 : (666660429/2000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (212440141/625000000) := imul_nn (666660429/2000000000) (212440141/625000000) hp7 hs7 (by norm_num)
  have hS7 : (14849194189/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (3779730777/2500000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (13159602789/5000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (26664411443/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (2918027/8388608) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (1482911/4194304) := rpow_mid 8 (by norm_num) rp19 rp20 h1 h2
  have hx8 : (2267329/1048576) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (2277183/1048576) := imul_nn (2267329/1048576) (2277183/1048576) hT hL8 (by norm_num)
  have hd8 := dtrig _ (2219/1024) (4927/1048576) (by norm_num) hx8
  have hc8 : (-5653868171/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-5576043919/10000000000) := cos_encl2 _ (2219/1024) (isub (-5653868171/10000000000) (-5576043919/10000000000) (imul_py (-2807493519/5000000000) (-1403731263/2500000000) pt107.1 hd8.1 (by norm_num)) (imul_px (-38881133/10000000000) (38881133/10000000000) pt107.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8 : (8248301377/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (1660231921/2000000000) := sin_encl2 _ (2219/1024) (iadd (8248301377/10000000000) (1660231921/2000000000) (imul_nn (8274684817/10000000000) (1654955233/2000000000) pt107.2 hd8.1 (by norm_num)) (imul_nx (-329793/125000000) (329793/125000000) pt107.1 hd8.2 (by norm_num)) (by norm_num))
  have hr8 : (-1998945071/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-969829959/5000000000) := imul_px (-1998945071/10000000000) (-969829959/5000000000) hp8 hc8 (by norm_num)
  have hi8 : (2869220509/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (2934904311/10000000000) := imul_nn (2869220509/10000000000) (2934904311/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (6425124559/5000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (1317926319/1000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (29188426087/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (14799657877/5000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (687153/2097152) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (699051/2097152) := rpow_mid 9 (by norm_num) rp22 rp23 h1 h2
  have hx9 : (2395755/1048576) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (2405781/1048576) := imul_nn (2395755/1048576) (2405781/1048576) hT hL9 (by norm_num)
  have hd9 := dtrig _ (4689/2048) (5013/1048576) (by norm_num) hx9
  have hc9 : (-331022943/500000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-3274210471/5000000000) := cos_encl2 _ (4689/2048) (isub (-331022943/500000000) (-3274210471/5000000000) (imul_py (-263379101/400000000) (-6584402277/10000000000) pt108.1 hd9.1 (by norm_num)) (imul_px (-7196267/2000000000) (7196267/2000000000) pt108.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9 : (3747349757/5000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (7557743263/10000000000) := sin_encl2 _ (4689/2048) (iadd (3747349757/5000000000) (7557743263/10000000000) (imul_nn (7526178383/10000000000) (3763132197/5000000000) pt108.2 hd9.1 (by norm_num)) (imul_nx (-31478869/10000000000) (31478869/10000000000) pt108.1 hd9.2 (by norm_num)) (by norm_num))
  have hr9 : (-2206820673/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-1072828077/5000000000) := imul_px (-2206820673/10000000000) (-1072828077/5000000000) hp9 hc9 (by norm_num)
  have hi9 : (245571387/1000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (629812239/2500000000) := imul_nn (245571387/1000000000) (629812239/2500000000) hp9 hs9 (by norm_num)
  have hS9 : (2128685689/2000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (2758401759/2500000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (31644139957/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (3211856471/1000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (5210833/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (331589/1048576) := rpow_mid 10 (by norm_num) rp25 rp26 h1 h2
  have hx10 : (2510635/1048576) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (2521301/1048576) := imul_nn (2510635/1048576) (2521301/1048576) hT hL10 (by norm_num)
  have hd10 := dtrig _ (2457/1024) (5333/1048576) (by norm_num) hx10
  have hc10 : (-3702176877/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (-7335507121/10000000000) := cos_encl2 _ (2457/1024) (isub (-3702176877/5000000000) (-7335507121/10000000000) (imul_py (-3684989049/5000000000) (-7369882777/10000000000) pt109.1 hd10.1 (by norm_num)) (imul_px (-4296957/1250000000) (4296957/1250000000) pt109.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10 : (672138059/1000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (3398217309/5000000000) := sin_encl2 _ (2457/1024) (iadd (672138059/1000000000) (3398217309/5000000000) (imul_nn (1351772779/2000000000) (6758951313/10000000000) pt109.2 hd10.1 (by norm_num)) (imul_nx (-7496661/2000000000) (7496661/2000000000) pt109.1 hd10.2 (by norm_num)) (by norm_num))
  have hr10 : (-468292667/2000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (-284791757/1250000000) := imul_px (-468292667/2000000000) (-284791757/1250000000) hp10 hc10 (by norm_num)
  have hi10 : (521898147/2500000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (429844467/2000000000) := imul_nn (521898147/2500000000) (429844467/2000000000) hp10 hs10 (by norm_num)
  have hS10 : (830196511/1000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (437763649/500000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (6746346509/2000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (6853557409/2000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1241159/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (5058523/16777216) := rpow_mid 11 (by norm_num) rp28 rp29 h1 h2
  have hx11 : (1307223/524288) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (1312681/524288) := imul_nn (1307223/524288) (1312681/524288) hT hL11 (by norm_num)
  have hd11 := dtrig _ (5117/2048) (2729/524288) (by norm_num) hx11
  have hc11 : (-8033873333/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-7971340019/10000000000) := cos_encl2 _ (5117/2048) (isub (-8033873333/10000000000) (-7971340019/10000000000) (imul_py (-4001330441/5000000000) (-800255247/1000000000) pt110.1 hd11.1 (by norm_num)) (imul_px (-31212451/10000000000) (31212451/10000000000) pt110.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11 : (5954714199/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (1207621121/2000000000) := sin_encl2 _ (5117/2048) (iadd (5954714199/10000000000) (1207621121/2000000000) (imul_nn (1199273857/2000000000) (5996450519/10000000000) pt110.2 hd11.1 (by norm_num)) (imul_nx (-20827543/5000000000) (20827543/5000000000) pt110.1 hd11.2 (by norm_num)) (by norm_num))
  have hr11 : (-2422304931/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-2358841993/10000000000) := imul_px (-2422304931/10000000000) (-2358841993/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (881045713/5000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (455139519/2500000000) := imul_nn (881045713/5000000000) (455139519/2500000000) hp11 hs11 (by norm_num)
  have hS11 : (5879660179/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (6396430987/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (35493823971/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (36088345121/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (4750047/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (151349/524288) := rpow_mid 12 (by norm_num) rp31 rp32 h1 h2
  have hx12 : (1354715/524288) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (1360421/524288) := imul_nn (1354715/524288) (1360421/524288) hT hL12 (by norm_num)
  have hd12 := dtrig _ (5303/2048) (2853/524288) (by norm_num) hx12
  have hc12 : (-266939907/312500000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-4242428879/5000000000) := cos_encl2 _ (5303/2048) (isub (-266939907/312500000) (-4242428879/5000000000) (imul_py (-8513530417/10000000000) (-1702680873/2000000000) pt111.1 hd12.1 (by norm_num)) (imul_px (-28546607/10000000000) (28546607/10000000000) pt111.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12 : (1299881571/2500000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (529225953/1000000000) := sin_encl2 _ (5303/2048) (iadd (1299881571/2500000000) (529225953/1000000000) (imul_nn (5245854071/10000000000) (5245931743/10000000000) pt111.2 hd12.1 (by norm_num)) (imul_nx (-46327787/10000000000) (46327787/10000000000) pt111.1 hd12.2 (by norm_num)) (by norm_num))
  have hr12 : (-1232943359/5000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-2402274199/10000000000) := imul_px (-1232943359/5000000000) (-2402274199/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (368028793/2500000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (381936163/2500000000) := imul_nn (368028793/2500000000) (381936163/2500000000) hp12 hs12 (by norm_num)
  have hS12 : (3413773461/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (998539197/2500000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (36965939143/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (37616089773/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (4560845/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (4653165/16777216) := rpow_mid 13 (by norm_num) rp45 rp46 h1 h2
  have hx13 : (2796705/1048576) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (2808671/1048576) := imul_nn (2796705/1048576) (2808671/1048576) hT hL13 (by norm_num)
  have hd13 := dtrig _ (2737/1024) (5983/1048576) (by norm_num) hx13
  have hc13 : (-8947154117/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-8895455141/10000000000) := cos_encl2 _ (2737/1024) (isub (-8947154117/10000000000) (-8895455141/10000000000) (imul_py (-4460688621/5000000000) (-557577001/625000000) pt112.1 hd13.1 (by norm_num)) (imul_px (-41243/16000000) (41243/16000000) pt112.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13 : (2233328901/5000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (4568539129/10000000000) := sin_encl2 _ (2737/1024) (iadd (2233328901/5000000000) (4568539129/10000000000) (imul_nn (903512339/2000000000) (1129408809/2500000000) pt112.2 hd13.1 (by norm_num)) (imul_nx (-50903893/10000000000) (50903893/10000000000) pt112.1 hd13.2 (by norm_num)) (by norm_num))
  have hr13 : (-620373851/2500000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-2418207651/10000000000) := imul_px (-620373851/2500000000) (-2418207651/10000000000) hp13 hc13 (by norm_num)
  have hi13 : (607124981/5000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (79192841/625000000) := imul_nn (607124981/5000000000) (79192841/625000000) hp13 hs13 (by norm_num)
  have hS13 : (932278057/10000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (1575949137/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (7636037821/2000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (38883175229/10000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (1098099/4194304) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (2241951/8388608) := rpow_mid 14 (by norm_num) rp114 rp115 h1 h2
  have hx14 : (2877509/1048576) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (2889659/1048576) := imul_nn (2877509/1048576) (2889659/1048576) hT hL14 (by norm_num)
  have hd14 := dtrig _ (11/4) (6075/1048576) (by norm_num) hx14
  have hc14 : (-926513559/1000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (-9220756859/10000000000) := cos_encl2 _ (11/4) (isub (-926513559/1000000000) (-9220756859/10000000000) (imul_py (-9243023787/10000000000) (-4621434331/5000000000) pt113.1 hd14.1 (by norm_num)) (imul_px (-22111803/10000000000) (22111803/10000000000) pt113.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14 : (3762995747/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (96754001/250000000) := sin_encl2 _ (11/4) (iadd (3762995747/10000000000) (96754001/250000000) (imul_nn (1908272933/5000000000) (3816609921/10000000000) pt113.2 hd14.1 (by norm_num)) (imul_nx (-53550119/10000000000) (53550119/10000000000) pt113.1 hd14.2 (by norm_num)) (by norm_num))
  have hr14 : (-2476212979/10000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (-482812113/2000000000) := imul_px (-2476212979/10000000000) (-482812113/2000000000) hp14 hc14 (by norm_num)
  have hi14 : (3848357/39062500) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (1034344337/10000000000) := imul_nn (3848357/39062500) (1034344337/10000000000) hp14 hs14 (by norm_num)
  have hS14 : (-771967461/5000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-209527857/2500000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (39165368497/10000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (19958759783/5000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have e1 := imul_nx (6445437/156250000) (771967461/10000000000) hM hS14 (by norm_num)
  have e2 := imul_nn (1272683239/312500000) (41679503829/10000000000) hT hI14 (by norm_num)
  have e3 := icmul (-17333490853/5000000000) (-3379684791/1000000000) (((14:ℕ)):ℝ) (by positivity) hr14 (by norm_num)
  have hPR : (647138991/1000000000) ≤ PRe 14 σ t ∧ PRe 14 σ t ≤ (432731169/500000000) := iadd (647138991/1000000000) (432731169/500000000) (iadd (1285574113/312500000) (4245147129/1000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-64483407/400000000) (-87150493/1000000000) hT hS14 (by norm_num)
  have f2 := imul_py (-19958759783/10000000000) (-19276704807/10000000000) hM hI14 (by norm_num)
  have f3 := icmul (26938499/19531250) (7240410359/5000000000) (((14:ℕ)):ℝ) (by positivity) hi14 (by norm_num)
  have hPI : (1591899457/5000000000) ≤ PIm 14 σ t ∧ PIm 14 σ t ≤ (1058948673/2000000000) := isub (1591899457/5000000000) (1058948673/2000000000) (isub (1104038727/625000000) (19087254853/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (647138991/1000000000)^2 ≤ PRe 14 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (1591899457/5000000000)^2 ≤ PIm 14 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 14 σ t (1/2) (65/128) (2673/2560) (2241951/8388608) (647138991/1000000000) (1591899457/5000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp14.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx4 (σ t : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (65/128)) (h3 : (2673/2560) ≤ t) (h4 : t ≤ (671/640)) : ZC σ t := by
  refine ⟨15, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (2673/2560) ≤ t ∧ t ≤ (671/640) := ⟨h3, h4⟩
  have hM : (-1/2) ≤ σ - 1 ∧ σ - 1 ≤ (-63/128) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2949803/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5931643/8388608) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2 : (758617/1048576) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (762023/1048576) := imul_nn (758617/1048576) (762023/1048576) hT hL2 (by norm_num)
  have hd2 := dtrig _ (1485/2048) (1703/1048576) (by norm_num) hx2
  have hc2 : (14947131/20000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (749511781/1000000000) := cos_encl2 _ (1485/2048) (isub (14947131/20000000) (749511781/1000000000) (imul_nn (7484336719/10000000000) (7484346591/10000000000) pt116.1 hd2.1 (by norm_num)) (imul_px (-10771219/10000000000) (10771219/10000000000) pt116.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (6619921221/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (1328848147/2000000000) := sin_encl2 _ (1485/2048) (iadd (6619921221/10000000000) (1328848147/2000000000) (imul_nn (1658019151/2500000000) (829010669/1250000000) pt116.2 hd2.1 (by norm_num)) (imul_px (-12155383/10000000000) (12155383/10000000000) pt116.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (657008467/1250000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (5299849879/10000000000) := imul_nn (657008467/1250000000) (5299849879/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (931142019/2000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (1174547197/2500000000) := imul_nn (931142019/2000000000) (1174547197/2500000000) hp2 hs2 (by norm_num)
  have hS2 : (1907008467/1250000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (15299849879/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (931142019/2000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (1174547197/2500000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9603547/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9686333/16777216) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3 : (601359/524288) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (603889/524288) := imul_nn (601359/524288) (603889/524288) hT hL3 (by norm_num)
  have hd3 := dtrig _ (1177/1024) (1265/524288) (by norm_num) hx3
  have hc3 : (4068192673/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (514029911/1250000000) := cos_encl2 _ (1177/1024) (isub (4068192673/10000000000) (514029911/1250000000) (imul_nn (4090210027/10000000000) (2045110967/5000000000) pt117.1 hd3.1 (by norm_num)) (imul_px (-11008677/5000000000) (11008677/5000000000) pt117.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (227883723/250000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (9135113227/10000000000) := sin_encl2 _ (1177/1024) (iadd (227883723/250000000) (9135113227/10000000000) (imul_nn (17822691/19531250) (1825048871/2000000000) pt117.2 hd3.1 (by norm_num)) (imul_px (-1233609/1250000000) (1233609/1250000000) pt117.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (2328698607/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (2374203153/10000000000) := imul_nn (2328698607/10000000000) (2374203153/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (1043554327/2000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (263708081/500000000) := imul_nn (1043554327/2000000000) (263708081/500000000) hp3 hs3 (by norm_num)
  have hS3 : (17584766343/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (2209256629/1250000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (987348173/1000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (1246543801/1250000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (2074561/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (4194305/8388608) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4 : (1517799/1048576) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1524505/1048576) := imul_nn (1517799/1048576) (1524505/1048576) hT hL4 (by norm_num)
  have hd4 := dtrig _ (2971/2048) (3353/1048576) (by norm_num) hx4
  have hc4 : (1166488849/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (1229987601/10000000000) := cos_encl2 _ (2971/2048) (isub (1166488849/10000000000) (1229987601/10000000000) (imul_nn (1198235161/10000000000) (1198241289/10000000000) pt118.1 hd4.1 (by norm_num)) (imul_px (-3968289/1250000000) (3968289/1250000000) pt118.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (9924069001/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (4965891461/5000000000) := sin_encl2 _ (2971/2048) (iadd (9924069001/10000000000) (4965891461/5000000000) (imul_nn (4963950291/5000000000) (9927951341/10000000000) pt118.2 hd4.1 (by norm_num)) (imul_px (-3831581/10000000000) (3831581/10000000000) pt118.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (288480791/5000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (153748487/2500000000) := imul_nn (288480791/5000000000) (153748487/2500000000) hp4 hc4 (by norm_num)
  have hi4 : (1227145583/2500000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (993178529/2000000000) := imul_nn (1227145583/2500000000) (993178529/2000000000) hp4 hs4 (by norm_num)
  have hS4 : (726469117/400000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (914452349/500000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (7391032031/5000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (14938243053/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (7409247/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3751501/8388608) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5 : (881055/524288) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (884833/524288) := imul_nn (881055/524288) (884833/524288) hT hL5 (by norm_num)
  have hd5 := dtrig _ (3449/2048) (1889/524288) (by norm_num) hx5
  have hc5 : (-23324687/200000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-1094629279/10000000000) := cos_encl2 _ (3449/2048) (isub (-23324687/200000000) (-1094629279/10000000000) (imul_py (-282608871/2500000000) (-226085629/2000000000) pt119.1 hd5.1 (by norm_num)) (imul_px (-17899433/5000000000) (17899433/5000000000) pt119.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (9931762911/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (4969986641/5000000000) := sin_encl2 _ (3449/2048) (iadd (9931762911/10000000000) (4969986641/5000000000) (imul_nn (198716717/200000000) (9935900343/10000000000) pt119.2 hd5.1 (by norm_num)) (imul_nx (-4072939/10000000000) (4072939/10000000000) pt119.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-26077803/500000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-483416241/10000000000) := imul_px (-26077803/500000000) (-483416241/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (4386120113/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (889058583/2000000000) := imul_nn (4386120113/10000000000) (889058583/2000000000) hp5 hs5 (by norm_num)
  have hS5 : (3528034373/2000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (17805630739/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (766727367/400000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (605735499/312500000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (3377029/8388608) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (856159/2097152) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6 : (1961335/1048576) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (1969801/1048576) := imul_nn (1961335/1048576) (1969801/1048576) hT hL6 (by norm_num)
  have hd6 := dtrig _ (3839/2048) (4233/1048576) (by norm_num) hx6
  have hc6 : (-605839501/2000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-2952130293/10000000000) := cos_encl2 _ (3839/2048) (isub (-605839501/2000000000) (-2952130293/10000000000) (imul_py (-747669021/2500000000) (-1495325857/5000000000) pt120.1 hd6.1 (by norm_num)) (imul_px (-38521421/10000000000) (38521421/10000000000) pt120.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (9530168419/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (2388598079/2500000000) := sin_encl2 _ (3839/2048) (iadd (9530168419/10000000000) (2388598079/2500000000) (imul_nn (954224149/1000000000) (1908463849/2000000000) pt120.2 hd6.1 (by norm_num)) (imul_nx (-12073071/10000000000) (12073071/10000000000) pt120.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-123666511/1000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-1188448621/10000000000) := imul_px (-123666511/1000000000) (-1188448621/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (1918295331/5000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (3900565611/10000000000) := imul_nn (1918295331/5000000000) (3900565611/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (3280701351/2000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (8308591059/5000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (23004774837/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (23284101579/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (6245517/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (3170597/8388608) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7 : (532625/262144) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (534895/262144) := imul_nn (532625/262144) (534895/262144) hT hL7 (by norm_num)
  have hd7 := dtrig _ (2085/1024) (1135/262144) (by norm_num) hx7
  have hc7 : (-2262964217/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-4448500191/10000000000) := cos_encl2 _ (2085/1024) (isub (-2262964217/5000000000) (-4448500191/10000000000) (imul_py (-4487235343/10000000000) (-2243596641/5000000000) pt121.1 hd7.1 (by norm_num)) (imul_px (-38693091/10000000000) (38693091/10000000000) pt121.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (4458597103/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (2239033643/2500000000) := sin_encl2 _ (2085/1024) (iadd (4458597103/5000000000) (2239033643/2500000000) (imul_nn (4468311253/5000000000) (279272071/312500000) pt121.2 hd7.1 (by norm_num)) (imul_nx (-194283/100000000) (194283/100000000) pt121.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-855320401/5000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-1656006787/10000000000) := imul_px (-855320401/5000000000) (-1656006787/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (829882741/2500000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (3385101963/10000000000) := imul_nn (829882741/2500000000) (3385101963/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (14692865953/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (14961175331/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (26324305801/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (13334601771/5000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (2918027/8388608) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (1482911/4194304) := rpow_mid 8 (by norm_num) rp19 rp20 h1 h2
  have hx8 : (2276699/1048576) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (2286245/1048576) := imul_nn (2276699/1048576) (2286245/1048576) hT hL8 (by norm_num)
  have hd8 := dtrig _ (557/256) (4773/1048576) (by norm_num) hx8
  have hc8 : (-1431234129/2500000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-5649998071/10000000000) := cos_encl2 _ (557/256) (isub (-1431234129/2500000000) (-5649998071/10000000000) (imul_py (-1137499351/2000000000) (-710929729/1250000000) pt122.1 hd8.1 (by norm_num)) (imul_px (-37439761/10000000000) (37439761/10000000000) pt122.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8 : (8199132669/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (8250995573/10000000000) := sin_encl2 _ (557/256) (iadd (8199132669/10000000000) (8250995573/10000000000) (imul_nn (1645004303/2000000000) (8225106727/10000000000) pt122.2 hd8.1 (by norm_num)) (imul_nx (-12944423/5000000000) (12944423/5000000000) pt122.1 hd8.2 (by norm_num)) (by norm_num))
  have hr8 : (-404814307/2000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-491346327/2500000000) := imul_px (-404814307/2000000000) (-491346327/2500000000) hp8 hc8 (by norm_num)
  have hi8 : (2852116883/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (2917168641/10000000000) := imul_nn (2852116883/10000000000) (2917168641/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (6334397209/5000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (12995790023/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (7294105671/2500000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (29586372183/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (687153/2097152) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (699051/2097152) := rpow_mid 9 (by norm_num) rp22 rp23 h1 h2
  have hx9 : (2405437/1048576) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (2415555/1048576) := imul_nn (2405437/1048576) (2415555/1048576) hT hL9 (by norm_num)
  have hd9 := dtrig _ (1177/512) (5059/1048576) (by norm_num) hx9
  have hc9 : (-6690032133/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-1654481059/2500000000) := cos_encl2 _ (1177/512) (isub (-6690032133/10000000000) (-1654481059/2500000000) (imul_py (-6654016907/10000000000) (-3326969731/5000000000) pt123.1 hd9.1 (by norm_num)) (imul_px (-18007613/5000000000) (18007613/5000000000) pt123.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9 : (3716332407/5000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (1874239537/2500000000) := sin_encl2 _ (1177/512) (iadd (3716332407/5000000000) (1874239537/2500000000) (imul_nn (186619201/250000000) (3732427461/5000000000) pt123.2 hd9.1 (by norm_num)) (imul_nx (-16051613/5000000000) (16051613/5000000000) pt123.1 hd9.2 (by norm_num)) (by norm_num))
  have hr9 : (-89200471/400000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-2168429609/10000000000) := imul_px (-89200471/400000000) (-2168429609/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (97415503/400000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (2498987241/10000000000) := imul_nn (97415503/400000000) (2498987241/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (10438782643/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (5413680207/5000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (31611810259/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (501333741/156250000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (5210833/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (331589/1048576) := rpow_mid 10 (by norm_num) rp25 rp26 h1 h2
  have hx10 : (1260505/524288) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (1265703/524288) := imul_nn (1260505/524288) (1265703/524288) hT hL10 (by norm_num)
  have hd10 := dtrig _ (2467/1024) (2599/524288) (by norm_num) hx10
  have hc10 : (-3734389051/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (-925299069/1250000000) := cos_encl2 _ (2467/1024) (isub (-3734389051/5000000000) (-925299069/1250000000) (imul_py (-232363469/312500000) (-3717769823/5000000000) pt124.1 hd10.1 (by norm_num)) (imul_px (-16573547/5000000000) (16573547/5000000000) pt124.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10 : (6649715661/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (6723517629/10000000000) := sin_encl2 _ (2467/1024) (iadd (6649715661/10000000000) (6723517629/10000000000) (imul_nn (1337315113/2000000000) (267466309/400000000) pt124.2 hd10.1 (by norm_num)) (imul_nx (-35996/9765625) (35996/9765625) pt124.1 hd10.2 (by norm_num)) (by norm_num))
  have hr10 : (-147614757/625000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (-2299107991/10000000000) := imul_px (-147614757/625000000) (-2299107991/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (2065334189/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (531540987/2500000000) := imul_nn (2065334189/10000000000) (531540987/2500000000) hp10 hs10 (by norm_num)
  have hS10 : (8076946531/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (8528252423/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (263102691/78125000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (8552880843/2500000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1241159/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (5058523/16777216) := rpow_mid 11 (by norm_num) rp28 rp29 h1 h2
  have hx11 : (1312573/524288) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (1318083/524288) := imul_nn (1312573/524288) (1318083/524288) hT hL11 (by norm_num)
  have hd11 := dtrig _ (2569/1024) (2755/524288) (by norm_num) hx11
  have hc11 : (-1618960623/2000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-1004067229/1250000000) := cos_encl2 _ (2569/1024) (isub (-1618960623/2000000000) (-1004067229/1250000000) (imul_py (-8063726139/10000000000) (-1007951851/1250000000) pt125.1 hd11.1 (by norm_num)) (imul_px (-1942311/625000000) (1942311/625000000) pt125.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11 : (5871623703/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (5956451013/10000000000) := sin_encl2 _ (2569/1024) (iadd (5871623703/10000000000) (5956451013/10000000000) (imul_nn (1478499133/2500000000) (739259773/1250000000) pt125.2 hd11.1 (by norm_num)) (imul_nx (-42372829/10000000000) (42372829/10000000000) pt125.1 hd11.2 (by norm_num)) (by norm_num))
  have hr11 : (-2440675959/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-1188475683/5000000000) := imul_px (-2440675959/10000000000) (-1188475683/5000000000) hp11 hc11 (by norm_num)
  have hi11 : (217187959/1250000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (1795938281/10000000000) := imul_nn (217187959/1250000000) (1795938281/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (1409067643/2500000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (6151301057/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (885366203/250000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (36007461653/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (4750047/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (151349/524288) := rpow_mid 12 (by norm_num) rp31 rp32 h1 h2
  have hx12 : (1360313/524288) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (1366087/524288) := imul_nn (1360313/524288) (1366087/524288) hT hL12 (by norm_num)
  have hd12 := dtrig _ (5325/2048) (2887/524288) (by norm_num) hx12
  have hc12 : (-2149443117/2500000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-8540879437/10000000000) := cos_encl2 _ (5325/2048) (isub (-2149443117/2500000000) (-8540879437/10000000000) (imul_py (-8569390913/10000000000) (-133894703/156250000) pt126.1 hd12.1 (by norm_num)) (imul_px (-5676311/2000000000) (5676311/2000000000) pt126.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12 : (2553455631/5000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (5201364373/10000000000) := sin_encl2 _ (5325/2048) (iadd (2553455631/5000000000) (5201364373/10000000000) (imul_nn (2577049373/5000000000) (5154176889/10000000000) pt126.2 hd12.1 (by norm_num)) (imul_nx (-11796871/2500000000) (11796871/2500000000) pt126.1 hd12.2 (by norm_num)) (by norm_num))
  have hr12 : (-1240982309/5000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-2418135329/10000000000) := imul_px (-1240982309/5000000000) (-2418135329/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (1445893557/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (187688183/1250000000) := imul_nn (1445893557/10000000000) (187688183/1250000000) hp12 hs12 (by norm_num)
  have hS12 : (1577152977/5000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (116661429/312500000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (36860541677/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (37508967117/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (4560845/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (4653165/16777216) := rpow_mid 13 (by norm_num) rp45 rp46 h1 h2
  have hx13 : (702021/262144) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (704955/262144) := imul_nn (702021/262144) (704955/262144) hT hL13 (by norm_num)
  have hd13 := dtrig _ (687/256) (1467/262144) (by norm_num) hx13
  have hc13 : (-2248533629/2500000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-8944506753/10000000000) := cos_encl2 _ (687/256) (isub (-2248533629/2500000000) (-8944506753/10000000000) (imul_py (-8969390859/10000000000) (-896925041/1000000000) pt127.1 hd13.1 (by norm_num)) (imul_px (-24743657/10000000000) (24743657/10000000000) pt127.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13 : (546409741/1250000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (2235867737/5000000000) := sin_encl2 _ (687/256) (iadd (546409741/1250000000) (2235867737/5000000000) (imul_nn (4421472083/10000000000) (4421541319/10000000000) pt127.2 hd13.1 (by norm_num)) (imul_nx (-10038831/2000000000) (10038831/2000000000) pt127.1 hd13.2 (by norm_num)) (by norm_num))
  have hr13 : (-2494525429/10000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-2431542211/10000000000) := imul_px (-2494525429/10000000000) (-2431542211/10000000000) hp13 hc13 (by norm_num)
  have hi13 : (594160589/5000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (620118469/5000000000) := imul_nn (594160589/5000000000) (620118469/5000000000) hp13 hs13 (by norm_num)
  have hS13 : (26391221/400000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (1301623517/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (7609772571/2000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (7749840811/2000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (1098099/4194304) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (2241951/8388608) := rpow_mid 14 (by norm_num) rp114 rp115 h1 h2
  have hx14 : (361175/131072) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (362665/131072) := imul_nn (361175/131072) (362665/131072) hT hL14 (by norm_num)
  have hd14 := dtrig _ (5655/2048) (745/131072) (by norm_num) hx14
  have hc14 : (-930640419/1000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (-4632025239/5000000000) := cos_encl2 _ (5655/2048) (isub (-930640419/1000000000) (-4632025239/5000000000) (imul_py (-9285302329/10000000000) (-9285152339/10000000000) pt128.1 hd14.1 (by norm_num)) (imul_px (-21101861/10000000000) (21101861/10000000000) pt128.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14 : (1829865621/5000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (1882672327/5000000000) := sin_encl2 _ (5655/2048) (iadd (1829865621/5000000000) (1882672327/5000000000) (imul_nn (1856253981/5000000000) (1856283967/5000000000) pt128.2 hd14.1 (by norm_num)) (imul_nx (-659709/125000000) (659709/125000000) pt128.1 hd14.2 (by norm_num)) (by norm_num))
  have hr14 : (-1243621241/5000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (-1212697573/5000000000) := imul_px (-1243621241/5000000000) (-1212697573/5000000000) hp14 hc14 (by norm_num)
  have hi14 : (958144001/10000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (1006331231/10000000000) := imul_nn (958144001/10000000000) (1006331231/10000000000) hp14 hs14 (by norm_num)
  have hS14 : (-1827461957/10000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-1123771629/10000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (4875875857/1250000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (19877767643/5000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (4241171/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (4331861/16777216) := rpow_mid 15 (by norm_num) rp130 rp131 h1 h2
  have hx15 : (1482469/524288) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (1488667/524288) := imul_nn (1482469/524288) (1488667/524288) hT hL15 (by norm_num)
  have hd15 := dtrig _ (5803/2048) (3099/524288) (by norm_num) hx15
  have hc15 : (-298345297/312500000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (-4755517067/5000000000) := cos_encl2 _ (5803/2048) (isub (-298345297/312500000) (-4755517067/5000000000) (imul_py (-9529125053/10000000000) (-1905791717/2000000000) pt129.1 hd15.1 (by norm_num)) (imul_px (-17924451/10000000000) (17924451/10000000000) pt129.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15 : (1488037661/5000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (1544389601/5000000000) := sin_encl2 _ (5803/2048) (iadd (1488037661/5000000000) (1544389601/5000000000) (imul_nn (1516200387/5000000000) (2425963/8000000) pt129.2 hd15.1 (by norm_num)) (imul_nx (-14081363/2500000000) (14081363/2500000000) pt129.1 hd15.2 (by norm_num)) (by norm_num))
  have hr15 : (-123251949/500000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (-15027047/62500000) := imul_px (-123251949/500000000) (-15027047/62500000) hp15 hc15 (by norm_num)
  have hi15 : (752332469/10000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (797519813/10000000000) := imul_nn (752332469/10000000000) (797519813/10000000000) hp15 hs15 (by norm_num)
  have hS15 : (-4292500937/10000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (-3528099149/10000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (1590373573/400000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (40553055099/10000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have e1 := imul_nx (1736486299/10000000000) (2146250469/10000000000) hM hS15 (by norm_num)
  have e2 := imul_nn (10378585353/2500000000) (21258671853/5000000000) hT hI15 (by norm_num)
  have e3 := icmul (-369755847/100000000) (-45081141/12500000) (((15:ℕ)):ℝ) (by positivity) hr15 (by norm_num)
  have hPR : (6275243011/10000000000) ≤ PRe 15 σ t ∧ PRe 15 σ t ≤ (68789451/80000000) := iadd (6275243011/10000000000) (68789451/80000000) (iadd (43250827711/10000000000) (1786543767/400000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-562552369/1250000000) (-73676633/200000000) hT hS15 (by norm_num)
  have f2 := imul_py (-405530551/200000000) (-611532807/312500000) hM hI15 (by norm_num)
  have f3 := icmul (2256997407/2000000000) (2392559439/2000000000) (((15:ℕ)):ℝ) (by positivity) hi15 (by norm_num)
  have hPI : (3105833677/10000000000) ≤ PIm 15 σ t ∧ PIm 15 σ t ≤ (1061541773/2000000000) := isub (3105833677/10000000000) (1061541773/2000000000) (isub (1883578859/1250000000) (165926959/100000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (6275243011/10000000000)^2 ≤ PRe 15 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (3105833677/10000000000)^2 ≤ PIm 15 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 15 σ t (1/2) (65/128) (671/640) (4331861/16777216) (6275243011/10000000000) (3105833677/10000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp15.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx5 (σ t : ℝ) (h1 : (65/128) ≤ σ) (h2 : σ ≤ (33/64)) (h3 : (1331/1280) ≤ t) (h4 : t ≤ (2673/2560)) : ZC σ t := by
  refine ⟨11, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (1331/1280) ≤ t ∧ t ≤ (2673/2560) := ⟨h3, h4⟩
  have hM : (-63/128) ≤ σ - 1 ∧ σ - 1 ≤ (-31/64) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (5867745/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11799217/16777216) := rpow_mid 2 (by norm_num) rp48 rp49 h1 h2
  have hx2 : (188899/262144) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (189725/262144) := imul_nn (188899/262144) (189725/262144) hT hL2 (by norm_num)
  have hd2 := dtrig _ (1479/2048) (413/262144) (by norm_num) hx2
  have hc2 : (3746660503/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (1878539611/2500000000) := cos_encl2 _ (1479/2048) (isub (3746660503/5000000000) (1878539611/2500000000) (imul_nn (1875933767/2500000000) (3751872191/5000000000) pt101.1 hd2.1 (by norm_num)) (imul_px (-5207031/5000000000) (5207031/5000000000) pt101.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (1649574999/2500000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (6621952049/10000000000) := sin_encl2 _ (1479/2048) (iadd (1649574999/2500000000) (6621952049/10000000000) (imul_nn (20656631/31250000) (52881041/80000000) pt101.2 hd2.1 (by norm_num)) (imul_px (-2955481/2500000000) (2955481/2500000000) pt101.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (5241500957/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (5284618501/10000000000) := imul_nn (5241500957/10000000000) (5284618501/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (576930371/1250000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (2328570163/5000000000) := imul_nn (576930371/1250000000) (2328570163/5000000000) hp2 hs2 (by norm_num)
  have hS2 : (15241500957/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (15284618501/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (576930371/1250000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (2328570163/5000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9521473/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (300111/524288) := rpow_mid 3 (by norm_num) rp51 rp52 h1 h2
  have hx3 : (299357/262144) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (300707/262144) := imul_nn (299357/262144) (300707/262144) hT hL3 (by norm_num)
  have hd3 := dtrig _ (293/256) (675/262144) (by norm_num) hx3
  have hc3 : (4111271071/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (415817493/1000000000) := cos_encl2 _ (293/256) (isub (4111271071/10000000000) (415817493/1000000000) (imul_nn (2067358073/5000000000) (826945971/2000000000) pt102.1 hd3.1 (by norm_num)) (imul_px (-937803/400000000) (937803/400000000) pt102.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (9094487079/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (9115810469/10000000000) := sin_encl2 _ (293/256) (iadd (9094487079/10000000000) (9115810469/10000000000) (imul_nn (9105133681/10000000000) (9105163867/10000000000) pt102.2 hd3.1 (by norm_num)) (imul_px (-5323301/5000000000) (5323301/5000000000) pt102.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (583311267/2500000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (595051783/2500000000) := imul_nn (583311267/2500000000) (595051783/2500000000) hp3 hc3 (by norm_num)
  have hi3 : (5161339829/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (5218038551/10000000000) := imul_nn (5161339829/10000000000) (5218038551/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (702989841/400000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (17664825633/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (9776782797/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (9875178877/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (8208855/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (8298249/16777216) := rpow_mid 4 (by norm_num) rp54 rp55 h1 h2
  have hx4 : (188899/131072) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (189725/131072) := imul_nn (188899/131072) (189725/131072) hT hL4 (by norm_num)
  have hd4 := dtrig _ (1479/1024) (413/131072) (by norm_num) hx4
  have hc4 : (614985951/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (1292493731/10000000000) := cos_encl2 _ (1479/1024) (isub (614985951/5000000000) (1292493731/10000000000) (imul_nn (252245937/2000000000) (315308987/2500000000) pt103.1 hd4.1 (by norm_num)) (imul_px (-31257783/10000000000) (31257783/10000000000) pt103.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (991612203/1000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (1984823887/2000000000) := sin_encl2 _ (1479/1024) (iadd (991612203/1000000000) (1984823887/2000000000) (imul_nn (9920096109/10000000000) (2480036339/2500000000) pt103.2 hd4.1 (by norm_num)) (imul_px (-3974079/10000000000) (3974079/10000000000) pt103.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (150451973/2500000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (159821433/2500000000) := imul_nn (150451973/2500000000) (159821433/2500000000) hp4 hc4 (by norm_num)
  have hi4 : (970363711/2000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (1227152559/2500000000) := imul_nn (970363711/2000000000) (1227152559/2500000000) hp4 hs4 (by norm_num)
  have hS4 : (18176553917/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (3660822273/2000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (1828575169/1250000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (14783789113/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (1829167/4194304) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (1852313/4194304) := rpow_mid 5 (by norm_num) rp57 rp58 h1 h2
  have hx5 : (877429/524288) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (881291/524288) := imul_nn (877429/524288) (881291/524288) hT hL5 (by norm_num)
  have hd5 := dtrig _ (3435/2048) (1931/524288) (by norm_num) hx5
  have hc5 : (-1099110831/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-41034351/400000000) := cos_encl2 _ (3435/2048) (isub (-1099110831/10000000000) (-41034351/400000000) (imul_py (-1062488407/10000000000) (-1062481199/10000000000) pt104.1 hd5.1 (by norm_num)) (imul_px (-4577803/1250000000) (4577803/1250000000) pt104.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (4969707517/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (9947308959/10000000000) := sin_encl2 _ (3435/2048) (iadd (4969707517/5000000000) (9947308959/10000000000) (imul_nn (397733131/400000000) (4971697859/5000000000) pt104.2 hd5.1 (by norm_num)) (imul_nx (-3913241/10000000000) (3913241/10000000000) pt104.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-485395737/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-2236923/50000000) := imul_px (-485395737/10000000000) (-2236923/50000000) hp5 hc5 (by norm_num)
  have hi5 : (2167326209/5000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (4392988611/10000000000) := imul_nn (2167326209/5000000000) (4392988611/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (884557909/500000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (3571345353/2000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (1896325377/1000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (4794194431/2500000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (6660173/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6754063/16777216) := rpow_mid 6 (by norm_num) rp60 rp61 h1 h2
  have hx6 : (976827/524288) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (981061/524288) := imul_nn (976827/524288) (981061/524288) hT hL6 (by norm_num)
  have hd6 := dtrig _ (239/128) (2117/524288) (by norm_num) hx6
  have hc6 : (-2959324393/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-2882064713/10000000000) := cos_encl2 _ (239/128) (isub (-2959324393/10000000000) (-2882064713/10000000000) (imul_py (-2920706459/10000000000) (-2920682647/10000000000) pt105.1 hd6.1 (by norm_num)) (imul_px (-19308967/5000000000) (19308967/5000000000) pt105.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (9552096107/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (9575760867/10000000000) := sin_encl2 _ (239/128) (iadd (9552096107/10000000000) (9575760867/10000000000) (imul_nn (9563889503/10000000000) (9563967471/10000000000) pt105.2 hd6.1 (by norm_num)) (imul_nx (-2948349/2500000000) (2948349/2500000000) pt105.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-148918207/1250000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-17876783/156250000) := imul_px (-148918207/1250000000) (-17876783/156250000) hp6 hc6 (by norm_num)
  have hi6 : (947991201/2500000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (481868477/1250000000) := imul_nn (947991201/2500000000) (481868477/1250000000) hp6 hs6 (by norm_num)
  have hS6 : (4124953131/2500000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (16712612653/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (11377609287/5000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (1151586277/500000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (768911/2097152) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (3122761/8388608) := rpow_mid 7 (by norm_num) rp63 rp64 h1 h2
  have hx7 : (2121733/1048576) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (2130939/1048576) := imul_nn (2121733/1048576) (2130939/1048576) hT hL7 (by norm_num)
  have hd7 := dtrig _ (4153/2048) (4603/1048576) (by norm_num) hx7
  have hc7 : (-556536517/1250000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-273341579/625000000) := cos_encl2 _ (4153/2048) (isub (-556536517/1250000000) (-273341579/625000000) (imul_py (-110322499/250000000) (-27580359/62500000) pt106.1 hd7.1 (by norm_num)) (imul_px (-2462011/625000000) (2462011/625000000) pt106.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (4477093737/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (8993017107/10000000000) := sin_encl2 _ (4153/2048) (iadd (4477093737/5000000000) (8993017107/10000000000) (imul_nn (8973559059/10000000000) (4486822761/5000000000) pt106.2 hd7.1 (by norm_num)) (imul_nx (-3874317/2000000000) (3874317/2000000000) pt106.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-1657419711/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-1603510641/10000000000) := imul_px (-1657419711/10000000000) (-1603510641/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (820752769/2500000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (6538593/19531250) := imul_nn (820752769/2500000000) (6538593/19531250) hp7 hs7 (by norm_num)
  have hS7 : (14842392813/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (3777275503/2500000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (520764593/200000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (6594871289/2500000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (2871005/8388608) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (5836059/16777216) := rpow_mid 8 (by norm_num) rp66 rp67 h1 h2
  have hx8 : (2267329/1048576) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (2277183/1048576) := imul_nn (2267329/1048576) (2277183/1048576) hT hL8 (by norm_num)
  have hd8 := dtrig _ (2219/1024) (4927/1048576) (by norm_num) hx8
  have hc8 : (-5653868171/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-5576043919/10000000000) := cos_encl2 _ (2219/1024) (isub (-5653868171/10000000000) (-5576043919/10000000000) (imul_py (-2807493519/5000000000) (-1403731263/2500000000) pt107.1 hd8.1 (by norm_num)) (imul_px (-38881133/10000000000) (38881133/10000000000) pt107.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8 : (8248301377/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (1660231921/2000000000) := sin_encl2 _ (2219/1024) (iadd (8248301377/10000000000) (1660231921/2000000000) (imul_nn (8274684817/10000000000) (1654955233/2000000000) pt107.2 hd8.1 (by norm_num)) (imul_nx (-329793/125000000) (329793/125000000) pt107.1 hd8.2 (by norm_num)) (by norm_num))
  have hr8 : (-1966733231/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-1908403631/10000000000) := imul_px (-1966733231/10000000000) (-1908403631/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (88218281/312500000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (180475627/625000000) := imul_nn (88218281/312500000) (180475627/625000000) hp8 hs8 (by norm_num)
  have hS8 : (6437829791/5000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (13200698381/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (14430607321/5000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (7316773797/2500000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (5403665/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (5497229/16777216) := rpow_mid 9 (by norm_num) rp69 rp70 h1 h2
  have hx9 : (2395755/1048576) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (2405781/1048576) := imul_nn (2395755/1048576) (2405781/1048576) hT hL9 (by norm_num)
  have hd9 := dtrig _ (4689/2048) (5013/1048576) (by norm_num) hx9
  have hc9 : (-331022943/500000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-3274210471/5000000000) := cos_encl2 _ (4689/2048) (isub (-331022943/500000000) (-3274210471/5000000000) (imul_py (-263379101/400000000) (-6584402277/10000000000) pt108.1 hd9.1 (by norm_num)) (imul_px (-7196267/2000000000) (7196267/2000000000) pt108.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9 : (3747349757/5000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (7557743263/10000000000) := sin_encl2 _ (4689/2048) (iadd (3747349757/5000000000) (7557743263/10000000000) (imul_nn (7526178383/10000000000) (3763132197/5000000000) pt108.2 hd9.1 (by norm_num)) (imul_nx (-31478869/10000000000) (31478869/10000000000) pt108.1 hd9.2 (by norm_num)) (by norm_num))
  have hr9 : (-1084631039/5000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-2109138551/10000000000) := imul_px (-1084631039/5000000000) (-2109138551/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (37717489/156250000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (619093261/2500000000) := imul_nn (37717489/156250000) (619093261/2500000000) hp9 hs9 (by norm_num)
  have hS9 : (167287461/156250000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (1109155983/1000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (15637566969/5000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (3967933529/1250000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2558967/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (2605419/8388608) := rpow_mid 10 (by norm_num) rp72 rp73 h1 h2
  have hx10 : (2510635/1048576) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (2521301/1048576) := imul_nn (2510635/1048576) (2521301/1048576) hT hL10 (by norm_num)
  have hd10 := dtrig _ (2457/1024) (5333/1048576) (by norm_num) hx10
  have hc10 : (-3702176877/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (-7335507121/10000000000) := cos_encl2 _ (2457/1024) (isub (-3702176877/5000000000) (-7335507121/10000000000) (imul_py (-3684989049/5000000000) (-7369882777/10000000000) pt109.1 hd10.1 (by norm_num)) (imul_px (-4296957/1250000000) (4296957/1250000000) pt109.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10 : (672138059/1000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (3398217309/5000000000) := sin_encl2 _ (2457/1024) (iadd (672138059/1000000000) (3398217309/5000000000) (imul_nn (1351772779/2000000000) (6758951313/10000000000) pt109.2 hd10.1 (by norm_num)) (imul_nx (-7496661/2000000000) (7496661/2000000000) pt109.1 hd10.2 (by norm_num)) (by norm_num))
  have hr10 : (-2299719329/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (-1118857899/5000000000) := imul_px (-2299719329/10000000000) (-1118857899/5000000000) hp10 hc10 (by norm_num)
  have hi10 : (12814843/62500000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (1055452817/5000000000) := imul_nn (12814843/62500000) (1055452817/5000000000) hp10 hs10 (by norm_num)
  have hS10 : (336267127/400000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (138341313/156250000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (16662754409/5000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (16927186933/5000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (4872497/16777216) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4964641/16777216) := rpow_mid 11 (by norm_num) rp75 rp76 h1 h2
  have hx11 : (1307223/524288) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (1312681/524288) := imul_nn (1307223/524288) (1312681/524288) hT hL11 (by norm_num)
  have hd11 := dtrig _ (5117/2048) (2729/524288) (by norm_num) hx11
  have hc11 : (-8033873333/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-7971340019/10000000000) := cos_encl2 _ (5117/2048) (isub (-8033873333/10000000000) (-7971340019/10000000000) (imul_py (-4001330441/5000000000) (-800255247/1000000000) pt110.1 hd11.1 (by norm_num)) (imul_px (-31212451/10000000000) (31212451/10000000000) pt110.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11 : (5954714199/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (1207621121/2000000000) := sin_encl2 _ (5117/2048) (iadd (5954714199/10000000000) (1207621121/2000000000) (imul_nn (1199273857/2000000000) (5996450519/10000000000) pt110.2 hd11.1 (by norm_num)) (imul_nx (-20827543/5000000000) (20827543/5000000000) pt110.1 hd11.2 (by norm_num)) (by norm_num))
  have hr11 : (-594337239/2500000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-578766023/2500000000) := imul_px (-594337239/2500000000) (-578766023/2500000000) hp11 hc11 (by norm_num)
  have hi11 : (864694329/5000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (71470801/400000000) := imul_nn (864694329/5000000000) (71470801/400000000) hp11 hs11 (by norm_num)
  have hS11 : (6029329219/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (326938997/500000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (8763724369/2500000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (35641143891/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have e1 := imul_py (-402288219/1250000000) (-146022817/500000000) hM hS11 (by norm_num)
  have e2 := imul_nn (36451616047/10000000000) (37214366259/10000000000) hT hI11 (by norm_num)
  have e3 := icmul (-6537709629/2500000000) (-6366426253/2500000000) (((11:ℕ)):ℝ) (by positivity) hr11 (by norm_num)
  have hPR : (7082471779/10000000000) ≤ PRe 11 σ t ∧ PRe 11 σ t ≤ (8828204907/10000000000) := iadd (7082471779/10000000000) (8828204907/10000000000) (iadd (6646662059/2000000000) (34293909919/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (1253912061/2000000000) (3413702887/5000000000) hT hS11 (by norm_num)
  have f2 := imul_py (-17542125509/10000000000) (-4244928991/2500000000) hM hI11 (by norm_num)
  have f3 := icmul (9511637619/5000000000) (786178811/400000000) (((11:ℕ)):ℝ) (by positivity) hi11 (by norm_num)
  have hPI : (1797402997/5000000000) ≤ PIm 11 σ t ∧ PIm 11 σ t ≤ (1069251209/2000000000) := isub (1797402997/5000000000) (1069251209/2000000000) (isub (23249276269/10000000000) (24369531283/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (7082471779/10000000000)^2 ≤ PRe 11 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (1797402997/5000000000)^2 ≤ PIm 11 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 11 σ t (65/128) (33/64) (2673/2560) (4964641/16777216) (7082471779/10000000000) (1797402997/5000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp11.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx6 (σ t : ℝ) (h1 : (65/128) ≤ σ) (h2 : σ ≤ (33/64)) (h3 : (2673/2560) ≤ t) (h4 : t ≤ (671/640)) : ZC σ t := by
  refine ⟨11, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (2673/2560) ≤ t ∧ t ≤ (671/640) := ⟨h3, h4⟩
  have hM : (-63/128) ≤ σ - 1 ∧ σ - 1 ≤ (-31/64) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (5867745/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11799217/16777216) := rpow_mid 2 (by norm_num) rp48 rp49 h1 h2
  have hx2 : (758617/1048576) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (762023/1048576) := imul_nn (758617/1048576) (762023/1048576) hT hL2 (by norm_num)
  have hd2 := dtrig _ (1485/2048) (1703/1048576) (by norm_num) hx2
  have hc2 : (14947131/20000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (749511781/1000000000) := cos_encl2 _ (1485/2048) (isub (14947131/20000000) (749511781/1000000000) (imul_nn (7484336719/10000000000) (7484346591/10000000000) pt116.1 hd2.1 (by norm_num)) (imul_px (-10771219/10000000000) (10771219/10000000000) pt116.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (6619921221/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (1328848147/2000000000) := sin_encl2 _ (1485/2048) (iadd (6619921221/10000000000) (1328848147/2000000000) (imul_nn (1658019151/2500000000) (829010669/1250000000) pt116.2 hd2.1 (by norm_num)) (imul_px (-12155383/10000000000) (12155383/10000000000) pt116.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (653460273/1250000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (5271227449/10000000000) := imul_nn (653460273/1250000000) (5271227449/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (4630566793/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (934563139/2000000000) := imul_nn (4630566793/10000000000) (934563139/2000000000) hp2 hs2 (by norm_num)
  have hS2 : (1903460273/1250000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (15271227449/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (4630566793/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (934563139/2000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9521473/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (300111/524288) := rpow_mid 3 (by norm_num) rp51 rp52 h1 h2
  have hx3 : (601359/524288) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (603889/524288) := imul_nn (601359/524288) (603889/524288) hT hL3 (by norm_num)
  have hd3 := dtrig _ (1177/1024) (1265/524288) (by norm_num) hx3
  have hc3 : (4068192673/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (514029911/1250000000) := cos_encl2 _ (1177/1024) (isub (4068192673/10000000000) (514029911/1250000000) (imul_nn (4090210027/10000000000) (2045110967/5000000000) pt117.1 hd3.1 (by norm_num)) (imul_px (-11008677/5000000000) (11008677/5000000000) pt117.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (227883723/250000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (9135113227/10000000000) := sin_encl2 _ (1177/1024) (iadd (227883723/250000000) (9135113227/10000000000) (imul_nn (17822691/19531250) (1825048871/2000000000) pt117.2 hd3.1 (by norm_num)) (imul_px (-1233609/1250000000) (1233609/1250000000) pt117.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (2308797043/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (2353912821/10000000000) := imul_nn (2308797043/10000000000) (2353912821/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (206927177/400000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (1045817553/2000000000) := imul_nn (206927177/400000000) (1045817553/2000000000) hp3 hs3 (by norm_num)
  have hS3 : (17536479227/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (1762514027/1000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (4901873109/5000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (495095173/500000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (8208855/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (8298249/16777216) := rpow_mid 4 (by norm_num) rp54 rp55 h1 h2
  have hx4 : (1517799/1048576) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1524505/1048576) := imul_nn (1517799/1048576) (1524505/1048576) hT hL4 (by norm_num)
  have hd4 := dtrig _ (2971/2048) (3353/1048576) (by norm_num) hx4
  have hc4 : (1166488849/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (1229987601/10000000000) := cos_encl2 _ (2971/2048) (isub (1166488849/10000000000) (1229987601/10000000000) (imul_nn (1198235161/10000000000) (1198241289/10000000000) pt118.1 hd4.1 (by norm_num)) (imul_px (-3968289/1250000000) (3968289/1250000000) pt118.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (9924069001/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (4965891461/5000000000) := sin_encl2 _ (2971/2048) (iadd (9924069001/10000000000) (4965891461/5000000000) (imul_nn (4963950291/5000000000) (9927951341/10000000000) pt118.2 hd4.1 (by norm_num)) (imul_px (-3831581/10000000000) (3831581/10000000000) pt118.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (57074653/1000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (304184657/5000000000) := imul_nn (57074653/1000000000) (304184657/5000000000) hp4 hc4 (by norm_num)
  have hi4 : (303481681/625000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (982480141/2000000000) := imul_nn (303481681/625000000) (982480141/2000000000) hp4 hs4 (by norm_num)
  have hS4 : (18107225757/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (1139594349/625000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (7329726557/5000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (2962860833/2000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (1829167/4194304) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (1852313/4194304) := rpow_mid 5 (by norm_num) rp57 rp58 h1 h2
  have hx5 : (881055/524288) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (884833/524288) := imul_nn (881055/524288) (884833/524288) hT hL5 (by norm_num)
  have hd5 := dtrig _ (3449/2048) (1889/524288) (by norm_num) hx5
  have hc5 : (-23324687/200000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-1094629279/10000000000) := cos_encl2 _ (3449/2048) (isub (-23324687/200000000) (-1094629279/10000000000) (imul_py (-282608871/2500000000) (-226085629/2000000000) pt119.1 hd5.1 (by norm_num)) (imul_px (-17899433/5000000000) (17899433/5000000000) pt119.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (9931762911/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (4969986641/5000000000) := sin_encl2 _ (3449/2048) (iadd (9931762911/10000000000) (4969986641/5000000000) (imul_nn (198716717/200000000) (9935900343/10000000000) pt119.2 hd5.1 (by norm_num)) (imul_nx (-4072939/10000000000) (4072939/10000000000) pt119.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-515039217/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-19095037/400000000) := imul_px (-515039217/10000000000) (-19095037/400000000) hp5 hc5 (by norm_num)
  have hi5 : (4331315271/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (2194874493/5000000000) := imul_nn (4331315271/10000000000) (2194874493/5000000000) hp5 hs5 (by norm_num)
  have hS5 : (879609327/500000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (17756133659/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (3798153677/2000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (19204053151/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (6660173/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6754063/16777216) := rpow_mid 6 (by norm_num) rp60 rp61 h1 h2
  have hx6 : (1961335/1048576) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (1969801/1048576) := imul_nn (1961335/1048576) (1969801/1048576) hT hL6 (by norm_num)
  have hd6 := dtrig _ (3839/2048) (4233/1048576) (by norm_num) hx6
  have hc6 : (-605839501/2000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-2952130293/10000000000) := cos_encl2 _ (3839/2048) (isub (-605839501/2000000000) (-2952130293/10000000000) (imul_py (-747669021/2500000000) (-1495325857/5000000000) pt120.1 hd6.1 (by norm_num)) (imul_px (-38521421/10000000000) (38521421/10000000000) pt120.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (9530168419/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (2388598079/2500000000) := sin_encl2 _ (3839/2048) (iadd (9530168419/10000000000) (2388598079/2500000000) (imul_nn (954224149/1000000000) (1908463849/2000000000) pt120.2 hd6.1 (by norm_num)) (imul_nx (-12073071/10000000000) (12073071/10000000000) pt120.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-1219474721/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-146491069/1250000000) := imul_px (-1219474721/10000000000) (-146491069/1250000000) hp6 hc6 (by norm_num)
  have hi6 : (3783260011/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (3846345403/10000000000) := imul_nn (3783260011/10000000000) (3846345403/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (16372711819/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (16584205107/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (5693507099/2500000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (11525199277/5000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (768911/2097152) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (3122761/8388608) := rpow_mid 7 (by norm_num) rp63 rp64 h1 h2
  have hx7 : (532625/262144) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (534895/262144) := imul_nn (532625/262144) (534895/262144) hT hL7 (by norm_num)
  have hd7 := dtrig _ (2085/1024) (1135/262144) (by norm_num) hx7
  have hc7 : (-2262964217/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-4448500191/10000000000) := cos_encl2 _ (2085/1024) (isub (-2262964217/5000000000) (-4448500191/10000000000) (imul_py (-4487235343/10000000000) (-2243596641/5000000000) pt121.1 hd7.1 (by norm_num)) (imul_px (-38693091/10000000000) (38693091/10000000000) pt121.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (4458597103/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (2239033643/2500000000) := sin_encl2 _ (2085/1024) (iadd (4458597103/5000000000) (2239033643/2500000000) (imul_nn (4468311253/5000000000) (279272071/312500000) pt121.2 hd7.1 (by norm_num)) (imul_nx (-194283/100000000) (194283/100000000) pt121.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-336966343/2000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-1631021847/10000000000) := imul_px (-336966343/2000000000) (-1631021847/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (3269447667/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (666805929/2000000000) := imul_nn (3269447667/10000000000) (666805929/2000000000) hp7 hs7 (by norm_num)
  have hS7 : (1835985013/1250000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (747659163/500000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (26043476063/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (26384428199/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (2871005/8388608) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (5836059/16777216) := rpow_mid 8 (by norm_num) rp66 rp67 h1 h2
  have hx8 : (2276699/1048576) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (2286245/1048576) := imul_nn (2276699/1048576) (2286245/1048576) hT hL8 (by norm_num)
  have hd8 := dtrig _ (557/256) (4773/1048576) (by norm_num) hx8
  have hc8 : (-1431234129/2500000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-5649998071/10000000000) := cos_encl2 _ (557/256) (isub (-1431234129/2500000000) (-5649998071/10000000000) (imul_py (-1137499351/2000000000) (-710929729/1250000000) pt122.1 hd8.1 (by norm_num)) (imul_px (-37439761/10000000000) (37439761/10000000000) pt122.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8 : (8199132669/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (8250995573/10000000000) := sin_encl2 _ (557/256) (iadd (8199132669/10000000000) (8250995573/10000000000) (imul_nn (1645004303/2000000000) (8225106727/10000000000) pt122.2 hd8.1 (by norm_num)) (imul_nx (-12944423/5000000000) (12944423/5000000000) pt122.1 hd8.2 (by norm_num)) (by norm_num))
  have hr8 : (-1991454797/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-966857237/5000000000) := imul_px (-1991454797/10000000000) (-966857237/5000000000) hp8 hc8 (by norm_num)
  have hi8 : (2806156979/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (2870160161/10000000000) := imul_nn (2806156979/10000000000) (2870160161/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (12696425307/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (6509734393/5000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (14424816521/5000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (731364709/250000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (5403665/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (5497229/16777216) := rpow_mid 9 (by norm_num) rp69 rp70 h1 h2
  have hx9 : (2405437/1048576) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (2415555/1048576) := imul_nn (2405437/1048576) (2415555/1048576) hT hL9 (by norm_num)
  have hd9 := dtrig _ (1177/512) (5059/1048576) (by norm_num) hx9
  have hc9 : (-6690032133/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-1654481059/2500000000) := cos_encl2 _ (1177/512) (isub (-6690032133/10000000000) (-1654481059/2500000000) (imul_py (-6654016907/10000000000) (-3326969731/5000000000) pt123.1 hd9.1 (by norm_num)) (imul_px (-18007613/5000000000) (18007613/5000000000) pt123.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9 : (3716332407/5000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (1874239537/2500000000) := sin_encl2 _ (1177/512) (iadd (3716332407/5000000000) (1874239537/2500000000) (imul_nn (186619201/250000000) (3732427461/5000000000) pt123.2 hd9.1 (by norm_num)) (imul_nx (-16051613/5000000000) (16051613/5000000000) pt123.1 hd9.2 (by norm_num)) (by norm_num))
  have hr9 : (-2192058483/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-2131524417/10000000000) := imul_px (-2192058483/10000000000) (-2131524417/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (2393938941/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (245645617/1000000000) := imul_nn (2393938941/10000000000) (245645617/1000000000) hp9 hs9 (by norm_num)
  have hS9 : (1313045853/1250000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (10887944369/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (31243571983/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (3171104453/1000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2558967/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (2605419/8388608) := rpow_mid 10 (by norm_num) rp72 rp73 h1 h2
  have hx10 : (1260505/524288) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (1265703/524288) := imul_nn (1260505/524288) (1265703/524288) hT hL10 (by norm_num)
  have hd10 := dtrig _ (2467/1024) (2599/524288) (by norm_num) hx10
  have hc10 : (-3734389051/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (-925299069/1250000000) := cos_encl2 _ (2467/1024) (isub (-3734389051/5000000000) (-925299069/1250000000) (imul_py (-232363469/312500000) (-3717769823/5000000000) pt124.1 hd10.1 (by norm_num)) (imul_px (-16573547/5000000000) (16573547/5000000000) pt124.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10 : (6649715661/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (6723517629/10000000000) := sin_encl2 _ (2467/1024) (iadd (6649715661/10000000000) (6723517629/10000000000) (imul_nn (1337315113/2000000000) (267466309/400000000) pt124.2 hd10.1 (by norm_num)) (imul_nx (-35996/9765625) (35996/9765625) pt124.1 hd10.2 (by norm_num)) (by norm_num))
  have hr10 : (-9061441/39062500) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (-3612991/16000000) := imul_px (-9061441/39062500) (-3612991/16000000) hp10 hc10 (by norm_num)
  have hi10 : (253564163/1250000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (65258073/312500000) := imul_nn (253564163/1250000000) (65258073/312500000) hp10 hs10 (by norm_num)
  have hS10 : (1023079741/1250000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (4314912497/5000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (33272085287/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (16899651433/5000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (4872497/16777216) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4964641/16777216) := rpow_mid 11 (by norm_num) rp75 rp76 h1 h2
  have hx11 : (1312573/524288) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (1318083/524288) := imul_nn (1312573/524288) (1318083/524288) hT hL11 (by norm_num)
  have hd11 := dtrig _ (2569/1024) (2755/524288) (by norm_num) hx11
  have hc11 : (-1618960623/2000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-1004067229/1250000000) := cos_encl2 _ (2569/1024) (isub (-1618960623/2000000000) (-1004067229/1250000000) (imul_py (-8063726139/10000000000) (-1007951851/1250000000) pt125.1 hd11.1 (by norm_num)) (imul_px (-1942311/625000000) (1942311/625000000) pt125.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11 : (5871623703/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (5956451013/10000000000) := sin_encl2 _ (2569/1024) (iadd (5871623703/10000000000) (5956451013/10000000000) (imul_nn (1478499133/2500000000) (739259773/1250000000) pt125.2 hd11.1 (by norm_num)) (imul_nx (-42372829/10000000000) (42372829/10000000000) pt125.1 hd11.2 (by norm_num)) (by norm_num))
  have hr11 : (-2395379033/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-583209343/2500000000) := imul_px (-2395379033/10000000000) (-583209343/2500000000) hp11 hc11 (by norm_num)
  have hi11 : (1705257229/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (1762607153/10000000000) := imul_nn (1705257229/10000000000) (1762607153/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (1157851779/2000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (3148493811/5000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (8744335629/2500000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (35561910019/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have e1 := imul_py (-774824649/2500000000) (-2804172277/10000000000) hM hS11 (by norm_num)
  have e2 := imul_nn (1460850571/400000000) (9321110009/2500000000) hT hI11 (by norm_num)
  have e3 := icmul (-26349169363/10000000000) (-6415302773/2500000000) (((11:ℕ)):ℝ) (by positivity) hr11 (by norm_num)
  have hPR : (1768199079/2500000000) ≤ PRe 11 σ t ∧ PRe 11 σ t ≤ (8819056667/10000000000) := iadd (1768199079/2500000000) (8819056667/10000000000) (iadd (33421965679/10000000000) (34480267759/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (15112001/25000000) (165049949/250000000) hT hS11 (by norm_num)
  have f2 := imul_py (-4375781897/2500000000) (-16942150281/10000000000) hM hI11 (by norm_num)
  have f3 := icmul (18757829519/10000000000) (19388678683/10000000000) (((11:ℕ)):ℝ) (by positivity) hi11 (by norm_num)
  have hPI : (1799135999/5000000000) ≤ PIm 11 σ t ∧ PIm 11 σ t ≤ (5347296029/10000000000) := isub (1799135999/5000000000) (5347296029/10000000000) (isub (22986950681/10000000000) (6026281387/2500000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (1768199079/2500000000)^2 ≤ PRe 11 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (1799135999/5000000000)^2 ≤ PIm 11 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 11 σ t (65/128) (33/64) (671/640) (4964641/16777216) (1768199079/2500000000) (1799135999/5000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp11.2 hdR hdI (by norm_num)

theorem cover (σ t : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (33/64)) (h3 : (33/32) ≤ t) (h4 : t ≤ (671/640)) : ZC σ t := by
  rcases le_total t (1331/1280) with g1 | g1
  · 
    rcases le_total σ (65/128) with g2 | g2
    · 
      rcases le_total t (2651/2560) with g3 | g3
      · 
        exact bx0 σ t h1 g2 h3 g3
      · 
        exact bx1 σ t h1 g2 g3 g1
    · 
      exact bx2 σ t g2 h2 h3 g1
  · 
    rcases le_total σ (65/128) with g4 | g4
    · 
      rcases le_total t (2673/2560) with g5 | g5
      · 
        exact bx3 σ t h1 g4 g1 g5
      · 
        exact bx4 σ t h1 g4 g5 h4
    · 
      rcases le_total t (2673/2560) with g6 | g6
      · 
        exact bx5 σ t g4 h2 g1 g6
      · 
        exact bx6 σ t g4 h2 g6 h4

theorem zeta_ne_zero_rect (s : ℂ) : (1/2) ≤ s.re → s.re ≤ (33/64) → (33/32) ≤ |s.im| → |s.im| ≤ (671/640) → riemannZeta s ≠ 0 := by
  intro h1 h2 h0 h3
  exact zeta_of_ZC s (by linarith) (by linarith) (cover s.re |s.im| h1 h2 h0 h3)

end RB_T110_c29
end EM

#print axioms EM.RB_T110_c29.zeta_ne_zero_rect
