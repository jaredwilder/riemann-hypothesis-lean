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

namespace RB_T110_c33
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

theorem pt0 : ((1506544051/2000000000) ≤ Real.cos (735/1024) ∧ Real.cos (735/1024) ≤ (58849377/78125000)) ∧ ((1644272741/2500000000) ≤ Real.sin (735/1024) ∧ Real.sin (735/1024) ≤ (1315418193/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp1 : (11546379/16777216) ≤ (((2:ℕ)):ℝ)^(-((69/128):ℝ)) :=
  rpow_lo 2 (by norm_num) (69/128) 69 128 (11546379/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp2 : (((2:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (1451135/2097152) :=
  rpow_hi 2 (by norm_num) (17/32) 68 128 (1451135/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt3 : ((4196875093/10000000000) ≤ Real.cos (1165/1024) ∧ Real.cos (1165/1024) ≤ (2098437547/5000000000)) ∧ ((9076686589/10000000000) ≤ Real.sin (1165/1024) ∧ Real.sin (1165/1024) ≤ (907668659/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp4 : (2319859/4194304) ≤ (((3:ℕ)):ℝ)^(-((69/128):ℝ)) :=
  rpow_lo 3 (by norm_num) (69/128) 69 128 (2319859/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp5 : (((3:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (9359429/16777216) :=
  rpow_hi 3 (by norm_num) (17/32) 68 128 (9359429/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt6 : ((1348374889/10000000000) ≤ Real.cos (735/512) ∧ Real.cos (735/512) ≤ (134837489/1000000000)) ∧ ((1981735453/2000000000) ≤ Real.sin (735/512) ∧ Real.sin (735/512) ≤ (4954338633/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp7 : (7946425/16777216) ≤ (((4:ℕ)):ℝ)^(-((69/128):ℝ)) :=
  rpow_lo 4 (by norm_num) (69/128) 69 128 (7946425/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp8 : (((4:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (8032961/16777216) :=
  rpow_hi 4 (by norm_num) (17/32) 68 128 (8032961/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt9 : ((-477807669/5000000000) ≤ Real.cos (3413/2048) ∧ Real.cos (3413/2048) ≤ (-955615337/10000000000)) ∧ ((1990847049/2000000000) ≤ Real.sin (3413/2048) ∧ Real.sin (3413/2048) ≤ (4977117623/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp10 : (7045815/16777216) ≤ (((5:ℕ)):ℝ)^(-((69/128):ℝ)) :=
  rpow_lo 5 (by norm_num) (69/128) 69 128 (7045815/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp11 : (((5:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (7134971/16777216) :=
  rpow_hi 5 (by norm_num) (17/32) 68 128 (7134971/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt12 : ((-1404215367/5000000000) ≤ Real.cos (475/256) ∧ Real.cos (475/256) ≤ (-2808430733/10000000000)) ∧ ((4798768509/5000000000) ≤ Real.sin (475/256) ∧ Real.sin (475/256) ≤ (9597537019/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp13 : (3193137/8388608) ≤ (((6:ℕ)):ℝ)^(-((69/128):ℝ)) :=
  rpow_lo 6 (by norm_num) (69/128) 69 128 (3193137/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp14 : (((6:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (404769/1048576) :=
  rpow_hi 6 (by norm_num) (17/32) 68 128 (404769/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt15 : ((-171944967/400000000) ≤ Real.cos (4127/2048) ∧ Real.cos (4127/2048) ≤ (-2149312087/5000000000)) ∧ ((361157761/400000000) ≤ Real.sin (4127/2048) ∧ Real.sin (4127/2048) ≤ (4514472013/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp16 : (5877045/16777216) ≤ (((7:ℕ)):ℝ)^(-((69/128):ℝ)) :=
  rpow_lo 7 (by norm_num) (69/128) 69 128 (5877045/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp17 : (((7:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (2983539/8388608) :=
  rpow_hi 7 (by norm_num) (17/32) 68 128 (2983539/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp18 : (5742011/8388608) ≤ (((2:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 2 (by norm_num) (35/64) 70 128 (5742011/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp19 : (((2:ℕ)):ℝ)^(-((69/128):ℝ)) ≤ (721649/1048576) :=
  rpow_hi 2 (by norm_num) (69/128) 69 128 (721649/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp20 : (9200133/16777216) ≤ (((3:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 3 (by norm_num) (35/64) 70 128 (9200133/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp21 : (((3:ℕ)):ℝ)^(-((69/128):ℝ)) ≤ (9279441/16777216) :=
  rpow_hi 3 (by norm_num) (69/128) 69 128 (9279441/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp22 : (3930413/8388608) ≤ (((4:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 4 (by norm_num) (35/64) 70 128 (3930413/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp23 : (((4:ℕ)):ℝ)^(-((69/128):ℝ)) ≤ (3973215/8388608) :=
  rpow_hi 4 (by norm_num) (69/128) 69 128 (3973215/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp24 : (6957777/16777216) ≤ (((5:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 5 (by norm_num) (35/64) 70 128 (6957777/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp25 : (((5:ℕ)):ℝ)^(-((69/128):ℝ)) ≤ (1761455/4194304) :=
  rpow_hi 5 (by norm_num) (69/128) 69 128 (1761455/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp26 : (6297501/16777216) ≤ (((6:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 6 (by norm_num) (35/64) 70 128 (6297501/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp27 : (((6:ℕ)):ℝ)^(-((69/128):ℝ)) ≤ (6386279/16777216) :=
  rpow_hi 6 (by norm_num) (69/128) 69 128 (6386279/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt28 : ((3747026763/5000000000) ≤ Real.cos (741/1024) ∧ Real.cos (741/1024) ≤ (7494053527/10000000000)) ∧ ((6621114841/10000000000) ≤ Real.sin (741/1024) ∧ Real.sin (741/1024) ≤ (3310557421/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt29 : ((82249763/200000000) ≤ Real.cos (2349/2048) ∧ Real.cos (2349/2048) ≤ (4112488151/10000000000)) ∧ ((364609251/400000000) ≤ Real.sin (2349/2048) ∧ Real.sin (2349/2048) ≤ (2278807819/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt30 : ((24643353/200000000) ≤ Real.cos (741/512) ∧ Real.cos (741/512) ≤ (1232167651/10000000000)) ∧ ((1984759561/2000000000) ≤ Real.sin (741/512) ∧ Real.sin (741/512) ≤ (4961898903/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt31 : ((-21929367/200000000) ≤ Real.cos (1721/1024) ∧ Real.cos (1721/1024) ≤ (-1096468349/10000000000)) ∧ ((993970609/1000000000) ≤ Real.sin (1721/1024) ∧ Real.sin (1721/1024) ≤ (9939706091/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt32 : ((-2953378677/10000000000) ≤ Real.cos (3831/2048) ∧ Real.cos (3831/2048) ≤ (-738344669/2500000000)) ∧ ((9553928741/10000000000) ≤ Real.sin (3831/2048) ∧ Real.sin (3831/2048) ≤ (4776964371/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt33 : ((-2223959753/5000000000) ≤ Real.cos (4161/2048) ∧ Real.cos (4161/2048) ≤ (-889583901/2000000000)) ∧ ((8956339211/10000000000) ≤ Real.sin (4161/2048) ∧ Real.sin (4161/2048) ≤ (2239084803/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt34 : ((-1130259293/2000000000) ≤ Real.cos (4447/2048) ∧ Real.cos (4447/2048) ≤ (-353206029/625000000)) ∧ ((8250021107/10000000000) ≤ Real.sin (4447/2048) ∧ Real.sin (4447/2048) ≤ (2062505277/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp35 : (683609/2097152) ≤ (((8:ℕ)):ℝ)^(-((69/128):ℝ)) :=
  rpow_lo 8 (by norm_num) (69/128) 69 128 (683609/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp36 : (((8:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (347403/1048576) :=
  rpow_hi 8 (by norm_num) (17/32) 68 128 (347403/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp37 : (723547/2097152) ≤ (((7:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 7 (by norm_num) (35/64) 70 128 (723547/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp38 : (((7:ℕ)):ℝ)^(-((69/128):ℝ)) ≤ (2938525/8388608) :=
  rpow_hi 7 (by norm_num) (69/128) 69 128 (2938525/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp39 : (2840079/4194304) ≤ (((2:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 2 (by norm_num) (9/16) 36 64 (2840079/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp40 : (((2:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (11484027/16777216) :=
  rpow_hi 2 (by norm_num) (35/64) 35 64 (11484027/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp41 : (9043553/16777216) ≤ (((3:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 3 (by norm_num) (9/16) 36 64 (9043553/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp42 : (((3:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (4600069/8388608) :=
  rpow_hi 3 (by norm_num) (35/64) 35 64 (4600069/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp43 : (7692385/16777216) ≤ (((4:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 4 (by norm_num) (9/16) 36 64 (7692385/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp44 : (((4:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (7860831/16777216) :=
  rpow_hi 4 (by norm_num) (35/64) 35 64 (7860831/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp45 : (1696247/4194304) ≤ (((5:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 5 (by norm_num) (9/16) 36 64 (1696247/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp46 : (((5:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (3478891/8388608) :=
  rpow_hi 5 (by norm_num) (35/64) 35 64 (3478891/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp47 : (765455/2097152) ≤ (((6:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 6 (by norm_num) (9/16) 36 64 (765455/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp48 : (((6:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (3148753/8388608) :=
  rpow_hi 6 (by norm_num) (35/64) 35 64 (3148753/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp49 : (2807515/8388608) ≤ (((7:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 7 (by norm_num) (9/16) 36 64 (2807515/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp50 : (((7:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (5788381/16777216) :=
  rpow_hi 7 (by norm_num) (35/64) 35 64 (5788381/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx0 (σ t : ℝ) (h1 : (17/32) ≤ σ) (h2 : σ ≤ (69/128)) (h3 : (33/32) ≤ t) (h4 : t ≤ (1331/1280)) : ZC σ t := by
  refine ⟨7, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (33/32) ≤ t ∧ t ≤ (1331/1280) := ⟨h3, h4⟩
  have hM : (-15/32) ≤ σ - 1 ∧ σ - 1 ≤ (-59/128) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11546379/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (1451135/2097152) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2 : (749503/1048576) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (755777/1048576) := imul_nn (749503/1048576) (755777/1048576) hT hL2 (by norm_num)
  have hd2 := dtrig _ (735/1024) (3137/1048576) (by norm_num) hx2
  have hc2 : (7513010017/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (472024799/625000000) := cos_encl2 _ (735/1024) (isub (7513010017/10000000000) (472024799/625000000) (imul_nn (1506537309/2000000000) (58849377/78125000) pt0.1 hd2.1 (by norm_num)) (imul_px (-1229783/625000000) (1229783/625000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (655452607/1000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (3299813213/5000000000) := sin_encl2 _ (735/1024) (iadd (655452607/1000000000) (3299813213/5000000000) (imul_nn (6577061531/10000000000) (1315418193/2000000000) pt0.2 hd2.1 (by norm_num)) (imul_px (-22535461/10000000000) (22535461/10000000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (2585293683/5000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (2612959697/5000000000) := imul_nn (2585293683/5000000000) (2612959697/5000000000) hp2 hc2 (by norm_num)
  have hi2 : (2255470817/5000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (913329019/2000000000) := imul_nn (2255470817/5000000000) (913329019/2000000000) hp2 hs2 (by norm_num)
  have hS2 : (7585293683/5000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (7612959697/5000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (2255470817/5000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (913329019/2000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (2319859/4194304) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9359429/16777216) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3 : (1187977/1048576) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (1197943/1048576) := imul_nn (1187977/1048576) (1197943/1048576) hT hL3 (by norm_num)
  have hd3 := dtrig _ (1165/1024) (4983/1048576) (by norm_num) hx3
  have hc3 : (1038423461/2500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (4240008953/10000000000) := cos_encl2 _ (1165/1024) (isub (1038423461/2500000000) (4240008953/10000000000) (imul_nn (4196827703/10000000000) (2098437547/5000000000) pt3.1 hd3.1 (by norm_num)) (imul_px (-43133859/10000000000) (43133859/10000000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (226415997/250000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (9096630809/10000000000) := sin_encl2 _ (1165/1024) (iadd (226415997/250000000) (9096630809/10000000000) (imul_nn (9076584099/10000000000) (907668659/1000000000) pt3.2 hd3.1 (by norm_num)) (imul_px (-19944219/10000000000) (19944219/10000000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (287174703/1250000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (73917327/312500000) := imul_nn (287174703/1250000000) (73917327/312500000) hp3 hc3 (by norm_num)
  have hi3 : (5009204753/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (5074695957/10000000000) := imul_nn (5009204753/10000000000) (5074695957/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (1746798499/1000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (8795636929/5000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (9520146387/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (2410335263/2500000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (7946425/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (8032961/16777216) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4 : (749503/524288) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (755777/524288) := imul_nn (749503/524288) (755777/524288) hT hL4 (by norm_num)
  have hd4 := dtrig _ (735/512) (3137/524288) (by norm_num) hx4
  have hc4 : (1289063641/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (1407662001/10000000000) := cos_encl2 _ (735/512) (isub (1289063641/10000000000) (1407662001/10000000000) (imul_nn (42135961/312500000) (134837489/1000000000) pt6.1 hd4.1 (by norm_num)) (imul_px (-59287111/10000000000) (59287111/10000000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (4950216047/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (9916745069/10000000000) := sin_encl2 _ (735/512) (iadd (4950216047/5000000000) (9916745069/10000000000) (imul_nn (9908499897/10000000000) (4954338633/5000000000) pt6.2 hd4.1 (by norm_num)) (imul_px (-8067803/10000000000) (8067803/10000000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (152639263/2500000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (336995541/5000000000) := imul_nn (152639263/2500000000) (336995541/5000000000) hp4 hc4 (by norm_num)
  have hi4 : (1172319667/2500000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (237407763/500000000) := imul_nn (1172319667/2500000000) (237407763/500000000) hp4 hs4 (by norm_num)
  have hS4 : (9039271021/5000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (913263247/500000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (2841885011/2000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (1798687039/1250000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (7045815/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (7134971/16777216) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5 : (1740053/1048576) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1754859/1048576) := imul_nn (1740053/1048576) (1754859/1048576) hT hL5 (by norm_num)
  have hd5 := dtrig _ (3413/2048) (7403/1048576) (by norm_num) hx5
  have hc5 : (-1025892747/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-13833033/156250000) := cos_encl2 _ (3413/2048) (isub (-1025892747/10000000000) (-13833033/156250000) (imul_py (-477807669/5000000000) (-955591521/10000000000) pt9.1 hd5.1 (by norm_num)) (imul_px (-70277409/10000000000) (70277409/10000000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (994724047/1000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (9960981939/10000000000) := sin_encl2 _ (3413/2048) (iadd (994724047/1000000000) (9960981939/10000000000) (imul_nn (9953987163/10000000000) (4977117623/5000000000) pt9.2 hd5.1 (by norm_num)) (imul_nx (-6746693/10000000000) (6746693/10000000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-436289013/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-92949859/2500000000) := imul_px (-436289013/10000000000) (-92949859/2500000000) hp5 hc5 (by norm_num)
  have hi5 : (835495187/2000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (211809031/500000000) := imul_nn (835495187/2000000000) (211809031/500000000) hp5 hs5 (by norm_num)
  have hS5 : (17642253029/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (559170797/312500000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (1838690099/1000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (4656419233/2500000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (3193137/8388608) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (404769/1048576) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6 : (484377/262144) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (488423/262144) := imul_nn (484377/262144) (488423/262144) hT hL6 (by norm_num)
  have hd6 := dtrig _ (475/256) (2023/262144) (by norm_num) hx6
  have hc6 : (-14412481/50000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-68357041/250000000) := cos_encl2 _ (475/256) (isub (-14412481/50000000) (-68357041/250000000) (imul_py (-1404215367/5000000000) (-1404173553/5000000000) pt12.1 hd6.1 (by norm_num)) (imul_px (-37032733/5000000000) (37032733/5000000000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (4787789099/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (2404802513/2500000000) := sin_encl2 _ (475/256) (iadd (4787789099/5000000000) (2404802513/2500000000) (imul_nn (9597251231/10000000000) (9597537019/10000000000) pt12.2 hd6.1 (by norm_num)) (imul_nx (-21673033/10000000000) (21673033/10000000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-27817371/250000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-520404331/5000000000) := imul_px (-27817371/250000000) (-520404331/5000000000) hp6 hc6 (by norm_num)
  have hi6 : (455619887/1250000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (3713186297/10000000000) := imul_nn (455619887/1250000000) (3713186297/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (16529558189/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (8426328421/5000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (11015930043/5000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (22338863229/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (5877045/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (2983539/8388608) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7 : (1052099/524288) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (1060925/524288) := imul_nn (1052099/524288) (1060925/524288) hT hL7 (by norm_num)
  have hd7 := dtrig _ (4127/2048) (4413/524288) (by norm_num) hx7
  have hc7 : (-4374621967/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-4222474107/10000000000) := cos_encl2 _ (4127/2048) (isub (-4374621967/10000000000) (-4222474107/10000000000) (imul_py (-171944967/400000000) (-4298471899/10000000000) pt15.1 hd7.1 (by norm_num)) (imul_px (-2374931/312500000) (2374931/312500000) pt15.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (4496221053/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (9065126103/10000000000) := sin_encl2 _ (4127/2048) (iadd (4496221053/5000000000) (9065126103/10000000000) (imul_nn (9028624183/10000000000) (4514472013/5000000000) pt15.2 hd7.1 (by norm_num)) (imul_nx (-36182077/10000000000) (36182077/10000000000) pt15.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-194487799/1250000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-295825843/2000000000) := imul_px (-194487799/1250000000) (-295825843/2000000000) hp7 hc7 (by norm_num)
  have hi7 : (3150045091/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (1612076597/5000000000) := imul_nn (3150045091/10000000000) (1612076597/5000000000) hp7 hs7 (by norm_num)
  have hS7 : (14973655797/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (15373527627/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (25181905177/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (25563016423/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have e1 := imul_py (-1801585269/2500000000) (-1725479867/2500000000) hM hS7 (by norm_num)
  have e2 := imul_nn (25968839713/10000000000) (26581542859/10000000000) hT hI7 (by norm_num)
  have e3 := icmul (-1361414593/1250000000) (-2070780901/2000000000) (((7:ℕ)):ℝ) (by positivity) hr7 (by norm_num)
  have hPR : (7871181893/10000000000) ≤ PRe 7 σ t ∧ PRe 7 σ t ≤ (4662859443/5000000000) := iadd (7871181893/10000000000) (4662859443/5000000000) (iadd (18762498637/10000000000) (19679623391/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (772079127/500000000) (15986066619/10000000000) hT hS7 (by norm_num)
  have f2 := imul_py (-11982663949/10000000000) (-11607284417/10000000000) hM hI7 (by norm_num)
  have f3 := icmul (22050315637/10000000000) (11284536179/5000000000) (((7:ℕ)):ℝ) (by positivity) hi7 (by norm_num)
  have hPI : (4479794599/10000000000) ≤ PIm 7 σ t ∧ PIm 7 σ t ≤ (5918414931/10000000000) := isub (4479794599/10000000000) (5918414931/10000000000) (isub (27048866957/10000000000) (3496091321/1250000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (7871181893/10000000000)^2 ≤ PRe 7 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (4479794599/10000000000)^2 ≤ PIm 7 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 7 σ t (17/32) (69/128) (1331/1280) (2983539/8388608) (7871181893/10000000000) (4479794599/10000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp7.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx1 (σ t : ℝ) (h1 : (69/128) ≤ σ) (h2 : σ ≤ (35/64)) (h3 : (33/32) ≤ t) (h4 : t ≤ (1331/1280)) : ZC σ t := by
  refine ⟨6, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (33/32) ≤ t ∧ t ≤ (1331/1280) := ⟨h3, h4⟩
  have hM : (-59/128) ≤ σ - 1 ∧ σ - 1 ≤ (-29/64) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (5742011/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (721649/1048576) := rpow_mid 2 (by norm_num) rp18 rp19 h1 h2
  have hx2 : (749503/1048576) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (755777/1048576) := imul_nn (749503/1048576) (755777/1048576) hT hL2 (by norm_num)
  have hd2 := dtrig _ (735/1024) (3137/1048576) (by norm_num) hx2
  have hc2 : (7513010017/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (472024799/625000000) := cos_encl2 _ (735/1024) (isub (7513010017/10000000000) (472024799/625000000) (imul_nn (1506537309/2000000000) (58849377/78125000) pt0.1 hd2.1 (by norm_num)) (imul_px (-1229783/625000000) (1229783/625000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (655452607/1000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (3299813213/5000000000) := sin_encl2 _ (735/1024) (iadd (655452607/1000000000) (3299813213/5000000000) (imul_nn (6577061531/10000000000) (1315418193/2000000000) pt0.2 hd2.1 (by norm_num)) (imul_px (-22535461/10000000000) (22535461/10000000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (5142663259/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (1299424073/2500000000) := imul_nn (5142663259/10000000000) (1299424073/2500000000) hp2 hc2 (by norm_num)
  have hi2 : (4486579989/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (4541982471/10000000000) := imul_nn (4486579989/10000000000) (4541982471/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (15142663259/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (3799424073/2500000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (4486579989/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (4541982471/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9200133/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9279441/16777216) := rpow_mid 3 (by norm_num) rp20 rp21 h1 h2
  have hx3 : (1187977/1048576) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (1197943/1048576) := imul_nn (1187977/1048576) (1197943/1048576) hT hL3 (by norm_num)
  have hd3 := dtrig _ (1165/1024) (4983/1048576) (by norm_num) hx3
  have hc3 : (1038423461/2500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (4240008953/10000000000) := cos_encl2 _ (1165/1024) (isub (1038423461/2500000000) (4240008953/10000000000) (imul_nn (4196827703/10000000000) (2098437547/5000000000) pt3.1 hd3.1 (by norm_num)) (imul_px (-43133859/10000000000) (43133859/10000000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (226415997/250000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (9096630809/10000000000) := sin_encl2 _ (1165/1024) (iadd (226415997/250000000) (9096630809/10000000000) (imul_nn (9076584099/10000000000) (907668659/1000000000) pt3.2 hd3.1 (by norm_num)) (imul_px (-19944219/10000000000) (19944219/10000000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (2277763831/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (2345139559/10000000000) := imul_nn (2277763831/10000000000) (2345139559/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (2483197791/5000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (1257831587/2500000000) := imul_nn (2483197791/5000000000) (1257831587/2500000000) hp3 hs3 (by norm_num)
  have hS3 : (1742042709/1000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (17542835851/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (9452975571/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (9573308819/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (3930413/8388608) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (3973215/8388608) := rpow_mid 4 (by norm_num) rp22 rp23 h1 h2
  have hx4 : (749503/524288) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (755777/524288) := imul_nn (749503/524288) (755777/524288) hT hL4 (by norm_num)
  have hd4 := dtrig _ (735/512) (3137/524288) (by norm_num) hx4
  have hc4 : (1289063641/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (1407662001/10000000000) := cos_encl2 _ (735/512) (isub (1289063641/10000000000) (1407662001/10000000000) (imul_nn (42135961/312500000) (134837489/1000000000) pt6.1 hd4.1 (by norm_num)) (imul_px (-59287111/10000000000) (59287111/10000000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (4950216047/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (9916745069/10000000000) := sin_encl2 _ (735/512) (iadd (4950216047/5000000000) (9916745069/10000000000) (imul_nn (9908499897/10000000000) (4954338633/5000000000) pt6.2 hd4.1 (by norm_num)) (imul_px (-8067803/10000000000) (8067803/10000000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (603980123/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (133346171/2000000000) := imul_nn (603980123/10000000000) (133346171/2000000000) hp4 hc4 (by norm_num)
  have hi4 : (4638765693/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (1174252041/2500000000) := imul_nn (4638765693/10000000000) (1174252041/2500000000) hp4 hs4 (by norm_num)
  have hS4 : (18024407213/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (9104783353/5000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (880733829/625000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (14270316983/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (6957777/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (1761455/4194304) := rpow_mid 5 (by norm_num) rp24 rp25 h1 h2
  have hx5 : (1740053/1048576) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1754859/1048576) := imul_nn (1740053/1048576) (1754859/1048576) hT hL5 (by norm_num)
  have hd5 := dtrig _ (3413/2048) (7403/1048576) (by norm_num) hx5
  have hc5 : (-1025892747/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-13833033/156250000) := cos_encl2 _ (3413/2048) (isub (-1025892747/10000000000) (-13833033/156250000) (imul_py (-477807669/5000000000) (-955591521/10000000000) pt9.1 hd5.1 (by norm_num)) (imul_px (-70277409/10000000000) (70277409/10000000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (994724047/1000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (9960981939/10000000000) := sin_encl2 _ (3413/2048) (iadd (994724047/1000000000) (9960981939/10000000000) (imul_nn (9953987163/10000000000) (4977117623/5000000000) pt9.2 hd5.1 (by norm_num)) (imul_nx (-6746693/10000000000) (6746693/10000000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-43083761/1000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-367153773/10000000000) := imul_px (-43083761/1000000000) (-367153773/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (4125278053/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (2091624909/5000000000) := imul_nn (4125278053/10000000000) (2091624909/5000000000) hp5 hs5 (by norm_num)
  have hS5 : (17593569603/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (17842412933/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (18217019317/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (18453566801/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (6297501/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6386279/16777216) := rpow_mid 6 (by norm_num) rp26 rp27 h1 h2
  have hx6 : (484377/262144) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (488423/262144) := imul_nn (484377/262144) (488423/262144) hT hL6 (by norm_num)
  have hd6 := dtrig _ (475/256) (2023/262144) (by norm_num) hx6
  have hc6 : (-14412481/50000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-68357041/250000000) := cos_encl2 _ (475/256) (isub (-14412481/50000000) (-68357041/250000000) (imul_py (-1404215367/5000000000) (-1404173553/5000000000) pt12.1 hd6.1 (by norm_num)) (imul_px (-37032733/5000000000) (37032733/5000000000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (4787789099/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (2404802513/2500000000) := sin_encl2 _ (475/256) (iadd (4787789099/5000000000) (2404802513/2500000000) (imul_nn (9597251231/10000000000) (9597537019/10000000000) pt12.2 hd6.1 (by norm_num)) (imul_nx (-21673033/10000000000) (21673033/10000000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-109722763/1000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-256585201/2500000000) := imul_px (-109722763/1000000000) (-256585201/2500000000) hp6 hc6 (by norm_num)
  have hi6 : (3594292001/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (3661570499/10000000000) := imul_nn (3594292001/10000000000) (3661570499/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (16496341973/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (16816072129/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (10905655659/5000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (221151373/100000000) := SI_step 5 hI5 hi6 (by norm_num)
  have e1 := imul_py (-7751158247/10000000000) (-1868726239/2500000000) hM hS6 (by norm_num)
  have e2 := imul_nn (5623228699/2500000000) (11498143651/5000000000) hT hI6 (by norm_num)
  have e3 := icmul (-329168289/500000000) (-769755603/1250000000) (((6:ℕ)):ℝ) (by positivity) hr6 (by norm_num)
  have hPR : (8158390769/10000000000) ≤ PRe 6 σ t ∧ PRe 6 σ t ≤ (4681668761/5000000000) := iadd (8158390769/10000000000) (4681668761/5000000000) (iadd (14741756549/10000000000) (7760691173/5000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (17011852659/10000000000) (17486087503/10000000000) hT hS6 (by norm_num)
  have f2 := imul_py (-101936961/100000000) (-247081261/250000000) hM hI6 (by norm_num)
  have f3 := icmul (10782876003/5000000000) (10984711497/5000000000) (((6:ℕ)):ℝ) (by positivity) hi6 (by norm_num)
  have hPI : (985136021/2000000000) ≤ PIm 6 σ t ∧ PIm 6 σ t ≤ (6114031597/10000000000) := isub (985136021/2000000000) (6114031597/10000000000) (isub (26895103099/10000000000) (27679783603/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (8158390769/10000000000)^2 ≤ PRe 6 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (985136021/2000000000)^2 ≤ PIm 6 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 6 σ t (69/128) (35/64) (1331/1280) (6386279/16777216) (8158390769/10000000000) (985136021/2000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp6.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx2 (σ t : ℝ) (h1 : (17/32) ≤ σ) (h2 : σ ≤ (69/128)) (h3 : (1331/1280) ≤ t) (h4 : t ≤ (671/640)) : ZC σ t := by
  refine ⟨8, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (1331/1280) ≤ t ∧ t ≤ (671/640) := ⟨h3, h4⟩
  have hM : (-15/32) ≤ σ - 1 ∧ σ - 1 ≤ (-59/128) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11546379/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (1451135/2097152) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2 : (755545/1048576) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (762023/1048576) := imul_nn (755545/1048576) (762023/1048576) hT hL2 (by norm_num)
  have hd2 := dtrig _ (741/1024) (3239/1048576) (by norm_num) hx2
  have hc2 : (233548921/312500000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (1878626457/2500000000) := cos_encl2 _ (741/1024) (isub (233548921/312500000) (1878626457/2500000000) (imul_nn (7494017773/10000000000) (7494053527/10000000000) pt28.1 hd2.1 (by norm_num)) (imul_px (-20452301/10000000000) (20452301/10000000000) pt28.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (6597934487/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (6644263607/10000000000) := sin_encl2 _ (741/1024) (iadd (6597934487/10000000000) (6644263607/10000000000) (imul_nn (1655270813/2500000000) (3310557421/5000000000) pt28.2 hd2.1 (by norm_num)) (imul_px (-4629753/2000000000) (4629753/2000000000) pt28.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (5143440927/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (2599850277/5000000000) := imul_nn (5143440927/10000000000) (2599850277/5000000000) hp2 hc2 (by norm_num)
  have hi2 : (56760201/125000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (229876601/500000000) := imul_nn (56760201/125000000) (229876601/500000000) hp2 hs2 (by norm_num)
  have hS2 : (15143440927/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (7599850277/5000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (56760201/125000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (229876601/500000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (2319859/4194304) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9359429/16777216) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3 : (598799/524288) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (603889/524288) := imul_nn (598799/524288) (603889/524288) hT hL3 (by norm_num)
  have hd3 := dtrig _ (2349/2048) (2545/524288) (by norm_num) hx3
  have hc3 : (4068192521/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (129897979/312500000) := cos_encl2 _ (2349/2048) (isub (4068192521/10000000000) (129897979/312500000) (imul_nn (2056219849/5000000000) (4112488151/10000000000) pt29.1 hd3.1 (by norm_num)) (imul_px (-44247177/10000000000) (44247177/10000000000) pt29.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (1136895129/1250000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (4567597063/5000000000) := sin_encl2 _ (2349/2048) (iadd (1136895129/1250000000) (4567597063/5000000000) (imul_nn (4557561941/5000000000) (2278807819/2500000000) pt29.2 hd3.1 (by norm_num)) (imul_px (-399257/200000000) (399257/200000000) pt29.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (2250107057/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (2318898987/10000000000) := imul_nn (2250107057/10000000000) (2318898987/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (2515255353/5000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (5096209099/10000000000) := imul_nn (2515255353/5000000000) (5096209099/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (1087096749/625000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (17518599541/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (4785663393/5000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (9693741119/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (7946425/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (8032961/16777216) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4 : (755545/524288) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (762023/524288) := imul_nn (755545/524288) (762023/524288) hT hL4 (by norm_num)
  have hd4 := dtrig _ (741/512) (3239/524288) (by norm_num) hx4
  have hc4 : (1170835883/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (20210561/156250000) := cos_encl2 _ (741/512) (isub (1170835883/10000000000) (20210561/156250000) (imul_nn (154018017/1250000000) (1232167651/10000000000) pt30.1 hd4.1 (by norm_num)) (imul_px (-61308253/10000000000) (61308253/10000000000) pt30.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (4957998107/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (4965705009/5000000000) := sin_encl2 _ (741/512) (iadd (4957998107/5000000000) (4965705009/5000000000) (imul_nn (4961804213/5000000000) (4961898903/5000000000) pt30.2 hd4.1 (by norm_num)) (imul_px (-1903053/2500000000) (1903053/2500000000) pt30.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (277279601/5000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (24772743/400000000) := imul_nn (277279601/5000000000) (24772743/400000000) hp4 hc4 (by norm_num)
  have hi4 : (4696650517/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (148599277/312500000) := imul_nn (4696650517/10000000000) (148599277/312500000) hp4 hs4 (by norm_num)
  have hS4 : (8974053593/5000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (4534479529/2500000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (14267977303/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (14448917983/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (7045815/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (7134971/16777216) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5 : (877429/524288) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (884875/524288) := imul_nn (877429/524288) (884875/524288) hT hL5 (by norm_num)
  have hd5 := dtrig _ (1721/1024) (3723/524288) (by norm_num) hx5
  have hc5 : (-1167050789/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-205171653/2000000000) := cos_encl2 _ (1721/1024) (isub (-1167050789/10000000000) (-205171653/2000000000) (imul_py (-21929367/200000000) (-8565943/78125000) pt31.1 hd5.1 (by norm_num)) (imul_px (-70582439/10000000000) (70582439/10000000000) pt31.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (9931669397/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (4973746089/5000000000) := sin_encl2 _ (1721/1024) (iadd (9931669397/10000000000) (4973746089/5000000000) (imul_nn (2484863871/2500000000) (9939706091/10000000000) pt31.2 hd5.1 (by norm_num)) (imul_nx (-7786087/10000000000) (7786087/10000000000) pt31.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-24816017/500000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-215411411/5000000000) := imul_px (-24816017/500000000) (-215411411/5000000000) hp5 hc5 (by norm_num)
  have hi5 : (260683541/625000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (4230443729/10000000000) := imul_nn (260683541/625000000) (4230443729/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (8725893423/5000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (8853547647/5000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (18438913959/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (1167460107/625000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (3193137/8388608) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (404769/1048576) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6 : (1953143/1048576) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (1969801/1048576) := imul_nn (1953143/1048576) (1969801/1048576) hT hL6 (by norm_num)
  have hd6 := dtrig _ (3831/2048) (8329/1048576) (by norm_num) hx6
  have hc6 : (-3029266999/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-44959331/156250000) := cos_encl2 _ (3831/2048) (isub (-3029266999/10000000000) (-44959331/156250000) (imul_py (-2953378677/10000000000) (-1476642753/5000000000) pt32.1 hd6.1 (by norm_num)) (imul_px (-37944161/5000000000) (37944161/5000000000) pt32.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (2382542051/2500000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (4788693941/5000000000) := sin_encl2 _ (3831/2048) (iadd (2382542051/2500000000) (4788693941/5000000000) (imul_nn (597101709/625000000) (4776964371/5000000000) pt32.2 hd6.1 (by norm_num)) (imul_nx (-1172957/500000000) (1172957/500000000) pt32.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-1169350981/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-547642911/5000000000) := imul_px (-1169350981/10000000000) (-547642911/5000000000) hp6 hc6 (by norm_num)
  have hi6 : (362767371/1000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (1848521097/5000000000) := imul_nn (362767371/1000000000) (1848521097/5000000000) hp6 hs6 (by norm_num)
  have hS6 : (3256487173/2000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (259559523/156250000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (22066587669/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (11188201953/5000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (5877045/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (2983539/8388608) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7 : (2121595/1048576) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (2139269/1048576) := imul_nn (2121595/1048576) (2139269/1048576) hT hL7 (by norm_num)
  have hd7 := dtrig _ (4161/2048) (8837/1048576) (by norm_num) hx7
  have hc7 : (-4523400129/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-174891237/400000000) := cos_encl2 _ (4161/2048) (isub (-4523400129/10000000000) (-174891237/400000000) (imul_py (-2223959753/5000000000) (-1111940387/2500000000) pt33.1 hd7.1 (by norm_num)) (imul_px (-75480623/10000000000) (75480623/10000000000) pt33.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (8918535773/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (2248456147/2500000000) := sin_encl2 _ (4161/2048) (iadd (8918535773/10000000000) (2248456147/2500000000) (imul_nn (8956021149/10000000000) (2239084803/2500000000) pt33.2 hd7.1 (by norm_num)) (imul_nx (-585709/156250000) (585709/156250000) pt33.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-1608817661/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-76580321/500000000) := imul_px (-1608817661/10000000000) (-76580321/500000000) hp7 hc7 (by norm_num)
  have hi7 : (781038941/2500000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (31987937/100000000) := imul_nn (781038941/2500000000) (31987937/100000000) hp7 hs7 (by norm_num)
  have hS7 : (3668404551/2500000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (3770050763/2500000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (25190743433/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (12787598803/5000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (683609/2097152) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (347403/1048576) := rpow_mid 8 (by norm_num) rp35 rp36 h1 h2
  have hx8 : (2267329/1048576) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (2286399/1048576) := imul_nn (2267329/1048576) (2286399/1048576) hT hL8 (by norm_num)
  have hd8 := dtrig _ (4447/2048) (9535/1048576) (by norm_num) hx8
  have hc8 : (-1145263251/2000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-5576043027/10000000000) := cos_encl2 _ (4447/2048) (isub (-1145263251/2000000000) (-5576043027/10000000000) (imul_py (-1130259293/2000000000) (-5651062817/10000000000) pt34.1 hd8.1 (by norm_num)) (imul_px (-7501979/1000000000) (7501979/1000000000) pt34.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8 : (819829117/1000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (2075352489/2500000000) := sin_encl2 _ (4447/2048) (iadd (819829117/1000000000) (2075352489/2500000000) (imul_nn (4124840009/5000000000) (2062505277/2500000000) pt34.2 hd8.1 (by norm_num)) (imul_nx (-3211803/625000000) (3211803/625000000) pt34.1 hd8.2 (by norm_num)) (by norm_num))
  have hr8 : (-1897181937/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-1817623709/10000000000) := imul_px (-1897181937/10000000000) (-1817623709/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (267239839/1000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (687583619/2500000000) := imul_nn (267239839/1000000000) (687583619/2500000000) hp8 hs8 (by norm_num)
  have hS8 : (12776436267/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (13262579343/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (27863141823/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (14162766041/5000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have e1 := imul_py (-1554208517/2500000000) (-5889138591/10000000000) hM hS8 (by norm_num)
  have e2 := imul_nn (724332847/250000000) (29697550043/10000000000) hT hI8 (by norm_num)
  have e3 := icmul (-1897181937/1250000000) (-1817623709/1250000000) (((8:ℕ)):ℝ) (by positivity) hr8 (by norm_num)
  have hPR : (1894756079/2500000000) ≤ PRe 8 σ t ∧ PRe 8 σ t ≤ (463371089/500000000) := iadd (1894756079/2500000000) (463371089/500000000) (iadd (5689119953/2500000000) (5952102863/2500000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (13285497399/10000000000) (1390498553/1000000000) hT hS8 (by norm_num)
  have f2 := imul_py (-3319398291/2500000000) (-6421583467/5000000000) hM hI8 (by norm_num)
  have f3 := icmul (267239839/125000000) (687583619/312500000) (((8:ℕ)):ℝ) (by positivity) hi8 (by norm_num)
  have hPI : (165039541/400000000) ≤ PIm 8 σ t ∧ PIm 8 σ t ≤ (2901695787/5000000000) := isub (165039541/400000000) (2901695787/5000000000) (isub (26128664333/10000000000) (13591289347/5000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (1894756079/2500000000)^2 ≤ PRe 8 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (165039541/400000000)^2 ≤ PIm 8 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 8 σ t (17/32) (69/128) (671/640) (347403/1048576) (1894756079/2500000000) (165039541/400000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp8.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx3 (σ t : ℝ) (h1 : (69/128) ≤ σ) (h2 : σ ≤ (35/64)) (h3 : (1331/1280) ≤ t) (h4 : t ≤ (671/640)) : ZC σ t := by
  refine ⟨7, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (1331/1280) ≤ t ∧ t ≤ (671/640) := ⟨h3, h4⟩
  have hM : (-59/128) ≤ σ - 1 ∧ σ - 1 ≤ (-29/64) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (5742011/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (721649/1048576) := rpow_mid 2 (by norm_num) rp18 rp19 h1 h2
  have hx2 : (755545/1048576) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (762023/1048576) := imul_nn (755545/1048576) (762023/1048576) hT hL2 (by norm_num)
  have hd2 := dtrig _ (741/1024) (3239/1048576) (by norm_num) hx2
  have hc2 : (233548921/312500000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (1878626457/2500000000) := cos_encl2 _ (741/1024) (isub (233548921/312500000) (1878626457/2500000000) (imul_nn (7494017773/10000000000) (7494053527/10000000000) pt28.1 hd2.1 (by norm_num)) (imul_px (-20452301/10000000000) (20452301/10000000000) pt28.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (6597934487/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (6644263607/10000000000) := sin_encl2 _ (741/1024) (iadd (6597934487/10000000000) (6644263607/10000000000) (imul_nn (1655270813/2500000000) (3310557421/5000000000) pt28.2 hd2.1 (by norm_num)) (imul_px (-4629753/2000000000) (4629753/2000000000) pt28.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (5115663427/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (103432381/200000000) := imul_nn (5115663427/10000000000) (103432381/200000000) hp2 hc2 (by norm_num)
  have hi2 : (564536637/1250000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (4572702587/10000000000) := imul_nn (564536637/1250000000) (4572702587/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (15115663427/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (303432381/200000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (564536637/1250000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (4572702587/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9200133/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9279441/16777216) := rpow_mid 3 (by norm_num) rp20 rp21 h1 h2
  have hx3 : (598799/524288) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (603889/524288) := imul_nn (598799/524288) (603889/524288) hT hL3 (by norm_num)
  have hd3 := dtrig _ (2349/2048) (2545/524288) (by norm_num) hx3
  have hc3 : (4068192521/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (129897979/312500000) := cos_encl2 _ (2349/2048) (isub (4068192521/10000000000) (129897979/312500000) (imul_nn (2056219849/5000000000) (4112488151/10000000000) pt29.1 hd3.1 (by norm_num)) (imul_px (-44247177/10000000000) (44247177/10000000000) pt29.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (1136895129/1250000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (4567597063/5000000000) := sin_encl2 _ (2349/2048) (iadd (1136895129/1250000000) (4567597063/5000000000) (imul_nn (4557561941/5000000000) (2278807819/2500000000) pt29.2 hd3.1 (by norm_num)) (imul_px (-399257/200000000) (399257/200000000) pt29.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (446175483/2000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (2299081101/10000000000) := imul_nn (446175483/2000000000) (2299081101/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (1246879863/2500000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (5052655633/10000000000) := imul_nn (1246879863/2500000000) (5052655633/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (8673270421/5000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (17470700151/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (2375953137/2500000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (481267911/500000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (3930413/8388608) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (3973215/8388608) := rpow_mid 4 (by norm_num) rp22 rp23 h1 h2
  have hx4 : (755545/524288) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (762023/524288) := imul_nn (755545/524288) (762023/524288) hT hL4 (by norm_num)
  have hd4 := dtrig _ (741/512) (3239/524288) (by norm_num) hx4
  have hc4 : (1170835883/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (20210561/156250000) := cos_encl2 _ (741/512) (isub (1170835883/10000000000) (20210561/156250000) (imul_nn (154018017/1250000000) (1232167651/10000000000) pt30.1 hd4.1 (by norm_num)) (imul_px (-61308253/10000000000) (61308253/10000000000) pt30.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (4957998107/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (4965705009/5000000000) := sin_encl2 _ (741/512) (iadd (4957998107/5000000000) (4965705009/5000000000) (imul_nn (4961804213/5000000000) (4961898903/5000000000) pt30.2 hd4.1 (by norm_num)) (imul_px (-1903053/2500000000) (1903053/2500000000) pt30.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (548585483/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (612647279/10000000000) := imul_nn (548585483/10000000000) (612647279/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (4646058133/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (4703954131/10000000000) := imul_nn (4646058133/10000000000) (4703954131/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (715805053/400000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (1808334743/1000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (14149870681/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (14329312351/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (6957777/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (1761455/4194304) := rpow_mid 5 (by norm_num) rp24 rp25 h1 h2
  have hx5 : (877429/524288) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (884875/524288) := imul_nn (877429/524288) (884875/524288) hT hL5 (by norm_num)
  have hd5 := dtrig _ (1721/1024) (3723/524288) (by norm_num) hx5
  have hc5 : (-1167050789/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-205171653/2000000000) := cos_encl2 _ (1721/1024) (isub (-1167050789/10000000000) (-205171653/2000000000) (imul_py (-21929367/200000000) (-8565943/78125000) pt31.1 hd5.1 (by norm_num)) (imul_px (-70582439/10000000000) (70582439/10000000000) pt31.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (9931669397/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (4973746089/5000000000) := sin_encl2 _ (1721/1024) (iadd (9931669397/10000000000) (4973746089/5000000000) (imul_nn (2484863871/2500000000) (9939706091/10000000000) pt31.2 hd5.1 (by norm_num)) (imul_nx (-7786087/10000000000) (7786087/10000000000) pt31.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-490118849/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-212719829/5000000000) := imul_px (-490118849/10000000000) (-212719829/5000000000) hp5 hc5 (by norm_num)
  have hi5 : (2059410241/5000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (4177584609/10000000000) := imul_nn (2059410241/5000000000) (4177584609/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (4351251869/2500000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (4414476943/2500000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (18268691163/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (57834053/31250000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (6297501/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6386279/16777216) := rpow_mid 6 (by norm_num) rp26 rp27 h1 h2
  have hx6 : (1953143/1048576) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (1969801/1048576) := imul_nn (1953143/1048576) (1969801/1048576) hT hL6 (by norm_num)
  have hd6 := dtrig _ (3831/2048) (8329/1048576) (by norm_num) hx6
  have hc6 : (-3029266999/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-44959331/156250000) := cos_encl2 _ (3831/2048) (isub (-3029266999/10000000000) (-44959331/156250000) (imul_py (-2953378677/10000000000) (-1476642753/5000000000) pt32.1 hd6.1 (by norm_num)) (imul_px (-37944161/5000000000) (37944161/5000000000) pt32.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (2382542051/2500000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (4788693941/5000000000) := sin_encl2 _ (3831/2048) (iadd (2382542051/2500000000) (4788693941/5000000000) (imul_nn (597101709/625000000) (4776964371/5000000000) pt32.2 hd6.1 (by norm_num)) (imul_nx (-1172957/500000000) (1172957/500000000) pt32.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-1153096213/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-1080060699/10000000000) := imul_px (-1153096213/10000000000) (-1080060699/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (894311723/2500000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (3645650811/10000000000) := imul_nn (894311723/2500000000) (3645650811/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (16251911263/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (16577847073/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (4369187611/2000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (22152547771/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (723547/2097152) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (2938525/8388608) := rpow_mid 7 (by norm_num) rp37 rp38 h1 h2
  have hx7 : (2121595/1048576) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (2139269/1048576) := imul_nn (2121595/1048576) (2139269/1048576) hT hL7 (by norm_num)
  have hd7 := dtrig _ (4161/2048) (8837/1048576) (by norm_num) hx7
  have hc7 : (-4523400129/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-174891237/400000000) := cos_encl2 _ (4161/2048) (isub (-4523400129/10000000000) (-174891237/400000000) (imul_py (-2223959753/5000000000) (-1111940387/2500000000) pt33.1 hd7.1 (by norm_num)) (imul_px (-75480623/10000000000) (75480623/10000000000) pt33.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (8918535773/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (2248456147/2500000000) := sin_encl2 _ (4161/2048) (iadd (8918535773/10000000000) (2248456147/2500000000) (imul_nn (8956021149/10000000000) (2239084803/2500000000) pt33.2 hd7.1 (by norm_num)) (imul_nx (-585709/156250000) (585709/156250000) pt33.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-1584544703/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-1508498547/10000000000) := imul_px (-1584544703/10000000000) (-1508498547/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (3077020551/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (630106411/2000000000) := imul_nn (3077020551/10000000000) (630106411/2000000000) hp7 hs7 (by norm_num)
  have hS7 : (91671041/62500000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (7534674263/5000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (12461479303/5000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (12651539913/5000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have e1 := imul_py (-6946027837/10000000000) (-830768809/1250000000) hM hS7 (by norm_num)
  have e2 := imul_nn (25915982737/10000000000) (6632174439/2500000000) hT hI7 (by norm_num)
  have e3 := icmul (-11091812921/10000000000) (-10559489829/10000000000) (((7:ℕ)):ℝ) (by positivity) hr7 (by norm_num)
  have hPR : (7878141979/10000000000) ≤ PRe 7 σ t ∧ PRe 7 σ t ≤ (1864611491/2000000000) := iadd (7878141979/10000000000) (1864611491/2000000000) (iadd (189699549/100000000) (4970636821/2500000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (7625884723/5000000000) (987454381/625000000) hT hS7 (by norm_num)
  have f2 := imul_py (-5831569179/5000000000) (-5646607809/5000000000) hM hI7 (by norm_num)
  have f3 := icmul (21539143857/10000000000) (4410744877/2000000000) (((7:ℕ)):ℝ) (by positivity) hi7 (by norm_num)
  have hPI : (4491260679/10000000000) ≤ PIm 7 σ t ∧ PIm 7 σ t ≤ (5923264597/10000000000) := isub (4491260679/10000000000) (5923264597/10000000000) (isub (3318123133/1250000000) (13731204227/5000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (7878141979/10000000000)^2 ≤ PRe 7 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (4491260679/10000000000)^2 ≤ PIm 7 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 7 σ t (69/128) (35/64) (671/640) (2938525/8388608) (7878141979/10000000000) (4491260679/10000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp7.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx4 (σ t : ℝ) (h1 : (35/64) ≤ σ) (h2 : σ ≤ (9/16)) (h3 : (33/32) ≤ t) (h4 : t ≤ (1331/1280)) : ZC σ t := by
  refine ⟨7, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (33/32) ≤ t ∧ t ≤ (1331/1280) := ⟨h3, h4⟩
  have hM : (-29/64) ≤ σ - 1 ∧ σ - 1 ≤ (-7/16) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2840079/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11484027/16777216) := rpow_mid 2 (by norm_num) rp39 rp40 h1 h2
  have hx2 : (749503/1048576) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (755777/1048576) := imul_nn (749503/1048576) (755777/1048576) hT hL2 (by norm_num)
  have hd2 := dtrig _ (735/1024) (3137/1048576) (by norm_num) hx2
  have hc2 : (7513010017/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (472024799/625000000) := cos_encl2 _ (735/1024) (isub (7513010017/10000000000) (472024799/625000000) (imul_nn (1506537309/2000000000) (58849377/78125000) pt0.1 hd2.1 (by norm_num)) (imul_px (-1229783/625000000) (1229783/625000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (655452607/1000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (3299813213/5000000000) := sin_encl2 _ (735/1024) (iadd (655452607/1000000000) (3299813213/5000000000) (imul_nn (6577061531/10000000000) (1315418193/2000000000) pt0.2 hd2.1 (by norm_num)) (imul_px (-22535461/10000000000) (22535461/10000000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (5087266439/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (2584812897/5000000000) := imul_nn (5087266439/10000000000) (2584812897/5000000000) hp2 hc2 (by norm_num)
  have hi2 : (887650101/2000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (2258726599/5000000000) := imul_nn (887650101/2000000000) (2258726599/5000000000) hp2 hs2 (by norm_num)
  have hS2 : (15087266439/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (7584812897/5000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (887650101/2000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (2258726599/5000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9043553/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4600069/8388608) := rpow_mid 3 (by norm_num) rp41 rp42 h1 h2
  have hx3 : (1187977/1048576) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (1197943/1048576) := imul_nn (1187977/1048576) (1197943/1048576) hT hL3 (by norm_num)
  have hd3 := dtrig _ (1165/1024) (4983/1048576) (by norm_num) hx3
  have hc3 : (1038423461/2500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (4240008953/10000000000) := cos_encl2 _ (1165/1024) (isub (1038423461/2500000000) (4240008953/10000000000) (imul_nn (4196827703/10000000000) (2098437547/5000000000) pt3.1 hd3.1 (by norm_num)) (imul_px (-43133859/10000000000) (43133859/10000000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (226415997/250000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (9096630809/10000000000) := sin_encl2 _ (1165/1024) (iadd (226415997/250000000) (9096630809/10000000000) (imul_nn (9076584099/10000000000) (907668659/1000000000) pt3.2 hd3.1 (by norm_num)) (imul_px (-19944219/10000000000) (19944219/10000000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (1119498921/5000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (2325097769/10000000000) := imul_nn (1119498921/5000000000) (2325097769/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (488187091/1000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (2494164073/5000000000) := imul_nn (488187091/1000000000) (2494164073/5000000000) hp3 hs3 (by norm_num)
  have hS3 : (17326264281/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (17494723563/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (1864024283/2000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (297055667/312500000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (7692385/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (7860831/16777216) := rpow_mid 4 (by norm_num) rp43 rp44 h1 h2
  have hx4 : (749503/524288) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (755777/524288) := imul_nn (749503/524288) (755777/524288) hT hL4 (by norm_num)
  have hd4 := dtrig _ (735/512) (3137/524288) (by norm_num) hx4
  have hc4 : (1289063641/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (1407662001/10000000000) := cos_encl2 _ (735/512) (isub (1289063641/10000000000) (1407662001/10000000000) (imul_nn (42135961/312500000) (134837489/1000000000) pt6.1 hd4.1 (by norm_num)) (imul_px (-59287111/10000000000) (59287111/10000000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (4950216047/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (9916745069/10000000000) := sin_encl2 _ (735/512) (iadd (4950216047/5000000000) (9916745069/10000000000) (imul_nn (9908499897/10000000000) (4954338633/5000000000) pt6.2 hd4.1 (by norm_num)) (imul_px (-8067803/10000000000) (8067803/10000000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (36939881/625000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (26381953/400000000) := imul_nn (36939881/625000000) (26381953/400000000) hp4 hc4 (by norm_num)
  have hi4 : (2269683341/5000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (4646411959/10000000000) := imul_nn (2269683341/5000000000) (4646411959/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (17917302377/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (4538568097/2500000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (13859488097/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (14152193303/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (1696247/4194304) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3478891/8388608) := rpow_mid 5 (by norm_num) rp45 rp46 h1 h2
  have hx5 : (1740053/1048576) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1754859/1048576) := imul_nn (1740053/1048576) (1754859/1048576) hT hL5 (by norm_num)
  have hd5 := dtrig _ (3413/2048) (7403/1048576) (by norm_num) hx5
  have hc5 : (-1025892747/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-13833033/156250000) := cos_encl2 _ (3413/2048) (isub (-1025892747/10000000000) (-13833033/156250000) (imul_py (-477807669/5000000000) (-955591521/10000000000) pt9.1 hd5.1 (by norm_num)) (imul_px (-70277409/10000000000) (70277409/10000000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (994724047/1000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (9960981939/10000000000) := sin_encl2 _ (3413/2048) (iadd (994724047/1000000000) (9960981939/10000000000) (imul_nn (9953987163/10000000000) (4977117623/5000000000) pt9.2 hd5.1 (by norm_num)) (imul_nx (-6746693/10000000000) (6746693/10000000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-85090853/2000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-358035899/10000000000) := imul_px (-85090853/2000000000) (-358035899/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (804566231/2000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (4130979827/10000000000) := imul_nn (804566231/2000000000) (4130979827/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (1093240507/625000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (17796236489/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (4470579813/2500000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (1828317313/1000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (765455/2097152) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (3148753/8388608) := rpow_mid 6 (by norm_num) rp47 rp48 h1 h2
  have hx6 : (484377/262144) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (488423/262144) := imul_nn (484377/262144) (488423/262144) hT hL6 (by norm_num)
  have hd6 := dtrig _ (475/256) (2023/262144) (by norm_num) hx6
  have hc6 : (-14412481/50000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-68357041/250000000) := cos_encl2 _ (475/256) (isub (-14412481/50000000) (-68357041/250000000) (imul_py (-1404215367/5000000000) (-1404173553/5000000000) pt12.1 hd6.1 (by norm_num)) (imul_px (-37032733/5000000000) (37032733/5000000000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (4787789099/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (2404802513/2500000000) := sin_encl2 _ (475/256) (iadd (4787789099/5000000000) (2404802513/2500000000) (imul_nn (9597251231/10000000000) (9597537019/10000000000) pt12.2 hd6.1 (by norm_num)) (imul_nx (-21673033/10000000000) (21673033/10000000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-1081975527/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-998005653/10000000000) := imul_px (-1081975527/10000000000) (-998005653/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (174753051/500000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (722134507/2000000000) := imul_nn (174753051/500000000) (722134507/2000000000) hp6 hs6 (by norm_num)
  have hS6 : (3281974517/2000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (4199557709/2500000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (1336086267/625000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (4378769133/2000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (2807515/8388608) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (5788381/16777216) := rpow_mid 7 (by norm_num) rp49 rp50 h1 h2
  have hx7 : (1052099/524288) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (1060925/524288) := imul_nn (1052099/524288) (1060925/524288) hT hL7 (by norm_num)
  have hd7 := dtrig _ (4127/2048) (4413/524288) (by norm_num) hx7
  have hc7 : (-4374621967/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-4222474107/10000000000) := cos_encl2 _ (4127/2048) (isub (-4374621967/10000000000) (-4222474107/10000000000) (imul_py (-171944967/400000000) (-4298471899/10000000000) pt15.1 hd7.1 (by norm_num)) (imul_px (-2374931/312500000) (2374931/312500000) pt15.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (4496221053/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (9065126103/10000000000) := sin_encl2 _ (4127/2048) (iadd (4496221053/5000000000) (9065126103/10000000000) (imul_nn (9028624183/10000000000) (4514472013/5000000000) pt15.2 hd7.1 (by norm_num)) (imul_nx (-36182077/10000000000) (36182077/10000000000) pt15.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-188663443/1250000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-353296381/2500000000) := imul_px (-188663443/1250000000) (-353296381/2500000000) hp7 hc7 (by norm_num)
  have hi7 : (1504803663/5000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (3127598983/10000000000) := imul_nn (1504803663/5000000000) (3127598983/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (14900565041/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (240391333/156250000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (12193493799/5000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (3127680581/1250000000) := SI_step 6 hI6 hi7 (by norm_num)
  have e1 := imul_py (-6971348657/10000000000) (-1303799441/2000000000) hM hS7 (by norm_num)
  have e2 := imul_nn (39295439/15625000) (13009196417/5000000000) hT hI7 (by norm_num)
  have e3 := icmul (-1320644101/1250000000) (-2473074667/2500000000) (((7:ℕ)):ℝ) (by positivity) hr7 (by norm_num)
  have hPR : (1522515899/2000000000) ≤ PRe 7 σ t ∧ PRe 7 σ t ≤ (9607096961/10000000000) := iadd (1522515899/2000000000) (9607096961/10000000000) (iadd (18177732303/10000000000) (19499395629/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (7683103849/5000000000) (3999510803/2500000000) hT hS7 (by norm_num)
  have f2 := imul_py (-11337842107/10000000000) (-5334653537/5000000000) hM hI7 (by norm_num)
  have f3 := icmul (10533625641/5000000000) (21893192881/10000000000) (((7:ℕ)):ℝ) (by positivity) hi7 (by norm_num)
  have hPI : (4142321891/10000000000) ≤ PIm 7 σ t ∧ PIm 7 σ t ≤ (6268634037/10000000000) := isub (4142321891/10000000000) (6268634037/10000000000) (isub (6508878693/2500000000) (27335885319/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (1522515899/2000000000)^2 ≤ PRe 7 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (4142321891/10000000000)^2 ≤ PIm 7 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 7 σ t (35/64) (9/16) (1331/1280) (5788381/16777216) (1522515899/2000000000) (4142321891/10000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp7.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx5 (σ t : ℝ) (h1 : (35/64) ≤ σ) (h2 : σ ≤ (9/16)) (h3 : (1331/1280) ≤ t) (h4 : t ≤ (671/640)) : ZC σ t := by
  refine ⟨7, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (1331/1280) ≤ t ∧ t ≤ (671/640) := ⟨h3, h4⟩
  have hM : (-29/64) ≤ σ - 1 ∧ σ - 1 ≤ (-7/16) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2840079/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11484027/16777216) := rpow_mid 2 (by norm_num) rp39 rp40 h1 h2
  have hx2 : (755545/1048576) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (762023/1048576) := imul_nn (755545/1048576) (762023/1048576) hT hL2 (by norm_num)
  have hd2 := dtrig _ (741/1024) (3239/1048576) (by norm_num) hx2
  have hc2 : (233548921/312500000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (1878626457/2500000000) := cos_encl2 _ (741/1024) (isub (233548921/312500000) (1878626457/2500000000) (imul_nn (7494017773/10000000000) (7494053527/10000000000) pt28.1 hd2.1 (by norm_num)) (imul_px (-20452301/10000000000) (20452301/10000000000) pt28.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (6597934487/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (6644263607/10000000000) := sin_encl2 _ (741/1024) (iadd (6597934487/10000000000) (6644263607/10000000000) (imul_nn (1655270813/2500000000) (3310557421/5000000000) pt28.2 hd2.1 (by norm_num)) (imul_px (-4629753/2000000000) (4629753/2000000000) pt28.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (5060557449/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (642961173/1250000000) := imul_nn (5060557449/10000000000) (642961173/1250000000) hp2 hc2 (by norm_num)
  have hi2 : (2233821771/5000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (4548007409/10000000000) := imul_nn (2233821771/5000000000) (4548007409/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (15060557449/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (1892961173/1250000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (2233821771/5000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (4548007409/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9043553/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4600069/8388608) := rpow_mid 3 (by norm_num) rp41 rp42 h1 h2
  have hx3 : (598799/524288) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (603889/524288) := imul_nn (598799/524288) (603889/524288) hT hL3 (by norm_num)
  have hd3 := dtrig _ (2349/2048) (2545/524288) (by norm_num) hx3
  have hc3 : (4068192521/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (129897979/312500000) := cos_encl2 _ (2349/2048) (isub (4068192521/10000000000) (129897979/312500000) (imul_nn (2056219849/5000000000) (4112488151/10000000000) pt29.1 hd3.1 (by norm_num)) (imul_px (-44247177/10000000000) (44247177/10000000000) pt29.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (1136895129/1250000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (4567597063/5000000000) := sin_encl2 _ (2349/2048) (iadd (1136895129/1250000000) (4567597063/5000000000) (imul_nn (4557561941/5000000000) (2278807819/2500000000) pt29.2 hd3.1 (by norm_num)) (imul_px (-399257/200000000) (399257/200000000) pt29.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (10964547/50000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (569858233/2500000000) := imul_nn (10964547/50000000) (569858233/2500000000) hp3 hc3 (by norm_num)
  have hi3 : (2451317633/5000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (5009475149/10000000000) := imul_nn (2451317633/5000000000) (5009475149/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (17253466849/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (4355780579/2500000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (1171284851/1250000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (4778741279/5000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (7692385/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (7860831/16777216) := rpow_mid 4 (by norm_num) rp43 rp44 h1 h2
  have hx4 : (755545/524288) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (762023/524288) := imul_nn (755545/524288) (762023/524288) hT hL4 (by norm_num)
  have hd4 := dtrig _ (741/512) (3239/524288) (by norm_num) hx4
  have hc4 : (1170835883/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (20210561/156250000) := cos_encl2 _ (741/512) (isub (1170835883/10000000000) (20210561/156250000) (imul_nn (154018017/1250000000) (1232167651/10000000000) pt30.1 hd4.1 (by norm_num)) (imul_px (-61308253/10000000000) (61308253/10000000000) pt30.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (4957998107/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (4965705009/5000000000) := sin_encl2 _ (741/512) (iadd (4957998107/5000000000) (4965705009/5000000000) (imul_nn (4961804213/5000000000) (4961898903/5000000000) pt30.2 hd4.1 (by norm_num)) (imul_px (-1903053/2500000000) (1903053/2500000000) pt30.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (33551903/625000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (303023919/5000000000) := imul_nn (33551903/625000000) (303023919/5000000000) hp4 hc4 (by norm_num)
  have hi4 : (227325143/500000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (145415097/312500000) := imul_nn (227325143/500000000) (145415097/312500000) hp4 hs4 (by norm_num)
  have hS4 : (17790297297/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (9014585077/5000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (3479195417/2500000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (7105382831/5000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (1696247/4194304) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3478891/8388608) := rpow_mid 5 (by norm_num) rp45 rp46 h1 h2
  have hx5 : (877429/524288) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (884875/524288) := imul_nn (877429/524288) (884875/524288) hT hL5 (by norm_num)
  have hd5 := dtrig _ (1721/1024) (3723/524288) (by norm_num) hx5
  have hc5 : (-1167050789/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-205171653/2000000000) := cos_encl2 _ (1721/1024) (isub (-1167050789/10000000000) (-205171653/2000000000) (imul_py (-21929367/200000000) (-8565943/78125000) pt31.1 hd5.1 (by norm_num)) (imul_px (-70582439/10000000000) (70582439/10000000000) pt31.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (9931669397/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (4973746089/5000000000) := sin_encl2 _ (1721/1024) (iadd (9931669397/10000000000) (4973746089/5000000000) (imul_nn (2484863871/2500000000) (9939706091/10000000000) pt31.2 hd5.1 (by norm_num)) (imul_nx (-7786087/10000000000) (7786087/10000000000) pt31.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-483994781/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-103718579/2500000000) := imul_px (-483994781/10000000000) (-103718579/2500000000) hp5 hc5 (by norm_num)
  have hi5 : (4016533951/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (825077081/2000000000) := imul_nn (4016533951/10000000000) (825077081/2000000000) hp5 hs5 (by norm_num)
  have hS5 : (4326575629/2500000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (8807147919/5000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (17933315619/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (18336151067/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (765455/2097152) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (3148753/8388608) := rpow_mid 6 (by norm_num) rp47 rp48 h1 h2
  have hx6 : (1953143/1048576) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (1969801/1048576) := imul_nn (1953143/1048576) (1969801/1048576) hT hL6 (by norm_num)
  have hd6 := dtrig _ (3831/2048) (8329/1048576) (by norm_num) hx6
  have hc6 : (-3029266999/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-44959331/156250000) := cos_encl2 _ (3831/2048) (isub (-3029266999/10000000000) (-44959331/156250000) (imul_py (-2953378677/10000000000) (-1476642753/5000000000) pt32.1 hd6.1 (by norm_num)) (imul_px (-37944161/5000000000) (37944161/5000000000) pt32.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (2382542051/2500000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (4788693941/5000000000) := sin_encl2 _ (3831/2048) (iadd (2382542051/2500000000) (4788693941/5000000000) (imul_nn (597101709/625000000) (4776964371/5000000000) pt32.2 hd6.1 (by norm_num)) (imul_nx (-1172957/500000000) (1172957/500000000) pt32.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-1137067503/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-1050242453/10000000000) := imul_px (-1137067503/10000000000) (-1050242453/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (3478486491/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (179748707/500000000) := imul_nn (3478486491/10000000000) (179748707/500000000) hp6 hs6 (by norm_num)
  have hS6 : (16169235013/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (3312810677/2000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (2141180211/1000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (21931125207/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (2807515/8388608) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (5788381/16777216) := rpow_mid 7 (by norm_num) rp49 rp50 h1 h2
  have hx7 : (2121595/1048576) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (2139269/1048576) := imul_nn (2121595/1048576) (2139269/1048576) hT hL7 (by norm_num)
  have hd7 := dtrig _ (4161/2048) (8837/1048576) (by norm_num) hx7
  have hc7 : (-4523400129/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-174891237/400000000) := cos_encl2 _ (4161/2048) (isub (-4523400129/10000000000) (-174891237/400000000) (imul_py (-2223959753/5000000000) (-1111940387/2500000000) pt33.1 hd7.1 (by norm_num)) (imul_px (-75480623/10000000000) (75480623/10000000000) pt33.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (8918535773/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (2248456147/2500000000) := sin_encl2 _ (4161/2048) (iadd (8918535773/10000000000) (2248456147/2500000000) (imul_nn (8956021149/10000000000) (2239084803/2500000000) pt33.2 hd7.1 (by norm_num)) (imul_nx (-585709/156250000) (585709/156250000) pt33.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-195079769/1250000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-1463323149/10000000000) := imul_px (-195079769/1250000000) (-1463323149/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (2984872217/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (1551499467/5000000000) := imul_nn (2984872217/10000000000) (1551499467/5000000000) hp7 hs7 (by norm_num)
  have hS7 : (14608596861/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (3775182559/2500000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (24396674327/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (25034124141/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have e1 := imul_py (-6842518389/10000000000) (-3195630563/5000000000) hM hS7 (by norm_num)
  have e2 := imul_nn (25368729319/10000000000) (2624671453/1000000000) hT hI7 (by norm_num)
  have e3 := icmul (-1365558383/1250000000) (-10243262043/10000000000) (((7:ℕ)):ℝ) (by positivity) hr7 (by norm_num)
  have hPR : (3800871933/5000000000) ≤ PRe 7 σ t ∧ PRe 7 σ t ≤ (9612191361/10000000000) := iadd (3800871933/5000000000) (9612191361/10000000000) (iadd (1852621093/1000000000) (4963863351/2500000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (7595329071/5000000000) (15832171857/10000000000) hT hS7 (by norm_num)
  have f2 := imul_py (-5671793751/5000000000) (-5336772509/5000000000) hM hI7 (by norm_num)
  have f3 := icmul (20894105519/10000000000) (10860496269/5000000000) (((7:ℕ)):ℝ) (by positivity) hi7 (by norm_num)
  have hPI : (2071605311/5000000000) ≤ PIm 7 σ t ∧ PIm 7 σ t ≤ (78520673/125000000) := isub (2071605311/5000000000) (78520673/125000000) (isub (646605079/250000000) (27175759359/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (3800871933/5000000000)^2 ≤ PRe 7 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (2071605311/5000000000)^2 ≤ PIm 7 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 7 σ t (35/64) (9/16) (671/640) (5788381/16777216) (3800871933/5000000000) (2071605311/5000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp7.2 hdR hdI (by norm_num)

theorem cover (σ t : ℝ) (h1 : (17/32) ≤ σ) (h2 : σ ≤ (9/16)) (h3 : (33/32) ≤ t) (h4 : t ≤ (671/640)) : ZC σ t := by
  rcases le_total σ (35/64) with g1 | g1
  · 
    rcases le_total t (1331/1280) with g2 | g2
    · 
      rcases le_total σ (69/128) with g3 | g3
      · 
        exact bx0 σ t h1 g3 h3 g2
      · 
        exact bx1 σ t g3 g1 h3 g2
    · 
      rcases le_total σ (69/128) with g4 | g4
      · 
        exact bx2 σ t h1 g4 g2 h4
      · 
        exact bx3 σ t g4 g1 g2 h4
  · 
    rcases le_total t (1331/1280) with g5 | g5
    · 
      exact bx4 σ t g1 h2 h3 g5
    · 
      exact bx5 σ t g1 h2 g5 h4

theorem zeta_ne_zero_rect (s : ℂ) : (17/32) ≤ s.re → s.re ≤ (9/16) → (33/32) ≤ |s.im| → |s.im| ≤ (671/640) → riemannZeta s ≠ 0 := by
  intro h1 h2 h0 h3
  exact zeta_of_ZC s (by linarith) (by linarith) (cover s.re |s.im| h1 h2 h0 h3)

end RB_T110_c33
end EM

#print axioms EM.RB_T110_c33.zeta_ne_zero_rect
