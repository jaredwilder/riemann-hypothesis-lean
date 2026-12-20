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

namespace RB_T110_c36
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

theorem pt0 : ((7343459311/10000000000) ≤ Real.cos (191/256) ∧ Real.cos (191/256) ≤ (458966207/625000000)) ∧ ((6787754071/10000000000) ≤ Real.sin (191/256) ∧ Real.sin (191/256) ≤ (848469259/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp1 : (11831203/16777216) ≤ (((2:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 2 (by norm_num) (129/256) 129 256 (11831203/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp2 : (((2:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (5931643/8388608) :=
  rpow_hi 2 (by norm_num) (1/2) 128 256 (5931643/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt3 : ((473129569/1250000000) ≤ Real.cos (1211/1024) ∧ Real.cos (1211/1024) ≤ (3785036553/10000000000)) ∧ ((9255997963/10000000000) ≤ Real.sin (1211/1024) ∧ Real.sin (1211/1024) ≤ (2313999491/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp4 : (602803/1048576) ≤ (((3:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 3 (by norm_num) (129/256) 129 256 (602803/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp5 : (((3:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (9686333/16777216) :=
  rpow_hi 3 (by norm_num) (1/2) 128 256 (9686333/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt6 : ((196319733/2500000000) ≤ Real.cos (191/128) ∧ Real.cos (191/128) ≤ (785278933/10000000000)) ∧ ((155767487/156250000) ≤ Real.sin (191/128) ∧ Real.sin (191/128) ≤ (9969119169/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp7 : (4171651/8388608) ≤ (((4:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 4 (by norm_num) (129/256) 129 256 (4171651/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp8 : (((4:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (4194305/8388608) :=
  rpow_hi 4 (by norm_num) (1/2) 128 256 (4194305/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt9 : ((-160922781/1000000000) ≤ Real.cos (887/512) ∧ Real.cos (887/512) ≤ (-1609227809/10000000000)) ∧ ((9869669997/10000000000) ≤ Real.sin (887/512) ∧ Real.sin (887/512) ≤ (4934834999/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp10 : (3727987/8388608) ≤ (((5:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 5 (by norm_num) (129/256) 129 256 (3727987/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp11 : (((5:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (3751501/8388608) :=
  rpow_hi 5 (by norm_num) (1/2) 128 256 (3751501/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt12 : ((-700643519/2000000000) ≤ Real.cos (1975/1024) ∧ Real.cos (1975/1024) ≤ (-1751608797/5000000000)) ∧ ((936629417/1000000000) ≤ Real.sin (1975/1024) ∧ Real.sin (1975/1024) ≤ (9366294171/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp13 : (850187/2097152) ≤ (((6:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 6 (by norm_num) (129/256) 129 256 (850187/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp14 : (((6:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (856159/2097152) :=
  rpow_hi 6 (by norm_num) (1/2) 128 256 (856159/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt15 : ((-1000574051/2000000000) ≤ Real.cos (2145/1024) ∧ Real.cos (2145/1024) ≤ (-2501435127/5000000000)) ∧ ((8658596261/10000000000) ≤ Real.sin (2145/1024) ∧ Real.sin (2145/1024) ≤ (4329298131/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp16 : (6293171/16777216) ≤ (((7:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 7 (by norm_num) (129/256) 129 256 (6293171/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp17 : (((7:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (3170597/8388608) :=
  rpow_hi 7 (by norm_num) (1/2) 128 256 (3170597/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt18 : ((-3095063267/5000000000) ≤ Real.cos (573/256) ∧ Real.cos (573/256) ≤ (-6190126533/10000000000)) ∧ ((3926905063/5000000000) ≤ Real.sin (573/256) ∧ Real.sin (573/256) ≤ (7853810127/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp19 : (5883653/16777216) ≤ (((8:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 8 (by norm_num) (129/256) 129 256 (5883653/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp20 : (((8:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (1482911/4194304) :=
  rpow_hi 8 (by norm_num) (1/2) 128 256 (1482911/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt21 : ((-356734983/500000000) ≤ Real.cos (1211/512) ∧ Real.cos (1211/512) ≤ (-7134699659/10000000000)) ∧ ((7006858123/10000000000) ≤ Real.sin (1211/512) ∧ Real.sin (1211/512) ≤ (1751714531/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp22 : (5544609/16777216) ≤ (((9:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 9 (by norm_num) (129/256) 129 256 (5544609/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp23 : (((9:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (699051/2097152) :=
  rpow_hi 9 (by norm_num) (1/2) 128 256 (699051/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt24 : ((-3940509583/5000000000) ≤ Real.cos (1269/512) ∧ Real.cos (1269/512) ≤ (-1576203833/2000000000)) ∧ ((3077723871/5000000000) ≤ Real.sin (1269/512) ∧ Real.sin (1269/512) ≤ (6155447743/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp25 : (2628957/8388608) ≤ (((10:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 10 (by norm_num) (129/256) 129 256 (2628957/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp26 : (((10:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (331589/1048576) :=
  rpow_hi 10 (by norm_num) (1/2) 128 256 (331589/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt27 : ((-8469692283/10000000000) ≤ Real.cos (2643/1024) ∧ Real.cos (2643/1024) ≤ (-4234846141/5000000000)) ∧ ((1063283831/2000000000) ≤ Real.sin (2643/1024) ∧ Real.sin (2643/1024) ≤ (1329104789/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp28 : (2505679/8388608) ≤ (((11:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 11 (by norm_num) (129/256) 129 256 (2505679/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp29 : (((11:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (5058523/16777216) :=
  rpow_hi 11 (by norm_num) (1/2) 128 256 (5058523/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt30 : ((-4465091863/5000000000) ≤ Real.cos (2739/1024) ∧ Real.cos (2739/1024) ≤ (-357207349/400000000)) ∧ ((281262629/625000000) ≤ Real.sin (2739/1024) ∧ Real.sin (2739/1024) ≤ (900040413/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp31 : (4796379/16777216) ≤ (((12:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 12 (by norm_num) (129/256) 129 256 (4796379/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp32 : (((12:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (151349/524288) :=
  rpow_hi 12 (by norm_num) (1/2) 128 256 (151349/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt33 : ((-1856697689/2000000000) ≤ Real.cos (2827/1024) ∧ Real.cos (2827/1024) ≤ (-2320872111/2500000000)) ∧ ((3717101329/10000000000) ≤ Real.sin (2827/1024) ∧ Real.sin (2827/1024) ≤ (371710133/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp34 : (4606771/16777216) ≤ (((13:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 13 (by norm_num) (129/256) 129 256 (4606771/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp35 : (((13:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (4653165/16777216) :=
  rpow_hi 13 (by norm_num) (1/2) 128 256 (4653165/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt36 : ((-9551079619/10000000000) ≤ Real.cos (2909/1024) ∧ Real.cos (2909/1024) ≤ (-4775539809/5000000000)) ∧ ((74064491/250000000) ≤ Real.sin (2909/1024) ∧ Real.sin (2909/1024) ≤ (2962579641/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp37 : (4437911/16777216) ≤ (((14:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 14 (by norm_num) (129/256) 129 256 (4437911/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp38 : (((14:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (2241951/8388608) :=
  rpow_hi 14 (by norm_num) (1/2) 128 256 (2241951/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp39 : (2949803/4194304) ≤ (((2:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 2 (by norm_num) (65/128) 130 256 (2949803/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp40 : (((2:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (1478901/2097152) :=
  rpow_hi 2 (by norm_num) (129/256) 129 256 (1478901/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp41 : (9603547/16777216) ≤ (((3:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 3 (by norm_num) (65/128) 130 256 (9603547/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp42 : (((3:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (9644853/16777216) :=
  rpow_hi 3 (by norm_num) (129/256) 129 256 (9644853/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp43 : (2074561/4194304) ≤ (((4:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 4 (by norm_num) (65/128) 130 256 (2074561/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp44 : (((4:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (8343307/16777216) :=
  rpow_hi 4 (by norm_num) (129/256) 129 256 (8343307/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp45 : (7409247/16777216) ≤ (((5:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 5 (by norm_num) (65/128) 130 256 (7409247/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp46 : (((5:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (7455979/16777216) :=
  rpow_hi 5 (by norm_num) (129/256) 129 256 (7455979/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp47 : (3377029/8388608) ≤ (((6:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 6 (by norm_num) (65/128) 130 256 (3377029/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp48 : (((6:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (6801501/16777216) :=
  rpow_hi 6 (by norm_num) (129/256) 129 256 (6801501/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp49 : (6245517/16777216) ≤ (((7:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 7 (by norm_num) (65/128) 130 256 (6245517/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp50 : (((7:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (786647/2097152) :=
  rpow_hi 7 (by norm_num) (129/256) 129 256 (786647/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp51 : (2918027/8388608) ≤ (((8:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 8 (by norm_num) (65/128) 130 256 (2918027/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp52 : (((8:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (2941829/8388608) :=
  rpow_hi 8 (by norm_num) (129/256) 129 256 (2941829/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp53 : (687153/2097152) ≤ (((9:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 9 (by norm_num) (65/128) 130 256 (687153/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp54 : (((9:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (2772307/8388608) :=
  rpow_hi 9 (by norm_num) (129/256) 129 256 (2772307/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp55 : (5210833/16777216) ≤ (((10:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 10 (by norm_num) (65/128) 130 256 (5210833/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp56 : (((10:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (5257919/16777216) :=
  rpow_hi 10 (by norm_num) (129/256) 129 256 (5257919/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp57 : (1241159/4194304) ≤ (((11:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 11 (by norm_num) (65/128) 130 256 (1241159/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp58 : (((11:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (5011363/16777216) :=
  rpow_hi 11 (by norm_num) (129/256) 129 256 (5011363/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp59 : (4750047/16777216) ≤ (((12:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 12 (by norm_num) (65/128) 130 256 (4750047/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp60 : (((12:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (149887/524288) :=
  rpow_hi 12 (by norm_num) (129/256) 129 256 (149887/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp61 : (4560845/16777216) ≤ (((13:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 13 (by norm_num) (65/128) 130 256 (4560845/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp62 : (((13:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (575847/2097152) :=
  rpow_hi 13 (by norm_num) (129/256) 129 256 (575847/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt63 : ((7323541827/10000000000) ≤ Real.cos (767/1024) ∧ Real.cos (767/1024) ≤ (1830885457/2500000000)) ∧ ((6809238951/10000000000) ≤ Real.sin (767/1024) ∧ Real.sin (767/1024) ≤ (851154869/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt64 : ((1872162181/5000000000) ≤ Real.cos (2431/2048) ∧ Real.cos (2431/2048) ≤ (3744324363/10000000000)) ∧ ((1854508399/2000000000) ≤ Real.sin (2431/2048) ∧ Real.sin (2431/2048) ≤ (2318135499/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt65 : ((726852979/10000000000) ≤ Real.cos (767/512) ∧ Real.cos (767/512) ≤ (36342649/500000000)) ∧ ((1994709851/2000000000) ≤ Real.sin (767/512) ∧ Real.sin (767/512) ≤ (1246693657/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt66 : ((-419164533/2500000000) ≤ Real.cos (1781/1024) ∧ Real.cos (1781/1024) ≤ (-1676658131/10000000000)) ∧ ((4929219449/5000000000) ≤ Real.sin (1781/1024) ∧ Real.sin (1781/1024) ≤ (9858438899/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt67 : ((-715256823/2000000000) ≤ Real.cos (1983/1024) ∧ Real.cos (1983/1024) ≤ (-1788142057/5000000000)) ∧ ((4669319863/5000000000) ≤ Real.sin (1983/1024) ∧ Real.sin (1983/1024) ≤ (9338639727/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt68 : ((-5074570187/10000000000) ≤ Real.cos (4307/2048) ∧ Real.cos (4307/2048) ≤ (-2537285093/5000000000)) ∧ ((8616770707/10000000000) ≤ Real.sin (4307/2048) ∧ Real.sin (4307/2048) ≤ (2154192677/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt69 : ((-6258914189/10000000000) ≤ Real.cos (2301/1024) ∧ Real.cos (2301/1024) ≤ (-1564728547/2500000000)) ∧ ((311964083/400000000) ≤ Real.sin (2301/1024) ∧ Real.sin (2301/1024) ≤ (1949775519/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt70 : ((-7199396723/10000000000) ≤ Real.cos (4863/2048) ∧ Real.cos (4863/2048) ≤ (-3599698361/5000000000)) ∧ ((6940366477/10000000000) ≤ Real.sin (4863/2048) ∧ Real.sin (4863/2048) ≤ (3470183239/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt71 : ((-7940754211/10000000000) ≤ Real.cos (637/256) ∧ Real.cos (637/256) ≤ (-794075421/1000000000)) ∧ ((759774047/1250000000) ≤ Real.sin (637/256) ∧ Real.sin (637/256) ≤ (6078192377/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt72 : ((-8523760133/10000000000) ≤ Real.cos (5307/2048) ∧ Real.cos (5307/2048) ≤ (-2130940033/2500000000)) ∧ ((2614646879/5000000000) ≤ Real.sin (5307/2048) ∧ Real.sin (5307/2048) ≤ (5229293759/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt73 : ((-280562799/312500000) ≤ Real.cos (1375/512) ∧ Real.cos (1375/512) ≤ (-8978009567/10000000000)) ∧ ((2202007277/5000000000) ≤ Real.sin (1375/512) ∧ Real.sin (1375/512) ≤ (880802911/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt74 : ((-2331161733/2500000000) ≤ Real.cos (5677/2048) ∧ Real.cos (5677/2048) ≤ (-9324646931/10000000000)) ∧ ((3612611189/10000000000) ≤ Real.sin (5677/2048) ∧ Real.sin (5677/2048) ≤ (361261119/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt75 : ((-149746059/156250000) ≤ Real.cos (5841/2048) ∧ Real.cos (5841/2048) ≤ (-383349911/400000000)) ∧ ((285513197/1000000000) ≤ Real.sin (5841/2048) ∧ Real.sin (5841/2048) ≤ (2855131971/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt76 : ((-9769074059/10000000000) ≤ Real.cos (5993/2048) ∧ Real.cos (5993/2048) ≤ (-4884537029/5000000000)) ∧ ((2136631/10000000) ≤ Real.sin (5993/2048) ∧ Real.sin (5993/2048) ≤ (2136631001/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp77 : (2143137/8388608) ≤ (((15:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 15 (by norm_num) (129/256) 129 256 (2143137/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp78 : (((15:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (4331861/16777216) :=
  rpow_hi 15 (by norm_num) (1/2) 128 256 (4331861/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp79 : (5867745/8388608) ≤ (((2:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 2 (by norm_num) (33/64) 66 128 (5867745/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp80 : (((2:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (11799217/16777216) :=
  rpow_hi 2 (by norm_num) (65/128) 65 128 (11799217/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp81 : (9521473/16777216) ≤ (((3:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 3 (by norm_num) (33/64) 66 128 (9521473/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp82 : (((3:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (300111/524288) :=
  rpow_hi 3 (by norm_num) (65/128) 65 128 (300111/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp83 : (8208855/16777216) ≤ (((4:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 4 (by norm_num) (33/64) 66 128 (8208855/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp84 : (((4:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (8298249/16777216) :=
  rpow_hi 4 (by norm_num) (65/128) 65 128 (8298249/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp85 : (1829167/4194304) ≤ (((5:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 5 (by norm_num) (33/64) 66 128 (1829167/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp86 : (((5:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (1852313/4194304) :=
  rpow_hi 5 (by norm_num) (65/128) 65 128 (1852313/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp87 : (6660173/16777216) ≤ (((6:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 6 (by norm_num) (33/64) 66 128 (6660173/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp88 : (((6:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (6754063/16777216) :=
  rpow_hi 6 (by norm_num) (65/128) 65 128 (6754063/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp89 : (768911/2097152) ≤ (((7:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 7 (by norm_num) (33/64) 66 128 (768911/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp90 : (((7:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (3122761/8388608) :=
  rpow_hi 7 (by norm_num) (65/128) 65 128 (3122761/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp91 : (2871005/8388608) ≤ (((8:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 8 (by norm_num) (33/64) 66 128 (2871005/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp92 : (((8:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (5836059/16777216) :=
  rpow_hi 8 (by norm_num) (65/128) 65 128 (5836059/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp93 : (5403665/16777216) ≤ (((9:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 9 (by norm_num) (33/64) 66 128 (5403665/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp94 : (((9:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (5497229/16777216) :=
  rpow_hi 9 (by norm_num) (65/128) 65 128 (5497229/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp95 : (2558967/8388608) ≤ (((10:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 10 (by norm_num) (33/64) 66 128 (2558967/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp96 : (((10:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (2605419/8388608) :=
  rpow_hi 10 (by norm_num) (65/128) 65 128 (2605419/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp97 : (4872497/16777216) ≤ (((11:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 11 (by norm_num) (33/64) 66 128 (4872497/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp98 : (((11:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (4964641/16777216) :=
  rpow_hi 11 (by norm_num) (65/128) 65 128 (4964641/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp99 : (2329361/8388608) ≤ (((12:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 12 (by norm_num) (33/64) 66 128 (2329361/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp100 : (((12:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (1187513/4194304) :=
  rpow_hi 12 (by norm_num) (65/128) 65 128 (1187513/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp101 : (4470361/16777216) ≤ (((13:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 13 (by norm_num) (33/64) 66 128 (4470361/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp102 : (((13:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (2280425/8388608) :=
  rpow_hi 13 (by norm_num) (65/128) 65 128 (2280425/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp103 : (4302763/16777216) ≤ (((14:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 14 (by norm_num) (33/64) 66 128 (4302763/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp104 : (((14:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (4392401/16777216) :=
  rpow_hi 14 (by norm_num) (65/128) 65 128 (4392401/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt105 : ((-2436115787/2500000000) ≤ Real.cos (2985/1024) ∧ Real.cos (2985/1024) ≤ (-9744463147/10000000000)) ∧ ((2246205237/10000000000) ≤ Real.sin (2985/1024) ∧ Real.sin (2985/1024) ≤ (1123102619/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp106 : (4152385/16777216) ≤ (((15:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 15 (by norm_num) (33/64) 66 128 (4152385/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp107 : (((15:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (530147/2097152) :=
  rpow_hi 15 (by norm_num) (65/128) 65 128 (530147/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt108 : ((-49383337/50000000) ≤ Real.cos (191/64) ∧ Real.cos (191/64) ≤ (-9876667399/10000000000)) ∧ ((1565707851/10000000000) ≤ Real.sin (191/64) ∧ Real.sin (191/64) ≤ (391426963/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp109 : (4016477/16777216) ≤ (((16:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 16 (by norm_num) (33/64) 66 128 (4016477/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp110 : (((16:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (4104431/16777216) :=
  rpow_hi 16 (by norm_num) (65/128) 65 128 (4104431/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt111 : ((-4978952207/5000000000) ≤ Real.cos (3123/1024) ∧ Real.cos (3123/1024) ≤ (-9957904413/10000000000)) ∧ ((916591343/10000000000) ≤ Real.sin (3123/1024) ∧ Real.sin (3123/1024) ≤ (57286959/625000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp112 : (3892865/16777216) ≤ (((17:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 17 (by norm_num) (33/64) 66 128 (3892865/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp113 : (((17:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (1989999/8388608) :=
  rpow_hi 17 (by norm_num) (65/128) 65 128 (1989999/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt114 : ((-197886739/200000000) ≤ Real.cos (767/256) ∧ Real.cos (767/256) ≤ (-9894336949/10000000000)) ∧ ((1449860797/10000000000) ≤ Real.sin (767/256) ∧ Real.sin (767/256) ≤ (724930399/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt115 : ((-4983980863/5000000000) ≤ Real.cos (3135/1024) ∧ Real.cos (3135/1024) ≤ (-398718469/400000000)) ∧ ((199959221/2500000000) ≤ Real.sin (3135/1024) ∧ Real.sin (3135/1024) ≤ (159967377/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt116 : ((-9998369679/10000000000) ≤ Real.cos (6397/2048) ∧ Real.cos (6397/2048) ≤ (-4999184839/5000000000)) ∧ ((4514129/250000000) ≤ Real.sin (6397/2048) ∧ Real.sin (6397/2048) ≤ (180565161/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp117 : (118119/524288) ≤ (((18:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 18 (by norm_num) (33/64) 66 128 (118119/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp118 : (((18:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (483267/2097152) :=
  rpow_hi 18 (by norm_num) (65/128) 65 128 (483267/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx0 (σ t : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (129/256)) (h3 : (275/256) ≤ t) (h4 : t ≤ (2761/2560)) : ZC σ t := by
  refine ⟨14, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (275/256) ≤ t ∧ t ≤ (2761/2560) := ⟨h3, h4⟩
  have hM : (-1/2) ≤ σ - 1 ∧ σ - 1 ≤ (-127/256) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11831203/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5931643/8388608) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2 : (97595/131072) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (97989/131072) := imul_nn (97595/131072) (97989/131072) hT hL2 (by norm_num)
  have hd2 := dtrig _ (191/256) (197/131072) (by norm_num) hx2
  have hc2 : (1833312271/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (1838415311/2500000000) := cos_encl2 _ (191/256) (isub (1833312271/2500000000) (1838415311/2500000000) (imul_nn (917931377/1250000000) (458966207/625000000) pt0.1 hd2.1 (by norm_num)) (imul_px (-2550483/2500000000) (2550483/2500000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (1694177313/2500000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (849848903/1250000000) := sin_encl2 _ (191/256) (iadd (1694177313/2500000000) (849848903/1250000000) (imul_nn (1696936601/2500000000) (848469259/1250000000) pt0.2 hd2.1 (by norm_num)) (imul_px (-344911/312500000) (344911/312500000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (1292842009/2500000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (5199824959/10000000000) := imul_nn (1292842009/2500000000) (5199824959/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (4778899123/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (37558379/78125000) := imul_nn (4778899123/10000000000) (37558379/78125000) hp2 hs2 (by norm_num)
  have hS2 : (3792842009/2500000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (15199824959/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (4778899123/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (37558379/78125000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (602803/1048576) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9686333/16777216) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3 : (309369/262144) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (310663/262144) := imul_nn (309369/262144) (310663/262144) hT hL3 (by norm_num)
  have hd3 := dtrig _ (1211/1024) (647/262144) (by norm_num) hx3
  have hc3 : (3762180209/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (3807881367/10000000000) := cos_encl2 _ (1211/1024) (isub (3762180209/10000000000) (3807881367/10000000000) (imul_nn (3785025023/10000000000) (3785036553/10000000000) pt3.1 hd3.1 (by norm_num)) (imul_px (-11422407/5000000000) (11422407/5000000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (9246627887/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (1158167481/1250000000) := sin_encl2 _ (1211/1024) (iadd (9246627887/10000000000) (1158167481/1250000000) (imul_nn (9255969771/10000000000) (2313999491/2500000000) pt3.2 hd3.1 (by norm_num)) (imul_px (-2335471/2500000000) (2335471/2500000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (540698413/2500000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (1099240987/5000000000) := imul_nn (540698413/2500000000) (1099240987/5000000000) hp3 hc3 (by norm_num)
  have hi3 : (1328920133/2500000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (5349348017/10000000000) := imul_nn (1328920133/2500000000) (5349348017/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (2166770211/1250000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (17398306933/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (2018915931/2000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (10156820529/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (4171651/8388608) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (4194305/8388608) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4 : (1561521/1048576) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1567823/1048576) := imul_nn (1561521/1048576) (1567823/1048576) hT hL4 (by norm_num)
  have hd4 := dtrig _ (191/128) (3151/1048576) (by norm_num) hx4
  have hc4 : (377658953/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (815236413/10000000000) := cos_encl2 _ (191/128) (isub (377658953/5000000000) (815236413/10000000000) (imul_nn (392637693/5000000000) (785278933/10000000000) pt6.1 hd4.1 (by norm_num)) (imul_px (-748937/250000000) (748937/250000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (996671437/1000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (1994295791/2000000000) := sin_encl2 _ (191/128) (iadd (996671437/1000000000) (1994295791/2000000000) (imul_nn (2492268539/2500000000) (9969119169/10000000000) pt6.2 hd4.1 (by norm_num)) (imul_px (-1179893/5000000000) (1179893/5000000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (46952407/1250000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (1592259/39062500) := imul_nn (46952407/1250000000) (1592259/39062500) hp4 hc4 (by norm_num)
  have hi4 : (495644259/1000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (4985740667/10000000000) := imul_nn (495644259/1000000000) (4985740667/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (1106861309/625000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (17805925237/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (3010204449/2000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (3785640299/2500000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (3727987/8388608) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3751501/8388608) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5 : (906435/524288) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (910141/524288) := imul_nn (906435/524288) (910141/524288) hT hL5 (by norm_num)
  have hd5 := dtrig _ (887/512) (1853/524288) (by norm_num) hx5
  have hc5 : (-1644110353/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-314867043/2000000000) := cos_encl2 _ (887/512) (isub (-1644110353/10000000000) (-314867043/2000000000) (imul_py (-160922781/1000000000) (-804608879/5000000000) pt9.1 hd5.1 (by norm_num)) (imul_px (-34882543/10000000000) (34882543/10000000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (154123763/156250000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (123441969/125000000) := sin_encl2 _ (887/512) (iadd (154123763/156250000) (123441969/125000000) (imul_nn (4934804177/5000000000) (4934834999/5000000000) pt9.2 hd5.1 (by norm_num)) (imul_nx (-2843761/5000000000) (2843761/5000000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-183817197/2500000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-349825693/5000000000) := imul_px (-183817197/2500000000) (-349825693/5000000000) hp5 hc5 (by norm_num)
  have hi5 : (4383631781/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (4416395857/10000000000) := imul_nn (4383631781/10000000000) (4416395857/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (4243628039/2500000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (17106273851/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (9717327013/5000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (19558957053/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (850187/2097152) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (856159/2097152) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6 : (2018237/1048576) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (2026563/1048576) := imul_nn (2018237/1048576) (2026563/1048576) hT hL6 (by norm_num)
  have hd6 := dtrig _ (1975/1024) (4163/1048576) (by norm_num) hx6
  have hc6 : (-3540403153/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-3466004427/10000000000) := cos_encl2 _ (1975/1024) (isub (-3540403153/10000000000) (-3466004427/10000000000) (imul_py (-700643519/2000000000) (-700637997/2000000000) pt12.1 hd6.1 (by norm_num)) (imul_px (-18592779/5000000000) (18592779/5000000000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (9352312067/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (9380202457/10000000000) := sin_encl2 _ (1975/1024) (iadd (9352312067/10000000000) (9380202457/10000000000) (imul_nn (9366220353/10000000000) (9366294171/10000000000) pt12.2 hd6.1 (by norm_num)) (imul_nx (-6954143/5000000000) (6954143/5000000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-144536401/1000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-351280201/2500000000) := imul_px (-144536401/1000000000) (-351280201/2500000000) hp6 hc6 (by norm_num)
  have hi6 : (1895717177/5000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (30635623/80000000) := imul_nn (1895717177/5000000000) (30635623/80000000) hp6 hs6 (by norm_num)
  have hS6 : (7764574073/5000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (15701153047/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (1161304419/500000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (2923551241/1250000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (6293171/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (3170597/8388608) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7 : (2191873/1048576) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (2201087/1048576) := imul_nn (2191873/1048576) (2201087/1048576) hT hL7 (by norm_num)
  have hd7 := dtrig _ (2145/1024) (4607/1048576) (by norm_num) hx7
  have hc7 : (-504091247/1000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-620597469/1250000000) := cos_encl2 _ (2145/1024) (isub (-504091247/1000000000) (-620597469/1250000000) (imul_py (-1000574051/2000000000) (-5002821967/10000000000) pt15.1 hd7.1 (by norm_num)) (imul_px (-7608443/2000000000) (7608443/2000000000) pt15.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (8636532191/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (8680576761/10000000000) := sin_encl2 _ (2145/1024) (iadd (8636532191/10000000000) (8680576761/10000000000) (imul_nn (865851269/1000000000) (4329298131/5000000000) pt15.2 hd7.1 (by norm_num)) (imul_nx (-21980499/10000000000) (21980499/10000000000) pt15.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-952643273/5000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-465574979/2500000000) := imul_px (-952643273/5000000000) (-465574979/2500000000) hp7 hc7 (by norm_num)
  have hi7 : (1619791207/5000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (3280950861/10000000000) := imul_nn (1619791207/5000000000) (3280950861/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (17029827/12500000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (13838853131/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (13232835397/5000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (26669360789/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5883653/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (1482911/4194304) := rpow_mid 8 (by norm_num) rp19 rp20 h1 h2
  have hx8 : (1171141/524288) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (1175867/524288) := imul_nn (1171141/524288) (1175867/524288) hT hL8 (by norm_num)
  have hd8 := dtrig _ (573/256) (2363/524288) (by norm_num) hx8
  have hc8 : (-3112762083/5000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-6154666029/10000000000) := cos_encl2 _ (573/256) (isub (-3112762083/5000000000) (-6154666029/10000000000) (imul_py (-3095063267/5000000000) (-6190063661/10000000000) pt18.1 hd8.1 (by norm_num)) (imul_px (-34568/9765625) (34568/9765625) pt18.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8 : (3912915527/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (7881709429/10000000000) := sin_encl2 _ (573/256) (iadd (3912915527/5000000000) (7881709429/10000000000) (imul_nn (1963432589/2500000000) (7853810127/10000000000) pt18.2 hd8.1 (by norm_num)) (imul_nx (-13949651/5000000000) (13949651/5000000000) pt18.1 hd8.2 (by norm_num)) (by norm_num))
  have hr8 : (-550264017/2500000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-2158398583/10000000000) := imul_px (-550264017/2500000000) (-2158398583/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (2744464537/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (139330311/500000000) := imul_nn (2744464537/10000000000) (139330311/500000000) hp8 hs8 (by norm_num)
  have hS8 : (2855701383/2500000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (2920113637/2500000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (29210135331/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (29455967009/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (5544609/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (699051/2097152) := rpow_mid 9 (by norm_num) rp22 rp23 h1 h2
  have hx9 : (2474953/1048576) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (2485303/1048576) := imul_nn (2474953/1048576) (2485303/1048576) hT hL9 (by norm_num)
  have hd9 := dtrig _ (1211/512) (5175/1048576) (by norm_num) hx9
  have hc9 : (-7169280359/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-710003207/1000000000) := cos_encl2 _ (1211/512) (isub (-7169280359/10000000000) (-710003207/1000000000) (imul_py (-356734983/500000000) (-7134612769/10000000000) pt21.1 hd9.1 (by norm_num)) (imul_px (-34580699/10000000000) (34580699/10000000000) pt21.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9 : (6971561159/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (1408413951/2000000000) := sin_encl2 _ (1211/512) (iadd (6971561159/10000000000) (1408413951/2000000000) (imul_nn (700677279/1000000000) (1751714531/2500000000) pt21.2 hd9.1 (by norm_num)) (imul_nx (-35211631/10000000000) (35211631/10000000000) pt21.1 hd9.2 (by norm_num)) (by norm_num))
  have hr9 : (-119488063/500000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-146653137/625000000) := imul_px (-119488063/500000000) (-146653137/625000000) hp9 hc9 (by norm_num)
  have hi9 : (1151996277/5000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (469471541/2000000000) := imul_nn (1151996277/5000000000) (469471541/2000000000) hp9 hs9 (by norm_num)
  have hS9 : (564565267/625000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (2333501089/2500000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (6302825577/2000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (15901662357/5000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2628957/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (331589/1048576) := rpow_mid 10 (by norm_num) rp25 rp26 h1 h2
  have hx10 : (2593631/1048576) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (2604193/1048576) := imul_nn (2593631/1048576) (2604193/1048576) hT hL10 (by norm_num)
  have hd10 := dtrig _ (1269/512) (5281/1048576) (by norm_num) hx10
  have hc10 : (-7912020181/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (-7849918199/10000000000) := cos_encl2 _ (1269/512) (isub (-7912020181/10000000000) (-7849918199/10000000000) (imul_py (-3940509583/5000000000) (-3940459607/5000000000) pt24.1 hd10.1 (by norm_num)) (imul_px (-6200203/2000000000) (6200203/2000000000) pt24.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10 : (764459759/1250000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (3097569673/5000000000) := sin_encl2 _ (1269/512) (iadd (764459759/1250000000) (3097569673/5000000000) (imul_nn (246214787/400000000) (6155447743/10000000000) pt24.2 hd10.1 (by norm_num)) (imul_nx (-39691603/10000000000) (39691603/10000000000) pt24.1 hd10.2 (by norm_num)) (by norm_num))
  have hr10 : (-2502001629/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (-2460133719/10000000000) := imul_px (-2502001629/10000000000) (-2460133719/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (1916629633/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (979537993/5000000000) := imul_nn (1916629633/10000000000) (979537993/5000000000) hp10 hs10 (by norm_num)
  have hS10 : (6531042643/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (6873870637/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (16715378759/5000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (337624007/100000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (2505679/8388608) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (5058523/16777216) := rpow_mid 11 (by norm_num) rp28 rp29 h1 h2
  have hx11 : (2700989/1048576) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (2711875/1048576) := imul_nn (2700989/1048576) (2711875/1048576) hT hL11 (by norm_num)
  have hd11 := dtrig _ (2643/1024) (5443/1048576) (by norm_num) hx11
  have hc11 : (-4248644507/5000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-8441981443/10000000000) := cos_encl2 _ (2643/1024) (isub (-4248644507/5000000000) (-8441981443/10000000000) (imul_py (-8469692283/10000000000) (-4234789087/5000000000) pt27.1 hd11.1 (by norm_num)) (imul_px (-27596731/10000000000) (27596731/10000000000) pt27.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11 : (659047829/1250000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (5360384053/10000000000) := sin_encl2 _ (2643/1024) (iadd (659047829/1250000000) (5360384053/10000000000) (imul_nn (5316347529/10000000000) (1329104789/2500000000) pt27.2 hd11.1 (by norm_num)) (imul_nx (-43964897/10000000000) (43964897/10000000000) pt27.1 hd11.2 (by norm_num)) (by norm_num))
  have hr11 : (-320253759/1250000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-1260810829/5000000000) := imul_px (-320253759/1250000000) (-1260810829/5000000000) hp11 hc11 (by norm_num)
  have hi11 : (1574861817/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (1616217257/10000000000) := imul_nn (1574861817/10000000000) (1616217257/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (3969012571/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (4352248979/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (7001123867/2000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (35378617957/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (4796379/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (151349/524288) := rpow_mid 12 (by norm_num) rp31 rp32 h1 h2
  have hx12 : (1399499/524288) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (1405237/524288) := imul_nn (1399499/524288) (1405237/524288) hT hL12 (by norm_num)
  have hd12 := dtrig _ (2739/1024) (2869/524288) (by norm_num) hx12
  have hc12 : (-8954809657/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-8905424087/10000000000) := cos_encl2 _ (2739/1024) (isub (-8954809657/10000000000) (-8905424087/10000000000) (imul_py (-4465091863/5000000000) (-4465025009/5000000000) pt30.1 hd12.1 (by norm_num)) (imul_px (-24625931/10000000000) (24625931/10000000000) pt30.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12 : (4451267083/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (4549069667/10000000000) := sin_encl2 _ (2739/1024) (iadd (4451267083/10000000000) (4549069667/10000000000) (imul_nn (900026937/2000000000) (900040413/2000000000) pt30.2 hd12.1 (by norm_num)) (imul_nx (-24433801/5000000000) (24433801/5000000000) pt30.1 hd12.2 (by norm_num)) (by norm_num))
  have hr12 : (-1292516219/5000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-9945079/39062500) := imul_px (-1292516219/5000000000) (-9945079/39062500) hp12 hc12 (by norm_num)
  have hi12 : (1272557017/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (1313204089/10000000000) := imul_nn (1272557017/10000000000) (1313204089/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (1383980133/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (361261751/2000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (1133693011/312500000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (18345911023/5000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (4606771/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (4653165/16777216) := rpow_mid 13 (by norm_num) rp34 rp35 h1 h2
  have hx13 : (722245/262144) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (725179/262144) := imul_nn (722245/262144) (725179/262144) hT hL13 (by norm_num)
  have hd13 := dtrig _ (2827/1024) (1467/262144) (by norm_num) hx13
  have hc13 : (-9304289943/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-463127079/500000000) := cos_encl2 _ (2827/1024) (isub (-9304289943/10000000000) (-463127079/500000000) (imul_py (-1856697689/2000000000) (-4641671539/5000000000) pt33.1 hd13.1 (by norm_num)) (imul_px (-10400749/5000000000) (10400749/5000000000) pt33.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13 : (3665091229/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (150762129/400000000) := sin_encl2 _ (2827/1024) (iadd (3665091229/10000000000) (150762129/400000000) (imul_nn (929260781/2500000000) (371710133/1000000000) pt33.2 hd13.1 (by norm_num)) (imul_nx (-10390379/2000000000) (10390379/2000000000) pt33.1 hd13.2 (by norm_num)) (by norm_num))
  have hr13 : (-2580547113/10000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-2543354507/10000000000) := imul_px (-2580547113/10000000000) (-2543354507/10000000000) hp13 hc13 (by norm_num)
  have hi13 : (125797361/1250000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (1045347843/10000000000) := imul_nn (125797361/1250000000) (1045347843/10000000000) hp13 hs13 (by norm_num)
  have hS13 : (-59828349/500000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-92130719/1250000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (932113881/250000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (37737169889/10000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (4437911/16777216) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (2241951/8388608) := rpow_mid 14 (by norm_num) rp37 rp38 h1 h2
  have hx14 : (1486317/524288) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (1492499/524288) := imul_nn (1486317/524288) (1492499/524288) hT hL14 (by norm_num)
  have hd14 := dtrig _ (2909/1024) (3091/524288) (by norm_num) hx14
  have hc14 : (-9568545847/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (-47667237/50000000) := cos_encl2 _ (2909/1024) (isub (-9568545847/10000000000) (-47667237/50000000) (imul_py (-9551079619/10000000000) (-2387728407/2500000000) pt36.1 hd14.1 (by norm_num)) (imul_px (-4366557/2500000000) (4366557/2500000000) pt36.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14 : (2906218667/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (1509444563/5000000000) := sin_encl2 _ (2909/1024) (iadd (2906218667/10000000000) (1509444563/5000000000) (imul_nn (370316019/1250000000) (2962579641/10000000000) pt36.2 hd14.1 (by norm_num)) (imul_nx (-11261897/2000000000) (11261897/2000000000) pt36.1 hd14.2 (by norm_num)) (by norm_num))
  have hr14 : (-102292113/400000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (-1260894271/5000000000) := imul_px (-102292113/400000000) (-1260894271/5000000000) hp14 hc14 (by norm_num)
  have hi14 : (768753277/10000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (201708123/2500000000) := imul_nn (768753277/10000000000) (201708123/2500000000) hp14 hs14 (by norm_num)
  have hS14 : (-750773961/2000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-1629417147/5000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (38053308517/10000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (38544002381/10000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have e1 := imul_nx (64667493/400000000) (1876934903/10000000000) hM hS14 (by norm_num)
  have e2 := imul_nn (10219394377/2500000000) (20785154409/5000000000) hT hI14 (by norm_num)
  have e3 := icmul (-716044791/200000000) (-8826259897/2500000000) (((14:ℕ)):ℝ) (by positivity) hr14 (by norm_num)
  have hPR : (6692025283/10000000000) ≤ PRe 14 σ t ∧ PRe 14 σ t ≤ (8142204133/10000000000) := iadd (6692025283/10000000000) (8142204133/10000000000) (iadd (42494264833/10000000000) (43447243721/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-4048607239/10000000000) (-3500700901/10000000000) hT hS14 (by norm_num)
  have f2 := imul_py (-19272001191/10000000000) (-9439004261/5000000000) hM hI14 (by norm_num)
  have f3 := icmul (5381272939/5000000000) (1411956861/1250000000) (((14:ℕ)):ℝ) (by positivity) hi14 (by norm_num)
  have hPI : (706749279/2000000000) ≤ PIm 14 σ t ∧ PIm 14 σ t ≤ (1252188603/2500000000) := isub (706749279/2000000000) (1252188603/2500000000) (isub (14829401283/10000000000) (1577130029/1000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (6692025283/10000000000)^2 ≤ PRe 14 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (706749279/2000000000)^2 ≤ PIm 14 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 14 σ t (1/2) (129/256) (2761/2560) (2241951/8388608) (6692025283/10000000000) (706749279/2000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp14.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx1 (σ t : ℝ) (h1 : (129/256) ≤ σ) (h2 : σ ≤ (65/128)) (h3 : (275/256) ≤ t) (h4 : t ≤ (2761/2560)) : ZC σ t := by
  refine ⟨13, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (275/256) ≤ t ∧ t ≤ (2761/2560) := ⟨h3, h4⟩
  have hM : (-127/256) ≤ σ - 1 ∧ σ - 1 ≤ (-63/128) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2949803/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (1478901/2097152) := rpow_mid 2 (by norm_num) rp39 rp40 h1 h2
  have hx2 : (97595/131072) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (97989/131072) := imul_nn (97595/131072) (97989/131072) hT hL2 (by norm_num)
  have hd2 := dtrig _ (191/256) (197/131072) (by norm_num) hx2
  have hc2 : (1833312271/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (1838415311/2500000000) := cos_encl2 _ (191/256) (isub (1833312271/2500000000) (1838415311/2500000000) (imul_nn (917931377/1250000000) (458966207/625000000) pt0.1 hd2.1 (by norm_num)) (imul_px (-2550483/2500000000) (2550483/2500000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (1694177313/2500000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (849848903/1250000000) := sin_encl2 _ (191/256) (iadd (1694177313/2500000000) (849848903/1250000000) (imul_nn (1696936601/2500000000) (848469259/1250000000) pt0.2 hd2.1 (by norm_num)) (imul_px (-344911/312500000) (344911/312500000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (5157384907/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (207430591/400000000) := imul_nn (5157384907/10000000000) (207430591/400000000) hp2 hc2 (by norm_num)
  have hi2 : (4765977211/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (2397236619/5000000000) := imul_nn (4765977211/10000000000) (2397236619/5000000000) hp2 hs2 (by norm_num)
  have hS2 : (15157384907/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (607430591/400000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (4765977211/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (2397236619/5000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9603547/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9644853/16777216) := rpow_mid 3 (by norm_num) rp41 rp42 h1 h2
  have hx3 : (309369/262144) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (310663/262144) := imul_nn (309369/262144) (310663/262144) hT hL3 (by norm_num)
  have hd3 := dtrig _ (1211/1024) (647/262144) (by norm_num) hx3
  have hc3 : (3762180209/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (3807881367/10000000000) := cos_encl2 _ (1211/1024) (isub (3762180209/10000000000) (3807881367/10000000000) (imul_nn (3785025023/10000000000) (3785036553/10000000000) pt3.1 hd3.1 (by norm_num)) (imul_px (-11422407/5000000000) (11422407/5000000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (9246627887/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (1158167481/1250000000) := sin_encl2 _ (1211/1024) (iadd (9246627887/10000000000) (1158167481/1250000000) (imul_nn (9255969771/10000000000) (2313999491/2500000000) pt3.2 hd3.1 (by norm_num)) (imul_px (-2335471/2500000000) (2335471/2500000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (1076766087/5000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (1094533683/5000000000) := imul_nn (1076766087/5000000000) (1094533683/5000000000) hp3 hc3 (by norm_num)
  have hi3 : (2646458909/5000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (83225631/156250000) := imul_nn (2646458909/5000000000) (83225631/156250000) hp3 hs3 (by norm_num)
  have hS3 : (17310917081/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (17374832141/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (10058895029/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (5060456811/5000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (2074561/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (8343307/16777216) := rpow_mid 4 (by norm_num) rp43 rp44 h1 h2
  have hx4 : (1561521/1048576) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1567823/1048576) := imul_nn (1561521/1048576) (1567823/1048576) hT hL4 (by norm_num)
  have hd4 := dtrig _ (191/128) (3151/1048576) (by norm_num) hx4
  have hc4 : (377658953/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (815236413/10000000000) := cos_encl2 _ (191/128) (isub (377658953/5000000000) (815236413/10000000000) (imul_nn (392637693/5000000000) (785278933/10000000000) pt6.1 hd4.1 (by norm_num)) (imul_px (-748937/250000000) (748937/250000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (996671437/1000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (1994295791/2000000000) := sin_encl2 _ (191/128) (iadd (996671437/1000000000) (1994295791/2000000000) (imul_nn (2492268539/2500000000) (9969119169/10000000000) pt6.2 hd4.1 (by norm_num)) (imul_px (-1179893/5000000000) (1179893/5000000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (93397681/2500000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (202708473/5000000000) := imul_nn (93397681/2500000000) (202708473/5000000000) hp4 hc4 (by norm_num)
  have hi4 : (4929675323/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (4958814989/10000000000) := imul_nn (4929675323/10000000000) (4958814989/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (3536901561/2000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (17780249087/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (936785647/625000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (15079728611/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (7409247/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (7455979/16777216) := rpow_mid 5 (by norm_num) rp45 rp46 h1 h2
  have hx5 : (906435/524288) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (910141/524288) := imul_nn (906435/524288) (910141/524288) hT hL5 (by norm_num)
  have hd5 := dtrig _ (887/512) (1853/524288) (by norm_num) hx5
  have hc5 : (-1644110353/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-314867043/2000000000) := cos_encl2 _ (887/512) (isub (-1644110353/10000000000) (-314867043/2000000000) (imul_py (-160922781/1000000000) (-804608879/5000000000) pt9.1 hd5.1 (by norm_num)) (imul_px (-34882543/10000000000) (34882543/10000000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (154123763/156250000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (123441969/125000000) := sin_encl2 _ (887/512) (iadd (154123763/156250000) (123441969/125000000) (imul_nn (4934804177/5000000000) (4934834999/5000000000) pt9.2 hd5.1 (by norm_num)) (imul_nx (-2843761/5000000000) (2843761/5000000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-730660693/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-86908329/1250000000) := imul_px (-730660693/10000000000) (-86908329/1250000000) hp5 hc5 (by norm_num)
  have hi5 : (4356159319/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (4388717311/10000000000) := imul_nn (4356159319/10000000000) (4388717311/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (2119230889/1250000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (3416996491/2000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (19344729671/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (9734222961/5000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (3377029/8388608) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6801501/16777216) := rpow_mid 6 (by norm_num) rp47 rp48 h1 h2
  have hx6 : (2018237/1048576) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (2026563/1048576) := imul_nn (2018237/1048576) (2026563/1048576) hT hL6 (by norm_num)
  have hd6 := dtrig _ (1975/1024) (4163/1048576) (by norm_num) hx6
  have hc6 : (-3540403153/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-3466004427/10000000000) := cos_encl2 _ (1975/1024) (isub (-3540403153/10000000000) (-3466004427/10000000000) (imul_py (-700643519/2000000000) (-700637997/2000000000) pt12.1 hd6.1 (by norm_num)) (imul_px (-18592779/5000000000) (18592779/5000000000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (9352312067/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (9380202457/10000000000) := sin_encl2 _ (1975/1024) (iadd (9352312067/10000000000) (9380202457/10000000000) (imul_nn (9366220353/10000000000) (9366294171/10000000000) pt12.2 hd6.1 (by norm_num)) (imul_nx (-6954143/5000000000) (6954143/5000000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-35882079/250000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-139532059/1000000000) := imul_px (-35882079/250000000) (-139532059/1000000000) hp6 hc6 (by norm_num)
  have hi6 : (470623807/1250000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (29708937/78125000) := imul_nn (470623807/1250000000) (29708937/78125000) hp6 hs6 (by norm_num)
  have hS6 : (969910247/625000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (3137932373/2000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (23109720127/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (11635594929/5000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (6245517/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (786647/2097152) := rpow_mid 7 (by norm_num) rp49 rp50 h1 h2
  have hx7 : (2191873/1048576) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (2201087/1048576) := imul_nn (2191873/1048576) (2201087/1048576) hT hL7 (by norm_num)
  have hd7 := dtrig _ (2145/1024) (4607/1048576) (by norm_num) hx7
  have hc7 : (-504091247/1000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-620597469/1250000000) := cos_encl2 _ (2145/1024) (isub (-504091247/1000000000) (-620597469/1250000000) (imul_py (-1000574051/2000000000) (-5002821967/10000000000) pt15.1 hd7.1 (by norm_num)) (imul_px (-7608443/2000000000) (7608443/2000000000) pt15.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (8636532191/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (8680576761/10000000000) := sin_encl2 _ (2145/1024) (iadd (8636532191/10000000000) (8680576761/10000000000) (imul_nn (865851269/1000000000) (4329298131/5000000000) pt15.2 hd7.1 (by norm_num)) (imul_nx (-21980499/10000000000) (21980499/10000000000) pt15.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-1890858971/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-1848197957/10000000000) := imul_px (-1890858971/10000000000) (-1848197957/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (3215051211/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (3256106219/10000000000) := imul_nn (3215051211/10000000000) (3256106219/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (13627704981/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (3460365977/2500000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (13162385669/5000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (26527296077/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (2918027/8388608) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (2941829/8388608) := rpow_mid 8 (by norm_num) rp51 rp52 h1 h2
  have hx8 : (1171141/524288) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (1175867/524288) := imul_nn (1171141/524288) (1175867/524288) hT hL8 (by norm_num)
  have hd8 := dtrig _ (573/256) (2363/524288) (by norm_num) hx8
  have hc8 : (-3112762083/5000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-6154666029/10000000000) := cos_encl2 _ (573/256) (isub (-3112762083/5000000000) (-6154666029/10000000000) (imul_py (-3095063267/5000000000) (-6190063661/10000000000) pt18.1 hd8.1 (by norm_num)) (imul_px (-34568/9765625) (34568/9765625) pt18.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8 : (3912915527/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (7881709429/10000000000) := sin_encl2 _ (573/256) (iadd (3912915527/5000000000) (7881709429/10000000000) (imul_nn (1963432589/2500000000) (7853810127/10000000000) pt18.2 hd8.1 (by norm_num)) (imul_nx (-13949651/5000000000) (13949651/5000000000) pt18.1 hd8.2 (by norm_num)) (by norm_num))
  have hr8 : (-436649979/2000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-267617131/1250000000) := imul_px (-436649979/2000000000) (-267617131/1250000000) hp8 hc8 (by norm_num)
  have hi8 : (340282713/1250000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (552812609/2000000000) := imul_nn (340282713/1250000000) (552812609/2000000000) hp8 hs8 (by norm_num)
  have hS8 : (5722227543/5000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (585026343/500000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (14523516521/5000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (14645679561/5000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (687153/2097152) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (2772307/8388608) := rpow_mid 9 (by norm_num) rp53 rp54 h1 h2
  have hx9 : (2474953/1048576) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (2485303/1048576) := imul_nn (2474953/1048576) (2485303/1048576) hT hL9 (by norm_num)
  have hd9 := dtrig _ (1211/512) (5175/1048576) (by norm_num) hx9
  have hc9 : (-7169280359/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-710003207/1000000000) := cos_encl2 _ (1211/512) (isub (-7169280359/10000000000) (-710003207/1000000000) (imul_py (-356734983/500000000) (-7134612769/10000000000) pt21.1 hd9.1 (by norm_num)) (imul_px (-34580699/10000000000) (34580699/10000000000) pt21.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9 : (6971561159/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (1408413951/2000000000) := sin_encl2 _ (1211/512) (iadd (6971561159/10000000000) (1408413951/2000000000) (imul_nn (700677279/1000000000) (1751714531/2500000000) pt21.2 hd9.1 (by norm_num)) (imul_nx (-35211631/10000000000) (35211631/10000000000) pt21.1 hd9.2 (by norm_num)) (by norm_num))
  have hr9 : (-592334453/2500000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-1163198551/5000000000) := imul_px (-592334453/2500000000) (-1163198551/5000000000) hp9 hc9 (by norm_num)
  have hi9 : (2284302313/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (290912081/1250000000) := imul_nn (2284302313/10000000000) (290912081/1250000000) hp9 hs9 (by norm_num)
  have hS9 : (4537558637/5000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (4687064879/5000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (6266267071/2000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (3161865577/1000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (5210833/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (5257919/16777216) := rpow_mid 10 (by norm_num) rp55 rp56 h1 h2
  have hx10 : (2593631/1048576) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (2604193/1048576) := imul_nn (2593631/1048576) (2604193/1048576) hT hL10 (by norm_num)
  have hd10 := dtrig _ (1269/512) (5281/1048576) (by norm_num) hx10
  have hc10 : (-7912020181/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (-7849918199/10000000000) := cos_encl2 _ (1269/512) (isub (-7912020181/10000000000) (-7849918199/10000000000) (imul_py (-3940509583/5000000000) (-3940459607/5000000000) pt24.1 hd10.1 (by norm_num)) (imul_px (-6200203/2000000000) (6200203/2000000000) pt24.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10 : (764459759/1250000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (3097569673/5000000000) := sin_encl2 _ (1269/512) (iadd (764459759/1250000000) (3097569673/5000000000) (imul_nn (246214787/400000000) (6155447743/10000000000) pt24.2 hd10.1 (by norm_num)) (imul_nx (-39691603/10000000000) (39691603/10000000000) pt24.1 hd10.2 (by norm_num)) (by norm_num))
  have hr10 : (-619899649/2500000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (-487620983/2000000000) := imul_px (-619899649/2500000000) (-487620983/2000000000) hp10 hc10 (by norm_num)
  have hi10 : (949733767/5000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (1941534333/10000000000) := imul_nn (949733767/5000000000) (1941534333/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (3297759339/5000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (6936024843/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (33230802889/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (33560190103/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1241159/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (5011363/16777216) := rpow_mid 11 (by norm_num) rp57 rp58 h1 h2
  have hx11 : (2700989/1048576) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (2711875/1048576) := imul_nn (2700989/1048576) (2711875/1048576) hT hL11 (by norm_num)
  have hd11 := dtrig _ (2643/1024) (5443/1048576) (by norm_num) hx11
  have hc11 : (-4248644507/5000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-8441981443/10000000000) := cos_encl2 _ (2643/1024) (isub (-4248644507/5000000000) (-8441981443/10000000000) (imul_py (-8469692283/10000000000) (-4234789087/5000000000) pt27.1 hd11.1 (by norm_num)) (imul_px (-27596731/10000000000) (27596731/10000000000) pt27.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11 : (659047829/1250000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (5360384053/10000000000) := sin_encl2 _ (2643/1024) (iadd (659047829/1250000000) (5360384053/10000000000) (imul_nn (5316347529/10000000000) (1329104789/2500000000) pt27.2 hd11.1 (by norm_num)) (imul_nx (-43964897/10000000000) (43964897/10000000000) pt27.1 hd11.2 (by norm_num)) (by norm_num))
  have hr11 : (-101525783/400000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-2498112021/10000000000) := imul_px (-101525783/400000000) (-2498112021/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (195022379/1250000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (1601149459/10000000000) := imul_nn (195022379/1250000000) (1601149459/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (4057374103/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (2218956411/5000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (34790981921/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (17580669781/5000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (4750047/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (149887/524288) := rpow_mid 12 (by norm_num) rp59 rp60 h1 h2
  have hx12 : (1399499/524288) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (1405237/524288) := imul_nn (1399499/524288) (1405237/524288) hT hL12 (by norm_num)
  have hd12 := dtrig _ (2739/1024) (2869/524288) (by norm_num) hx12
  have hc12 : (-8954809657/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-8905424087/10000000000) := cos_encl2 _ (2739/1024) (isub (-8954809657/10000000000) (-8905424087/10000000000) (imul_py (-4465091863/5000000000) (-4465025009/5000000000) pt30.1 hd12.1 (by norm_num)) (imul_px (-24625931/10000000000) (24625931/10000000000) pt30.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12 : (4451267083/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (4549069667/10000000000) := sin_encl2 _ (2739/1024) (iadd (4451267083/10000000000) (4549069667/10000000000) (imul_nn (900026937/2000000000) (900040413/2000000000) pt30.2 hd12.1 (by norm_num)) (imul_nx (-24433801/5000000000) (24433801/5000000000) pt30.1 hd12.2 (by norm_num)) (by norm_num))
  have hr12 : (-64001539/250000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-315168373/1250000000) := imul_px (-64001539/250000000) (-315168373/1250000000) hp12 hc12 (by norm_num)
  have hi12 : (1260264387/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (1300518809/10000000000) := imul_nn (1260264387/10000000000) (1300518809/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (1497312543/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (958282919/5000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (9012811577/2500000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (36461858371/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (4560845/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (575847/2097152) := rpow_mid 13 (by norm_num) rp61 rp62 h1 h2
  have hx13 : (722245/262144) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (725179/262144) := imul_nn (722245/262144) (725179/262144) hT hL13 (by norm_num)
  have hd13 := dtrig _ (2827/1024) (1467/262144) (by norm_num) hx13
  have hc13 : (-9304289943/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-463127079/500000000) := cos_encl2 _ (2827/1024) (isub (-9304289943/10000000000) (-463127079/500000000) (imul_py (-1856697689/2000000000) (-4641671539/5000000000) pt33.1 hd13.1 (by norm_num)) (imul_px (-10400749/5000000000) (10400749/5000000000) pt33.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13 : (3665091229/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (150762129/400000000) := sin_encl2 _ (2827/1024) (iadd (3665091229/10000000000) (150762129/400000000) (imul_nn (929260781/2500000000) (371710133/1000000000) pt33.2 hd13.1 (by norm_num)) (imul_nx (-10390379/2000000000) (10390379/2000000000) pt33.1 hd13.2 (by norm_num)) (by norm_num))
  have hr13 : (-2554820753/10000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-2517999199/10000000000) := imul_px (-2554820753/10000000000) (-2517999199/10000000000) hp13 hc13 (by norm_num)
  have hi13 : (124543257/1250000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (1034926411/10000000000) := imul_nn (124543257/1250000000) (1034926411/10000000000) hp13 hs13 (by norm_num)
  have hS13 : (-105750821/1000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-601433361/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (9261898091/2500000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (18748392391/5000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have e1 := imul_nx (148008991/5000000000) (262311607/5000000000) hM hS13 (by norm_num)
  have e2 := imul_nn (39797218359/10000000000) (1617634731/400000000) hT hI13 (by norm_num)
  have e3 := icmul (-33212669789/10000000000) (-32733989587/10000000000) (((13:ℕ)):ℝ) (by positivity) hr13 (by norm_num)
  have hPR : (860070819/1250000000) ≤ PRe 13 σ t ∧ PRe 13 σ t ≤ (4115750951/5000000000) := iadd (860070819/1250000000) (4115750951/5000000000) (iadd (40093236341/10000000000) (40965491489/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-1140539129/10000000000) (-646070993/10000000000) hT hS13 (by norm_num)
  have f2 := imul_py (-290655009/156250000) (-9117180933/5000000000) hM hI13 (by norm_num)
  have f3 := icmul (1619062341/1250000000) (13454043343/10000000000) (((13:ℕ)):ℝ) (by positivity) hi13 (by norm_num)
  have hPI : (1819889697/5000000000) ≤ PIm 13 σ t ∧ PIm 13 σ t ≤ (1000670171/2000000000) := isub (1819889697/5000000000) (1000670171/2000000000) (isub (17093822737/10000000000) (17955849583/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (860070819/1250000000)^2 ≤ PRe 13 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (1819889697/5000000000)^2 ≤ PIm 13 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 13 σ t (129/256) (65/128) (2761/2560) (575847/2097152) (860070819/1250000000) (1819889697/5000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp13.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx2 (σ t : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (129/256)) (h3 : (2761/2560) ≤ t) (h4 : t ≤ (693/640)) : ZC σ t := by
  refine ⟨15, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (2761/2560) ≤ t ∧ t ≤ (693/640) := ⟨h3, h4⟩
  have hM : (-1/2) ≤ σ - 1 ∧ σ - 1 ≤ (-127/256) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11831203/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5931643/8388608) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2 : (12247/16384) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (12297/16384) := imul_nn (12247/16384) (12297/16384) hT hL2 (by norm_num)
  have hd2 := dtrig _ (767/1024) (25/16384) (by norm_num) hx2
  have hc2 : (3656571613/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (7333931903/10000000000) := cos_encl2 _ (767/1024) (isub (3656571613/5000000000) (7333931903/10000000000) (imul_nn (7323533301/10000000000) (1830885457/2500000000) pt63.1 hd2.1 (by norm_num)) (imul_px (-415603/400000000) (415603/400000000) pt63.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (3399028093/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (682041379/1000000000) := sin_encl2 _ (767/1024) (iadd (3399028093/5000000000) (682041379/1000000000) (imul_nn (425576939/625000000) (851154869/1250000000) pt63.2 hd2.1 (by norm_num)) (imul_px (-5587419/5000000000) (5587419/5000000000) pt63.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (1289297373/2500000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (1037174841/2000000000) := imul_nn (1289297373/2500000000) (1037174841/2000000000) hp2 hc2 (by norm_num)
  have hi2 : (2396976433/5000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (4822761979/10000000000) := imul_nn (2396976433/5000000000) (4822761979/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (3789297373/2500000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (3037174841/2000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (2396976433/5000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (4822761979/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (602803/1048576) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9686333/16777216) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3 : (1241967/1048576) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (1247377/1048576) := imul_nn (1241967/1048576) (1247377/1048576) hT hL3 (by norm_num)
  have hd3 := dtrig _ (2431/2048) (2705/1048576) (by norm_num) hx3
  have hc3 : (930097907/2500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (1884122319/5000000000) := cos_encl2 _ (2431/2048) (isub (930097907/2500000000) (1884122319/5000000000) (imul_nn (3744311903/10000000000) (3744324363/10000000000) pt64.1 hd3.1 (by norm_num)) (imul_px (-956811/400000000) (956811/400000000) pt64.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (2315712987/2500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (9282201189/10000000000) := sin_encl2 _ (2431/2048) (iadd (2315712987/2500000000) (9282201189/10000000000) (imul_nn (9272511141/10000000000) (2318135499/2500000000) pt64.2 hd3.1 (by norm_num)) (imul_px (-9659193/10000000000) (9659193/10000000000) pt64.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (2138770327/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (2175597691/10000000000) := imul_nn (2138770327/10000000000) (2175597691/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (665625923/1250000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (5359082919/10000000000) := imul_nn (665625923/1250000000) (5359082919/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (17295959819/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (2170183987/1250000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (40475841/40000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (5090922449/5000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (4171651/8388608) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (4194305/8388608) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4 : (1567617/1048576) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1574015/1048576) := imul_nn (1567617/1048576) (1574015/1048576) hT hL4 (by norm_num)
  have hd4 := dtrig _ (767/512) (3199/1048576) (by norm_num) hx4
  have hc4 : (2785689/40000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (378640163/5000000000) := cos_encl2 _ (767/512) (isub (2785689/40000000) (378640163/5000000000) (imul_nn (181712399/2500000000) (36342649/500000000) pt65.1 hd4.1 (by norm_num)) (imul_px (-15213673/5000000000) (15213673/5000000000) pt65.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (4985642677/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (9975766743/10000000000) := sin_encl2 _ (767/512) (iadd (4985642677/5000000000) (9975766743/10000000000) (imul_nn (9973502841/10000000000) (1246693657/1250000000) pt65.2 hd4.1 (by norm_num)) (imul_px (-2217487/10000000000) (2217487/10000000000) pt65.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (43291309/1250000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (189320127/5000000000) := imul_nn (43291309/1250000000) (189320127/5000000000) hp4 hc4 (by norm_num)
  have hi4 : (4958715739/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (4987884561/10000000000) := imul_nn (4958715739/10000000000) (4987884561/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (17642290291/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (354802243/200000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (15077675989/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (15169729459/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (3727987/8388608) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3751501/8388608) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5 : (910057/524288) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (913687/524288) := imul_nn (910057/524288) (913687/524288) hT hL5 (by norm_num)
  have hd5 := dtrig _ (1781/1024) (1815/524288) (by norm_num) hx5
  have hc5 : (-1710786449/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-1642519767/10000000000) := cos_encl2 _ (1781/1024) (isub (-1710786449/10000000000) (-1642519767/10000000000) (imul_py (-419164533/2500000000) (-419162021/2500000000) pt66.1 hd5.1 (by norm_num)) (imul_px (-34128317/10000000000) (34128317/10000000000) pt66.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (1970515101/2000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (4932121609/5000000000) := sin_encl2 _ (1781/1024) (iadd (1970515101/2000000000) (4932121609/5000000000) (imul_nn (616148739/625000000) (9858438899/10000000000) pt66.2 hd5.1 (by norm_num)) (imul_nx (-5804319/10000000000) (5804319/10000000000) pt66.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-95635907/1250000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-729953329/10000000000) := imul_px (-95635907/1250000000) (-729953329/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (1094647449/2500000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (1102856347/2500000000) := imul_nn (1094647449/2500000000) (1102856347/2500000000) hp5 hs5 (by norm_num)
  have hS5 : (3375440607/2000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (17010158821/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (3891253157/2000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (19581154847/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (850187/2097152) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (856159/2097152) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6 : (1013155/524288) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (1017437/524288) := imul_nn (1013155/524288) (1017437/524288) hT hL6 (by norm_num)
  have hd6 := dtrig _ (1983/1024) (2141/524288) (by norm_num) hx6
  have hc6 : (-3614419697/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-442264839/1250000000) := cos_encl2 _ (1983/1024) (isub (-3614419697/10000000000) (-442264839/1250000000) (imul_py (-715256823/2000000000) (-1788127147/5000000000) pt67.1 hd6.1 (by norm_num)) (imul_px (-19067791/5000000000) (19067791/5000000000) pt67.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (4661978813/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (9353243961/10000000000) := sin_encl2 _ (1983/1024) (iadd (4661978813/5000000000) (9353243961/10000000000) (imul_nn (466928093/500000000) (9338639727/10000000000) pt67.2 hd6.1 (by norm_num)) (imul_nx (-7302117/5000000000) (7302117/5000000000) pt67.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-1475581147/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-143435599/1000000000) := imul_px (-1475581147/10000000000) (-143435599/1000000000) hp6 hc6 (by norm_num)
  have hi6 : (1889969721/5000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (477305889/1250000000) := imul_nn (1889969721/5000000000) (477305889/1250000000) hp6 hs6 (by norm_num)
  have hS6 : (120325171/78125000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (15575802831/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (23236205227/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (23399601959/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (6293171/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (3170597/8388608) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7 : (34385/16384) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (34527/16384) := imul_nn (34385/16384) (34527/16384) hT hL7 (by norm_num)
  have hd7 := dtrig _ (4307/2048) (71/16384) (by norm_num) hx7
  have hc7 : (-511191093/1000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-2518590897/5000000000) := cos_encl2 _ (4307/2048) (isub (-511191093/1000000000) (-2518590897/5000000000) (imul_py (-5074570187/10000000000) (-5074522537/10000000000) pt68.1 hd7.1 (by norm_num)) (imul_px (-37340743/10000000000) (37340743/10000000000) pt68.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (268584349/312500000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (8638761339/10000000000) := sin_encl2 _ (4307/2048) (iadd (268584349/312500000) (8638761339/10000000000) (imul_nn (8616689799/10000000000) (2154192677/2500000000) pt68.2 hd7.1 (by norm_num)) (imul_nx (-21990631/10000000000) (21990631/10000000000) pt68.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-1932121451/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-1889458083/10000000000) := imul_px (-1932121451/10000000000) (-1889458083/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (644778151/2000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (3265146111/10000000000) := imul_nn (644778151/2000000000) (3265146111/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (13469500437/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (3421586187/2500000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (13230047991/5000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (2666474807/1000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5883653/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (1482911/4194304) := rpow_mid 8 (by norm_num) rp19 rp20 h1 h2
  have hx8 : (1175713/524288) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (1180511/524288) := imul_nn (1175713/524288) (1180511/524288) hT hL8 (by norm_num)
  have hd8 := dtrig _ (2301/1024) (2399/524288) (by norm_num) hx8
  have hc8 : (-629460077/1000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-1555790521/2500000000) := cos_encl2 _ (2301/1024) (isub (-629460077/1000000000) (-1555790521/2500000000) (imul_py (-6258914189/10000000000) (-1251769733/2000000000) pt69.1 hd8.1 (by norm_num)) (imul_px (-35686581/10000000000) (35686581/10000000000) pt69.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8 : (777038133/1000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (3913870587/5000000000) := sin_encl2 _ (2301/1024) (iadd (777038133/1000000000) (3913870587/5000000000) (imul_nn (1949755107/2500000000) (1949775519/2500000000) pt69.2 hd8.1 (by norm_num)) (imul_nx (-14319549/5000000000) (14319549/5000000000) pt69.1 hd8.2 (by norm_num)) (by norm_num))
  have hr8 : (-445095669/2000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-2182419673/10000000000) := imul_px (-445095669/2000000000) (-2182419673/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (545003741/2000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (172970347/625000000) := imul_nn (545003741/2000000000) (172970347/625000000) hp8 hs8 (by norm_num)
  have hS8 : (2811005523/2500000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (460157003/400000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (29185114687/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (14716136811/5000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (5544609/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (699051/2097152) := rpow_mid 9 (by norm_num) rp22 rp23 h1 h2
  have hx9 : (2484853/1048576) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (2494859/1048576) := imul_nn (2484853/1048576) (2494859/1048576) hT hL9 (by norm_num)
  have hd9 := dtrig _ (4863/2048) (5003/1048576) (by norm_num) hx9
  have hc9 : (-3616255413/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-7166200673/10000000000) := cos_encl2 _ (4863/2048) (isub (-3616255413/5000000000) (-7166200673/10000000000) (imul_py (-7199396723/10000000000) (-899914347/1250000000) pt70.1 hd9.1 (by norm_num)) (imul_px (-33114103/10000000000) (33114103/10000000000) pt70.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9 : (3452968741/5000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (278988659/400000000) := sin_encl2 _ (4863/2048) (iadd (3452968741/5000000000) (278988659/400000000) (imul_nn (6940287479/10000000000) (3470183239/5000000000) pt70.2 hd9.1 (by norm_num)) (imul_nx (-34349997/10000000000) (34349997/10000000000) pt70.1 hd9.2 (by norm_num)) (by norm_num))
  have hr9 : (-602709523/2500000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-2368317887/10000000000) := imul_px (-602709523/2500000000) (-2368317887/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (2282304949/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (2324906601/10000000000) := imul_nn (2282304949/10000000000) (2324906601/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (276037/312500) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (2283901797/2500000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (7866854909/2500000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (31757180223/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2628957/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (331589/1048576) := rpow_mid 10 (by norm_num) rp25 rp26 h1 h2
  have hx10 : (2603923/1048576) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (2614381/1048576) := imul_nn (2603923/1048576) (2614381/1048576) hT hL10 (by norm_num)
  have hd10 := dtrig _ (637/256) (5229/1048576) (by norm_num) hx10
  have hc10 : (-1992766179/2500000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (-791034497/1000000000) := cos_encl2 _ (637/256) (isub (-1992766179/2500000000) (-791034497/1000000000) (imul_py (-7940754211/10000000000) (-317626219/400000000) pt71.1 hd10.1 (by norm_num)) (imul_px (-6062101/2000000000) (6062101/2000000000) pt71.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10 : (301925907/500000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (6117791037/10000000000) := sin_encl2 _ (637/256) (iadd (301925907/500000000) (6117791037/10000000000) (imul_nn (3798823/6250000) (6078192377/10000000000) pt71.2 hd10.1 (by norm_num)) (imul_nx (-1979933/500000000) (1979933/500000000) pt71.1 hd10.2 (by norm_num)) (by norm_num))
  have hr10 : (-2520673159/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (-2479071233/10000000000) := imul_px (-2520673159/10000000000) (-2479071233/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (473112003/2500000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (483654073/2500000000) := imul_nn (473112003/2500000000) (483654073/2500000000) hp10 hs10 (by norm_num)
  have hS10 : (6312510841/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (1331307191/2000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (130311983/39062500) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (6738359303/2000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (2505679/8388608) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (5058523/16777216) := rpow_mid 11 (by norm_num) rp28 rp29 h1 h2
  have hx11 : (1355885/524288) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (1361299/524288) := imul_nn (1355885/524288) (1361299/524288) hT hL11 (by norm_num)
  have hd11 := dtrig _ (5307/2048) (2707/524288) (by norm_num) hx11
  have hc11 : (-1710151997/2000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-1062080833/1250000000) := cos_encl2 _ (5307/2048) (isub (-1710151997/2000000000) (-1062080833/1250000000) (imul_py (-8523760133/10000000000) (-2130911629/2500000000) pt72.1 hd11.1 (by norm_num)) (imul_px (-6749963/2500000000) (6749963/2500000000) pt72.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11 : (2592607119/5000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (659162947/1250000000) := sin_encl2 _ (5307/2048) (iadd (2592607119/5000000000) (659162947/1250000000) (imul_nn (1045844811/2000000000) (5229293759/10000000000) pt72.2 hd11.1 (by norm_num)) (imul_nx (-44009817/10000000000) (44009817/10000000000) pt72.1 hd11.2 (by norm_num)) (by norm_num))
  have hr11 : (-2578152183/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-2537950171/10000000000) := imul_px (-2578152183/10000000000) (-2537950171/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (1548824599/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (317992299/2000000000) := imul_nn (1548824599/10000000000) (317992299/2000000000) hp11 hs11 (by norm_num)
  have hS11 : (1867179329/5000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (514823223/1250000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (34908692247/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (3528175801/1000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (4796379/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (151349/524288) := rpow_mid 12 (by norm_num) rp31 rp32 h1 h2
  have hx12 : (1405097/524288) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (1410903/524288) := imul_nn (1405097/524288) (1410903/524288) hT hL12 (by norm_num)
  have hd12 := dtrig _ (1375/512) (2903/524288) (by norm_num) hx12
  have hc12 : (-9002394743/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-2238371691/2500000000) := cos_encl2 _ (1375/512) (isub (-9002394743/10000000000) (-2238371691/2500000000) (imul_py (-280562799/312500000) (-8977871939/10000000000) pt73.1 hd12.1 (by norm_num)) (imul_px (-975407/400000000) (975407/400000000) pt73.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12 : (4354235507/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (4453726091/10000000000) := sin_encl2 _ (1375/512) (iadd (4354235507/10000000000) (4453726091/10000000000) (imul_nn (4403947043/10000000000) (880802911/2000000000) pt73.2 hd12.1 (by norm_num)) (imul_nx (-3106971/625000000) (3106971/625000000) pt73.1 hd12.2 (by norm_num)) (by norm_num))
  have hr12 : (-1299384539/5000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-2559680693/10000000000) := imul_px (-1299384539/5000000000) (-2559680693/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (1244817003/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (1285680753/10000000000) := imul_nn (1244817003/10000000000) (1285680753/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (56779479/500000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (1558905091/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (144614037/40000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (36567438763/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (4606771/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (4653165/16777216) := rpow_mid 13 (by norm_num) rp34 rp35 h1 h2
  have hx13 : (2900715/1048576) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (2912533/1048576) := imul_nn (2900715/1048576) (2912533/1048576) hT hL13 (by norm_num)
  have hd13 := dtrig _ (5677/2048) (5909/1048576) (by norm_num) hx13
  have hc13 : (-9345004941/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-145377201/156250000) := cos_encl2 _ (5677/2048) (isub (-9345004941/10000000000) (-145377201/156250000) (imul_py (-2331161733/2500000000) (-9324498873/10000000000) pt74.1 hd13.1 (by norm_num)) (imul_px (-20358009/10000000000) (20358009/10000000000) pt74.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13 : (1780003501/5000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (733031603/2000000000) := sin_encl2 _ (5677/2048) (iadd (1780003501/5000000000) (733031603/2000000000) (imul_nn (3612553827/10000000000) (361261119/1000000000) pt74.2 hd13.1 (by norm_num)) (imul_nx (-2101873/400000000) (2101873/400000000) pt74.1 hd13.2 (by norm_num)) (by norm_num))
  have hr13 : (-647959857/2500000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-638694261/2500000000) := imul_px (-647959857/2500000000) (-638694261/2500000000) hp13 hc13 (by norm_num)
  have hi13 : (977524341/10000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (1016532481/10000000000) := imul_nn (977524341/10000000000) (1016532481/10000000000) hp13 hs13 (by norm_num)
  have hS13 : (-182031231/1250000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-995871953/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (37131033591/10000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (9395992811/2500000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (4437911/16777216) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (2241951/8388608) := rpow_mid 14 (by norm_num) rp37 rp38 h1 h2
  have hx14 : (746131/262144) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (749165/262144) := imul_nn (746131/262144) (749165/262144) hT hL14 (by norm_num)
  have hd14 := dtrig _ (5841/2048) (1517/262144) (by norm_num) hx14
  have hc14 : (-600016883/625000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (-9567064951/10000000000) := cos_encl2 _ (5841/2048) (isub (-600016883/625000000) (-9567064951/10000000000) (imul_py (-149746059/156250000) (-9583587303/10000000000) pt75.1 hd14.1 (by norm_num)) (imul_px (-1032647/625000000) (1032647/625000000) pt75.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14 : (2799624013/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (2910592121/10000000000) := sin_encl2 _ (5841/2048) (iadd (2799624013/10000000000) (2910592121/10000000000) (imul_nn (2855084163/10000000000) (2855131971/10000000000) pt75.2 hd14.1 (by norm_num)) (imul_nx (-1109203/200000000) (1109203/200000000) pt75.1 hd14.2 (by norm_num)) (by norm_num))
  have hr14 : (-5131563/20000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (-126534053/500000000) := imul_px (-5131563/20000000) (-126534053/500000000) hp14 hc14 (by norm_num)
  have hi14 : (46284803/625000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (155577777/2000000000) := imul_nn (46284803/625000000) (155577777/2000000000) hp14 hs14 (by norm_num)
  have hS14 : (-1005507837/2500000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-3526553013/10000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (37871590439/10000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (38361860129/10000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (2143137/8388608) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (4331861/16777216) := rpow_mid 15 (by norm_num) rp77 rp78 h1 h2
  have hx15 : (3062081/1048576) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (3074751/1048576) := imul_nn (3062081/1048576) (3074751/1048576) hT hL15 (by norm_num)
  have hd15 := dtrig _ (5993/2048) (6335/1048576) (by norm_num) hx15
  have hc15 : (-9781982573/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (-4877993629/5000000000) := cos_encl2 _ (5993/2048) (isub (-9781982573/10000000000) (-4877993629/5000000000) (imul_py (-9769074059/10000000000) (-2442223943/2500000000) pt76.1 hd15.1 (by norm_num)) (imul_px (-6454257/5000000000) (6454257/5000000000) pt76.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15 : (2077571883/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (548912781/2500000000) := sin_encl2 _ (5993/2048) (iadd (2077571883/10000000000) (548912781/2500000000) (imul_nn (1068296003/5000000000) (2136631001/10000000000) pt76.2 hd15.1 (by norm_num)) (imul_nx (-59020123/10000000000) (59020123/10000000000) pt76.1 hd15.2 (by norm_num)) (by norm_num))
  have hr15 : (-315712309/1250000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (-2492477567/10000000000) := imul_px (-315712309/1250000000) (-2492477567/10000000000) hp15 hc15 (by norm_num)
  have hi15 : (106156377/2000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (141728751/2500000000) := imul_nn (106156377/2000000000) (141728751/2500000000) hp15 hs15 (by norm_num)
  have hS15 : (-327386491/500000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (-300951529/500000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (9600593081/2500000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (38928775133/10000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have e1 := imul_nx (2986003451/10000000000) (327386491/1000000000) hM hS15 (by norm_num)
  have e2 := imul_nn (10354389647/2500000000) (10538141081/2500000000) hT hI15 (by norm_num)
  have e3 := icmul (-947136927/250000000) (-7477432701/2000000000) (((15:ℕ)):ℝ) (by positivity) hr15 (by norm_num)
  have hPR : (6518084959/10000000000) ≤ PRe 15 σ t ∧ PRe 15 σ t ≤ (8039265729/10000000000) := iadd (6518084959/10000000000) (8039265729/10000000000) (iadd (44403562039/10000000000) (22713214617/5000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-443122731/625000000) (-6491618527/10000000000) hT hS15 (by norm_num)
  have f2 := imul_py (-19464387567/10000000000) (-3810235379/2000000000) hM hI15 (by norm_num)
  have f3 := icmul (318469131/400000000) (425186253/500000000) (((15:ℕ)):ℝ) (by positivity) hi15 (by norm_num)
  have hPI : (3457488139/10000000000) ≤ PIm 15 σ t ∧ PIm 15 σ t ≤ (1002208153/2000000000) := isub (3457488139/10000000000) (1002208153/2000000000) (isub (11961213199/10000000000) (162159613/125000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (6518084959/10000000000)^2 ≤ PRe 15 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (3457488139/10000000000)^2 ≤ PIm 15 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 15 σ t (1/2) (129/256) (693/640) (4331861/16777216) (6518084959/10000000000) (3457488139/10000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp15.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx3 (σ t : ℝ) (h1 : (129/256) ≤ σ) (h2 : σ ≤ (65/128)) (h3 : (2761/2560) ≤ t) (h4 : t ≤ (693/640)) : ZC σ t := by
  refine ⟨13, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (2761/2560) ≤ t ∧ t ≤ (693/640) := ⟨h3, h4⟩
  have hM : (-127/256) ≤ σ - 1 ∧ σ - 1 ≤ (-63/128) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2949803/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (1478901/2097152) := rpow_mid 2 (by norm_num) rp39 rp40 h1 h2
  have hx2 : (12247/16384) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (12297/16384) := imul_nn (12247/16384) (12297/16384) hT hL2 (by norm_num)
  have hd2 := dtrig _ (767/1024) (25/16384) (by norm_num) hx2
  have hc2 : (3656571613/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (7333931903/10000000000) := cos_encl2 _ (767/1024) (isub (3656571613/5000000000) (7333931903/10000000000) (imul_nn (7323533301/10000000000) (1830885457/2500000000) pt63.1 hd2.1 (by norm_num)) (imul_px (-415603/400000000) (415603/400000000) pt63.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (3399028093/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (682041379/1000000000) := sin_encl2 _ (767/1024) (iadd (3399028093/5000000000) (682041379/1000000000) (imul_nn (425576939/625000000) (851154869/1250000000) pt63.2 hd2.1 (by norm_num)) (imul_px (-5587419/5000000000) (5587419/5000000000) pt63.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (2571622351/5000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (5171851743/10000000000) := imul_nn (2571622351/5000000000) (5171851743/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (19123961/40000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (4809721363/10000000000) := imul_nn (19123961/40000000) (4809721363/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (7571622351/5000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (15171851743/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (19123961/40000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (4809721363/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9603547/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9644853/16777216) := rpow_mid 3 (by norm_num) rp41 rp42 h1 h2
  have hx3 : (1241967/1048576) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (1247377/1048576) := imul_nn (1241967/1048576) (1247377/1048576) hT hL3 (by norm_num)
  have hd3 := dtrig _ (2431/2048) (2705/1048576) (by norm_num) hx3
  have hc3 : (930097907/2500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (1884122319/5000000000) := cos_encl2 _ (2431/2048) (isub (930097907/2500000000) (1884122319/5000000000) (imul_nn (3744311903/10000000000) (3744324363/10000000000) pt64.1 hd3.1 (by norm_num)) (imul_px (-956811/400000000) (956811/400000000) pt64.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (2315712987/2500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (9282201189/10000000000) := sin_encl2 _ (2431/2048) (iadd (2315712987/2500000000) (9282201189/10000000000) (imul_nn (9272511141/10000000000) (2318135499/2500000000) pt64.2 hd3.1 (by norm_num)) (imul_px (-9659193/10000000000) (9659193/10000000000) pt64.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (1064805861/5000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (2166281081/10000000000) := imul_nn (1064805861/5000000000) (2166281081/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (530220473/1000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (5336133599/10000000000) := imul_nn (530220473/1000000000) (5336133599/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (2159107053/1250000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (2167266603/1250000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (504159749/500000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (5072927481/5000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (2074561/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (8343307/16777216) := rpow_mid 4 (by norm_num) rp43 rp44 h1 h2
  have hx4 : (1567617/1048576) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1574015/1048576) := imul_nn (1567617/1048576) (1574015/1048576) hT hL4 (by norm_num)
  have hd4 := dtrig _ (767/512) (3199/1048576) (by norm_num) hx4
  have hc4 : (2785689/40000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (378640163/5000000000) := cos_encl2 _ (767/512) (isub (2785689/40000000) (378640163/5000000000) (imul_nn (181712399/2500000000) (36342649/500000000) pt65.1 hd4.1 (by norm_num)) (imul_px (-15213673/5000000000) (15213673/5000000000) pt65.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (4985642677/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (9975766743/10000000000) := sin_encl2 _ (767/512) (iadd (4985642677/5000000000) (9975766743/10000000000) (imul_nn (9973502841/10000000000) (1246693657/1250000000) pt65.2 hd4.1 (by norm_num)) (imul_px (-2217487/10000000000) (2217487/10000000000) pt65.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (68892023/2000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (376595393/10000000000) := imul_nn (68892023/2000000000) (376595393/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (1232984049/2500000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (992189461/2000000000) := imul_nn (1232984049/2500000000) (992189461/2000000000) hp4 hs4 (by norm_num)
  have hS4 : (17617316539/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (17714728217/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (1876891397/1250000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (15106802267/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (7409247/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (7455979/16777216) := rpow_mid 5 (by norm_num) rp45 rp46 h1 h2
  have hx5 : (910057/524288) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (913687/524288) := imul_nn (910057/524288) (913687/524288) hT hL5 (by norm_num)
  have hd5 := dtrig _ (1781/1024) (1815/524288) (by norm_num) hx5
  have hc5 : (-1710786449/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-1642519767/10000000000) := cos_encl2 _ (1781/1024) (isub (-1710786449/10000000000) (-1642519767/10000000000) (imul_py (-419164533/2500000000) (-419162021/2500000000) pt66.1 hd5.1 (by norm_num)) (imul_px (-34128317/10000000000) (34128317/10000000000) pt66.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (1970515101/2000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (4932121609/5000000000) := sin_encl2 _ (1781/1024) (iadd (1970515101/2000000000) (4932121609/5000000000) (imul_nn (616148739/625000000) (9858438899/10000000000) pt66.2 hd5.1 (by norm_num)) (imul_nx (-5804319/10000000000) (5804319/10000000000) pt66.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-380146141/5000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-725378671/10000000000) := imul_px (-380146141/5000000000) (-725378671/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (4351148933/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (4383777993/10000000000) := imul_nn (4351148933/10000000000) (4383777993/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (16857024257/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (8494674773/5000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (19366280109/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (974529013/500000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (3377029/8388608) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6801501/16777216) := rpow_mid 6 (by norm_num) rp47 rp48 h1 h2
  have hx6 : (1013155/524288) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (1017437/524288) := imul_nn (1013155/524288) (1017437/524288) hT hL6 (by norm_num)
  have hd6 := dtrig _ (1983/1024) (2141/524288) (by norm_num) hx6
  have hc6 : (-3614419697/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-442264839/1250000000) := cos_encl2 _ (1983/1024) (isub (-3614419697/10000000000) (-442264839/1250000000) (imul_py (-715256823/2000000000) (-1788127147/5000000000) pt67.1 hd6.1 (by norm_num)) (imul_px (-19067791/5000000000) (19067791/5000000000) pt67.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (4661978813/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (9353243961/10000000000) := sin_encl2 _ (1983/1024) (iadd (4661978813/5000000000) (9353243961/10000000000) (imul_nn (466928093/500000000) (9338639727/10000000000) pt67.2 hd6.1 (by norm_num)) (imul_nx (-7302117/5000000000) (7302117/5000000000) pt67.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-293057909/2000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-142435187/1000000000) := imul_px (-293057909/2000000000) (-142435187/1000000000) hp6 hc6 (by norm_num)
  have hi6 : (1876787859/5000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (3791814933/10000000000) := imul_nn (1876787859/5000000000) (3791814933/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (1923966839/1250000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (3891249419/2500000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (23119855827/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (23282395193/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (6245517/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (786647/2097152) := rpow_mid 7 (by norm_num) rp49 rp50 h1 h2
  have hx7 : (34385/16384) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (34527/16384) := imul_nn (34385/16384) (34527/16384) hT hL7 (by norm_num)
  have hd7 := dtrig _ (4307/2048) (71/16384) (by norm_num) hx7
  have hc7 : (-511191093/1000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-2518590897/5000000000) := cos_encl2 _ (4307/2048) (isub (-511191093/1000000000) (-2518590897/5000000000) (imul_py (-5074570187/10000000000) (-5074522537/10000000000) pt68.1 hd7.1 (by norm_num)) (imul_px (-37340743/10000000000) (37340743/10000000000) pt68.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (268584349/312500000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (8638761339/10000000000) := sin_encl2 _ (4307/2048) (iadd (268584349/312500000) (8638761339/10000000000) (imul_nn (8616689799/10000000000) (2154192677/2500000000) pt68.2 hd7.1 (by norm_num)) (imul_nx (-21990631/10000000000) (21990631/10000000000) pt68.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-119843167/625000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-1875150473/10000000000) := imul_px (-119843167/625000000) (-1875150473/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (3199478373/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (810105287/2500000000) := imul_nn (3199478373/10000000000) (810105287/2500000000) hp7 hs7 (by norm_num)
  have hS7 : (336856101/250000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (13689847203/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (131596671/50000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (26522816341/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (2918027/8388608) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (2941829/8388608) := rpow_mid 8 (by norm_num) rp51 rp52 h1 h2
  have hx8 : (1175713/524288) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (1180511/524288) := imul_nn (1175713/524288) (1180511/524288) hT hL8 (by norm_num)
  have hd8 := dtrig _ (2301/1024) (2399/524288) (by norm_num) hx8
  have hc8 : (-629460077/1000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-1555790521/2500000000) := cos_encl2 _ (2301/1024) (isub (-629460077/1000000000) (-1555790521/2500000000) (imul_py (-6258914189/10000000000) (-1251769733/2000000000) pt69.1 hd8.1 (by norm_num)) (imul_px (-35686581/10000000000) (35686581/10000000000) pt69.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8 : (777038133/1000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (3913870587/5000000000) := sin_encl2 _ (2301/1024) (iadd (777038133/1000000000) (3913870587/5000000000) (imul_nn (1949755107/2500000000) (1949775519/2500000000) pt69.2 hd8.1 (by norm_num)) (imul_nx (-14319549/5000000000) (14319549/5000000000) pt69.1 hd8.2 (by norm_num)) (by norm_num))
  have hr8 : (-11037373/50000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-1082381903/5000000000) := imul_px (-11037373/50000000) (-1082381903/5000000000) hp8 hc8 (by norm_num)
  have hi8 : (2702973189/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (2745136737/10000000000) := imul_nn (2702973189/10000000000) (2745136737/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (70417309/62500000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (11525083397/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (29022307389/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (14633976539/5000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (687153/2097152) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (2772307/8388608) := rpow_mid 9 (by norm_num) rp53 rp54 h1 h2
  have hx9 : (2484853/1048576) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (2494859/1048576) := imul_nn (2484853/1048576) (2494859/1048576) hT hL9 (by norm_num)
  have hd9 := dtrig _ (4863/2048) (5003/1048576) (by norm_num) hx9
  have hc9 : (-3616255413/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-7166200673/10000000000) := cos_encl2 _ (4863/2048) (isub (-3616255413/5000000000) (-7166200673/10000000000) (imul_py (-7199396723/10000000000) (-899914347/1250000000) pt70.1 hd9.1 (by norm_num)) (imul_px (-33114103/10000000000) (33114103/10000000000) pt70.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9 : (3452968741/5000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (278988659/400000000) := sin_encl2 _ (4863/2048) (iadd (3452968741/5000000000) (278988659/400000000) (imul_nn (6940287479/10000000000) (3470183239/5000000000) pt70.2 hd9.1 (by norm_num)) (imul_nx (-34349997/10000000000) (34349997/10000000000) pt70.1 hd9.2 (by norm_num)) (by norm_num))
  have hr9 : (-2390234517/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-293509739/1250000000) := imul_px (-2390234517/10000000000) (-293509739/1250000000) hp9 hc9 (by norm_num)
  have hi9 : (2262800053/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (288129677/1250000000) := imul_nn (2262800053/10000000000) (288129677/1250000000) hp9 hs9 (by norm_num)
  have hS9 : (8876534923/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (1835401097/2000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (15642553721/5000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (15786495247/5000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (5210833/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (5257919/16777216) := rpow_mid 10 (by norm_num) rp55 rp56 h1 h2
  have hx10 : (2603923/1048576) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (2614381/1048576) := imul_nn (2603923/1048576) (2614381/1048576) hT hL10 (by norm_num)
  have hd10 := dtrig _ (637/256) (5229/1048576) (by norm_num) hx10
  have hc10 : (-1992766179/2500000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (-791034497/1000000000) := cos_encl2 _ (637/256) (isub (-1992766179/2500000000) (-791034497/1000000000) (imul_py (-7940754211/10000000000) (-317626219/400000000) pt71.1 hd10.1 (by norm_num)) (imul_px (-6062101/2000000000) (6062101/2000000000) pt71.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10 : (301925907/500000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (6117791037/10000000000) := sin_encl2 _ (637/256) (iadd (301925907/500000000) (6117791037/10000000000) (imul_nn (3798823/6250000) (6078192377/10000000000) pt71.2 hd10.1 (by norm_num)) (imul_nx (-1979933/500000000) (1979933/500000000) pt71.1 hd10.2 (by norm_num)) (by norm_num))
  have hr10 : (-2498102941/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (-2456872857/10000000000) := imul_px (-2498102941/10000000000) (-2456872857/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (1875502443/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (479323413/2500000000) := imul_nn (1875502443/10000000000) (479323413/2500000000) hp10 hs10 (by norm_num)
  have hS10 : (3189215991/5000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (1680033157/2500000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (6632121977/2000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (16745142073/5000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1241159/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (5011363/16777216) := rpow_mid 11 (by norm_num) rp57 rp58 h1 h2
  have hx11 : (1355885/524288) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (1361299/524288) := imul_nn (1355885/524288) (1361299/524288) hT hL11 (by norm_num)
  have hd11 := dtrig _ (5307/2048) (2707/524288) (by norm_num) hx11
  have hc11 : (-1710151997/2000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-1062080833/1250000000) := cos_encl2 _ (5307/2048) (isub (-1710151997/2000000000) (-1062080833/1250000000) (imul_py (-8523760133/10000000000) (-2130911629/2500000000) pt72.1 hd11.1 (by norm_num)) (imul_px (-6749963/2500000000) (6749963/2500000000) pt72.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11 : (2592607119/5000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (659162947/1250000000) := sin_encl2 _ (5307/2048) (iadd (2592607119/5000000000) (659162947/1250000000) (imul_nn (1045844811/2000000000) (5229293759/10000000000) pt72.2 hd11.1 (by norm_num)) (imul_nx (-44009817/10000000000) (44009817/10000000000) pt72.1 hd11.2 (by norm_num)) (by norm_num))
  have hr11 : (-2554116381/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-25142883/100000000) := imul_px (-2554116381/10000000000) (-25142883/100000000) hp11 hc11 (by norm_num)
  have hi11 : (383596141/2500000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (393784619/2500000000) := imul_nn (383596141/2500000000) (393784619/2500000000) hp11 hs11 (by norm_num)
  have hS11 : (3824315601/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (525730541/1250000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (34694994449/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (17532711311/5000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (4750047/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (149887/524288) := rpow_mid 12 (by norm_num) rp59 rp60 h1 h2
  have hx12 : (1405097/524288) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (1410903/524288) := imul_nn (1405097/524288) (1410903/524288) hT hL12 (by norm_num)
  have hd12 := dtrig _ (1375/512) (2903/524288) (by norm_num) hx12
  have hc12 : (-9002394743/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-2238371691/2500000000) := cos_encl2 _ (1375/512) (isub (-9002394743/10000000000) (-2238371691/2500000000) (imul_py (-280562799/312500000) (-8977871939/10000000000) pt73.1 hd12.1 (by norm_num)) (imul_px (-975407/400000000) (975407/400000000) pt73.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12 : (4354235507/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (4453726091/10000000000) := sin_encl2 _ (1375/512) (iadd (4354235507/10000000000) (4453726091/10000000000) (imul_nn (4403947043/10000000000) (880802911/2000000000) pt73.2 hd12.1 (by norm_num)) (imul_nx (-3106971/625000000) (3106971/625000000) pt73.1 hd12.2 (by norm_num)) (by norm_num))
  have hr12 : (-2573665507/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-2534954723/10000000000) := imul_px (-2573665507/10000000000) (-2534954723/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (77049521/625000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (1273261343/10000000000) := imul_nn (77049521/625000000) (1273261343/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (625325047/5000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (334177921/2000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (7185557357/2000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (7267736793/2000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (4560845/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (575847/2097152) := rpow_mid 13 (by norm_num) rp61 rp62 h1 h2
  have hx13 : (2900715/1048576) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (2912533/1048576) := imul_nn (2900715/1048576) (2912533/1048576) hT hL13 (by norm_num)
  have hd13 := dtrig _ (5677/2048) (5909/1048576) (by norm_num) hx13
  have hc13 : (-9345004941/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-145377201/156250000) := cos_encl2 _ (5677/2048) (isub (-9345004941/10000000000) (-145377201/156250000) (imul_py (-2331161733/2500000000) (-9324498873/10000000000) pt74.1 hd13.1 (by norm_num)) (imul_px (-20358009/10000000000) (20358009/10000000000) pt74.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13 : (1780003501/5000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (733031603/2000000000) := sin_encl2 _ (5677/2048) (iadd (1780003501/5000000000) (733031603/2000000000) (imul_nn (3612553827/10000000000) (361261119/1000000000) pt74.2 hd13.1 (by norm_num)) (imul_nx (-2101873/400000000) (2101873/400000000) pt74.1 hd13.2 (by norm_num)) (by norm_num))
  have hr13 : (-2566000491/10000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-1264653931/5000000000) := imul_px (-2566000491/10000000000) (-1264653931/5000000000) hp13 hc13 (by norm_num)
  have hi13 : (967779167/10000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (1006398319/10000000000) := imul_nn (967779167/10000000000) (1006398319/10000000000) hp13 hs13 (by norm_num)
  have hS13 : (-1315350397/10000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-858418257/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (288246609/78125000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (9336270571/2500000000) := SI_step 12 hI12 hi13 (by norm_num)
  have e1 := imul_nx (84500547/2000000000) (81567139/1250000000) hM hS13 (by norm_num)
  have e2 := imul_nn (9948111093/2500000000) (40437721911/10000000000) hT hI13 (by norm_num)
  have e3 := icmul (-33358006383/10000000000) (-16440501103/5000000000) (((13:ℕ)):ℝ) (by positivity) hr13 (by norm_num)
  have hPR : (1714235181/2500000000) ≤ PRe 13 σ t ∧ PRe 13 σ t ≤ (8209256817/10000000000) := iadd (1714235181/2500000000) (8209256817/10000000000) (iadd (40214947107/10000000000) (41090259023/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-356069463/2500000000) (-462908751/5000000000) hT hS13 (by norm_num)
  have f2 := imul_py (-3705332383/2000000000) (-18159536367/10000000000) hM hI13 (by norm_num)
  have f3 := icmul (12581129171/10000000000) (13083178147/10000000000) (((13:ℕ)):ℝ) (by positivity) hi13 (by norm_num)
  have hPI : (228255023/625000000) ≤ PIm 13 σ t ∧ PIm 13 σ t ≤ (2509857621/5000000000) := isub (228255023/625000000) (2509857621/5000000000) (isub (3347051703/2000000000) (17600844413/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (1714235181/2500000000)^2 ≤ PRe 13 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (228255023/625000000)^2 ≤ PIm 13 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 13 σ t (129/256) (65/128) (693/640) (575847/2097152) (1714235181/2500000000) (228255023/625000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp13.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx4 (σ t : ℝ) (h1 : (65/128) ≤ σ) (h2 : σ ≤ (33/64)) (h3 : (275/256) ≤ t) (h4 : t ≤ (2761/2560)) : ZC σ t := by
  refine ⟨17, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (275/256) ≤ t ∧ t ≤ (2761/2560) := ⟨h3, h4⟩
  have hM : (-63/128) ≤ σ - 1 ∧ σ - 1 ≤ (-31/64) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (5867745/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11799217/16777216) := rpow_mid 2 (by norm_num) rp79 rp80 h1 h2
  have hx2 : (97595/131072) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (97989/131072) := imul_nn (97595/131072) (97989/131072) hT hL2 (by norm_num)
  have hd2 := dtrig _ (191/256) (197/131072) (by norm_num) hx2
  have hc2 : (1833312271/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (1838415311/2500000000) := cos_encl2 _ (191/256) (isub (1833312271/2500000000) (1838415311/2500000000) (imul_nn (917931377/1250000000) (458966207/625000000) pt0.1 hd2.1 (by norm_num)) (imul_px (-2550483/2500000000) (2550483/2500000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (1694177313/2500000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (849848903/1250000000) := sin_encl2 _ (191/256) (iadd (1694177313/2500000000) (849848903/1250000000) (imul_nn (1696936601/2500000000) (848469259/1250000000) pt0.2 hd2.1 (by norm_num)) (imul_px (-344911/312500000) (344911/312500000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (1025906459/2000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (1292935681/2500000000) := imul_nn (1025906459/2000000000) (1292935681/2500000000) hp2 hc2 (by norm_num)
  have hi2 : (4740238407/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (239075461/500000000) := imul_nn (4740238407/10000000000) (239075461/500000000) hp2 hs2 (by norm_num)
  have hS2 : (3025906459/2000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (3792935681/2500000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (4740238407/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (239075461/500000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9521473/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (300111/524288) := rpow_mid 3 (by norm_num) rp81 rp82 h1 h2
  have hx3 : (309369/262144) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (310663/262144) := imul_nn (309369/262144) (310663/262144) hT hL3 (by norm_num)
  have hd3 := dtrig _ (1211/1024) (647/262144) (by norm_num) hx3
  have hc3 : (3762180209/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (3807881367/10000000000) := cos_encl2 _ (1211/1024) (isub (3762180209/10000000000) (3807881367/10000000000) (imul_nn (3785025023/10000000000) (3785036553/10000000000) pt3.1 hd3.1 (by norm_num)) (imul_px (-11422407/5000000000) (11422407/5000000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (9246627887/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (1158167481/1250000000) := sin_encl2 _ (1211/1024) (iadd (9246627887/10000000000) (1158167481/1250000000) (imul_nn (9255969771/10000000000) (2313999491/2500000000) pt3.2 hd3.1 (by norm_num)) (imul_px (-2335471/2500000000) (2335471/2500000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (106756381/500000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (435938677/2000000000) := imul_nn (106756381/500000000) (435938677/2000000000) hp3 hc3 (by norm_num)
  have hi3 : (5247683391/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (2651815803/5000000000) := imul_nn (5247683391/10000000000) (2651815803/5000000000) hp3 hs3 (by norm_num)
  have hS3 : (3452931983/2000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (17351436109/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (4993960899/5000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (5042570413/5000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (8208855/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (8298249/16777216) := rpow_mid 4 (by norm_num) rp83 rp84 h1 h2
  have hx4 : (1561521/1048576) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1567823/1048576) := imul_nn (1561521/1048576) (1567823/1048576) hT hL4 (by norm_num)
  have hd4 := dtrig _ (191/128) (3151/1048576) (by norm_num) hx4
  have hc4 : (377658953/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (815236413/10000000000) := cos_encl2 _ (191/128) (isub (377658953/5000000000) (815236413/10000000000) (imul_nn (392637693/5000000000) (785278933/10000000000) pt6.1 hd4.1 (by norm_num)) (imul_px (-748937/250000000) (748937/250000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (996671437/1000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (1994295791/2000000000) := sin_encl2 _ (191/128) (iadd (996671437/1000000000) (1994295791/2000000000) (imul_nn (2492268539/2500000000) (9969119169/10000000000) pt6.2 hd4.1 (by norm_num)) (imul_px (-1179893/5000000000) (1179893/5000000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (369566391/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (201613747/5000000000) := imul_nn (369566391/10000000000) (201613747/5000000000) hp4 hc4 (by norm_num)
  have hi4 : (4876572673/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (2466017463/5000000000) := imul_nn (4876572673/10000000000) (2466017463/5000000000) hp4 hs4 (by norm_num)
  have hS4 : (8817113153/5000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (17754663603/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (14864494471/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (1877146969/1250000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (1829167/4194304) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (1852313/4194304) := rpow_mid 5 (by norm_num) rp85 rp86 h1 h2
  have hx5 : (906435/524288) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (910141/524288) := imul_nn (906435/524288) (910141/524288) hT hL5 (by norm_num)
  have hd5 := dtrig _ (887/512) (1853/524288) (by norm_num) hx5
  have hc5 : (-1644110353/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-314867043/2000000000) := cos_encl2 _ (887/512) (isub (-1644110353/10000000000) (-314867043/2000000000) (imul_py (-160922781/1000000000) (-804608879/5000000000) pt9.1 hd5.1 (by norm_num)) (imul_px (-34882543/10000000000) (34882543/10000000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (154123763/156250000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (123441969/125000000) := sin_encl2 _ (887/512) (iadd (154123763/156250000) (123441969/125000000) (imul_nn (4934804177/5000000000) (4934834999/5000000000) pt9.2 hd5.1 (by norm_num)) (imul_nx (-2843761/5000000000) (2843761/5000000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-363040803/5000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-21455601/312500000) := imul_px (-363040803/5000000000) (-21455601/312500000) hp5 hc5 (by norm_num)
  have hi5 : (4301728839/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (1090303249/2500000000) := imul_nn (4301728839/10000000000) (1090303249/2500000000) hp5 hs5 (by norm_num)
  have hS5 : (169081447/100000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (17068084371/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (1916622331/1000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (4844597187/2500000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (6660173/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6754063/16777216) := rpow_mid 6 (by norm_num) rp87 rp88 h1 h2
  have hx6 : (2018237/1048576) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (2026563/1048576) := imul_nn (2018237/1048576) (2026563/1048576) hT hL6 (by norm_num)
  have hd6 := dtrig _ (1975/1024) (4163/1048576) (by norm_num) hx6
  have hc6 : (-3540403153/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-3466004427/10000000000) := cos_encl2 _ (1975/1024) (isub (-3540403153/10000000000) (-3466004427/10000000000) (imul_py (-700643519/2000000000) (-700637997/2000000000) pt12.1 hd6.1 (by norm_num)) (imul_px (-18592779/5000000000) (18592779/5000000000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (9352312067/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (9380202457/10000000000) := sin_encl2 _ (1975/1024) (iadd (9352312067/10000000000) (9380202457/10000000000) (imul_nn (9366220353/10000000000) (9366294171/10000000000) pt12.2 hd6.1 (by norm_num)) (imul_nx (-6954143/5000000000) (6954143/5000000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-1425272581/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-1375924891/10000000000) := imul_px (-1425272581/10000000000) (-1375924891/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (1856327543/5000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (3776221177/10000000000) := imul_nn (1856327543/5000000000) (3776221177/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (15482872119/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (392303987/250000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (5719719599/2500000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (926184397/400000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (768911/2097152) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (3122761/8388608) := rpow_mid 7 (by norm_num) rp89 rp90 h1 h2
  have hx7 : (2191873/1048576) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (2201087/1048576) := imul_nn (2191873/1048576) (2201087/1048576) hT hL7 (by norm_num)
  have hd7 := dtrig _ (2145/1024) (4607/1048576) (by norm_num) hx7
  have hc7 : (-504091247/1000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-620597469/1250000000) := cos_encl2 _ (2145/1024) (isub (-504091247/1000000000) (-620597469/1250000000) (imul_py (-1000574051/2000000000) (-5002821967/10000000000) pt15.1 hd7.1 (by norm_num)) (imul_px (-7608443/2000000000) (7608443/2000000000) pt15.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (8636532191/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (8680576761/10000000000) := sin_encl2 _ (2145/1024) (iadd (8636532191/10000000000) (8680576761/10000000000) (imul_nn (865851269/1000000000) (4329298131/5000000000) pt15.2 hd7.1 (by norm_num)) (imul_nx (-21980499/10000000000) (21980499/10000000000) pt15.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-375308153/2000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-1820313341/10000000000) := imul_px (-375308153/2000000000) (-1820313341/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (395818031/1250000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (3231449911/10000000000) := imul_nn (395818031/1250000000) (3231449911/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (6803165677/5000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (13871846139/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (6511355661/2500000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (6596514959/2500000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (2871005/8388608) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (5836059/16777216) := rpow_mid 8 (by norm_num) rp91 rp92 h1 h2
  have hx8 : (1171141/524288) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (1175867/524288) := imul_nn (1171141/524288) (1175867/524288) hT hL8 (by norm_num)
  have hd8 := dtrig _ (573/256) (2363/524288) (by norm_num) hx8
  have hc8 : (-3112762083/5000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-6154666029/10000000000) := cos_encl2 _ (573/256) (isub (-3112762083/5000000000) (-6154666029/10000000000) (imul_py (-3095063267/5000000000) (-6190063661/10000000000) pt18.1 hd8.1 (by norm_num)) (imul_px (-34568/9765625) (34568/9765625) pt18.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8 : (3912915527/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (7881709429/10000000000) := sin_encl2 _ (573/256) (iadd (3912915527/5000000000) (7881709429/10000000000) (imul_nn (1963432589/2500000000) (7853810127/10000000000) pt18.2 hd8.1 (by norm_num)) (imul_nx (-13949651/5000000000) (13949651/5000000000) pt18.1 hd8.2 (by norm_num)) (by norm_num))
  have hr8 : (-2165587327/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-1053218659/5000000000) := imul_px (-2165587327/10000000000) (-1053218659/5000000000) hp8 hc8 (by norm_num)
  have hi8 : (2678394327/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (1370850839/5000000000) := imul_nn (2678394327/10000000000) (1370850839/5000000000) hp8 hs8 (by norm_num)
  have hS8 : (11440744027/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (11765408821/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (28723816971/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (14563880757/5000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (5403665/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (5497229/16777216) := rpow_mid 9 (by norm_num) rp93 rp94 h1 h2
  have hx9 : (2474953/1048576) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (2485303/1048576) := imul_nn (2474953/1048576) (2485303/1048576) hT hL9 (by norm_num)
  have hd9 := dtrig _ (1211/512) (5175/1048576) (by norm_num) hx9
  have hc9 : (-7169280359/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-710003207/1000000000) := cos_encl2 _ (1211/512) (isub (-7169280359/10000000000) (-710003207/1000000000) (imul_py (-356734983/500000000) (-7134612769/10000000000) pt21.1 hd9.1 (by norm_num)) (imul_px (-34580699/10000000000) (34580699/10000000000) pt21.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9 : (6971561159/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (1408413951/2000000000) := sin_encl2 _ (1211/512) (iadd (6971561159/10000000000) (1408413951/2000000000) (imul_nn (700677279/1000000000) (1751714531/2500000000) pt21.2 hd9.1 (by norm_num)) (imul_nx (-35211631/10000000000) (35211631/10000000000) pt21.1 hd9.2 (by norm_num)) (by norm_num))
  have hr9 : (-117454457/500000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-571700853/2500000000) := imul_px (-117454457/500000000) (-571700853/2500000000) hp9 hc9 (by norm_num)
  have hi9 : (2245425047/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (461481453/2000000000) := imul_nn (2245425047/10000000000) (461481453/2000000000) hp9 hs9 (by norm_num)
  have hS9 : (9091654887/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (9478605409/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (15484621009/5000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (31435168779/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2558967/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (2605419/8388608) := rpow_mid 10 (by norm_num) rp95 rp96 h1 h2
  have hx10 : (2593631/1048576) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (2604193/1048576) := imul_nn (2593631/1048576) (2604193/1048576) hT hL10 (by norm_num)
  have hd10 := dtrig _ (1269/512) (5281/1048576) (by norm_num) hx10
  have hc10 : (-7912020181/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (-7849918199/10000000000) := cos_encl2 _ (1269/512) (isub (-7912020181/10000000000) (-7849918199/10000000000) (imul_py (-3940509583/5000000000) (-3940459607/5000000000) pt24.1 hd10.1 (by norm_num)) (imul_px (-6200203/2000000000) (6200203/2000000000) pt24.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10 : (764459759/1250000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (3097569673/5000000000) := sin_encl2 _ (1269/512) (iadd (764459759/1250000000) (3097569673/5000000000) (imul_nn (246214787/400000000) (6155447743/10000000000) pt24.2 hd10.1 (by norm_num)) (imul_nx (-39691603/10000000000) (39691603/10000000000) pt24.1 hd10.2 (by norm_num)) (by norm_num))
  have hr10 : (-2457395519/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (-478927651/2000000000) := imul_px (-2457395519/10000000000) (-478927651/2000000000) hp10 hc10 (by norm_num)
  have hi10 : (1865603729/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (1924149247/10000000000) := imul_nn (1865603729/10000000000) (1924149247/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (829282421/1250000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (3541983577/5000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (32834845747/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (16679659013/5000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (4872497/16777216) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4964641/16777216) := rpow_mid 11 (by norm_num) rp97 rp98 h1 h2
  have hx11 : (2700989/1048576) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (2711875/1048576) := imul_nn (2700989/1048576) (2711875/1048576) hT hL11 (by norm_num)
  have hd11 := dtrig _ (2643/1024) (5443/1048576) (by norm_num) hx11
  have hc11 : (-4248644507/5000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-8441981443/10000000000) := cos_encl2 _ (2643/1024) (isub (-4248644507/5000000000) (-8441981443/10000000000) (imul_py (-8469692283/10000000000) (-4234789087/5000000000) pt27.1 hd11.1 (by norm_num)) (imul_px (-27596731/10000000000) (27596731/10000000000) pt27.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11 : (659047829/1250000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (5360384053/10000000000) := sin_encl2 _ (2643/1024) (iadd (659047829/1250000000) (5360384053/10000000000) (imul_nn (5316347529/10000000000) (1329104789/2500000000) pt27.2 hd11.1 (by norm_num)) (imul_nx (-43964897/10000000000) (43964897/10000000000) pt27.1 hd11.2 (by norm_num)) (by norm_num))
  have hr11 : (-502896183/2000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-2451749399/10000000000) := imul_px (-502896183/2000000000) (-2451749399/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (95701473/625000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (1586221603/10000000000) := imul_nn (95701473/625000000) (1586221603/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (4119778453/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (926443551/2000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (6873213863/2000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (34945539629/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (2329361/8388608) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (1187513/4194304) := rpow_mid 12 (by norm_num) rp99 rp100 h1 h2
  have hx12 : (1399499/524288) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (1405237/524288) := imul_nn (1399499/524288) (1405237/524288) hT hL12 (by norm_num)
  have hd12 := dtrig _ (2739/1024) (2869/524288) (by norm_num) hx12
  have hc12 : (-8954809657/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-8905424087/10000000000) := cos_encl2 _ (2739/1024) (isub (-8954809657/10000000000) (-8905424087/10000000000) (imul_py (-4465091863/5000000000) (-4465025009/5000000000) pt30.1 hd12.1 (by norm_num)) (imul_px (-24625931/10000000000) (24625931/10000000000) pt30.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12 : (4451267083/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (4549069667/10000000000) := sin_encl2 _ (2739/1024) (iadd (4451267083/10000000000) (4549069667/10000000000) (imul_nn (900026937/2000000000) (900040413/2000000000) pt30.2 hd12.1 (by norm_num)) (imul_nx (-24433801/5000000000) (24433801/5000000000) pt30.1 hd12.2 (by norm_num)) (by norm_num))
  have hr12 : (-79229123/312500000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-1978297/8000000) := imul_px (-79229123/312500000) (-1978297/8000000) hp12 hc12 (by norm_num)
  have hi12 : (618017193/5000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (1287956087/10000000000) := imul_nn (618017193/5000000000) (1287956087/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (1584446517/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (431869301/2000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (35602103701/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (9058373929/2500000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (4470361/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (2280425/8388608) := rpow_mid 13 (by norm_num) rp101 rp102 h1 h2
  have hx13 : (722245/262144) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (725179/262144) := imul_nn (722245/262144) (725179/262144) hT hL13 (by norm_num)
  have hd13 := dtrig _ (2827/1024) (1467/262144) (by norm_num) hx13
  have hc13 : (-9304289943/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-463127079/500000000) := cos_encl2 _ (2827/1024) (isub (-9304289943/10000000000) (-463127079/500000000) (imul_py (-1856697689/2000000000) (-4641671539/5000000000) pt33.1 hd13.1 (by norm_num)) (imul_px (-10400749/5000000000) (10400749/5000000000) pt33.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13 : (3665091229/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (150762129/400000000) := sin_encl2 _ (2827/1024) (iadd (3665091229/10000000000) (150762129/400000000) (imul_nn (929260781/2500000000) (371710133/1000000000) pt33.2 hd13.1 (by norm_num)) (imul_nx (-10390379/2000000000) (10390379/2000000000) pt33.1 hd13.2 (by norm_num)) (by norm_num))
  have hr13 : (-2529351163/10000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-1234021921/5000000000) := imul_px (-2529351163/10000000000) (-1234021921/5000000000) hp13 hc13 (by norm_num)
  have hi13 : (488289621/5000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (512304497/5000000000) := imul_nn (488289621/5000000000) (512304497/5000000000) hp13 hs13 (by norm_num)
  have hS13 : (-472452323/5000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-308697337/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (36578682943/10000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (3725810471/1000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (4302763/16777216) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (4392401/16777216) := rpow_mid 14 (by norm_num) rp103 rp104 h1 h2
  have hx14 : (1486317/524288) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (1492499/524288) := imul_nn (1486317/524288) (1492499/524288) hT hL14 (by norm_num)
  have hd14 := dtrig _ (2909/1024) (3091/524288) (by norm_num) hx14
  have hc14 : (-9568545847/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (-47667237/50000000) := cos_encl2 _ (2909/1024) (isub (-9568545847/10000000000) (-47667237/50000000) (imul_py (-9551079619/10000000000) (-2387728407/2500000000) pt36.1 hd14.1 (by norm_num)) (imul_px (-4366557/2500000000) (4366557/2500000000) pt36.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14 : (2906218667/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (1509444563/5000000000) := sin_encl2 _ (2909/1024) (iadd (2906218667/10000000000) (1509444563/5000000000) (imul_nn (370316019/1250000000) (2962579641/10000000000) pt36.2 hd14.1 (by norm_num)) (imul_nx (-11261897/2000000000) (11261897/2000000000) pt36.1 hd14.2 (by norm_num)) (by norm_num))
  have hr14 : (-62627927/250000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (-2444992347/10000000000) := imul_px (-62627927/250000000) (-2444992347/10000000000) hp14 hc14 (by norm_num)
  have hi14 : (372671191/5000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (790367819/10000000000) := imul_nn (372671191/5000000000) (790367819/10000000000) hp14 hs14 (by norm_num)
  have hS14 : (-1725010863/5000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-688422421/2500000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (1492961013/400000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (38048472529/10000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (4152385/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (530147/2097152) := rpow_mid 15 (by norm_num) rp106 rp107 h1 h2
  have hx15 : (3050347/1048576) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (3062933/1048576) := imul_nn (3050347/1048576) (3062933/1048576) hT hL15 (by norm_num)
  have hd15 := dtrig _ (2985/1024) (6293/1048576) (by norm_num) hx15
  have hc15 : (-9757943687/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (-9730807121/10000000000) := cos_encl2 _ (2985/1024) (isub (-9757943687/10000000000) (-9730807121/10000000000) (imul_py (-2436115787/2500000000) (-487214383/500000000) pt105.1 hd15.1 (by norm_num)) (imul_px (-13480539/10000000000) (13480539/10000000000) pt105.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15 : (2187683657/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (1152343183/5000000000) := sin_encl2 _ (2985/1024) (iadd (2187683657/10000000000) (1152343183/5000000000) (imul_nn (449232957/2000000000) (1123102619/5000000000) pt105.2 hd15.1 (by norm_num)) (imul_nx (-7310141/1250000000) (7310141/1250000000) pt105.1 hd15.2 (by norm_num)) (by norm_num))
  have hr15 : (-2466747557/10000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (-481677741/2000000000) := imul_px (-2466747557/10000000000) (-481677741/2000000000) hp15 hc15 (by norm_num)
  have hi15 : (541454839/10000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (582610399/10000000000) := imul_nn (541454839/10000000000) (582610399/10000000000) hp15 hs15 (by norm_num)
  have hS15 : (-5916769283/10000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (-5162078389/10000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (9466370041/2500000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (2414442683/625000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (4016477/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (4104431/16777216) := rpow_mid 16 (by norm_num) rp109 rp110 h1 h2
  have hx16 : (3123043/1048576) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (3135645/1048576) := imul_nn (3123043/1048576) (3135645/1048576) hT hL16 (by norm_num)
  have hd16 := dtrig _ (191/64) (6301/1048576) (by norm_num) hx16
  have hc16 : (-4943037949/5000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (-9867080581/10000000000) := cos_encl2 _ (191/64) (isub (-4943037949/5000000000) (-9867080581/10000000000) (imul_py (-49383337/50000000) (-9876489079/10000000000) pt108.1 hd16.1 (by norm_num)) (imul_px (-4704249/5000000000) (4704249/5000000000) pt108.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16 : (1506329681/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (1625057753/10000000000) := sin_encl2 _ (191/64) (iadd (1506329681/10000000000) (1625057753/10000000000) (imul_nn (782839791/5000000000) (391426963/2500000000) pt108.2 hd16.1 (by norm_num)) (imul_nx (-59349901/10000000000) (59349901/10000000000) pt108.1 hd16.2 (by norm_num)) (by norm_num))
  have hr16 : (-2418560767/10000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (-295273231/1250000000) := imul_px (-2418560767/10000000000) (-295273231/1250000000) hp16 hc16 (by norm_num)
  have hi16 : (360616357/10000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (397559251/10000000000) := imul_nn (360616357/10000000000) (397559251/10000000000) hp16 hs16 (by norm_num)
  have hS16 : (-166706601/200000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (-7524264237/10000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (38226096521/10000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (39028642179/10000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (3892865/16777216) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (1989999/8388608) := rpow_mid 17 (by norm_num) rp112 rp113 h1 h2
  have hx17 : (3191331/1048576) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (3204573/1048576) := imul_nn (3191331/1048576) (3204573/1048576) hT hL17 (by norm_num)
  have hd17 := dtrig _ (3123/1024) (6621/1048576) (by norm_num) hx17
  have hc17 : (-9963692027/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-621994893/625000000) := cos_encl2 _ (3123/1024) (isub (-9963692027/10000000000) (-621994893/625000000) (imul_py (-4978952207/5000000000) (-9957705901/10000000000) pt111.1 hd17.1 (by norm_num)) (imul_px (-5787613/10000000000) (5787613/10000000000) pt111.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17 : (26678003/312500000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (489734159/5000000000) := sin_encl2 _ (3123/1024) (iadd (26678003/312500000) (489734159/5000000000) (imul_nn (91657307/1000000000) (57286959/625000000) pt111.2 hd17.1 (by norm_num)) (imul_nx (-31438487/5000000000) (31438487/5000000000) pt111.1 hd17.2 (by norm_num)) (by norm_num))
  have hr17 : (-1181825231/5000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-1154585909/5000000000) := imul_px (-1181825231/5000000000) (-1154585909/5000000000) hp17 hc17 (by norm_num)
  have hi17 : (7923421/400000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (232355711/10000000000) := imul_nn (7923421/400000000) (232355711/10000000000) hp17 hs17 (by norm_num)
  have hS17 : (-334343141/312500000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (-1966687211/2000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (19212091023/5000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (3926099789/1000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have e1 := imul_nx (4763070589/10000000000) (5265904471/10000000000) hM hS17 (by norm_num)
  have e2 := imul_nn (41275976807/10000000000) (21171799839/5000000000) hT hI17 (by norm_num)
  have e3 := icmul (-20091028927/5000000000) (-19627960453/5000000000) (((17:ℕ)):ℝ) (by positivity) hr17 (by norm_num)
  have hPR : (2928494771/5000000000) ≤ PRe 17 σ t ∧ PRe 17 σ t ≤ (8353583243/10000000000) := iadd (2928494771/5000000000) (8353583243/10000000000) (iadd (11509761849/2500000000) (47609504149/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-5769508827/5000000000) (-10563261387/10000000000) hT hS17 (by norm_num)
  have f2 := imul_py (-19323772399/10000000000) (-9305856589/5000000000) hM hI17 (by norm_num)
  have f3 := icmul (134698157/400000000) (3950047087/10000000000) (((17:ℕ)):ℝ) (by positivity) hi17 (by norm_num)
  have hPI : (3122648437/10000000000) ≤ PIm 17 σ t ∧ PIm 17 σ t ≤ (5393057087/10000000000) := isub (3122648437/10000000000) (5393057087/10000000000) (isub (1768173881/2500000000) (2190127753/2500000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (2928494771/5000000000)^2 ≤ PRe 17 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (3122648437/10000000000)^2 ≤ PIm 17 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 17 σ t (65/128) (33/64) (2761/2560) (1989999/8388608) (2928494771/5000000000) (3122648437/10000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp17.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx5 (σ t : ℝ) (h1 : (65/128) ≤ σ) (h2 : σ ≤ (33/64)) (h3 : (2761/2560) ≤ t) (h4 : t ≤ (693/640)) : ZC σ t := by
  refine ⟨18, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (2761/2560) ≤ t ∧ t ≤ (693/640) := ⟨h3, h4⟩
  have hM : (-63/128) ≤ σ - 1 ∧ σ - 1 ≤ (-31/64) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (5867745/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11799217/16777216) := rpow_mid 2 (by norm_num) rp79 rp80 h1 h2
  have hx2 : (12247/16384) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (12297/16384) := imul_nn (12247/16384) (12297/16384) hT hL2 (by norm_num)
  have hd2 := dtrig _ (767/1024) (25/16384) (by norm_num) hx2
  have hc2 : (3656571613/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (7333931903/10000000000) := cos_encl2 _ (767/1024) (isub (3656571613/5000000000) (7333931903/10000000000) (imul_nn (7323533301/10000000000) (1830885457/2500000000) pt63.1 hd2.1 (by norm_num)) (imul_px (-415603/400000000) (415603/400000000) pt63.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (3399028093/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (682041379/1000000000) := sin_encl2 _ (767/1024) (iadd (3399028093/5000000000) (682041379/1000000000) (imul_nn (425576939/625000000) (851154869/1250000000) pt63.2 hd2.1 (by norm_num)) (imul_px (-5587419/5000000000) (5587419/5000000000) pt63.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (2557734227/5000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (322366707/625000000) := imul_nn (2557734227/5000000000) (322366707/625000000) hp2 hc2 (by norm_num)
  have hi2 : (74299537/156250000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (959343223/2000000000) := imul_nn (74299537/156250000) (959343223/2000000000) hp2 hs2 (by norm_num)
  have hS2 : (7557734227/5000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (947366707/625000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (74299537/156250000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (959343223/2000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9521473/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (300111/524288) := rpow_mid 3 (by norm_num) rp81 rp82 h1 h2
  have hx3 : (1241967/1048576) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (1247377/1048576) := imul_nn (1241967/1048576) (1247377/1048576) hT hL3 (by norm_num)
  have hd3 := dtrig _ (2431/2048) (2705/1048576) (by norm_num) hx3
  have hc3 : (930097907/2500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (1884122319/5000000000) := cos_encl2 _ (2431/2048) (isub (930097907/2500000000) (1884122319/5000000000) (imul_nn (3744311903/10000000000) (3744324363/10000000000) pt64.1 hd3.1 (by norm_num)) (imul_px (-956811/400000000) (956811/400000000) pt64.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (2315712987/2500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (9282201189/10000000000) := sin_encl2 _ (2431/2048) (iadd (2315712987/2500000000) (9282201189/10000000000) (imul_nn (9272511141/10000000000) (2318135499/2500000000) pt64.2 hd3.1 (by norm_num)) (imul_px (-9659193/10000000000) (9659193/10000000000) pt64.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (2111411597/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (86280187/400000000) := imul_nn (2111411597/10000000000) (86280187/400000000) hp3 hc3 (by norm_num)
  have hi3 : (657111367/1250000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (332080207/625000000) := imul_nn (657111367/1250000000) (332080207/625000000) hp3 hs3 (by norm_num)
  have hS3 : (17226880051/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (17314871987/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (1251507663/1250000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (10109999427/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (8208855/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (8298249/16777216) := rpow_mid 4 (by norm_num) rp83 rp84 h1 h2
  have hx4 : (1567617/1048576) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1574015/1048576) := imul_nn (1567617/1048576) (1574015/1048576) hT hL4 (by norm_num)
  have hd4 := dtrig _ (767/512) (3199/1048576) (by norm_num) hx4
  have hc4 : (2785689/40000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (378640163/5000000000) := cos_encl2 _ (767/512) (isub (2785689/40000000) (378640163/5000000000) (imul_nn (181712399/2500000000) (36342649/500000000) pt65.1 hd4.1 (by norm_num)) (imul_px (-15213673/5000000000) (15213673/5000000000) pt65.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (4985642677/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (9975766743/10000000000) := sin_encl2 _ (767/512) (iadd (4985642677/5000000000) (9975766743/10000000000) (imul_nn (9973502841/10000000000) (1246693657/1250000000) pt65.2 hd4.1 (by norm_num)) (imul_px (-2217487/10000000000) (2217487/10000000000) pt65.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (340749577/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (374561591/10000000000) := imul_nn (340749577/10000000000) (374561591/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (4878809191/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (4934155727/10000000000) := imul_nn (4878809191/10000000000) (4934155727/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (4391907407/2500000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (8844716789/5000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (2978174099/2000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (7522077577/5000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (1829167/4194304) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (1852313/4194304) := rpow_mid 5 (by norm_num) rp85 rp86 h1 h2
  have hx5 : (910057/524288) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (913687/524288) := imul_nn (910057/524288) (913687/524288) hT hL5 (by norm_num)
  have hd5 := dtrig _ (1781/1024) (1815/524288) (by norm_num) hx5
  have hc5 : (-1710786449/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-1642519767/10000000000) := cos_encl2 _ (1781/1024) (isub (-1710786449/10000000000) (-1642519767/10000000000) (imul_py (-419164533/2500000000) (-419162021/2500000000) pt66.1 hd5.1 (by norm_num)) (imul_px (-34128317/10000000000) (34128317/10000000000) pt66.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (1970515101/2000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (4932121609/5000000000) := sin_encl2 _ (1781/1024) (iadd (1970515101/2000000000) (4932121609/5000000000) (imul_nn (616148739/625000000) (9858438899/10000000000) pt66.2 hd5.1 (by norm_num)) (imul_nx (-5804319/10000000000) (5804319/10000000000) pt66.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-188881873/2500000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-35815751/500000000) := imul_px (-188881873/2500000000) (-35815751/500000000) hp5 hc5 (by norm_num)
  have hi5 : (2148390529/5000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (2178152317/5000000000) := imul_nn (2148390529/5000000000) (2178152317/5000000000) hp5 hs5 (by norm_num)
  have hS5 : (2101512767/1250000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (8486559279/5000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (19187651553/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (4850114947/2500000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (6660173/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6754063/16777216) := rpow_mid 6 (by norm_num) rp87 rp88 h1 h2
  have hx6 : (1013155/524288) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (1017437/524288) := imul_nn (1013155/524288) (1017437/524288) hT hL6 (by norm_num)
  have hd6 := dtrig _ (1983/1024) (2141/524288) (by norm_num) hx6
  have hc6 : (-3614419697/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-442264839/1250000000) := cos_encl2 _ (1983/1024) (isub (-3614419697/10000000000) (-442264839/1250000000) (imul_py (-715256823/2000000000) (-1788127147/5000000000) pt67.1 hd6.1 (by norm_num)) (imul_px (-19067791/5000000000) (19067791/5000000000) pt67.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (4661978813/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (9353243961/10000000000) := sin_encl2 _ (1983/1024) (iadd (4661978813/5000000000) (9353243961/10000000000) (imul_nn (466928093/500000000) (9338639727/10000000000) pt67.2 hd6.1 (by norm_num)) (imul_nx (-7302117/5000000000) (7302117/5000000000) pt67.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-727534841/5000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-1404552621/10000000000) := imul_px (-727534841/5000000000) (-1404552621/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (1850699509/5000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (3765368401/10000000000) := imul_nn (1850699509/5000000000) (3765368401/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (7678516227/5000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (15568565937/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (22889050571/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (23165828189/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (768911/2097152) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (3122761/8388608) := rpow_mid 7 (by norm_num) rp89 rp90 h1 h2
  have hx7 : (34385/16384) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (34527/16384) := imul_nn (34385/16384) (34527/16384) hT hL7 (by norm_num)
  have hd7 := dtrig _ (4307/2048) (71/16384) (by norm_num) hx7
  have hc7 : (-511191093/1000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-2518590897/5000000000) := cos_encl2 _ (4307/2048) (isub (-511191093/1000000000) (-2518590897/5000000000) (imul_py (-5074570187/10000000000) (-5074522537/10000000000) pt68.1 hd7.1 (by norm_num)) (imul_px (-37340743/10000000000) (37340743/10000000000) pt68.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (268584349/312500000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (8638761339/10000000000) := sin_encl2 _ (4307/2048) (iadd (268584349/312500000) (8638761339/10000000000) (imul_nn (8616689799/10000000000) (2154192677/2500000000) pt68.2 hd7.1 (by norm_num)) (imul_nx (-21990631/10000000000) (21990631/10000000000) pt68.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-951485401/5000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-461714803/2500000000) := imul_px (-951485401/5000000000) (-461714803/2500000000) hp7 hc7 (by norm_num)
  have hi7 : (630241273/2000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (3215883613/10000000000) := imul_nn (630241273/2000000000) (3215883613/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (3363515413/2500000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (548868269/400000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (3255032117/1250000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (13190855901/5000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (2871005/8388608) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (5836059/16777216) := rpow_mid 8 (by norm_num) rp91 rp92 h1 h2
  have hx8 : (1175713/524288) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (1180511/524288) := imul_nn (1175713/524288) (1180511/524288) hT hL8 (by norm_num)
  have hd8 := dtrig _ (2301/1024) (2399/524288) (by norm_num) hx8
  have hc8 : (-629460077/1000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-1555790521/2500000000) := cos_encl2 _ (2301/1024) (isub (-629460077/1000000000) (-1555790521/2500000000) (imul_py (-6258914189/10000000000) (-1251769733/2000000000) pt69.1 hd8.1 (by norm_num)) (imul_px (-35686581/10000000000) (35686581/10000000000) pt69.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8 : (777038133/1000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (3913870587/5000000000) := sin_encl2 _ (2301/1024) (iadd (777038133/1000000000) (3913870587/5000000000) (imul_nn (1949755107/2500000000) (1949775519/2500000000) pt69.2 hd8.1 (by norm_num)) (imul_nx (-14319549/5000000000) (14319549/5000000000) pt69.1 hd8.2 (by norm_num)) (by norm_num))
  have hr8 : (-2189616053/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-17039041/80000000) := imul_px (-2189616053/10000000000) (-17039041/80000000) hp8 hc8 (by norm_num)
  have hi8 : (2659416633/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (680732121/2500000000) := imul_nn (2659416633/10000000000) (680732121/2500000000) hp8 hs8 (by norm_num)
  have hS8 : (11264445599/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (57959133/50000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (28699673569/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (14552320143/5000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (5403665/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (5497229/16777216) := rpow_mid 9 (by norm_num) rp93 rp94 h1 h2
  have hx9 : (2484853/1048576) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (2494859/1048576) := imul_nn (2484853/1048576) (2494859/1048576) hT hL9 (by norm_num)
  have hd9 := dtrig _ (4863/2048) (5003/1048576) (by norm_num) hx9
  have hc9 : (-3616255413/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-7166200673/10000000000) := cos_encl2 _ (4863/2048) (isub (-3616255413/5000000000) (-7166200673/10000000000) (imul_py (-7199396723/10000000000) (-899914347/1250000000) pt70.1 hd9.1 (by norm_num)) (imul_px (-33114103/10000000000) (33114103/10000000000) pt70.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9 : (3452968741/5000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (278988659/400000000) := sin_encl2 _ (4863/2048) (iadd (3452968741/5000000000) (278988659/400000000) (imul_nn (6940287479/10000000000) (3470183239/5000000000) pt70.2 hd9.1 (by norm_num)) (imul_nx (-34349997/10000000000) (34349997/10000000000) pt70.1 hd9.2 (by norm_num)) (by norm_num))
  have hr9 : (-2369807259/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-2308115229/10000000000) := imul_px (-2369807259/10000000000) (-2308115229/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (2224288741/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (285667283/1250000000) := imul_nn (2224288741/10000000000) (285667283/1250000000) hp9 hs9 (by norm_num)
  have hS9 : (444731917/500000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (9283711371/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (3092396231/1000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (627799571/200000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2558967/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (2605419/8388608) := rpow_mid 10 (by norm_num) rp95 rp96 h1 h2
  have hx10 : (2603923/1048576) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (2614381/1048576) := imul_nn (2603923/1048576) (2614381/1048576) hT hL10 (by norm_num)
  have hd10 := dtrig _ (637/256) (5229/1048576) (by norm_num) hx10
  have hc10 : (-1992766179/2500000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (-791034497/1000000000) := cos_encl2 _ (637/256) (isub (-1992766179/2500000000) (-791034497/1000000000) (imul_py (-7940754211/10000000000) (-317626219/400000000) pt71.1 hd10.1 (by norm_num)) (imul_px (-6062101/2000000000) (6062101/2000000000) pt71.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10 : (301925907/500000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (6117791037/10000000000) := sin_encl2 _ (637/256) (iadd (301925907/500000000) (6117791037/10000000000) (imul_nn (3798823/6250000) (6078192377/10000000000) pt71.2 hd10.1 (by norm_num)) (imul_nx (-1979933/500000000) (1979933/500000000) pt71.1 hd10.2 (by norm_num)) (by norm_num))
  have hr10 : (-247573417/1000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (-2413071601/10000000000) := imul_px (-247573417/1000000000) (-2413071601/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (57564559/312500000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (237515703/1250000000) := imul_nn (57564559/312500000) (237515703/1250000000) hp10 hs10 (by norm_num)
  have hS10 : (641890417/1000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (687063977/1000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (16383014099/5000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (16645052087/5000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (4872497/16777216) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4964641/16777216) := rpow_mid 11 (by norm_num) rp97 rp98 h1 h2
  have hx11 : (1355885/524288) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (1361299/524288) := imul_nn (1355885/524288) (1361299/524288) hT hL11 (by norm_num)
  have hd11 := dtrig _ (5307/2048) (2707/524288) (by norm_num) hx11
  have hc11 : (-1710151997/2000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-1062080833/1250000000) := cos_encl2 _ (5307/2048) (isub (-1710151997/2000000000) (-1062080833/1250000000) (imul_py (-8523760133/10000000000) (-2130911629/2500000000) pt72.1 hd11.1 (by norm_num)) (imul_px (-6749963/2500000000) (6749963/2500000000) pt72.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11 : (2592607119/5000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (659162947/1250000000) := sin_encl2 _ (5307/2048) (iadd (2592607119/5000000000) (659162947/1250000000) (imul_nn (1045844811/2000000000) (5229293759/10000000000) pt72.2 hd11.1 (by norm_num)) (imul_nx (-44009817/10000000000) (44009817/10000000000) pt72.1 hd11.2 (by norm_num)) (by norm_num))
  have hr11 : (-2530303813/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-2467625461/10000000000) := imul_px (-2530303813/10000000000) (-2467625461/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (752953911/5000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (780226563/5000000000) := imul_nn (752953911/5000000000) (780226563/5000000000) hp11 hs11 (by norm_num)
  have hS11 : (3888600357/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (4403014309/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (1713596801/500000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (348505573/100000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (2329361/8388608) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (1187513/4194304) := rpow_mid 12 (by norm_num) rp99 rp100 h1 h2
  have hx12 : (1405097/524288) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (1410903/524288) := imul_nn (1405097/524288) (1410903/524288) hT hL12 (by norm_num)
  have hd12 := dtrig _ (1375/512) (2903/524288) (by norm_num) hx12
  have hc12 : (-9002394743/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-2238371691/2500000000) := cos_encl2 _ (1375/512) (isub (-9002394743/10000000000) (-2238371691/2500000000) (imul_py (-280562799/312500000) (-8977871939/10000000000) pt73.1 hd12.1 (by norm_num)) (imul_px (-975407/400000000) (975407/400000000) pt73.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12 : (4354235507/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (4453726091/10000000000) := sin_encl2 _ (1375/512) (iadd (4354235507/10000000000) (4453726091/10000000000) (imul_nn (4403947043/10000000000) (880802911/2000000000) pt73.2 hd12.1 (by norm_num)) (imul_nx (-3106971/625000000) (3106971/625000000) pt73.1 hd12.2 (by norm_num)) (by norm_num))
  have hr12 : (-318600559/1250000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-497243473/2000000000) := imul_px (-318600559/1250000000) (-497243473/2000000000) hp12 hc12 (by norm_num)
  have hi12 : (241818103/2000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (630480961/5000000000) := imul_nn (241818103/2000000000) (630480961/5000000000) hp12 hs12 (by norm_num)
  have hS12 : (267959177/2000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (119799809/625000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (7096205307/2000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (18055759611/5000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (4470361/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (2280425/8388608) := rpow_mid 13 (by norm_num) rp101 rp102 h1 h2
  have hx13 : (2900715/1048576) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (2912533/1048576) := imul_nn (2900715/1048576) (2912533/1048576) hT hL13 (by norm_num)
  have hd13 := dtrig _ (5677/2048) (5909/1048576) (by norm_num) hx13
  have hc13 : (-9345004941/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-145377201/156250000) := cos_encl2 _ (5677/2048) (isub (-9345004941/10000000000) (-145377201/156250000) (imul_py (-2331161733/2500000000) (-9324498873/10000000000) pt74.1 hd13.1 (by norm_num)) (imul_px (-20358009/10000000000) (20358009/10000000000) pt74.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13 : (1780003501/5000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (733031603/2000000000) := sin_encl2 _ (5677/2048) (iadd (1780003501/5000000000) (733031603/2000000000) (imul_nn (3612553827/10000000000) (361261119/1000000000) pt74.2 hd13.1 (by norm_num)) (imul_nx (-2101873/400000000) (2101873/400000000) pt74.1 hd13.2 (by norm_num)) (by norm_num))
  have hr13 : (-2540419447/10000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-2479128149/10000000000) := imul_px (-2540419447/10000000000) (-2479128149/10000000000) hp13 hc13 (by norm_num)
  have hi13 : (9485791/100000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (199273061/2000000000) := imul_nn (9485791/100000000) (199273061/2000000000) hp13 hs13 (by norm_num)
  have hS13 : (-600311781/5000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-112466241/2000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (7285921127/2000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (37107884527/10000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (4302763/16777216) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (4392401/16777216) := rpow_mid 14 (by norm_num) rp103 rp104 h1 h2
  have hx14 : (746131/262144) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (749165/262144) := imul_nn (746131/262144) (749165/262144) hT hL14 (by norm_num)
  have hd14 := dtrig _ (5841/2048) (1517/262144) (by norm_num) hx14
  have hc14 : (-600016883/625000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (-9567064951/10000000000) := cos_encl2 _ (5841/2048) (isub (-600016883/625000000) (-9567064951/10000000000) (imul_py (-149746059/156250000) (-9583587303/10000000000) pt75.1 hd14.1 (by norm_num)) (imul_px (-1032647/625000000) (1032647/625000000) pt75.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14 : (2799624013/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (2910592121/10000000000) := sin_encl2 _ (5841/2048) (iadd (2799624013/10000000000) (2910592121/10000000000) (imul_nn (2855084163/10000000000) (2855131971/10000000000) pt75.2 hd14.1 (by norm_num)) (imul_nx (-1109203/200000000) (1109203/200000000) pt75.1 hd14.2 (by norm_num)) (by norm_num))
  have hr14 : (-502684547/2000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (-2453614061/10000000000) := imul_px (-502684547/2000000000) (-2453614061/10000000000) hp14 hc14 (by norm_num)
  have hi14 : (718004621/10000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (762014851/10000000000) := imul_nn (718004621/10000000000) (762014851/10000000000) hp14 hs14 (by norm_num)
  have hS14 : (-3714046297/10000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-1507972633/5000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (2321725641/625000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (18934949689/5000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (4152385/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (530147/2097152) := rpow_mid 15 (by norm_num) rp106 rp107 h1 h2
  have hx15 : (3062081/1048576) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (3074751/1048576) := imul_nn (3062081/1048576) (3074751/1048576) hT hL15 (by norm_num)
  have hd15 := dtrig _ (5993/2048) (6335/1048576) (by norm_num) hx15
  have hc15 : (-9781982573/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (-4877993629/5000000000) := cos_encl2 _ (5993/2048) (isub (-9781982573/10000000000) (-4877993629/5000000000) (imul_py (-9769074059/10000000000) (-2442223943/2500000000) pt76.1 hd15.1 (by norm_num)) (imul_px (-6454257/5000000000) (6454257/5000000000) pt76.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15 : (2077571883/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (548912781/2500000000) := sin_encl2 _ (5993/2048) (iadd (2077571883/10000000000) (548912781/2500000000) (imul_nn (1068296003/5000000000) (2136631001/10000000000) pt76.2 hd15.1 (by norm_num)) (imul_nx (-59020123/10000000000) (59020123/10000000000) pt76.1 hd15.2 (by norm_num)) (by norm_num))
  have hr15 : (-1236412219/5000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (-96584833/400000000) := imul_px (-1236412219/5000000000) (-96584833/400000000) hp15 hc15 (by norm_num)
  have hi15 : (514202017/10000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (555046967/10000000000) := imul_nn (514202017/10000000000) (555046967/10000000000) hp15 hs15 (by norm_num)
  have hS15 : (-1237374147/2000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (-5430566091/10000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (37661812273/10000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (7684989269/2000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (4016477/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (4104431/16777216) := rpow_mid 16 (by norm_num) rp109 rp110 h1 h2
  have hx16 : (3135235/1048576) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (3148029/1048576) := imul_nn (3135235/1048576) (3148029/1048576) hT hL16 (by norm_num)
  have hd16 := dtrig _ (767/256) (6397/1048576) (by norm_num) hx16
  have hc16 : (-198063641/200000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (-395412309/400000000) := cos_encl2 _ (767/256) (isub (-198063641/200000000) (-395412309/400000000) (imul_py (-197886739/200000000) (-395766113/400000000) pt114.1 hd16.1 (by norm_num)) (imul_px (-88451/100000000) (88451/100000000) pt114.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16 : (1389471883/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (1510222731/10000000000) := sin_encl2 _ (767/256) (iadd (1389471883/10000000000) (1510222731/10000000000) (imul_nn (181229227/1250000000) (724930399/5000000000) pt114.2 hd16.1 (by norm_num)) (imul_nx (-60361933/10000000000) (60361933/10000000000) pt114.1 hd16.2 (by norm_num)) (by norm_num))
  have hr16 : (-242274567/1000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (-2366549439/10000000000) := imul_px (-242274567/1000000000) (-2366549439/10000000000) hp16 hc16 (by norm_num)
  have hi16 : (8316013/250000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (369465649/10000000000) := imul_nn (8316013/250000000) (369465649/10000000000) hp16 hs16 (by norm_num)
  have hS16 : (-1721923281/2000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (-779711553/1000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (37994452793/10000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (19397205997/5000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (3892865/16777216) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (1989999/8388608) := rpow_mid 17 (by norm_num) rp112 rp113 h1 h2
  have hx17 : (3203617/1048576) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (3216863/1048576) := imul_nn (3203617/1048576) (3216863/1048576) hT hL17 (by norm_num)
  have hd17 := dtrig _ (3135/1024) (6623/1048576) (by norm_num) hx17
  have hc17 : (-2493253411/2500000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-398508439/400000000) := cos_encl2 _ (3135/1024) (isub (-2493253411/2500000000) (-398508439/400000000) (imul_py (-4983980863/5000000000) (-9967762893/10000000000) pt115.1 hd17.1 (by norm_num)) (imul_px (-2525959/5000000000) (2525959/5000000000) pt115.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17 : (368430719/5000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (107849547/1250000000) := sin_encl2 _ (3135/1024) (iadd (368430719/5000000000) (107849547/1250000000) (imul_nn (799820929/10000000000) (159967377/2000000000) pt115.2 hd17.1 (by norm_num)) (imul_nx (-62959491/10000000000) (62959491/10000000000) pt115.1 hd17.2 (by norm_num)) (by norm_num))
  have hr17 : (-473172359/2000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-577919019/2500000000) := imul_px (-473172359/2000000000) (-577919019/2500000000) hp17 hc17 (by norm_num)
  have hi17 : (10686003/625000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (4093561/200000000) := imul_nn (10686003/625000000) (4093561/200000000) hp17 hs17 (by norm_num)
  have hS17 : (-54877391/50000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (-5054395803/5000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (38165428841/10000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (9749772511/2500000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (118119/524288) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (483267/2097152) := rpow_mid 18 (by norm_num) rp117 rp118 h1 h2
  have hx18 : (3268737/1048576) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (3281791/1048576) := imul_nn (3268737/1048576) (3281791/1048576) hT hL18 (by norm_num)
  have hd18 := dtrig _ (6397/2048) (6527/1048576) (by norm_num) hx18
  have hc18 : (-9999493631/10000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-9997052027/10000000000) := cos_encl2 _ (6397/2048) (isub (-9999493631/10000000000) (-9997052027/10000000000) (imul_py (-9998369679/10000000000) (-9998175979/10000000000) pt116.1 hd18.1 (by norm_num)) (imul_px (-70247/625000000) (70247/625000000) pt116.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18 : (59162743/5000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (30350167/1250000000) := sin_encl2 _ (6397/2048) (iadd (59162743/5000000000) (30350167/1250000000) (imul_nn (180561661/10000000000) (180565161/10000000000) pt116.2 hd18.1 (by norm_num)) (imul_nx (-2489447/400000000) (2489447/400000000) pt116.1 hd18.2 (by norm_num)) (by norm_num))
  have hr18 : (-1152139971/5000000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-225227697/1000000000) := imul_px (-1152139971/5000000000) (-225227697/1000000000) hp18 hc18 (by norm_num)
  have hi18 : (5331607/2000000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (55951059/10000000000) := imul_nn (5331607/2000000000) (55951059/10000000000) hp18 hs18 (by norm_num)
  have hS18 : (-6639879071/5000000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (-386283393/312500000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (9548021719/2500000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (39055041103/10000000000) := SI_step 17 hI17 hi18 (by norm_num)
  have e1 := imul_nx (5987392591/10000000000) (6536130961/10000000000) hM hS18 (by norm_num)
  have e2 := imul_nn (41190762447/10000000000) (8457857339/2000000000) hT hI18 (by norm_num)
  have e3 := icmul (-10369259739/2500000000) (-2027049273/500000000) (((18:ℕ)):ℝ) (by positivity) hr18 (by norm_num)
  have hPR : (2850558041/5000000000) ≤ PRe 18 σ t ∧ PRe 18 σ t ≤ (2071108049/2500000000) := iadd (2850558041/5000000000) (2071108049/2500000000) (iadd (23589077519/5000000000) (6103177207/1250000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-7189744057/5000000000) (-16664507/12500000) hT hS18 (by norm_num)
  have f2 := imul_py (-19222403043/10000000000) (-231241151/125000000) hM hI18 (by norm_num)
  have f3 := icmul (47984463/1000000000) (503559531/5000000000) (((18:ℕ)):ℝ) (by positivity) hi18 (by norm_num)
  have hPI : (389085613/1250000000) ≤ PIm 18 σ t ∧ PIm 18 σ t ≤ (5410952813/10000000000) := isub (389085613/1250000000) (5410952813/10000000000) (isub (2059901983/5000000000) (5890797443/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (2850558041/5000000000)^2 ≤ PRe 18 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (389085613/1250000000)^2 ≤ PIm 18 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 18 σ t (65/128) (33/64) (693/640) (483267/2097152) (2850558041/5000000000) (389085613/1250000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp18.2 hdR hdI (by norm_num)

theorem cover (σ t : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (33/64)) (h3 : (275/256) ≤ t) (h4 : t ≤ (693/640)) : ZC σ t := by
  rcases le_total σ (65/128) with g1 | g1
  · 
    rcases le_total t (2761/2560) with g2 | g2
    · 
      rcases le_total σ (129/256) with g3 | g3
      · 
        exact bx0 σ t h1 g3 h3 g2
      · 
        exact bx1 σ t g3 g1 h3 g2
    · 
      rcases le_total σ (129/256) with g4 | g4
      · 
        exact bx2 σ t h1 g4 g2 h4
      · 
        exact bx3 σ t g4 g1 g2 h4
  · 
    rcases le_total t (2761/2560) with g5 | g5
    · 
      exact bx4 σ t g1 h2 h3 g5
    · 
      exact bx5 σ t g1 h2 g5 h4

theorem zeta_ne_zero_rect (s : ℂ) : (1/2) ≤ s.re → s.re ≤ (33/64) → (275/256) ≤ |s.im| → |s.im| ≤ (693/640) → riemannZeta s ≠ 0 := by
  intro h1 h2 h0 h3
  exact zeta_of_ZC s (by linarith) (by linarith) (cover s.re |s.im| h1 h2 h0 h3)

end RB_T110_c36
end EM

#print axioms EM.RB_T110_c36.zeta_ne_zero_rect
