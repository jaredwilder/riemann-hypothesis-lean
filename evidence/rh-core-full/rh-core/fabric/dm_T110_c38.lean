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

namespace RB_T110_c38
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

theorem pt0 : ((1825890371/2500000000) ≤ Real.cos (385/512) ∧ Real.cos (385/512) ≤ (1460712297/2000000000)) ∧ ((1707666347/2500000000) ≤ Real.sin (385/512) ∧ Real.sin (385/512) ≤ (6830665389/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp1 : (11831203/16777216) ≤ (((2:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 2 (by norm_num) (129/256) 129 256 (11831203/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp2 : (((2:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (5931643/8388608) :=
  rpow_hi 2 (by norm_num) (1/2) 128 256 (5931643/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt3 : ((3699003823/10000000000) ≤ Real.cos (2441/2048) ∧ Real.cos (2441/2048) ≤ (231187739/625000000)) ∧ ((9290714219/10000000000) ≤ Real.sin (2441/2048) ∧ Real.sin (2441/2048) ≤ (464535711/500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp4 : (602803/1048576) ≤ (((3:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 3 (by norm_num) (129/256) 129 256 (602803/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp5 : (((3:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (9686333/16777216) :=
  rpow_hi 3 (by norm_num) (1/2) 128 256 (9686333/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt6 : ((668402071/10000000000) ≤ Real.cos (385/256) ∧ Real.cos (385/256) ≤ (83550259/1250000000)) ∧ ((155900577/156250000) ≤ Real.sin (385/256) ∧ Real.sin (385/256) ≤ (9977636929/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp7 : (4171651/8388608) ≤ (((4:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 4 (by norm_num) (129/256) 129 256 (4171651/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp8 : (((4:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (4194305/8388608) :=
  rpow_hi 4 (by norm_num) (1/2) 128 256 (4194305/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt9 : ((-348802021/2000000000) ≤ Real.cos (447/256) ∧ Real.cos (447/256) ≤ (-218001263/1250000000)) ∧ ((1969349423/2000000000) ≤ Real.sin (447/256) ∧ Real.sin (447/256) ≤ (2461686779/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp10 : (3727987/8388608) ≤ (((5:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 5 (by norm_num) (129/256) 129 256 (3727987/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp11 : (((5:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (3751501/8388608) :=
  rpow_hi 5 (by norm_num) (1/2) 128 256 (3751501/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt12 : ((-3644585821/10000000000) ≤ Real.cos (3981/2048) ∧ Real.cos (3981/2048) ≤ (-182229291/500000000)) ∧ ((1164024499/1250000000) ≤ Real.sin (3981/2048) ∧ Real.sin (3981/2048) ≤ (9312195993/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp13 : (850187/2097152) ≤ (((6:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 6 (by norm_num) (129/256) 129 256 (850187/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp14 : (((6:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (856159/2097152) :=
  rpow_hi 6 (by norm_num) (1/2) 128 256 (856159/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt15 : ((-5145920469/10000000000) ≤ Real.cos (1081/512) ∧ Real.cos (1081/512) ≤ (-1286480117/2500000000)) ∧ ((4287175717/5000000000) ≤ Real.sin (1081/512) ∧ Real.sin (1081/512) ≤ (1714870287/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp16 : (6293171/16777216) ≤ (((7:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 7 (by norm_num) (129/256) 129 256 (6293171/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp17 : (((7:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (3170597/8388608) :=
  rpow_hi 7 (by norm_num) (1/2) 128 256 (3170597/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt18 : ((-3165499377/5000000000) ≤ Real.cos (4621/2048) ∧ Real.cos (4621/2048) ≤ (-6330998753/10000000000)) ∧ ((7740701181/10000000000) ≤ Real.sin (4621/2048) ∧ Real.sin (4621/2048) ≤ (3870350591/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp19 : (5883653/16777216) ≤ (((8:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 8 (by norm_num) (129/256) 129 256 (5883653/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp20 : (((8:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (1482911/4194304) :=
  rpow_hi 8 (by norm_num) (1/2) 128 256 (1482911/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt21 : ((-226983567/312500000) ≤ Real.cos (2441/1024) ∧ Real.cos (2441/1024) ≤ (-7263474143/10000000000)) ∧ ((6873277483/10000000000) ≤ Real.sin (2441/1024) ∧ Real.sin (2441/1024) ≤ (1718319371/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp22 : (5544609/16777216) ≤ (((9:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 9 (by norm_num) (129/256) 129 256 (5544609/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp23 : (((9:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (699051/2097152) :=
  rpow_hi 9 (by norm_num) (1/2) 128 256 (699051/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt24 : ((-3999865987/5000000000) ≤ Real.cos (1279/512) ∧ Real.cos (1279/512) ≤ (-7999731973/10000000000)) ∧ ((750044669/1250000000) ≤ Real.sin (1279/512) ∧ Real.sin (1279/512) ≤ (6000357353/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp25 : (2628957/8388608) ≤ (((10:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 10 (by norm_num) (129/256) 129 256 (2628957/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp26 : (((10:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (331589/1048576) :=
  rpow_hi 10 (by norm_num) (1/2) 128 256 (331589/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt27 : ((-428846589/500000000) ≤ Real.cos (333/128) ∧ Real.cos (333/128) ≤ (-8576931779/10000000000)) ∧ ((321351159/625000000) ≤ Real.sin (333/128) ∧ Real.sin (333/128) ≤ (1028323709/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp28 : (2505679/8388608) ≤ (((11:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 11 (by norm_num) (129/256) 129 256 (2505679/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp29 : (((11:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (5058523/16777216) :=
  rpow_hi 11 (by norm_num) (1/2) 128 256 (5058523/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt30 : ((-2255673787/2500000000) ≤ Real.cos (5521/2048) ∧ Real.cos (5521/2048) ≤ (-9022695147/10000000000)) ∧ ((269482811/625000000) ≤ Real.sin (5521/2048) ∧ Real.sin (5521/2048) ≤ (4311724977/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp31 : (4796379/16777216) ≤ (((12:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 12 (by norm_num) (129/256) 129 256 (4796379/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp32 : (((12:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (151349/524288) :=
  rpow_hi 12 (by norm_num) (1/2) 128 256 (151349/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt33 : ((-936291553/1000000000) ≤ Real.cos (5699/2048) ∧ Real.cos (5699/2048) ≤ (-9362915529/10000000000)) ∧ ((1756118787/5000000000) ≤ Real.sin (5699/2048) ∧ Real.sin (5699/2048) ≤ (140489503/400000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp34 : (4606771/16777216) ≤ (((13:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 13 (by norm_num) (129/256) 129 256 (4606771/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp35 : (((13:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (4653165/16777216) :=
  rpow_hi 13 (by norm_num) (1/2) 128 256 (4653165/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt36 : ((-9615207211/10000000000) ≤ Real.cos (733/256) ∧ Real.cos (733/256) ≤ (-961520721/1000000000)) ∧ ((549464841/2000000000) ≤ Real.sin (733/256) ∧ Real.sin (733/256) ≤ (1373662103/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp37 : (4437911/16777216) ≤ (((14:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 14 (by norm_num) (129/256) 129 256 (4437911/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp38 : (((14:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (2241951/8388608) :=
  rpow_hi 14 (by norm_num) (1/2) 128 256 (2241951/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt39 : ((-9793441349/10000000000) ≤ Real.cos (6017/2048) ∧ Real.cos (6017/2048) ≤ (-2448360337/2500000000)) ∧ ((80880223/400000000) ≤ Real.sin (6017/2048) ∧ Real.sin (6017/2048) ≤ (252750697/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp40 : (2143137/8388608) ≤ (((15:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 15 (by norm_num) (129/256) 129 256 (2143137/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp41 : (((15:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (4331861/16777216) :=
  rpow_hi 15 (by norm_num) (1/2) 128 256 (4331861/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt42 : ((-991129783/1000000000) ≤ Real.cos (6161/2048) ∧ Real.cos (6161/2048) ≤ (-9911297829/10000000000)) ∧ ((265795059/2000000000) ≤ Real.sin (6161/2048) ∧ Real.sin (6161/2048) ≤ (20765239/156250000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp43 : (4149121/16777216) ≤ (((16:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 16 (by norm_num) (129/256) 129 256 (4149121/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp44 : (((16:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (2097153/8388608) :=
  rpow_hi 16 (by norm_num) (1/2) 128 256 (2097153/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp45 : (2949803/4194304) ≤ (((2:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 2 (by norm_num) (65/128) 130 256 (2949803/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp46 : (((2:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (1478901/2097152) :=
  rpow_hi 2 (by norm_num) (129/256) 129 256 (1478901/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp47 : (9603547/16777216) ≤ (((3:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 3 (by norm_num) (65/128) 130 256 (9603547/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp48 : (((3:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (9644853/16777216) :=
  rpow_hi 3 (by norm_num) (129/256) 129 256 (9644853/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp49 : (2074561/4194304) ≤ (((4:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 4 (by norm_num) (65/128) 130 256 (2074561/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp50 : (((4:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (8343307/16777216) :=
  rpow_hi 4 (by norm_num) (129/256) 129 256 (8343307/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp51 : (7409247/16777216) ≤ (((5:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 5 (by norm_num) (65/128) 130 256 (7409247/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp52 : (((5:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (7455979/16777216) :=
  rpow_hi 5 (by norm_num) (129/256) 129 256 (7455979/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp53 : (3377029/8388608) ≤ (((6:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 6 (by norm_num) (65/128) 130 256 (3377029/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp54 : (((6:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (6801501/16777216) :=
  rpow_hi 6 (by norm_num) (129/256) 129 256 (6801501/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp55 : (6245517/16777216) ≤ (((7:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 7 (by norm_num) (65/128) 130 256 (6245517/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp56 : (((7:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (786647/2097152) :=
  rpow_hi 7 (by norm_num) (129/256) 129 256 (786647/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp57 : (2918027/8388608) ≤ (((8:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 8 (by norm_num) (65/128) 130 256 (2918027/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp58 : (((8:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (2941829/8388608) :=
  rpow_hi 8 (by norm_num) (129/256) 129 256 (2941829/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp59 : (687153/2097152) ≤ (((9:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 9 (by norm_num) (65/128) 130 256 (687153/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp60 : (((9:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (2772307/8388608) :=
  rpow_hi 9 (by norm_num) (129/256) 129 256 (2772307/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp61 : (5210833/16777216) ≤ (((10:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 10 (by norm_num) (65/128) 130 256 (5210833/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp62 : (((10:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (5257919/16777216) :=
  rpow_hi 10 (by norm_num) (129/256) 129 256 (5257919/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp63 : (1241159/4194304) ≤ (((11:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 11 (by norm_num) (65/128) 130 256 (1241159/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp64 : (((11:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (5011363/16777216) :=
  rpow_hi 11 (by norm_num) (129/256) 129 256 (5011363/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp65 : (4750047/16777216) ≤ (((12:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 12 (by norm_num) (65/128) 130 256 (4750047/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp66 : (((12:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (149887/524288) :=
  rpow_hi 12 (by norm_num) (129/256) 129 256 (149887/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp67 : (4560845/16777216) ≤ (((13:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 13 (by norm_num) (65/128) 130 256 (4560845/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp68 : (((13:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (575847/2097152) :=
  rpow_hi 13 (by norm_num) (129/256) 129 256 (575847/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp69 : (1098099/4194304) ≤ (((14:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 14 (by norm_num) (65/128) 130 256 (1098099/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp70 : (((14:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (1109479/4194304) :=
  rpow_hi 14 (by norm_num) (129/256) 129 256 (1109479/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt71 : ((3641759227/5000000000) ≤ Real.cos (773/1024) ∧ Real.cos (773/1024) ≤ (1456703691/2000000000)) ∧ ((1713008299/2500000000) ≤ Real.sin (773/1024) ∧ Real.sin (773/1024) ≤ (6852033197/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt72 : ((913398773/2500000000) ≤ Real.cos (2451/2048) ∧ Real.cos (2451/2048) ≤ (3653595093/10000000000)) ∧ ((1163583117/1250000000) ≤ Real.sin (2451/2048) ∧ Real.sin (2451/2048) ≤ (9308664937/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt73 : ((605054421/10000000000) ≤ Real.cos (3093/2048) ∧ Real.cos (3093/2048) ≤ (302527211/5000000000)) ∧ ((9981678673/10000000000) ≤ Real.sin (3093/2048) ∧ Real.sin (3093/2048) ≤ (4990839337/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt74 : ((-90564029/500000000) ≤ Real.cos (1795/1024) ∧ Real.cos (1795/1024) ≤ (-1811280579/10000000000)) ∧ ((1966919039/2000000000) ≤ Real.sin (1795/1024) ∧ Real.sin (1795/1024) ≤ (2458648799/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt75 : ((-929306347/2500000000) ≤ Real.cos (3997/2048) ∧ Real.cos (3997/2048) ≤ (-3717225387/10000000000)) ∧ ((9283438771/10000000000) ≤ Real.sin (3997/2048) ∧ Real.sin (3997/2048) ≤ (2320859693/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt76 : ((-652114523/1250000000) ≤ Real.cos (4341/2048) ∧ Real.cos (4341/2048) ≤ (-5216916183/10000000000)) ∧ ((8531341367/10000000000) ≤ Real.sin (4341/2048) ∧ Real.sin (4341/2048) ≤ (1066417671/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt77 : ((-6398786859/10000000000) ≤ Real.cos (4639/2048) ∧ Real.cos (4639/2048) ≤ (-3199393429/5000000000)) ∧ ((384237969/500000000) ≤ Real.sin (4639/2048) ∧ Real.sin (4639/2048) ≤ (7684759381/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt78 : ((-7330248581/10000000000) ≤ Real.cos (2451/1024) ∧ Real.cos (2451/1024) ≤ (-366512429/500000000)) ∧ ((1360403701/2000000000) ≤ Real.sin (2451/1024) ∧ Real.sin (2451/1024) ≤ (3401009253/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt79 : ((-1612167489/2000000000) ≤ Real.cos (5137/2048) ∧ Real.cos (5137/2048) ≤ (-2015209361/2500000000)) ∧ ((1479503711/2500000000) ≤ Real.sin (5137/2048) ∧ Real.sin (5137/2048) ≤ (1183602969/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt80 : ((-4314600817/5000000000) ≤ Real.cos (5349/2048) ∧ Real.cos (5349/2048) ≤ (-8629201633/10000000000)) ∧ ((5053402731/10000000000) ≤ Real.sin (5349/2048) ∧ Real.sin (5349/2048) ≤ (1263350683/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt81 : ((-1813698207/2000000000) ≤ Real.cos (5543/2048) ∧ Real.cos (5543/2048) ≤ (-4534245517/5000000000)) ∧ ((842910917/2000000000) ≤ Real.sin (5543/2048) ∧ Real.sin (5543/2048) ≤ (2107277293/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt82 : ((-470088417/500000000) ≤ Real.cos (2861/1024) ∧ Real.cos (2861/1024) ≤ (-9401768339/10000000000)) ∧ ((3406868369/10000000000) ≤ Real.sin (2861/1024) ∧ Real.sin (2861/1024) ≤ (340686837/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt83 : ((-2411363489/2500000000) ≤ Real.cos (5887/2048) ∧ Real.cos (5887/2048) ≤ (-1929090791/2000000000)) ∧ ((1319584971/5000000000) ≤ Real.sin (5887/2048) ∧ Real.sin (5887/2048) ≤ (2639169943/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt84 : ((-981646373/1000000000) ≤ Real.cos (6041/2048) ∧ Real.cos (6041/2048) ≤ (-9816463729/10000000000)) ∧ ((238387809/1250000000) ≤ Real.sin (6041/2048) ∧ Real.sin (6041/2048) ≤ (1907102473/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt85 : ((-1240773857/1250000000) ≤ Real.cos (6185/2048) ∧ Real.cos (6185/2048) ≤ (-1985238171/2000000000)) ∧ ((1212738679/10000000000) ≤ Real.sin (6185/2048) ∧ Real.sin (6185/2048) ≤ (30318467/250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt86 : ((-9984516517/10000000000) ≤ Real.cos (395/128) ∧ Real.cos (395/128) ≤ (-2496129129/2500000000)) ∧ ((556264261/10000000000) ≤ Real.sin (395/128) ∧ Real.sin (395/128) ≤ (278132131/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp87 : (4024285/16777216) ≤ (((17:ℕ)):ℝ)^(-((129/256):ℝ)) :=
  rpow_lo 17 (by norm_num) (129/256) 129 256 (4024285/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp88 : (((17:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (4069075/16777216) :=
  rpow_hi 17 (by norm_num) (1/2) 128 256 (4069075/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp89 : (4241171/16777216) ≤ (((15:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 15 (by norm_num) (65/128) 130 256 (4241171/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp90 : (((15:ℕ)):ℝ)^(-((129/256):ℝ)) ≤ (4286279/16777216) :=
  rpow_hi 15 (by norm_num) (129/256) 129 256 (4286279/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp91 : (2941827/4194304) ≤ (((2:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 2 (by norm_num) (131/256) 131 256 (2941827/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp92 : (((2:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (11799217/16777216) :=
  rpow_hi 2 (by norm_num) (65/128) 130 256 (11799217/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp93 : (4781211/8388608) ≤ (((3:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 3 (by norm_num) (131/256) 131 256 (4781211/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp94 : (((3:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (300111/524288) :=
  rpow_hi 3 (by norm_num) (65/128) 130 256 (300111/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp95 : (2063357/4194304) ≤ (((4:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 4 (by norm_num) (131/256) 131 256 (2063357/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp96 : (((4:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (8298249/16777216) :=
  rpow_hi 4 (by norm_num) (65/128) 130 256 (8298249/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp97 : (1840703/4194304) ≤ (((5:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 5 (by norm_num) (131/256) 131 256 (1840703/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp98 : (((5:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (1852313/4194304) :=
  rpow_hi 5 (by norm_num) (65/128) 130 256 (1852313/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp99 : (6706951/16777216) ≤ (((6:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 6 (by norm_num) (131/256) 131 256 (6706951/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp100 : (((6:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (6754063/16777216) :=
  rpow_hi 6 (by norm_num) (65/128) 130 256 (6754063/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp101 : (6198223/16777216) ≤ (((7:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 7 (by norm_num) (131/256) 131 256 (6198223/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp102 : (((7:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (3122761/8388608) :=
  rpow_hi 7 (by norm_num) (65/128) 130 256 (3122761/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp103 : (5788841/16777216) ≤ (((8:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 8 (by norm_num) (131/256) 131 256 (5788841/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp104 : (((8:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (5836059/16777216) :=
  rpow_hi 8 (by norm_num) (65/128) 130 256 (5836059/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp105 : (1362561/4194304) ≤ (((9:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 9 (by norm_num) (131/256) 131 256 (1362561/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp106 : (((9:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (5497229/16777216) :=
  rpow_hi 9 (by norm_num) (65/128) 130 256 (5497229/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp107 : (5164175/16777216) ≤ (((10:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 10 (by norm_num) (131/256) 131 256 (5164175/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp108 : (((10:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (2605419/8388608) :=
  rpow_hi 10 (by norm_num) (65/128) 130 256 (2605419/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp109 : (4918351/16777216) ≤ (((11:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 11 (by norm_num) (131/256) 131 256 (4918351/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp110 : (((11:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (4964641/16777216) :=
  rpow_hi 11 (by norm_num) (65/128) 130 256 (4964641/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp111 : (4704163/16777216) ≤ (((12:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 12 (by norm_num) (131/256) 131 256 (4704163/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp112 : (((12:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (1187513/4194304) :=
  rpow_hi 12 (by norm_num) (65/128) 130 256 (1187513/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp113 : (282211/1048576) ≤ (((13:ℕ)):ℝ)^(-((131/256):ℝ)) :=
  rpow_lo 13 (by norm_num) (131/256) 131 256 (282211/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp114 : (((13:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (2280425/8388608) :=
  rpow_hi 13 (by norm_num) (65/128) 130 256 (2280425/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp115 : (5867745/8388608) ≤ (((2:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 2 (by norm_num) (33/64) 132 256 (5867745/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp116 : (((2:ℕ)):ℝ)^(-((131/256):ℝ)) ≤ (11767313/16777216) :=
  rpow_hi 2 (by norm_num) (131/256) 131 256 (11767313/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp117 : (9521473/16777216) ≤ (((3:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 3 (by norm_num) (33/64) 132 256 (9521473/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp118 : (((3:ℕ)):ℝ)^(-((131/256):ℝ)) ≤ (9562427/16777216) :=
  rpow_hi 3 (by norm_num) (131/256) 131 256 (9562427/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp119 : (8208855/16777216) ≤ (((4:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 4 (by norm_num) (33/64) 132 256 (8208855/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp120 : (((4:ℕ)):ℝ)^(-((131/256):ℝ)) ≤ (8253433/16777216) :=
  rpow_hi 4 (by norm_num) (131/256) 131 256 (8253433/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp121 : (1829167/4194304) ≤ (((5:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 5 (by norm_num) (33/64) 132 256 (1829167/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp122 : (((5:ℕ)):ℝ)^(-((131/256):ℝ)) ≤ (7362817/16777216) :=
  rpow_hi 5 (by norm_num) (131/256) 131 256 (7362817/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp123 : (6660173/16777216) ≤ (((6:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 6 (by norm_num) (33/64) 132 256 (6660173/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp124 : (((6:ℕ)):ℝ)^(-((131/256):ℝ)) ≤ (1676739/4194304) :=
  rpow_hi 6 (by norm_num) (131/256) 131 256 (1676739/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp125 : (768911/2097152) ≤ (((7:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 7 (by norm_num) (33/64) 132 256 (768911/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp126 : (((7:ℕ)):ℝ)^(-((131/256):ℝ)) ≤ (1549557/4194304) :=
  rpow_hi 7 (by norm_num) (131/256) 131 256 (1549557/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp127 : (2871005/8388608) ≤ (((8:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 8 (by norm_num) (33/64) 132 256 (2871005/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp128 : (((8:ℕ)):ℝ)^(-((131/256):ℝ)) ≤ (2894423/8388608) :=
  rpow_hi 8 (by norm_num) (131/256) 131 256 (2894423/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp129 : (5403665/16777216) ≤ (((9:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 9 (by norm_num) (33/64) 132 256 (5403665/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp130 : (((9:ℕ)):ℝ)^(-((131/256):ℝ)) ≤ (5450249/16777216) :=
  rpow_hi 9 (by norm_num) (131/256) 131 256 (5450249/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp131 : (2558967/8388608) ≤ (((10:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 10 (by norm_num) (33/64) 132 256 (2558967/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp132 : (((10:ℕ)):ℝ)^(-((131/256):ℝ)) ≤ (1291045/4194304) :=
  rpow_hi 10 (by norm_num) (131/256) 131 256 (1291045/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp133 : (4872497/16777216) ≤ (((11:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 11 (by norm_num) (33/64) 132 256 (4872497/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp134 : (((11:ℕ)):ℝ)^(-((131/256):ℝ)) ≤ (1229589/4194304) :=
  rpow_hi 11 (by norm_num) (131/256) 131 256 (1229589/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp135 : (2329361/8388608) ≤ (((12:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 12 (by norm_num) (33/64) 132 256 (2329361/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp136 : (((12:ℕ)):ℝ)^(-((131/256):ℝ)) ≤ (588021/2097152) :=
  rpow_hi 12 (by norm_num) (131/256) 131 256 (588021/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx0 (σ t : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (129/256)) (h3 : (693/640) ≤ t) (h4 : t ≤ (2783/2560)) : ZC σ t := by
  refine ⟨16, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (693/640) ≤ t ∧ t ≤ (2783/2560) := ⟨h3, h4⟩
  have hM : (-1/2) ≤ σ - 1 ∧ σ - 1 ≤ (-127/256) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11831203/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5931643/8388608) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2 : (786829/1048576) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (790131/1048576) := imul_nn (786829/1048576) (790131/1048576) hT hL2 (by norm_num)
  have hd2 := dtrig _ (385/512) (1651/1048576) (by norm_num) hx2
  have hc2 : (1823199359/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (7314316479/10000000000) := cos_encl2 _ (385/512) (isub (1823199359/2500000000) (7314316479/10000000000) (imul_nn (730355243/1000000000) (1460712297/2000000000) pt0.1 hd2.1 (by norm_num)) (imul_px (-5377497/5000000000) (5377497/5000000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (213098667/312500000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (3421082483/5000000000) := sin_encl2 _ (385/512) (iadd (213098667/312500000) (3421082483/5000000000) (imul_nn (6830656921/10000000000) (6830665389/10000000000) pt0.2 hd2.1 (by norm_num)) (imul_px (-11499577/10000000000) (11499577/10000000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (20571367/40000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (2586002001/5000000000) := imul_nn (20571367/40000000) (2586002001/5000000000) hp2 hc2 (by norm_num)
  have hi2 : (480883329/1000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (4838142387/10000000000) := imul_nn (480883329/1000000000) (4838142387/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (60571367/40000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (7586002001/5000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (480883329/1000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (4838142387/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (602803/1048576) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9686333/16777216) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3 : (1247257/1048576) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (1252327/1048576) := imul_nn (1247257/1048576) (1252327/1048576) hT hL3 (by norm_num)
  have hd3 := dtrig _ (2441/2048) (2535/1048576) (by norm_num) hx3
  have hc3 : (3676532113/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (930366181/2500000000) := cos_encl2 _ (2441/2048) (isub (3676532113/10000000000) (930366181/2500000000) (imul_nn (3698993013/10000000000) (231187739/625000000) pt3.1 hd3.1 (by norm_num)) (imul_px (-224609/100000000) (224609/100000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (1160218061/1250000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (11624571/12500000) := sin_encl2 _ (2441/2048) (iadd (1160218061/1250000000) (11624571/12500000) (imul_nn (2322671767/2500000000) (464535711/500000000) pt3.2 hd3.1 (by norm_num)) (imul_px (-447129/500000000) (447129/500000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (528389117/2500000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (268573661/1250000000) := imul_nn (528389117/2500000000) (268573661/1250000000) hp3 hc3 (by norm_num)
  have hi3 : (1333967071/2500000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (1342290231/2500000000) := imul_nn (1333967071/2500000000) (1342290231/2500000000) hp3 hs3 (by norm_num)
  have hS3 : (8628199109/5000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (1732059329/1000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (5072350787/5000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (10207303311/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (4171651/8388608) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (4194305/8388608) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4 : (1573659/1048576) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1580261/1048576) := imul_nn (1573659/1048576) (1580261/1048576) hT hL4 (by norm_num)
  have hd4 := dtrig _ (385/256) (3301/1048576) (by norm_num) hx4
  have hc4 : (636988369/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (699812461/10000000000) := cos_encl2 _ (385/256) (isub (636988369/10000000000) (699812461/10000000000) (imul_nn (334199379/5000000000) (83550259/1250000000) pt6.1 hd4.1 (by norm_num)) (imul_px (-31410389/10000000000) (31410389/10000000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (9975483303/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (1247467639/1250000000) := sin_encl2 _ (385/256) (iadd (9975483303/10000000000) (1247467639/1250000000) (imul_nn (4988793743/5000000000) (9977636929/10000000000) pt6.2 hd4.1 (by norm_num)) (imul_px (-2104183/10000000000) (2104183/10000000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (31677403/1000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (174953157/5000000000) := imul_nn (31677403/1000000000) (174953157/5000000000) hp4 hc4 (by norm_num)
  have hi4 : (4960803377/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (2494935873/5000000000) := imul_nn (4960803377/10000000000) (2494935873/5000000000) hp4 hs4 (by norm_num)
  have hS4 : (2196646531/1250000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (4417624901/2500000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (15105504951/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (15197175057/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (3727987/8388608) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3751501/8388608) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5 : (913599/524288) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (917313/524288) := imul_nn (913599/524288) (917313/524288) hT hL5 (by norm_num)
  have hd5 := dtrig _ (447/256) (1857/524288) (by norm_num) hx5
  have hc5 : (-444721689/2500000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-1709122513/10000000000) := cos_encl2 _ (447/256) (isub (-444721689/2500000000) (-1709122513/10000000000) (imul_py (-348802021/2000000000) (-435999791/2500000000) pt9.1 hd5.1 (by norm_num)) (imul_px (-34876651/10000000000) (34876651/10000000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (4920254079/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (9852924307/10000000000) := sin_encl2 _ (447/256) (iadd (4920254079/5000000000) (9852924307/10000000000) (imul_nn (9846685349/10000000000) (2461686779/2500000000) pt9.2 hd5.1 (by norm_num)) (imul_nx (-6177191/10000000000) (6177191/10000000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-795542651/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-759552301/10000000000) := imul_px (-795542651/10000000000) (-759552301/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (4373226939/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (881272683/2000000000) := imul_nn (4373226939/10000000000) (881272683/2000000000) hp5 hs5 (by norm_num)
  have hS5 : (16777629597/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (16910947303/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (1947873189/1000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (2450442309/1250000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (850187/2097152) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (856159/2097152) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6 : (2034087/1048576) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (2042457/1048576) := imul_nn (2034087/1048576) (2042457/1048576) hT hL6 (by norm_num)
  have hd6 := dtrig _ (3981/2048) (4185/1048576) (by norm_num) hx6
  have hc6 : (-1840875989/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-721478127/2000000000) := cos_encl2 _ (3981/2048) (isub (-1840875989/5000000000) (-721478127/2000000000) (imul_py (-3644585821/10000000000) (-455569599/1250000000) pt12.1 hd6.1 (by norm_num)) (imul_px (-37166157/10000000000) (37166157/10000000000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (9297575819/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (4663370999/5000000000) := sin_encl2 _ (3981/2048) (iadd (9297575819/10000000000) (4663370999/5000000000) (imul_nn (291003807/312500000) (9312195993/10000000000) pt12.2 hd6.1 (by norm_num)) (imul_nx (-2909201/2000000000) (2909201/2000000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-300613889/2000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-1462438879/10000000000) := imul_px (-300613889/2000000000) (-1462438879/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (1884622119/5000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (3807627727/10000000000) := imul_nn (1884622119/5000000000) (3807627727/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (1909320019/1250000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (1931063553/1250000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (363249627/156250000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (23411166199/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (6293171/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (3170597/8388608) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7 : (17261/8192) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (17331/8192) := imul_nn (17261/8192) (17331/8192) hT hL7 (by norm_num)
  have hd7 := dtrig _ (1081/512) (35/8192) (by norm_num) hx7
  have hc7 : (-5182554051/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-5109239919/10000000000) := cos_encl2 _ (1081/512) (isub (-5182554051/10000000000) (-5109239919/10000000000) (imul_py (-5145920469/10000000000) (-5145873501/10000000000) pt15.1 hd7.1 (by norm_num)) (imul_px (-18316791/5000000000) (18316791/5000000000) pt15.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (8552287431/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (429816859/500000000) := sin_encl2 _ (1081/512) (iadd (8552287431/10000000000) (429816859/500000000) (imul_nn (1071784147/1250000000) (1714870287/2000000000) pt15.2 hd7.1 (by norm_num)) (imul_nx (-4397149/2000000000) (4397149/2000000000) pt15.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-1958822051/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-958243623/5000000000) := imul_px (-1958822051/10000000000) (-958243623/5000000000) hp7 hc7 (by norm_num)
  have hi7 : (1603991009/5000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (40613891/125000000) := imul_nn (1603991009/5000000000) (40613891/125000000) hp7 hs7 (by norm_num)
  have hS7 : (13315738101/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (6766010589/5000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (13227979073/5000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (26660277479/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5883653/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (1482911/4194304) := rpow_mid 8 (by norm_num) rp19 rp20 h1 h2
  have hx8 : (2361021/1048576) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (2370883/1048576) := imul_nn (2361021/1048576) (2370883/1048576) hT hL8 (by norm_num)
  have hd8 := dtrig _ (4621/2048) (4931/1048576) (by norm_num) hx8
  have hc8 : (-6367399929/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-251781103/400000000) := cos_encl2 _ (4621/2048) (isub (-6367399929/10000000000) (-251781103/400000000) (imul_py (-3165499377/5000000000) (-5064743/8000000) pt18.1 hd8.1 (by norm_num)) (imul_px (-1456047/400000000) (1456047/400000000) pt18.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8 : (3855421819/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (1554094627/2000000000) := sin_encl2 _ (4621/2048) (iadd (3855421819/5000000000) (1554094627/2000000000) (imul_nn (7740615591/10000000000) (3870350591/5000000000) pt18.2 hd8.1 (by norm_num)) (imul_nx (-29771953/10000000000) (29771953/10000000000) pt18.1 hd8.2 (by norm_num)) (by norm_num))
  have hr8 : (-450243349/2000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-1103723527/5000000000) := imul_px (-450243349/2000000000) (-1103723527/5000000000) hp8 hc8 (by norm_num)
  have hi8 : (10816557/40000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (549455647/2000000000) := imul_nn (10816557/40000000) (549455647/2000000000) hp8 hs8 (by norm_num)
  have hS8 : (2766130339/2500000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (2831143531/2500000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (7290024349/2500000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (14703777857/5000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (5544609/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (699051/2097152) := rpow_mid 9 (by norm_num) rp22 rp23 h1 h2
  have hx9 : (1247257/524288) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (1252327/524288) := imul_nn (1247257/524288) (1252327/524288) hT hL9 (by norm_num)
  have hd9 := dtrig _ (2441/1024) (2535/524288) (by norm_num) hx9
  have hc9 : (-3648353663/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-903769507/1250000000) := cos_encl2 _ (2441/1024) (isub (-3648353663/5000000000) (-903769507/1250000000) (imul_py (-226983567/312500000) (-3631694619/5000000000) pt21.1 hd9.1 (by norm_num)) (imul_px (-16616591/5000000000) (16616591/5000000000) pt21.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9 : (3419038653/5000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (6908397317/10000000000) := sin_encl2 _ (2441/1024) (iadd (3419038653/5000000000) (6908397317/10000000000) (imul_nn (6873197139/10000000000) (1718319371/2500000000) pt21.2 hd9.1 (by norm_num)) (imul_nx (-35119833/10000000000) (35119833/10000000000) pt21.1 hd9.2 (by norm_num)) (by norm_num))
  have hr9 : (-304029617/1250000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-1194727073/5000000000) := imul_px (-304029617/1250000000) (-1194727073/5000000000) hp9 hc9 (by norm_num)
  have hi9 : (282484777/1250000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (575700051/2500000000) := imul_nn (282484777/1250000000) (575700051/2500000000) hp9 hs9 (by norm_num)
  have hS9 : (431614221/500000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (4467559989/5000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (7854993903/2500000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (15855177959/5000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2628957/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (331589/1048576) := rpow_mid 10 (by norm_num) rp25 rp26 h1 h2
  have hx10 : (653507/262144) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (656189/262144) := imul_nn (653507/262144) (656189/262144) hT hL10 (by norm_num)
  have hd10 := dtrig _ (1279/512) (1341/262144) (by norm_num) hx10
  have hc10 : (-8030426857/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (-7968932419/10000000000) := cos_encl2 _ (1279/512) (isub (-8030426857/10000000000) (-7968932419/10000000000) (imul_py (-3999865987/5000000000) (-3999813651/5000000000) pt24.1 hd10.1 (by norm_num)) (imul_px (-30694883/10000000000) (30694883/10000000000) pt24.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10 : (297967807/500000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (1208256011/2000000000) := sin_encl2 _ (1279/512) (iadd (297967807/500000000) (1208256011/2000000000) (imul_nn (3000139421/5000000000) (6000357353/10000000000) pt24.2 hd10.1 (by norm_num)) (imul_nx (-20461351/5000000000) (20461351/5000000000) pt24.1 hd10.2 (by norm_num)) (by norm_num))
  have hr10 : (-20315561/80000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (-2497432311/10000000000) := imul_px (-20315561/80000000) (-2497432311/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (37352779/200000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (238802673/1250000000) := imul_nn (37352779/200000000) (238802673/1250000000) hp10 hs10 (by norm_num)
  have hS10 : (1218567859/2000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (6437687667/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (16643807281/5000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (16810388651/5000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (2505679/8388608) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (5058523/16777216) := rpow_mid 11 (by norm_num) rp28 rp29 h1 h2
  have hx11 : (1361235/524288) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (1366701/524288) := imul_nn (1361235/524288) (1366701/524288) hT hL11 (by norm_num)
  have hd11 := dtrig _ (333/128) (2733/524288) (by norm_num) hx11
  have hc11 : (-4301866963/5000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-4275006551/5000000000) := cos_encl2 _ (333/128) (isub (-4301866963/5000000000) (-4275006551/5000000000) (imul_py (-428846589/500000000) (-536050953/625000000) pt27.1 hd11.1 (by norm_num)) (imul_px (-13401073/5000000000) (13401073/5000000000) pt27.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11 : (1019367799/2000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (5186328237/10000000000) := sin_encl2 _ (333/128) (iadd (1019367799/2000000000) (5186328237/10000000000) (imul_nn (5141548687/10000000000) (1028323709/2000000000) pt27.2 hd11.1 (by norm_num)) (imul_nx (-11177423/2500000000) (11177423/2500000000) pt27.1 hd11.2 (by norm_num)) (by norm_num))
  have hr11 : (-1297062217/5000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-1276945369/5000000000) := imul_px (-1297062217/5000000000) (-1276945369/5000000000) hp11 hc11 (by norm_num)
  have hi11 : (304485379/2000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (1563737433/10000000000) := imul_nn (304485379/2000000000) (1563737433/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (3498714861/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (3883796929/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (34810041457/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (7036902947/2000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (4796379/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (151349/524288) := rpow_mid 12 (by norm_num) rp31 rp32 h1 h2
  have hx12 : (2820917/1048576) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (2832587/1048576) := imul_nn (2820917/1048576) (2832587/1048576) hT hL12 (by norm_num)
  have hd12 := dtrig _ (5521/2048) (5835/1048576) (by norm_num) hx12
  have hc12 : (-113083607/125000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-8998562037/10000000000) := cos_encl2 _ (5521/2048) (isub (-113083607/125000000) (-8998562037/10000000000) (imul_py (-2255673787/2500000000) (-9022555449/10000000000) pt30.1 hd12.1 (by norm_num)) (imul_px (-5998353/2500000000) (5998353/2500000000) pt30.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12 : (4261449719/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (1090483369/2500000000) := sin_encl2 _ (5521/2048) (iadd (4261449719/10000000000) (1090483369/2500000000) (imul_nn (2155829109/5000000000) (4311724977/10000000000) pt30.2 hd12.1 (by norm_num)) (imul_nx (-50208499/10000000000) (50208499/10000000000) pt30.1 hd12.2 (by norm_num)) (by norm_num))
  have hr12 : (-2611555609/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-40196361/156250000) := imul_px (-2611555609/10000000000) (-40196361/156250000) hp12 hc12 (by norm_num)
  have hi12 : (609145401/5000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (1259182491/10000000000) := imul_nn (609145401/5000000000) (1259182491/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (221789813/2500000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (52449193/400000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (36028332259/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (18221848613/5000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (4606771/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (4653165/16777216) := rpow_mid 13 (by norm_num) rp34 rp35 h1 h2
  have hx13 : (2911947/1048576) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (2923829/1048576) := imul_nn (2911947/1048576) (2923829/1048576) hT hL13 (by norm_num)
  have hd13 := dtrig _ (5699/2048) (5941/1048576) (by norm_num) hx13
  have hc13 : (-9382815093/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-4671432843/5000000000) := cos_encl2 _ (5699/2048) (isub (-9382815093/10000000000) (-4671432843/5000000000) (imul_py (-936291553/1000000000) (-9362765249/10000000000) pt33.1 hd13.1 (by norm_num)) (imul_px (-19899563/10000000000) (19899563/10000000000) pt33.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13 : (864783247/2500000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (3565285787/10000000000) := sin_encl2 _ (5699/2048) (iadd (864783247/2500000000) (3565285787/10000000000) (imul_nn (8780453/25000000) (140489503/400000000) pt33.2 hd13.1 (by norm_num)) (imul_nx (-13262053/2500000000) (13262053/2500000000) pt33.1 hd13.2 (by norm_num)) (by norm_num))
  have hr13 : (-2602326083/10000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-1282705149/5000000000) := imul_px (-2602326083/10000000000) (-1282705149/5000000000) hp13 hc13 (by norm_num)
  have hi13 : (189965171/2000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (494416447/5000000000) := imul_nn (189965171/2000000000) (494416447/5000000000) hp13 hs13 (by norm_num)
  have hS13 : (-1715166831/10000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-1254180473/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (18489079057/5000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (935813253/250000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (4437911/16777216) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (2241951/8388608) := rpow_mid 14 (by norm_num) rp37 rp38 h1 h2
  have hx14 : (2996415/1048576) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (3008321/1048576) := imul_nn (2996415/1048576) (3008321/1048576) hT hL14 (by norm_num)
  have hd14 := dtrig _ (733/256) (5953/1048576) (by norm_num) hx14
  have hc14 : (-300962637/312500000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (-9599455083/10000000000) := cos_encl2 _ (733/256) (isub (-300962637/312500000) (-9599455083/10000000000) (imul_py (-9615207211/10000000000) (-300470383/312500000) pt36.1 hd14.1 (by norm_num)) (imul_px (-15597173/10000000000) (15597173/10000000000) pt36.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14 : (673173063/2500000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (700477971/2500000000) := sin_encl2 _ (733/256) (iadd (673173063/2500000000) (700477971/2500000000) (imul_nn (274727993/1000000000) (1373662103/5000000000) pt36.2 hd14.1 (by norm_num)) (imul_nx (-27293839/5000000000) (27293839/5000000000) pt36.1 hd14.2 (by norm_num)) (by norm_num))
  have hr14 : (-160871383/625000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (-1269624451/5000000000) := imul_px (-160871383/625000000) (-1269624451/5000000000) hp14 hc14 (by norm_num)
  have hi14 : (712271247/10000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (374421427/5000000000) := imul_nn (712271247/10000000000) (374421427/5000000000) hp14 hs14 (by norm_num)
  have hS14 : (-4289108959/10000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-6069487/16000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (37690429361/10000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (19090686487/5000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (2143137/8388608) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (4331861/16777216) := rpow_mid 15 (by norm_num) rp40 rp41 h1 h2
  have hx15 : (384307/131072) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (385869/131072) := imul_nn (384307/131072) (385869/131072) hT hL15 (by norm_num)
  have hd15 := dtrig _ (6017/2048) (781/131072) (by norm_num) hx15
  have hc15 : (-1961097917/2000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (-1222652407/1250000000) := cos_encl2 _ (6017/2048) (isub (-1961097917/2000000000) (-1222652407/1250000000) (imul_py (-9793441349/10000000000) (-2448316873/2500000000) pt39.1 hd15.1 (by norm_num)) (imul_px (-3012059/2500000000) (3012059/2500000000) pt39.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15 : (1963614899/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (520090089/2500000000) := sin_encl2 _ (6017/2048) (iadd (1963614899/10000000000) (520090089/2500000000) (imul_nn (2021969679/10000000000) (252750697/1250000000) pt39.2 hd15.1 (by norm_num)) (imul_nx (-2917739/500000000) (2917739/500000000) pt39.1 hd15.2 (by norm_num)) (by norm_num))
  have hr15 : (-63294199/250000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (-624730971/2500000000) := imul_px (-63294199/250000000) (-624730971/2500000000) hp15 hc15 (by norm_num)
  have hi15 : (100333589/2000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (537147039/10000000000) := imul_nn (100333589/2000000000) (537147039/10000000000) hp15 hs15 (by norm_num)
  have hS15 : (-6820876919/10000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (-6292353259/10000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (19096048653/5000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (38718520013/10000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (4149121/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (2097153/8388608) := rpow_mid 16 (by norm_num) rp43 rp44 h1 h2
  have hx16 : (787007/262144) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (790209/262144) := imul_nn (787007/262144) (790209/262144) hT hL16 (by norm_num)
  have hd16 := dtrig _ (6161/2048) (1601/262144) (by norm_num) hx16
  have hc16 : (-4959707161/5000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (-9902996493/10000000000) := cos_encl2 _ (6161/2048) (isub (-4959707161/5000000000) (-9902996493/10000000000) (imul_py (-991129783/1000000000) (-1982222597/2000000000) pt42.1 hd16.1 (by norm_num)) (imul_px (-2029123/2500000000) (2029123/2500000000) pt42.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16 : (1268418939/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (694753433/5000000000) := sin_encl2 _ (6161/2048) (iadd (1268418939/10000000000) (694753433/5000000000) (imul_nn (1328950509/10000000000) (20765239/156250000) pt42.2 hd16.1 (by norm_num)) (imul_nx (-6053157/1000000000) (6053157/1000000000) pt42.1 hd16.2 (by norm_num)) (by norm_num))
  have hr16 : (-2479854763/10000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (-1224539599/5000000000) := imul_px (-2479854763/10000000000) (-1224539599/5000000000) hp16 hc16 (by norm_num)
  have hi16 : (156844367/5000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (347376883/10000000000) := imul_nn (156844367/5000000000) (347376883/10000000000) hp16 hs16 (by norm_num)
  have hS16 : (-4650365841/5000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (-8741432457/10000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (962644651/250000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (610404639/156250000) := SI_step 15 hI15 hi16 (by norm_num)
  have e1 := imul_nx (4336570007/10000000000) (4650365841/10000000000) hM hS16 (by norm_num)
  have e2 := imul_nn (20847273223/5000000000) (42468902759/10000000000) hT hI16 (by norm_num)
  have e3 := icmul (-2479854763/625000000) (-1224539599/312500000) (((16:ℕ)):ℝ) (by positivity) hr16 (by norm_num)
  have hPR : (1270688049/2000000000) ≤ PRe 16 σ t ∧ PRe 16 σ t ≤ (991750179/1250000000) := iadd (1270688049/2000000000) (991750179/1250000000) (iadd (46031116453/10000000000) (235596343/50000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-5055456303/5000000000) (-2366333083/2500000000) hT hS16 (by norm_num)
  have f2 := imul_py (-610404639/312500000) (-19102479793/10000000000) hM hI16 (by norm_num)
  have f3 := icmul (156844367/312500000) (347376883/625000000) (((16:ℕ)):ℝ) (by positivity) hi16 (by norm_num)
  have hPI : (3433537059/10000000000) ≤ PIm 16 σ t ∧ PIm 16 σ t ≤ (1262149093/2500000000) := isub (3433537059/10000000000) (1262149093/2500000000) (isub (8991567187/10000000000) (2516904029/2500000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (1270688049/2000000000)^2 ≤ PRe 16 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (3433537059/10000000000)^2 ≤ PIm 16 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 16 σ t (1/2) (129/256) (2783/2560) (2097153/8388608) (1270688049/2000000000) (3433537059/10000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp16.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx1 (σ t : ℝ) (h1 : (129/256) ≤ σ) (h2 : σ ≤ (65/128)) (h3 : (693/640) ≤ t) (h4 : t ≤ (2783/2560)) : ZC σ t := by
  refine ⟨14, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (693/640) ≤ t ∧ t ≤ (2783/2560) := ⟨h3, h4⟩
  have hM : (-127/256) ≤ σ - 1 ∧ σ - 1 ≤ (-63/128) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2949803/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (1478901/2097152) := rpow_mid 2 (by norm_num) rp45 rp46 h1 h2
  have hx2 : (786829/1048576) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (790131/1048576) := imul_nn (786829/1048576) (790131/1048576) hT hL2 (by norm_num)
  have hd2 := dtrig _ (385/512) (1651/1048576) (by norm_num) hx2
  have hc2 : (1823199359/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (7314316479/10000000000) := cos_encl2 _ (385/512) (isub (1823199359/2500000000) (7314316479/10000000000) (imul_nn (730355243/1000000000) (1460712297/2000000000) pt0.1 hd2.1 (by norm_num)) (imul_px (-5377497/5000000000) (5377497/5000000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (213098667/312500000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (3421082483/5000000000) := sin_encl2 _ (385/512) (iadd (213098667/312500000) (3421082483/5000000000) (imul_nn (6830656921/10000000000) (6830665389/10000000000) pt0.2 hd2.1 (by norm_num)) (imul_px (-11499577/10000000000) (11499577/10000000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (1025787151/2000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (1031603809/2000000000) := imul_nn (1025787151/2000000000) (1031603809/2000000000) hp2 hc2 (by norm_num)
  have hi2 : (2397915219/5000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (2412530091/5000000000) := imul_nn (2397915219/5000000000) (2412530091/5000000000) hp2 hs2 (by norm_num)
  have hS2 : (3025787151/2000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (3031603809/2000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (2397915219/5000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (2412530091/5000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9603547/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9644853/16777216) := rpow_mid 3 (by norm_num) rp47 rp48 h1 h2
  have hx3 : (1247257/1048576) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (1252327/1048576) := imul_nn (1247257/1048576) (1252327/1048576) hT hL3 (by norm_num)
  have hd3 := dtrig _ (2441/2048) (2535/1048576) (by norm_num) hx3
  have hc3 : (3676532113/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (930366181/2500000000) := cos_encl2 _ (2441/2048) (isub (3676532113/10000000000) (930366181/2500000000) (imul_nn (3698993013/10000000000) (231187739/625000000) pt3.1 hd3.1 (by norm_num)) (imul_px (-224609/100000000) (224609/100000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (1160218061/1250000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (11624571/12500000) := sin_encl2 _ (2441/2048) (iadd (1160218061/1250000000) (11624571/12500000) (imul_nn (2322671767/2500000000) (464535711/500000000) pt3.2 hd3.1 (by norm_num)) (imul_px (-447129/500000000) (447129/500000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (2104505833/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (133711771/625000000) := imul_nn (2104505833/10000000000) (133711771/625000000) hp3 hc3 (by norm_num)
  have hi3 : (2656509561/5000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (2673084223/5000000000) := imul_nn (2656509561/5000000000) (2673084223/5000000000) hp3 hs3 (by norm_num)
  have hS3 : (4308360397/2500000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (17297407381/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (252721239/250000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (2542807157/2500000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (2074561/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (8343307/16777216) := rpow_mid 4 (by norm_num) rp49 rp50 h1 h2
  have hx4 : (1573659/1048576) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1580261/1048576) := imul_nn (1573659/1048576) (1580261/1048576) hT hL4 (by norm_num)
  have hd4 := dtrig _ (385/256) (3301/1048576) (by norm_num) hx4
  have hc4 : (636988369/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (699812461/10000000000) := cos_encl2 _ (385/256) (isub (636988369/10000000000) (699812461/10000000000) (imul_nn (334199379/5000000000) (83550259/1250000000) pt6.1 hd4.1 (by norm_num)) (imul_px (-31410389/10000000000) (31410389/10000000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (9975483303/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (1247467639/1250000000) := sin_encl2 _ (385/256) (iadd (9975483303/10000000000) (1247467639/1250000000) (imul_nn (4988793743/5000000000) (9977636929/10000000000) pt6.2 hd4.1 (by norm_num)) (imul_px (-2104183/10000000000) (2104183/10000000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (78765823/2500000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (43502079/1250000000) := imul_nn (78765823/2500000000) (43502079/1250000000) hp4 hc4 (by norm_num)
  have hi4 : (61675157/125000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (2481461879/5000000000) := imul_nn (61675157/125000000) (2481461879/5000000000) hp4 hs4 (by norm_num)
  have hS4 : (219356311/125000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (17645424013/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (376071553/250000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (7567076193/5000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (7409247/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (7455979/16777216) := rpow_mid 5 (by norm_num) rp51 rp52 h1 h2
  have hx5 : (913599/524288) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (917313/524288) := imul_nn (913599/524288) (917313/524288) hT hL5 (by norm_num)
  have hd5 := dtrig _ (447/256) (1857/524288) (by norm_num) hx5
  have hc5 : (-444721689/2500000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-1709122513/10000000000) := cos_encl2 _ (447/256) (isub (-444721689/2500000000) (-1709122513/10000000000) (imul_py (-348802021/2000000000) (-435999791/2500000000) pt9.1 hd5.1 (by norm_num)) (imul_px (-34876651/10000000000) (34876651/10000000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (4920254079/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (9852924307/10000000000) := sin_encl2 _ (447/256) (iadd (4920254079/5000000000) (9852924307/10000000000) (imul_nn (9846685349/10000000000) (2461686779/2500000000) pt9.2 hd5.1 (by norm_num)) (imul_nx (-6177191/10000000000) (6177191/10000000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-790556807/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-150958429/2000000000) := imul_px (-790556807/10000000000) (-150958429/2000000000) hp5 hc5 (by norm_num)
  have hi5 : (1086454921/2500000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (875749549/2000000000) := imul_nn (1086454921/2500000000) (875749549/2000000000) hp5 hs5 (by norm_num)
  have hS5 : (16757948073/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (4222657967/2500000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (4847170451/2500000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (19512900131/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (3377029/8388608) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6801501/16777216) := rpow_mid 6 (by norm_num) rp53 rp54 h1 h2
  have hx6 : (2034087/1048576) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (2042457/1048576) := imul_nn (2034087/1048576) (2042457/1048576) hT hL6 (by norm_num)
  have hd6 := dtrig _ (3981/2048) (4185/1048576) (by norm_num) hx6
  have hc6 : (-1840875989/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-721478127/2000000000) := cos_encl2 _ (3981/2048) (isub (-1840875989/5000000000) (-721478127/2000000000) (imul_py (-3644585821/10000000000) (-455569599/1250000000) pt12.1 hd6.1 (by norm_num)) (imul_px (-37166157/10000000000) (37166157/10000000000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (9297575819/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (4663370999/5000000000) := sin_encl2 _ (3981/2048) (iadd (9297575819/10000000000) (4663370999/5000000000) (imul_nn (291003807/312500000) (9312195993/10000000000) pt12.2 hd6.1 (by norm_num)) (imul_nx (-2909201/2000000000) (2909201/2000000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-746293061/5000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-363059723/2500000000) := imul_px (-746293061/5000000000) (-363059723/2500000000) hp6 hc6 (by norm_num)
  have hi6 : (935738777/2500000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (3781071009/10000000000) := imul_nn (935738777/2500000000) (3781071009/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (15265361951/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (964899561/625000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (1445727307/625000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (1164698557/500000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (6245517/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (786647/2097152) := rpow_mid 7 (by norm_num) rp55 rp56 h1 h2
  have hx7 : (17261/8192) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (17331/8192) := imul_nn (17261/8192) (17331/8192) hT hL7 (by norm_num)
  have hd7 := dtrig _ (1081/512) (35/8192) (by norm_num) hx7
  have hc7 : (-5182554051/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-5109239919/10000000000) := cos_encl2 _ (1081/512) (isub (-5182554051/10000000000) (-5109239919/10000000000) (imul_py (-5145920469/10000000000) (-5145873501/10000000000) pt15.1 hd7.1 (by norm_num)) (imul_px (-18316791/5000000000) (18316791/5000000000) pt15.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (8552287431/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (429816859/500000000) := sin_encl2 _ (1081/512) (iadd (8552287431/10000000000) (429816859/500000000) (imul_nn (1071784147/1250000000) (1714870287/2000000000) pt15.2 hd7.1 (by norm_num)) (imul_nx (-4397149/2000000000) (4397149/2000000000) pt15.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-388797817/2000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-950987481/5000000000) := imul_px (-388797817/2000000000) (-950987481/5000000000) hp7 hc7 (by norm_num)
  have hi7 : (3183690103/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (3224507739/10000000000) := imul_nn (3183690103/10000000000) (3224507739/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (6660686433/5000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (6768209007/5000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (5263065403/2000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (26518478879/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (2918027/8388608) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (2941829/8388608) := rpow_mid 8 (by norm_num) rp57 rp58 h1 h2
  have hx8 : (2361021/1048576) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (2370883/1048576) := imul_nn (2361021/1048576) (2370883/1048576) hT hL8 (by norm_num)
  have hd8 := dtrig _ (4621/2048) (4931/1048576) (by norm_num) hx8
  have hc8 : (-6367399929/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-251781103/400000000) := cos_encl2 _ (4621/2048) (isub (-6367399929/10000000000) (-251781103/400000000) (imul_py (-3165499377/5000000000) (-5064743/8000000) pt18.1 hd8.1 (by norm_num)) (imul_px (-1456047/400000000) (1456047/400000000) pt18.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8 : (3855421819/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (1554094627/2000000000) := sin_encl2 _ (4621/2048) (iadd (3855421819/5000000000) (1554094627/2000000000) (imul_nn (7740615591/10000000000) (3870350591/5000000000) pt18.2 hd8.1 (by norm_num)) (imul_nx (-29771953/10000000000) (29771953/10000000000) pt18.1 hd8.2 (by norm_num)) (by norm_num))
  have hr8 : (-2233004781/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-437917743/2000000000) := imul_px (-2233004781/10000000000) (-437917743/2000000000) hp8 hc8 (by norm_num)
  have hi8 : (53645253/200000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (2725053217/10000000000) := imul_nn (53645253/200000000) (2725053217/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (2217673617/2000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (11346829299/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (5799517933/2000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (456930189/156250000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (687153/2097152) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (2772307/8388608) := rpow_mid 9 (by norm_num) rp59 rp60 h1 h2
  have hx9 : (1247257/524288) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (1252327/524288) := imul_nn (1247257/524288) (1252327/524288) hT hL9 (by norm_num)
  have hd9 := dtrig _ (2441/1024) (2535/524288) (by norm_num) hx9
  have hc9 : (-3648353663/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-903769507/1250000000) := cos_encl2 _ (2441/1024) (isub (-3648353663/5000000000) (-903769507/1250000000) (imul_py (-226983567/312500000) (-3631694619/5000000000) pt21.1 hd9.1 (by norm_num)) (imul_px (-16616591/5000000000) (16616591/5000000000) pt21.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9 : (3419038653/5000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (6908397317/10000000000) := sin_encl2 _ (2441/1024) (iadd (3419038653/5000000000) (6908397317/10000000000) (imul_nn (6873197139/10000000000) (1718319371/2500000000) pt21.2 hd9.1 (by norm_num)) (imul_nx (-35119833/10000000000) (35119833/10000000000) pt21.1 hd9.2 (by norm_num)) (by norm_num))
  have hr9 : (-1205725241/5000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-1184516769/5000000000) := imul_px (-1205725241/5000000000) (-1184516769/5000000000) hp9 hc9 (by norm_num)
  have hi9 : (1120282491/5000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (1141559973/5000000000) := imul_nn (1120282491/5000000000) (1141559973/5000000000) hp9 hs9 (by norm_num)
  have hS9 : (8676917603/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (8977795761/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (31238154647/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (15763326021/5000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (5210833/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (5257919/16777216) := rpow_mid 10 (by norm_num) rp61 rp62 h1 h2
  have hx10 : (653507/262144) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (656189/262144) := imul_nn (653507/262144) (656189/262144) hT hL10 (by norm_num)
  have hd10 := dtrig _ (1279/512) (1341/262144) (by norm_num) hx10
  have hc10 : (-8030426857/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (-7968932419/10000000000) := cos_encl2 _ (1279/512) (isub (-8030426857/10000000000) (-7968932419/10000000000) (imul_py (-3999865987/5000000000) (-3999813651/5000000000) pt24.1 hd10.1 (by norm_num)) (imul_px (-30694883/10000000000) (30694883/10000000000) pt24.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10 : (297967807/500000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (1208256011/2000000000) := sin_encl2 _ (1279/512) (iadd (297967807/500000000) (1208256011/2000000000) (imul_nn (3000139421/5000000000) (6000357353/10000000000) pt24.2 hd10.1 (by norm_num)) (imul_nx (-20461351/5000000000) (20461351/5000000000) pt24.1 hd10.2 (by norm_num)) (by norm_num))
  have hr10 : (-1258353411/5000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (-618767381/2500000000) := imul_px (-1258353411/5000000000) (-618767381/2500000000) hp10 hc10 (by norm_num)
  have hi10 : (1850915529/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (946657693/5000000000) := imul_nn (1850915529/10000000000) (946657693/5000000000) hp10 hs10 (by norm_num)
  have hS10 : (6160210781/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (6502726237/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (1034033443/312500000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (8354991857/2500000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1241159/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (5011363/16777216) := rpow_mid 11 (by norm_num) rp63 rp64 h1 h2
  have hx11 : (1361235/524288) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (1366701/524288) := imul_nn (1361235/524288) (1366701/524288) hT hL11 (by norm_num)
  have hd11 := dtrig _ (333/128) (2733/524288) (by norm_num) hx11
  have hc11 : (-4301866963/5000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-4275006551/5000000000) := cos_encl2 _ (333/128) (isub (-4301866963/5000000000) (-4275006551/5000000000) (imul_py (-428846589/500000000) (-536050953/625000000) pt27.1 hd11.1 (by norm_num)) (imul_px (-13401073/5000000000) (13401073/5000000000) pt27.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11 : (1019367799/2000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (5186328237/10000000000) := sin_encl2 _ (333/128) (iadd (1019367799/2000000000) (5186328237/10000000000) (imul_nn (5141548687/10000000000) (1028323709/2000000000) pt27.2 hd11.1 (by norm_num)) (imul_nx (-11177423/2500000000) (11177423/2500000000) pt27.1 hd11.2 (by norm_num)) (by norm_num))
  have hr11 : (-102797589/400000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-2530080249/10000000000) := imul_px (-102797589/400000000) (-2530080249/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (377058243/2500000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (1549158897/10000000000) := imul_nn (377058243/2500000000) (1549158897/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (224391941/625000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (993161497/2500000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (8649325787/2500000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (1398765053/400000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (4750047/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (149887/524288) := rpow_mid 12 (by norm_num) rp65 rp66 h1 h2
  have hx12 : (2820917/1048576) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (2832587/1048576) := imul_nn (2820917/1048576) (2832587/1048576) hT hL12 (by norm_num)
  have hd12 := dtrig _ (5521/2048) (5835/1048576) (by norm_num) hx12
  have hc12 : (-113083607/125000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-8998562037/10000000000) := cos_encl2 _ (5521/2048) (isub (-113083607/125000000) (-8998562037/10000000000) (imul_py (-2255673787/2500000000) (-9022555449/10000000000) pt30.1 hd12.1 (by norm_num)) (imul_px (-5998353/2500000000) (5998353/2500000000) pt30.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12 : (4261449719/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (1090483369/2500000000) := sin_encl2 _ (5521/2048) (iadd (4261449719/10000000000) (1090483369/2500000000) (imul_nn (2155829109/5000000000) (4311724977/10000000000) pt30.2 hd12.1 (by norm_num)) (imul_nx (-50208499/10000000000) (50208499/10000000000) pt30.1 hd12.2 (by norm_num)) (by norm_num))
  have hr12 : (-2586328523/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-2547716653/10000000000) := imul_px (-2586328523/10000000000) (-2547716653/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (301630593/2500000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (1247019049/10000000000) := imul_nn (301630593/2500000000) (1247019049/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (1003942533/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (284985867/2000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (447547819/125000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (18108072687/5000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (4560845/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (575847/2097152) := rpow_mid 13 (by norm_num) rp67 rp68 h1 h2
  have hx13 : (2911947/1048576) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (2923829/1048576) := imul_nn (2911947/1048576) (2923829/1048576) hT hL13 (by norm_num)
  have hd13 := dtrig _ (5699/2048) (5941/1048576) (by norm_num) hx13
  have hc13 : (-9382815093/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-4671432843/5000000000) := cos_encl2 _ (5699/2048) (isub (-9382815093/10000000000) (-4671432843/5000000000) (imul_py (-936291553/1000000000) (-9362765249/10000000000) pt33.1 hd13.1 (by norm_num)) (imul_px (-19899563/10000000000) (19899563/10000000000) pt33.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13 : (864783247/2500000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (3565285787/10000000000) := sin_encl2 _ (5699/2048) (iadd (864783247/2500000000) (3565285787/10000000000) (imul_nn (8780453/25000000) (140489503/400000000) pt33.2 hd13.1 (by norm_num)) (imul_nx (-13262053/2500000000) (13262053/2500000000) pt33.1 hd13.2 (by norm_num)) (by norm_num))
  have hr13 : (-2576382601/10000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-253983511/1000000000) := imul_px (-2576382601/10000000000) (-253983511/1000000000) hp13 hc13 (by norm_num)
  have hi13 : (470178407/5000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (978974879/10000000000) := imul_nn (470178407/5000000000) (978974879/10000000000) hp13 hs13 (by norm_num)
  have hS13 : (-393110017/2500000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-44596231/400000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (18372091167/5000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (37195120253/10000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (1098099/4194304) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (1109479/4194304) := rpow_mid 14 (by norm_num) rp69 rp70 h1 h2
  have hx14 : (2996415/1048576) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (3008321/1048576) := imul_nn (2996415/1048576) (3008321/1048576) hT hL14 (by norm_num)
  have hd14 := dtrig _ (733/256) (5953/1048576) (by norm_num) hx14
  have hc14 : (-300962637/312500000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (-9599455083/10000000000) := cos_encl2 _ (733/256) (isub (-300962637/312500000) (-9599455083/10000000000) (imul_py (-9615207211/10000000000) (-300470383/312500000) pt36.1 hd14.1 (by norm_num)) (imul_px (-15597173/10000000000) (15597173/10000000000) pt36.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14 : (673173063/2500000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (700477971/2500000000) := sin_encl2 _ (733/256) (iadd (673173063/2500000000) (700477971/2500000000) (imul_nn (274727993/1000000000) (1373662103/5000000000) pt36.2 hd14.1 (by norm_num)) (imul_nx (-27293839/5000000000) (27293839/5000000000) pt36.1 hd14.2 (by norm_num)) (by norm_num))
  have hr14 : (-2547544293/10000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (-314150811/1250000000) := imul_px (-2547544293/10000000000) (-314150811/1250000000) hp14 hc14 (by norm_num)
  have hi14 : (704966227/10000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (92645359/1250000000) := imul_nn (704966227/10000000000) (92645359/1250000000) hp14 hs14 (by norm_num)
  have hS14 : (-4119984361/10000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-3628112263/10000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (37449148561/10000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (60698053/16000000) := SI_step 13 hI13 hi14 (by norm_num)
  have e1 := imul_nx (111606969/625000000) (510974623/2500000000) hM hS14 (by norm_num)
  have e2 := imul_nn (1267200193/312500000) (20620444519/5000000000) hT hI14 (by norm_num)
  have e3 := icmul (-17832810051/5000000000) (-2199055677/625000000) (((14:ℕ)):ℝ) (by positivity) hr14 (by norm_num)
  have hPR : (3335248789/5000000000) ≤ PRe 14 σ t ∧ PRe 14 σ t ≤ (4049948349/5000000000) := iadd (3335248789/5000000000) (4049948349/5000000000) (iadd (529201471/125000000) (4328478753/1000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-559859203/1250000000) (-3928565309/10000000000) hT hS14 (by norm_num)
  have f2 := imul_py (-18819952957/10000000000) (-18432002807/10000000000) hM hI14 (by norm_num)
  have f3 := icmul (4934763589/5000000000) (648517513/625000000) (((14:ℕ)):ℝ) (by positivity) hi14 (by norm_num)
  have hPI : (143073959/400000000) ≤ PIm 14 σ t ∧ PIm 14 σ t ≤ (502186047/1000000000) := isub (143073959/400000000) (502186047/1000000000) (isub (13953129183/10000000000) (58169483/39062500) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (3335248789/5000000000)^2 ≤ PRe 14 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (143073959/400000000)^2 ≤ PIm 14 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 14 σ t (129/256) (65/128) (2783/2560) (1109479/4194304) (3335248789/5000000000) (143073959/400000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp14.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx2 (σ t : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (129/256)) (h3 : (2783/2560) ≤ t) (h4 : t ≤ (1397/1280)) : ZC σ t := by
  refine ⟨17, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (2783/2560) ≤ t ∧ t ≤ (1397/1280) := ⟨h3, h4⟩
  have hM : (-1/2) ≤ σ - 1 ∧ σ - 1 ≤ (-127/256) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11831203/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5931643/8388608) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2 : (394925/524288) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (396627/524288) := imul_nn (394925/524288) (396627/524288) hT hL2 (by norm_num)
  have hd2 := dtrig _ (773/1024) (851/524288) (by norm_num) hx2
  have hc2 : (1818096739/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (3647320179/5000000000) := cos_encl2 _ (773/1024) (isub (1818096739/2500000000) (3647320179/5000000000) (imul_nn (7283508859/10000000000) (1456703691/2000000000) pt71.1 hd2.1 (by norm_num)) (imul_px (-11121903/10000000000) (11121903/10000000000) pt71.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (6840201899/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (6863855467/10000000000) := sin_encl2 _ (773/1024) (iadd (6840201899/10000000000) (6863855467/10000000000) (imul_nn (6852024169/10000000000) (6852033197/10000000000) pt71.2 hd2.1 (by norm_num)) (imul_px (-1182227/1000000000) (1182227/1000000000) pt71.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (5128448389/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (8059517/15625000) := imul_nn (5128448389/10000000000) (8059517/15625000) hp2 hc2 (by norm_num)
  have hi2 : (2411836899/5000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (4853479891/10000000000) := imul_nn (2411836899/5000000000) (4853479891/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (15128448389/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (23684517/15625000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (2411836899/5000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (4853479891/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (602803/1048576) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9686333/16777216) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3 : (626163/524288) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (628749/524288) := imul_nn (626163/524288) (628749/524288) hT hL3 (by norm_num)
  have hd3 := dtrig _ (2451/2048) (1293/524288) (by norm_num) hx3
  have hc3 : (1815313467/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (183827607/500000000) := cos_encl2 _ (2451/2048) (isub (1815313467/5000000000) (183827607/500000000) (imul_nn (3653583981/10000000000) (3653595093/10000000000) pt72.1 hd3.1 (by norm_num)) (imul_px (-22957047/10000000000) (22957047/10000000000) pt72.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (2324906531/2500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (116470943/125000000) := sin_encl2 _ (2451/2048) (iadd (2324906531/2500000000) (116470943/125000000) (imul_nn (9308636627/10000000000) (9308664937/10000000000) pt72.2 hd3.1 (by norm_num)) (imul_px (-9010503/10000000000) (9010503/10000000000) pt72.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (1043583301/5000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (530664747/2500000000) := imul_nn (1043583301/5000000000) (530664747/2500000000) hp3 hc3 (by norm_num)
  have hi3 : (5346148039/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (2689781997/5000000000) := imul_nn (5346148039/10000000000) (2689781997/5000000000) hp3 hs3 (by norm_num)
  have hS3 : (17215614991/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (4320187467/2500000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (10169821837/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (2046608777/2000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (4171651/8388608) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (4194305/8388608) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4 : (395065/262144) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (396743/262144) := imul_nn (395065/262144) (396743/262144) hT hL4 (by norm_num)
  have hd4 := dtrig _ (3093/2048) (839/262144) (by norm_num) hx4
  have hc4 : (573104649/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (127400219/2000000000) := cos_encl2 _ (3093/2048) (isub (573104649/10000000000) (127400219/2000000000) (imul_nn (302525661/5000000000) (302527211/5000000000) pt73.1 hd4.1 (by norm_num)) (imul_px (-31946673/10000000000) (31946673/10000000000) pt73.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (9979691053/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (998361517/1000000000) := sin_encl2 _ (3093/2048) (iadd (9979691053/10000000000) (998361517/1000000000) (imul_nn (9981627549/10000000000) (4990839337/5000000000) pt73.2 hd4.1 (by norm_num)) (imul_px (-121031/625000000) (121031/625000000) pt73.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (57000937/2000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (19906289/625000000) := imul_nn (57000937/2000000000) (19906289/625000000) hp4 hc4 (by norm_num)
  have hi4 : (4962895889/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (623976097/1250000000) := imul_nn (4962895889/10000000000) (623976097/1250000000) hp4 hs4 (by norm_num)
  have hS4 : (4375154919/2500000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (4399812623/2500000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (7566358863/5000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (15224852661/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (3727987/8388608) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3751501/8388608) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5 : (1834283/1048576) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1841877/1048576) := imul_nn (1834283/1048576) (1841877/1048576) hT hL5 (by norm_num)
  have hd5 := dtrig _ (1795/1024) (3797/1048576) (by norm_num) hx5
  have hc5 : (-1846892647/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-443914159/2500000000) := cos_encl2 _ (1795/1024) (isub (-1846892647/10000000000) (-443914159/2500000000) (imul_py (-90564029/500000000) (-1811268703/10000000000) pt74.1 hd5.1 (by norm_num)) (imul_px (-35612067/10000000000) (35612067/10000000000) pt74.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (4913985943/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (9841154027/10000000000) := sin_encl2 _ (1795/1024) (iadd (4913985943/5000000000) (9841154027/10000000000) (imul_nn (9834530717/10000000000) (2458648799/2500000000) pt74.2 hd5.1 (by norm_num)) (imul_nx (-6558831/10000000000) (6558831/10000000000) pt74.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-412977911/5000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-98640097/1250000000) := imul_px (-412977911/5000000000) (-98640097/1250000000) hp5 hc5 (by norm_num)
  have hi5 : (873531137/2000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (68767181/156250000) := imul_nn (873531137/2000000000) (68767181/156250000) hp5 hs5 (by norm_num)
  have hS5 : (8337331927/5000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (4202532429/2500000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (19500373411/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (3925190449/2000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (850187/2097152) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (856159/2097152) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6 : (1021199/524288) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (1025265/524288) := imul_nn (1021199/524288) (1025265/524288) hT hL6 (by norm_num)
  have hd6 := dtrig _ (3997/2048) (2033/524288) (by norm_num) hx6
  have hc6 : (-187661161/500000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-460149951/1250000000) := cos_encl2 _ (3997/2048) (isub (-187661161/500000000) (-460149951/1250000000) (imul_py (-929306347/2500000000) (-5808121/15625000) pt75.1 hd6.1 (by norm_num)) (imul_px (-4499729/1250000000) (4499729/1250000000) pt75.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (1853790983/2000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (4648926417/5000000000) := sin_encl2 _ (3997/2048) (iadd (1853790983/2000000000) (4648926417/5000000000) (imul_nn (9283368977/10000000000) (2320859693/2500000000) pt75.2 hd6.1 (by norm_num)) (imul_nx (-7207031/5000000000) (7207031/5000000000) pt75.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-1532247467/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-1492361093/10000000000) := imul_px (-1532247467/10000000000) (-1492361093/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (1878820651/5000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (3795833771/10000000000) := imul_nn (1878820651/5000000000) (3795833771/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (15142416387/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (15317768623/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (23258014713/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (731930813/312500000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (6293171/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (3170597/8388608) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7 : (2218175/1048576) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (2227009/1048576) := imul_nn (2218175/1048576) (2227009/1048576) hT hL7 (by norm_num)
  have hd7 := dtrig _ (4341/2048) (4417/1048576) (by norm_num) hx7
  have hc7 : (-656606679/1250000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-103618653/200000000) := cos_encl2 _ (4341/2048) (isub (-656606679/1250000000) (-103618653/200000000) (imul_py (-652114523/1250000000) (-2608434949/5000000000) pt76.1 hd7.1 (by norm_num)) (imul_px (-1123039/312500000) (1123039/312500000) pt76.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (1701858009/2000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (8553316999/10000000000) := sin_encl2 _ (4341/2048) (iadd (1701858009/2000000000) (8553316999/10000000000) (imul_nn (2132816419/2500000000) (1066417671/1250000000) pt76.2 hd7.1 (by norm_num)) (imul_nx (-21975631/10000000000) (21975631/10000000000) pt76.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-198539273/1000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-485844837/2500000000) := imul_px (-198539273/1000000000) (-485844837/2500000000) hp7 hc7 (by norm_num)
  have hi7 : (3191853603/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (1616425587/5000000000) := imul_nn (3191853603/10000000000) (1616425587/5000000000) hp7 hs7 (by norm_num)
  have hS7 : (13157023657/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (534975571/400000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (6612467079/2500000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (2665463719/1000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5883653/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (1482911/4194304) := rpow_mid 8 (by norm_num) rp19 rp20 h1 h2
  have hx8 : (1185195/524288) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (1189973/524288) := imul_nn (1185195/524288) (1189973/524288) hT hL8 (by norm_num)
  have hd8 := dtrig _ (4639/2048) (2389/524288) (by norm_num) hx8
  have hc8 : (-402112729/625000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-6363703623/10000000000) := cos_encl2 _ (4639/2048) (isub (-402112729/625000000) (-6363703623/10000000000) (imul_py (-6398786859/10000000000) (-1599680107/2500000000) pt77.1 hd8.1 (by norm_num)) (imul_px (-7003361/2000000000) (7003361/2000000000) pt77.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8 : (765552253/1000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (7713916451/10000000000) := sin_encl2 _ (4639/2048) (iadd (765552253/1000000000) (7713916451/10000000000) (imul_nn (19211699/25000000) (7684759381/10000000000) pt77.2 hd8.1 (by norm_num)) (imul_nx (-2915707/1000000000) (2915707/1000000000) pt77.1 hd8.2 (by norm_num)) (by norm_num))
  have hr8 : (-113734701/500000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-1115853307/5000000000) := imul_px (-113734701/500000000) (-1115853307/5000000000) hp8 hc8 (by norm_num)
  have hi8 : (1342369261/5000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (2727282419/10000000000) := imul_nn (1342369261/5000000000) (2727282419/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (10882329637/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (11142682661/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (14567303419/5000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (29381919609/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (5544609/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (699051/2097152) := rpow_mid 9 (by norm_num) rp22 rp23 h1 h2
  have hx9 : (2504653/1048576) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (2514995/1048576) := imul_nn (2504653/1048576) (2514995/1048576) hT hL9 (by norm_num)
  have hd9 := dtrig _ (2451/1024) (5171/1048576) (by norm_num) hx9
  have hc9 : (-1472758479/2000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-7296615633/10000000000) := cos_encl2 _ (2451/1024) (isub (-1472758479/2000000000) (-7296615633/10000000000) (imul_py (-7330248581/10000000000) (-7330159447/10000000000) pt78.1 hd9.1 (by norm_num)) (imul_px (-16771907/5000000000) (16771907/5000000000) pt78.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9 : (6765787041/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (341908363/500000000) := sin_encl2 _ (2451/1024) (iadd (6765787041/10000000000) (341908363/500000000) (imul_nn (1360387159/2000000000) (3401009253/5000000000) pt78.2 hd9.1 (by norm_num)) (imul_nx (-18074377/5000000000) (18074377/5000000000) pt78.1 hd9.2 (by norm_num)) (by norm_num))
  have hr9 : (-613649659/2500000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-2411418003/10000000000) := imul_px (-613649659/2500000000) (-2411418003/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (139749213/625000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (1139695087/5000000000) := imul_nn (139749213/625000000) (1139695087/5000000000) hp9 hs9 (by norm_num)
  have hS9 : (8427731001/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (4365632329/5000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (15685297123/5000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (31661309783/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2628957/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (331589/1048576) := rpow_mid 10 (by norm_num) rp25 rp26 h1 h2
  have hx10 : (2624755/1048576) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (2635533/1048576) := imul_nn (2624755/1048576) (2635533/1048576) hT hL10 (by norm_num)
  have hd10 := dtrig _ (5137/2048) (5389/1048576) (by norm_num) hx10
  have hc10 : (-40456261/50000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (-8030316233/10000000000) := cos_encl2 _ (5137/2048) (isub (-40456261/50000000) (-8030316233/10000000000) (imul_py (-1612167489/2000000000) (-2015182747/2500000000) pt79.1 hd10.1 (by norm_num)) (imul_px (-6082951/2000000000) (6082951/2000000000) pt79.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10 : (2938254607/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (2979721159/5000000000) := sin_encl2 _ (5137/2048) (iadd (2938254607/5000000000) (2979721159/5000000000) (imul_nn (5917936687/10000000000) (1183602969/2000000000) pt79.2 hd10.1 (by norm_num)) (imul_nx (-41427473/10000000000) (41427473/10000000000) pt79.1 hd10.2 (by norm_num)) (by norm_num))
  have hr10 : (-639669949/2500000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (-1258334879/5000000000) := imul_px (-639669949/2500000000) (-1258334879/5000000000) hp10 hc10 (by norm_num)
  have hi10 : (1841675047/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (1884542007/10000000000) := imul_nn (1841675047/10000000000) (1884542007/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (1173810241/2000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (62145949/100000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (33212269293/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (3354585179/1000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (2505679/8388608) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (5058523/16777216) := rpow_mid 11 (by norm_num) rp28 rp29 h1 h2
  have hx11 : (1366585/524288) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (1372103/524288) := imul_nn (1366585/524288) (1372103/524288) hT hL11 (by norm_num)
  have hd11 := dtrig _ (5349/2048) (2759/524288) (by norm_num) hx11
  have hc11 : (-4327897267/5000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-34409957/40000000) := cos_encl2 _ (5349/2048) (isub (-4327897267/5000000000) (-34409957/40000000) (imul_py (-4314600817/5000000000) (-172581643/200000000) pt80.1 hd11.1 (by norm_num)) (imul_px (-265929/100000000) (265929/100000000) pt80.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11 : (2503961333/5000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (2549406413/5000000000) := sin_encl2 _ (5349/2048) (iadd (2503961333/5000000000) (2549406413/5000000000) (imul_nn (126333319/250000000) (1263350683/2500000000) pt80.2 hd11.1 (by norm_num)) (imul_nx (-22705047/5000000000) (22705047/5000000000) pt80.1 hd11.2 (by norm_num)) (by norm_num))
  have hr11 : (-326227663/1250000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-20556523/80000000) := imul_px (-326227663/1250000000) (-20556523/80000000) hp11 hc11 (by norm_num)
  have hi11 : (1495867569/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (1537350533/10000000000) := imul_nn (1495867569/10000000000) (1537350533/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (3259229901/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (145801181/400000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (17354068431/5000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (35083202323/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (4796379/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (151349/524288) := rpow_mid 12 (by norm_num) rp31 rp32 h1 h2
  have hx12 : (2832249/1048576) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (2843783/1048576) := imul_nn (2832249/1048576) (2843783/1048576) hT hL12 (by norm_num)
  have hd12 := dtrig _ (5543/2048) (5767/1048576) (by norm_num) hx12
  have hc12 : (-909167041/1000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-4522587253/5000000000) := cos_encl2 _ (5543/2048) (isub (-909167041/1000000000) (-4522587253/5000000000) (imul_py (-1813698207/2000000000) (-9068353881/10000000000) pt81.1 hd12.1 (by norm_num)) (imul_px (-37087/16000000) (37087/16000000) pt81.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12 : (832923119/2000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (2132214917/5000000000) := sin_encl2 _ (5543/2048) (iadd (832923119/2000000000) (2132214917/5000000000) (imul_nn (4214490843/10000000000) (2107277293/5000000000) pt81.2 hd12.1 (by norm_num)) (imul_nx (-3117203/625000000) (3117203/625000000) pt81.1 hd12.2 (by norm_num)) (by norm_num))
  have hr12 : (-1312270379/5000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-1292946489/5000000000) := imul_px (-1312270379/5000000000) (-1292946489/5000000000) hp12 hc12 (by norm_num)
  have hi12 : (297651809/2500000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (1231035597/10000000000) := imul_nn (297651809/2500000000) (1231035597/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (634689143/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (1059136547/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (17949372049/5000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (226963987/62500000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (4606771/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (4653165/16777216) := rpow_mid 13 (by norm_num) rp34 rp35 h1 h2
  have hx13 : (730957/262144) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (733875/262144) := imul_nn (730957/262144) (733875/262144) hT hL13 (by norm_num)
  have hd13 := dtrig _ (2861/1024) (1459/262144) (by norm_num) hx13
  have hc13 : (-1884145951/2000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-9382661307/10000000000) := cos_encl2 _ (2861/1024) (isub (-1884145951/2000000000) (-9382661307/10000000000) (imul_py (-470088417/500000000) (-4700811361/5000000000) pt82.1 hd13.1 (by norm_num)) (imul_px (-3792283/2000000000) (3792283/2000000000) pt82.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13 : (419311089/1250000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (172959763/500000000) := sin_encl2 _ (2861/1024) (iadd (419311089/1250000000) (172959763/500000000) (imul_nn (1703407801/5000000000) (340686837/1000000000) pt82.2 hd13.1 (by norm_num)) (imul_nx (-5232689/1000000000) (5232689/1000000000) pt82.1 hd13.2 (by norm_num)) (by norm_num))
  have hr13 : (-653210431/2500000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-322042197/1250000000) := imul_px (-653210431/2500000000) (-322042197/1250000000) hp13 hc13 (by norm_num)
  have hi13 : (921092111/10000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (47970433/500000000) := imul_nn (921092111/10000000000) (47970433/500000000) hp13 hs13 (by norm_num)
  have hS13 : (-1978152581/10000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-1517201029/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (36819836209/10000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (1863682329/500000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (4437911/16777216) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (2241951/8388608) := rpow_mid 14 (by norm_num) rp37 rp38 h1 h2
  have hx14 : (3008091/1048576) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (3020197/1048576) := imul_nn (3008091/1048576) (3020197/1048576) hT hL14 (by norm_num)
  have hd14 := dtrig _ (5887/2048) (6053/1048576) (by norm_num) hx14
  have hc14 : (-2415172201/2500000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (-12037573/12500000) := cos_encl2 _ (5887/2048) (isub (-2415172201/2500000000) (-12037573/12500000) (imul_py (-2411363489/2500000000) (-150707707/156250000) pt83.1 hd14.1 (by norm_num)) (imul_px (-476089/312500000) (476089/312500000) pt83.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14 : (2583446711/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (2694849201/10000000000) := sin_encl2 _ (5887/2048) (iadd (2583446711/10000000000) (2694849201/10000000000) (imul_nn (2639125969/10000000000) (2639169943/10000000000) pt83.2 hd14.1 (by norm_num)) (imul_nx (-27839629/5000000000) (27839629/5000000000) pt83.1 hd14.2 (by norm_num)) (by norm_num))
  have hr14 : (-2581929079/10000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (-1273672047/5000000000) := imul_px (-2581929079/10000000000) (-1273672047/5000000000) hp14 hc14 (by norm_num)
  have hi14 : (170843401/2500000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (720229133/10000000000) := imul_nn (170843401/2500000000) (720229133/10000000000) hp14 hs14 (by norm_num)
  have hS14 : (-228004083/500000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-4064545123/10000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (37503209813/10000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (37993875713/10000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (2143137/8388608) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (4331861/16777216) := rpow_mid 15 (by norm_num) rp40 rp41 h1 h2
  have hx15 : (1543415/524288) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (1549577/524288) := imul_nn (1543415/524288) (1549577/524288) hT hL15 (by norm_num)
  have hd15 := dtrig _ (6041/2048) (3081/524288) (by norm_num) hx15
  have hc15 : (-9827670897/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (-4902543531/5000000000) := cos_encl2 _ (6041/2048) (isub (-9827670897/10000000000) (-4902543531/5000000000) (imul_py (-981646373/1000000000) (-9816294229/10000000000) pt84.1 hd15.1 (by norm_num)) (imul_px (-11207167/10000000000) (11207167/10000000000) pt84.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15 : (1849382689/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (982394663/5000000000) := sin_encl2 _ (6041/2048) (iadd (1849382689/10000000000) (982394663/5000000000) (imul_nn (953534771/5000000000) (1907102473/10000000000) pt84.2 hd15.1 (by norm_num)) (imul_nx (-57686853/10000000000) (57686853/10000000000) pt84.1 hd15.2 (by norm_num)) (by norm_num))
  have hr15 : (-2537495153/10000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (-100200867/400000000) := imul_px (-2537495153/10000000000) (-100200867/400000000) hp15 hc15 (by norm_num)
  have hi15 : (47248369/1000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (507306711/10000000000) := imul_nn (47248369/1000000000) (507306711/10000000000) hp15 hs15 (by norm_num)
  have hS15 : (-7097576813/10000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (-3284783399/5000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (37975693503/10000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (4812647803/1250000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (4149121/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (2097153/8388608) := rpow_mid 16 (by norm_num) rp43 rp44 h1 h2
  have hx16 : (3160427/1048576) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (3173013/1048576) := imul_nn (3160427/1048576) (3173013/1048576) hT hL16 (by norm_num)
  have hd16 := dtrig _ (6185/2048) (6293/1048576) (by norm_num) hx16
  have hc16 : (-4966734537/5000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (-9918733877/10000000000) := cos_encl2 _ (6185/2048) (isub (-4966734537/5000000000) (-9918733877/10000000000) (imul_py (-1240773857/1250000000) (-1985202419/2000000000) pt85.1 hd16.1 (by norm_num)) (imul_px (-3639109/5000000000) (3639109/5000000000) pt85.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16 : (288286269/2500000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (636155221/5000000000) := sin_encl2 _ (6185/2048) (iadd (288286269/2500000000) (636155221/5000000000) (imul_nn (606358419/5000000000) (30318467/250000000) pt85.2 hd16.1 (by norm_num)) (imul_nx (-29785881/5000000000) (29785881/5000000000) pt85.1 hd16.2 (by norm_num)) (by norm_num))
  have hr16 : (-2483368453/10000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (-2452971161/10000000000) := imul_px (-2483368453/10000000000) (-2452971161/10000000000) hp16 hc16 (by norm_num)
  have hi16 : (142590357/5000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (318077763/10000000000) := imul_nn (142590357/5000000000) (318077763/10000000000) hp16 hs16 (by norm_num)
  have hS16 : (-4790472633/5000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (-9022537959/10000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (38260874217/10000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (38819260187/10000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (4024285/16777216) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (4069075/16777216) := rpow_mid 17 (by norm_num) rp87 rp88 h1 h2
  have hx17 : (3229287/1048576) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (3242393/1048576) := imul_nn (3229287/1048576) (3242393/1048576) hT hL17 (by norm_num)
  have hd17 := dtrig _ (395/128) (6553/1048576) (by norm_num) hx17
  have hc17 : (-9987992851/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-9980845207/10000000000) := cos_encl2 _ (395/128) (isub (-9987992851/10000000000) (-9980845207/10000000000) (imul_py (-9984516517/10000000000) (-9984321541/10000000000) pt86.1 hd17.1 (by norm_num)) (imul_px (-1738167/5000000000) (1738167/5000000000) pt86.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17 : (246927941/5000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (309330889/5000000000) := sin_encl2 _ (395/128) (iadd (246927941/5000000000) (309330889/5000000000) (imul_nn (278126699/5000000000) (278132131/5000000000) pt86.2 hd17.1 (by norm_num)) (imul_nx (-15599379/2500000000) (15599379/2500000000) pt86.1 hd17.2 (by norm_num)) (by norm_num))
  have hr17 : (-2422445537/10000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-2394066193/10000000000) := imul_px (-2422445537/10000000000) (-2394066193/10000000000) hp17 hc17 (by norm_num)
  have hi17 : (118459273/10000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (150047611/10000000000) := imul_nn (118459273/10000000000) (150047611/10000000000) hp17 hs17 (by norm_num)
  have hS17 : (-12003390803/10000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (-1427075519/1250000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (3837933349/1000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (19484653899/5000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have e1 := imul_nx (2831852983/5000000000) (3000847701/5000000000) hM hS17 (by norm_num)
  have e2 := imul_nn (41722533243/10000000000) (42531346089/10000000000) hT hI17 (by norm_num)
  have e3 := icmul (-41181574129/10000000000) (-40699125281/10000000000) (((17:ℕ)):ℝ) (by positivity) hr17 (by norm_num)
  have hPR : (155116627/250000000) ≤ PRe 17 σ t ∧ PRe 17 σ t ≤ (783391621/1000000000) := iadd (155116627/250000000) (783391621/1000000000) (iadd (47386239209/10000000000) (48533041491/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-12793531/9765625) (-3102774351/2500000000) hT hS17 (by norm_num)
  have f2 := imul_py (-19484653899/10000000000) (-19039747473/10000000000) hM hI17 (by norm_num)
  have f3 := icmul (2013807641/10000000000) (2550809387/10000000000) (((17:ℕ)):ℝ) (by positivity) hi17 (by norm_num)
  have hPI : (1694181171/5000000000) ≤ PIm 17 σ t ∧ PIm 17 σ t ≤ (2529874427/5000000000) := isub (1694181171/5000000000) (2529874427/5000000000) (isub (5939171729/10000000000) (1414711299/2000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (155116627/250000000)^2 ≤ PRe 17 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (1694181171/5000000000)^2 ≤ PIm 17 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 17 σ t (1/2) (129/256) (1397/1280) (4069075/16777216) (155116627/250000000) (1694181171/5000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp17.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx3 (σ t : ℝ) (h1 : (129/256) ≤ σ) (h2 : σ ≤ (65/128)) (h3 : (2783/2560) ≤ t) (h4 : t ≤ (1397/1280)) : ZC σ t := by
  refine ⟨15, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (2783/2560) ≤ t ∧ t ≤ (1397/1280) := ⟨h3, h4⟩
  have hM : (-127/256) ≤ σ - 1 ∧ σ - 1 ≤ (-63/128) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2949803/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (1478901/2097152) := rpow_mid 2 (by norm_num) rp45 rp46 h1 h2
  have hx2 : (394925/524288) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (396627/524288) := imul_nn (394925/524288) (396627/524288) hT hL2 (by norm_num)
  have hd2 := dtrig _ (773/1024) (851/524288) (by norm_num) hx2
  have hc2 : (1818096739/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (3647320179/5000000000) := cos_encl2 _ (773/1024) (isub (1818096739/2500000000) (3647320179/5000000000) (imul_nn (7283508859/10000000000) (1456703691/2000000000) pt71.1 hd2.1 (by norm_num)) (imul_px (-11121903/10000000000) (11121903/10000000000) pt71.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (6840201899/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (6863855467/10000000000) := sin_encl2 _ (773/1024) (iadd (6840201899/10000000000) (6863855467/10000000000) (imul_nn (6852024169/10000000000) (6852033197/10000000000) pt71.2 hd2.1 (by norm_num)) (imul_px (-1182227/1000000000) (1182227/1000000000) pt71.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (5114581313/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (643017943/1250000000) := imul_nn (5114581313/10000000000) (643017943/1250000000) hp2 hc2 (by norm_num)
  have hi2 : (4810630817/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (2420178107/5000000000) := imul_nn (4810630817/10000000000) (2420178107/5000000000) hp2 hs2 (by norm_num)
  have hS2 : (15114581313/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (1893017943/1250000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (4810630817/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (2420178107/5000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9603547/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9644853/16777216) := rpow_mid 3 (by norm_num) rp47 rp48 h1 h2
  have hx3 : (626163/524288) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (628749/524288) := imul_nn (626163/524288) (628749/524288) hT hL3 (by norm_num)
  have hd3 := dtrig _ (2451/2048) (1293/524288) (by norm_num) hx3
  have hc3 : (1815313467/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (183827607/500000000) := cos_encl2 _ (2451/2048) (isub (1815313467/5000000000) (183827607/500000000) (imul_nn (3653583981/10000000000) (3653595093/10000000000) pt72.1 hd3.1 (by norm_num)) (imul_px (-22957047/10000000000) (22957047/10000000000) pt72.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (2324906531/2500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (116470943/125000000) := sin_encl2 _ (2451/2048) (iadd (2324906531/2500000000) (116470943/125000000) (imul_nn (9308636627/10000000000) (9308664937/10000000000) pt72.2 hd3.1 (by norm_num)) (imul_px (-9010503/10000000000) (9010503/10000000000) pt72.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (1039114487/5000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (1056784539/5000000000) := imul_nn (1039114487/5000000000) (1056784539/5000000000) hp3 hc3 (by norm_num)
  have hi3 : (5323254857/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (5356526967/10000000000) := imul_nn (5323254857/10000000000) (5356526967/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (17192810287/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (8628856311/5000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (5066942837/5000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (10196883181/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (2074561/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (8343307/16777216) := rpow_mid 4 (by norm_num) rp49 rp50 h1 h2
  have hx4 : (395065/262144) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (396743/262144) := imul_nn (395065/262144) (396743/262144) hT hL4 (by norm_num)
  have hd4 := dtrig _ (3093/2048) (839/262144) (by norm_num) hx4
  have hc4 : (573104649/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (127400219/2000000000) := cos_encl2 _ (3093/2048) (isub (573104649/10000000000) (127400219/2000000000) (imul_nn (302525661/5000000000) (302527211/5000000000) pt73.1 hd4.1 (by norm_num)) (imul_px (-31946673/10000000000) (31946673/10000000000) pt73.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (9979691053/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (998361517/1000000000) := sin_encl2 _ (3093/2048) (iadd (9979691053/10000000000) (998361517/1000000000) (imul_nn (9981627549/10000000000) (4990839337/5000000000) pt73.2 hd4.1 (by norm_num)) (imul_px (-121031/625000000) (121031/625000000) pt73.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (283465517/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (316780549/10000000000) := imul_nn (283465517/10000000000) (316780549/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (4936093771/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (4964850327/10000000000) := imul_nn (4936093771/10000000000) (4964850327/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (4369068951/2500000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (17574493171/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (3013995889/2000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (3790433377/2500000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (7409247/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (7455979/16777216) := rpow_mid 5 (by norm_num) rp51 rp52 h1 h2
  have hx5 : (1834283/1048576) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1841877/1048576) := imul_nn (1834283/1048576) (1841877/1048576) hT hL5 (by norm_num)
  have hd5 := dtrig _ (1795/1024) (3797/1048576) (by norm_num) hx5
  have hc5 : (-1846892647/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-443914159/2500000000) := cos_encl2 _ (1795/1024) (isub (-1846892647/10000000000) (-443914159/2500000000) (imul_py (-90564029/500000000) (-1811268703/10000000000) pt74.1 hd5.1 (by norm_num)) (imul_px (-35612067/10000000000) (35612067/10000000000) pt74.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (4913985943/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (9841154027/10000000000) := sin_encl2 _ (1795/1024) (iadd (4913985943/5000000000) (9841154027/10000000000) (imul_nn (9834530717/10000000000) (2458648799/2500000000) pt74.2 hd5.1 (by norm_num)) (imul_nx (-6558831/10000000000) (6558831/10000000000) pt74.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-820779371/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-49010957/625000000) := imul_px (-820779371/10000000000) (-49010957/625000000) hp5 hc5 (by norm_num)
  have hi5 : (2170141673/5000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (4373516903/10000000000) := imul_nn (2170141673/5000000000) (4373516903/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (16655496433/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (16790317859/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (19410262791/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (19535250411/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (3377029/8388608) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6801501/16777216) := rpow_mid 6 (by norm_num) rp53 rp54 h1 h2
  have hx6 : (1021199/524288) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (1025265/524288) := imul_nn (1021199/524288) (1025265/524288) hT hL6 (by norm_num)
  have hd6 := dtrig _ (3997/2048) (2033/524288) (by norm_num) hx6
  have hc6 : (-187661161/500000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-460149951/1250000000) := cos_encl2 _ (3997/2048) (isub (-187661161/500000000) (-460149951/1250000000) (imul_py (-929306347/2500000000) (-5808121/15625000) pt75.1 hd6.1 (by norm_num)) (imul_px (-4499729/1250000000) (4499729/1250000000) pt75.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (1853790983/2000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (4648926417/5000000000) := sin_encl2 _ (3997/2048) (iadd (1853790983/2000000000) (4648926417/5000000000) (imul_nn (9283368977/10000000000) (2320859693/2500000000) pt75.2 hd6.1 (by norm_num)) (imul_nx (-7207031/5000000000) (7207031/5000000000) pt75.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-1521560639/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-185244051/1250000000) := imul_px (-1521560639/10000000000) (-185244051/1250000000) hp6 hc6 (by norm_num)
  have hi6 : (3731433099/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (235584957/625000000) := imul_nn (3731433099/10000000000) (235584957/625000000) hp6 hs6 (by norm_num)
  have hS6 : (7566967897/5000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (15308365451/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (2314169589/1000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (23304609723/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (6245517/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (786647/2097152) := rpow_mid 7 (by norm_num) rp55 rp56 h1 h2
  have hx7 : (2218175/1048576) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (2227009/1048576) := imul_nn (2218175/1048576) (2227009/1048576) hT hL7 (by norm_num)
  have hd7 := dtrig _ (4341/2048) (4417/1048576) (by norm_num) hx7
  have hc7 : (-656606679/1250000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-103618653/200000000) := cos_encl2 _ (4341/2048) (isub (-656606679/1250000000) (-103618653/200000000) (imul_py (-652114523/1250000000) (-2608434949/5000000000) pt76.1 hd7.1 (by norm_num)) (imul_px (-1123039/312500000) (1123039/312500000) pt76.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (1701858009/2000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (8553316999/10000000000) := sin_encl2 _ (4341/2048) (iadd (1701858009/2000000000) (8553316999/10000000000) (imul_nn (2132816419/2500000000) (1066417671/1250000000) pt76.2 hd7.1 (by norm_num)) (imul_nx (-21975631/10000000000) (21975631/10000000000) pt76.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-12314741/62500000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-1928663429/10000000000) := imul_px (-12314741/62500000) (-1928663429/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (3167683817/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (3208370761/10000000000) := imul_nn (3167683817/10000000000) (3208370761/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (6581788617/5000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (6689851011/5000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (26309379707/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (6628245121/2500000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (2918027/8388608) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (2941829/8388608) := rpow_mid 8 (by norm_num) rp57 rp58 h1 h2
  have hx8 : (1185195/524288) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (1189973/524288) := imul_nn (1185195/524288) (1189973/524288) hT hL8 (by norm_num)
  have hd8 := dtrig _ (4639/2048) (2389/524288) (by norm_num) hx8
  have hc8 : (-402112729/625000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-6363703623/10000000000) := cos_encl2 _ (4639/2048) (isub (-402112729/625000000) (-6363703623/10000000000) (imul_py (-6398786859/10000000000) (-1599680107/2500000000) pt77.1 hd8.1 (by norm_num)) (imul_px (-7003361/2000000000) (7003361/2000000000) pt77.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8 : (765552253/1000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (7713916451/10000000000) := sin_encl2 _ (4639/2048) (iadd (765552253/1000000000) (7713916451/10000000000) (imul_nn (19211699/25000000) (7684759381/10000000000) pt77.2 hd8.1 (by norm_num)) (imul_nx (-2915707/1000000000) (2915707/1000000000) pt77.1 hd8.2 (by norm_num)) (by norm_num))
  have hr8 : (-2256292129/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-2213652013/10000000000) := imul_px (-2256292129/10000000000) (-2213652013/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (21304151/80000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (676304791/2500000000) := imul_nn (21304151/80000000) (676304791/2500000000) hp8 hs8 (by norm_num)
  have hS8 : (2181457021/2000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (11166050009/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (14486199291/5000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (913068739/312500000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (687153/2097152) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (2772307/8388608) := rpow_mid 9 (by norm_num) rp59 rp60 h1 h2
  have hx9 : (2504653/1048576) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (2514995/1048576) := imul_nn (2504653/1048576) (2514995/1048576) hT hL9 (by norm_num)
  have hd9 := dtrig _ (2451/1024) (5171/1048576) (by norm_num) hx9
  have hc9 : (-1472758479/2000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-7296615633/10000000000) := cos_encl2 _ (2451/1024) (isub (-1472758479/2000000000) (-7296615633/10000000000) (imul_py (-7330248581/10000000000) (-7330159447/10000000000) pt78.1 hd9.1 (by norm_num)) (imul_px (-16771907/5000000000) (16771907/5000000000) pt78.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9 : (6765787041/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (341908363/500000000) := sin_encl2 _ (2451/1024) (iadd (6765787041/10000000000) (341908363/500000000) (imul_nn (1360387159/2000000000) (3401009253/5000000000) pt78.2 hd9.1 (by norm_num)) (imul_nx (-18074377/5000000000) (18074377/5000000000) pt78.1 hd9.2 (by norm_num)) (by norm_num))
  have hr9 : (-1216810537/5000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-2390809689/10000000000) := imul_px (-1216810537/5000000000) (-2390809689/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (554219587/2500000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (2259909983/10000000000) := imul_nn (554219587/2500000000) (2259909983/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (8473664031/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (13711313/15625000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (3118927693/1000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (31478109631/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (5210833/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (5257919/16777216) := rpow_mid 10 (by norm_num) rp61 rp62 h1 h2
  have hx10 : (2624755/1048576) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (2635533/1048576) := imul_nn (2624755/1048576) (2635533/1048576) hT hL10 (by norm_num)
  have hd10 := dtrig _ (5137/2048) (5389/1048576) (by norm_num) hx10
  have hc10 : (-40456261/50000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (-8030316233/10000000000) := cos_encl2 _ (5137/2048) (isub (-40456261/50000000) (-8030316233/10000000000) (imul_py (-1612167489/2000000000) (-2015182747/2500000000) pt79.1 hd10.1 (by norm_num)) (imul_px (-6082951/2000000000) (6082951/2000000000) pt79.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10 : (2938254607/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (2979721159/5000000000) := sin_encl2 _ (5137/2048) (iadd (2938254607/5000000000) (2979721159/5000000000) (imul_nn (5917936687/10000000000) (1183602969/2000000000) pt79.2 hd10.1 (by norm_num)) (imul_nx (-41427473/10000000000) (41427473/10000000000) pt79.1 hd10.2 (by norm_num)) (by norm_num))
  have hr10 : (-507153853/2000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (-2494134713/10000000000) := imul_px (-507153853/2000000000) (-2494134713/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (912592057/5000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (373533547/2000000000) := imul_nn (912592057/5000000000) (373533547/2000000000) hp10 hs10 (by norm_num)
  have hS10 : (2968947383/5000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (6281105607/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (8253615261/2500000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (16672888683/5000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1241159/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (5011363/16777216) := rpow_mid 11 (by norm_num) rp63 rp64 h1 h2
  have hx11 : (1366585/524288) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (1372103/524288) := imul_nn (1366585/524288) (1372103/524288) hT hL11 (by norm_num)
  have hd11 := dtrig _ (5349/2048) (2759/524288) (by norm_num) hx11
  have hc11 : (-4327897267/5000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-34409957/40000000) := cos_encl2 _ (5349/2048) (isub (-4327897267/5000000000) (-34409957/40000000) (imul_py (-4314600817/5000000000) (-172581643/200000000) pt80.1 hd11.1 (by norm_num)) (imul_px (-265929/100000000) (265929/100000000) pt80.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11 : (2503961333/5000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (2549406413/5000000000) := sin_encl2 _ (5349/2048) (iadd (2503961333/5000000000) (2549406413/5000000000) (imul_nn (126333319/250000000) (1263350683/2500000000) pt80.2 hd11.1 (by norm_num)) (imul_nx (-22705047/5000000000) (22705047/5000000000) pt80.1 hd11.2 (by norm_num)) (by norm_num))
  have hr11 : (-517098051/2000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-636402187/2500000000) := imul_px (-517098051/2000000000) (-636402187/2500000000) hp11 hc11 (by norm_num)
  have hi11 : (92620079/625000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (1523017999/10000000000) := imul_nn (92620079/625000000) (1523017999/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (3352404511/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (3735496859/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (8624095577/2500000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (6973759073/2000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (4750047/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (149887/524288) := rpow_mid 12 (by norm_num) rp65 rp66 h1 h2
  have hx12 : (2832249/1048576) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (2843783/1048576) := imul_nn (2832249/1048576) (2843783/1048576) hT hL12 (by norm_num)
  have hd12 := dtrig _ (5543/2048) (5767/1048576) (by norm_num) hx12
  have hc12 : (-909167041/1000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-4522587253/5000000000) := cos_encl2 _ (5543/2048) (isub (-909167041/1000000000) (-4522587253/5000000000) (imul_py (-1813698207/2000000000) (-9068353881/10000000000) pt81.1 hd12.1 (by norm_num)) (imul_px (-37087/16000000) (37087/16000000) pt81.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12 : (832923119/2000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (2132214917/5000000000) := sin_encl2 _ (5543/2048) (iadd (832923119/2000000000) (2132214917/5000000000) (imul_nn (4214490843/10000000000) (2107277293/5000000000) pt81.2 hd12.1 (by norm_num)) (imul_nx (-3117203/625000000) (3117203/625000000) pt81.1 hd12.2 (by norm_num)) (by norm_num))
  have hr12 : (-1299594119/5000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-1280456901/5000000000) := imul_px (-1299594119/5000000000) (-1280456901/5000000000) hp12 hc12 (by norm_num)
  have hi12 : (73694139/625000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (76196503/625000000) := imul_nn (73694139/625000000) (76196503/625000000) hp12 hs12 (by norm_num)
  have hS12 : (753216273/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (1174583057/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (8918872133/2500000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (36087939413/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (4560845/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (575847/2097152) := rpow_mid 13 (by norm_num) rp67 rp68 h1 h2
  have hx13 : (730957/262144) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (733875/262144) := imul_nn (730957/262144) (733875/262144) hT hL13 (by norm_num)
  have hd13 := dtrig _ (2861/1024) (1459/262144) (by norm_num) hx13
  have hc13 : (-1884145951/2000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-9382661307/10000000000) := cos_encl2 _ (2861/1024) (isub (-1884145951/2000000000) (-9382661307/10000000000) (imul_py (-470088417/500000000) (-4700811361/5000000000) pt82.1 hd13.1 (by norm_num)) (imul_px (-3792283/2000000000) (3792283/2000000000) pt82.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13 : (419311089/1250000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (172959763/500000000) := sin_encl2 _ (2861/1024) (iadd (419311089/1250000000) (172959763/500000000) (imul_nn (1703407801/5000000000) (340686837/1000000000) pt82.2 hd13.1 (by norm_num)) (imul_nx (-5232689/1000000000) (5232689/1000000000) pt82.1 hd13.2 (by norm_num)) (by norm_num))
  have hr13 : (-40418647/156250000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-637663363/2500000000) := imul_px (-40418647/156250000) (-637663363/2500000000) hp13 hc13 (by norm_num)
  have hi13 : (227977381/2500000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (474921993/5000000000) := imul_nn (227977381/2500000000) (474921993/5000000000) hp13 hs13 (by norm_num)
  have hS13 : (-366715427/2000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-275214079/2000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (4573424757/1250000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (37037783399/10000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (1098099/4194304) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (1109479/4194304) := rpow_mid 14 (by norm_num) rp69 rp70 h1 h2
  have hx14 : (3008091/1048576) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (3020197/1048576) := imul_nn (3008091/1048576) (3020197/1048576) hT hL14 (by norm_num)
  have hd14 := dtrig _ (5887/2048) (6053/1048576) (by norm_num) hx14
  have hc14 : (-2415172201/2500000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (-12037573/12500000) := cos_encl2 _ (5887/2048) (isub (-2415172201/2500000000) (-12037573/12500000) (imul_py (-2411363489/2500000000) (-150707707/156250000) pt83.1 hd14.1 (by norm_num)) (imul_px (-476089/312500000) (476089/312500000) pt83.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14 : (2583446711/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (2694849201/10000000000) := sin_encl2 _ (5887/2048) (iadd (2583446711/10000000000) (2694849201/10000000000) (imul_nn (2639125969/10000000000) (2639169943/10000000000) pt83.2 hd14.1 (by norm_num)) (imul_nx (-27839629/5000000000) (27839629/5000000000) pt83.1 hd14.2 (by norm_num)) (by norm_num))
  have hr14 : (-638862333/2500000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (-2521218657/10000000000) := imul_px (-638862333/2500000000) (-2521218657/10000000000) hp14 hc14 (by norm_num)
  have hi14 : (338182479/5000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (712842607/10000000000) := imul_nn (338182479/5000000000) (712842607/10000000000) hp14 hs14 (by norm_num)
  have hS14 : (-4389026467/10000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-974322263/2500000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (18631881507/5000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (18875313003/5000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (4241171/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (4286279/16777216) := rpow_mid 15 (by norm_num) rp89 rp90 h1 h2
  have hx15 : (1543415/524288) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (1549577/524288) := imul_nn (1543415/524288) (1549577/524288) hT hL15 (by norm_num)
  have hd15 := dtrig _ (6041/2048) (3081/524288) (by norm_num) hx15
  have hc15 : (-9827670897/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (-4902543531/5000000000) := cos_encl2 _ (6041/2048) (isub (-9827670897/10000000000) (-4902543531/5000000000) (imul_py (-981646373/1000000000) (-9816294229/10000000000) pt84.1 hd15.1 (by norm_num)) (imul_px (-11207167/10000000000) (11207167/10000000000) pt84.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15 : (1849382689/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (982394663/5000000000) := sin_encl2 _ (6041/2048) (iadd (1849382689/10000000000) (982394663/5000000000) (imul_nn (953534771/5000000000) (1907102473/10000000000) pt84.2 hd15.1 (by norm_num)) (imul_nx (-57686853/10000000000) (57686853/10000000000) pt84.1 hd15.2 (by norm_num)) (by norm_num))
  have hr15 : (-502158873/2000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (-1239331093/5000000000) := imul_px (-502158873/2000000000) (-1239331093/5000000000) hp15 hc15 (by norm_num)
  have hi15 : (93502381/2000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (501968577/10000000000) := imul_nn (93502381/2000000000) (501968577/10000000000) hp15 hs15 (by norm_num)
  have hS15 : (-215619401/312500000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (-3187975619/5000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (37731274919/10000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (38252594583/10000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have e1 := imul_nx (3138163499/10000000000) (3422957991/10000000000) hM hS15 (by norm_num)
  have e2 := imul_nn (8203604539/2000000000) (41749120807/10000000000) hT hI15 (by norm_num)
  have e3 := icmul (-1506476619/400000000) (-3717993279/1000000000) (((15:ℕ)):ℝ) (by positivity) hr15 (by norm_num)
  have hPR : (6494270719/10000000000) ≤ PRe 15 σ t ∧ PRe 15 σ t ≤ (999018251/1250000000) := iadd (6494270719/10000000000) (999018251/1250000000) (iadd (22078093097/5000000000) (22586039399/5000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-376525379/500000000) (-1386271273/2000000000) hT hS15 (by norm_num)
  have f2 := imul_py (-9488436547/5000000000) (-9285430937/5000000000) hM hI15 (by norm_num)
  have f3 := icmul (280507143/400000000) (1505905731/2000000000) (((15:ℕ)):ℝ) (by positivity) hi15 (by norm_num)
  have hPI : (3510825639/10000000000) ≤ PIm 15 σ t ∧ PIm 15 σ t ≤ (2516419077/5000000000) := isub (3510825639/10000000000) (2516419077/5000000000) (isub (5520177147/5000000000) (12045516729/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (6494270719/10000000000)^2 ≤ PRe 15 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (3510825639/10000000000)^2 ≤ PIm 15 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 15 σ t (129/256) (65/128) (1397/1280) (4286279/16777216) (6494270719/10000000000) (3510825639/10000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp15.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx4 (σ t : ℝ) (h1 : (65/128) ≤ σ) (h2 : σ ≤ (131/256)) (h3 : (693/640) ≤ t) (h4 : t ≤ (2783/2560)) : ZC σ t := by
  refine ⟨13, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (693/640) ≤ t ∧ t ≤ (2783/2560) := ⟨h3, h4⟩
  have hM : (-63/128) ≤ σ - 1 ∧ σ - 1 ≤ (-125/256) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2941827/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11799217/16777216) := rpow_mid 2 (by norm_num) rp91 rp92 h1 h2
  have hx2 : (786829/1048576) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (790131/1048576) := imul_nn (786829/1048576) (790131/1048576) hT hL2 (by norm_num)
  have hd2 := dtrig _ (385/512) (1651/1048576) (by norm_num) hx2
  have hc2 : (1823199359/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (7314316479/10000000000) := cos_encl2 _ (385/512) (isub (1823199359/2500000000) (7314316479/10000000000) (imul_nn (730355243/1000000000) (1460712297/2000000000) pt0.1 hd2.1 (by norm_num)) (imul_px (-5377497/5000000000) (5377497/5000000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (213098667/312500000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (3421082483/5000000000) := sin_encl2 _ (385/512) (iadd (213098667/312500000) (3421082483/5000000000) (imul_nn (6830656921/10000000000) (6830665389/10000000000) pt0.2 hd2.1 (by norm_num)) (imul_px (-11499577/10000000000) (11499577/10000000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (2557533789/5000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (5144072017/10000000000) := imul_nn (2557533789/5000000000) (5144072017/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (4782862947/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (4812013459/10000000000) := imul_nn (4782862947/10000000000) (4812013459/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (7557533789/5000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (15144072017/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (4782862947/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (4812013459/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (4781211/8388608) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (300111/524288) := rpow_mid 3 (by norm_num) rp93 rp94 h1 h2
  have hx3 : (1247257/1048576) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (1252327/1048576) := imul_nn (1247257/1048576) (1252327/1048576) hT hL3 (by norm_num)
  have hd3 := dtrig _ (2441/2048) (2535/1048576) (by norm_num) hx3
  have hc3 : (3676532113/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (930366181/2500000000) := cos_encl2 _ (2441/2048) (isub (3676532113/10000000000) (930366181/2500000000) (imul_nn (3698993013/10000000000) (231187739/625000000) pt3.1 hd3.1 (by norm_num)) (imul_px (-224609/100000000) (224609/100000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (1160218061/1250000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (11624571/12500000) := sin_encl2 _ (2441/2048) (iadd (1160218061/1250000000) (11624571/12500000) (imul_nn (2322671767/2500000000) (464535711/500000000) pt3.2 hd3.1 (by norm_num)) (imul_px (-447129/500000000) (447129/500000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (2095493767/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (2130227089/10000000000) := imul_nn (2095493767/10000000000) (2130227089/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (5290267329/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (5323275189/10000000000) := imul_nn (5290267329/10000000000) (5323275189/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (3442112269/2000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (8637149553/5000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (2518282569/2500000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (1266911081/1250000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (2063357/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (8298249/16777216) := rpow_mid 4 (by norm_num) rp95 rp96 h1 h2
  have hx4 : (1573659/1048576) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1580261/1048576) := imul_nn (1573659/1048576) (1580261/1048576) hT hL4 (by norm_num)
  have hd4 := dtrig _ (385/256) (3301/1048576) (by norm_num) hx4
  have hc4 : (636988369/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (699812461/10000000000) := cos_encl2 _ (385/256) (isub (636988369/10000000000) (699812461/10000000000) (imul_nn (334199379/5000000000) (83550259/1250000000) pt6.1 hd4.1 (by norm_num)) (imul_px (-31410389/10000000000) (31410389/10000000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (9975483303/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (1247467639/1250000000) := sin_encl2 _ (385/256) (iadd (9975483303/10000000000) (1247467639/1250000000) (imul_nn (4988793743/5000000000) (9977636929/10000000000) pt6.2 hd4.1 (by norm_num)) (imul_px (-2104183/10000000000) (2104183/10000000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (156680871/5000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (34613717/1000000000) := imul_nn (156680871/5000000000) (34613717/1000000000) hp4 hc4 (by norm_num)
  have hi4 : (19169397/39062500) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (2468060753/5000000000) := imul_nn (19169397/39062500) (2468060753/5000000000) hp4 hs4 (by norm_num)
  have hS4 : (17523923087/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (4405109069/2500000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (3745123977/2500000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (7535705077/5000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (1840703/4194304) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (1852313/4194304) := rpow_mid 5 (by norm_num) rp97 rp98 h1 h2
  have hx5 : (913599/524288) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (917313/524288) := imul_nn (913599/524288) (917313/524288) hT hL5 (by norm_num)
  have hd5 := dtrig _ (447/256) (1857/524288) (by norm_num) hx5
  have hc5 : (-444721689/2500000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-1709122513/10000000000) := cos_encl2 _ (447/256) (isub (-444721689/2500000000) (-1709122513/10000000000) (imul_py (-348802021/2000000000) (-435999791/2500000000) pt9.1 hd5.1 (by norm_num)) (imul_px (-34876651/10000000000) (34876651/10000000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (4920254079/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (9852924307/10000000000) := sin_encl2 _ (447/256) (iadd (4920254079/5000000000) (9852924307/10000000000) (imul_nn (9846685349/10000000000) (2461686779/2500000000) pt9.2 hd5.1 (by norm_num)) (imul_nx (-6177191/10000000000) (6177191/10000000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-785602347/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-150012347/2000000000) := imul_px (-785602347/10000000000) (-150012347/2000000000) hp5 hc5 (by norm_num)
  have hi5 : (43185837/100000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (435130591/1000000000) := imul_nn (43185837/100000000) (435130591/1000000000) hp5 hs5 (by norm_num)
  have hS5 : (836916037/500000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (16870374541/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (2412384951/1250000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (606959877/312500000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (6706951/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6754063/16777216) := rpow_mid 6 (by norm_num) rp99 rp100 h1 h2
  have hx6 : (2034087/1048576) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (2042457/1048576) := imul_nn (2034087/1048576) (2042457/1048576) hT hL6 (by norm_num)
  have hd6 := dtrig _ (3981/2048) (4185/1048576) (by norm_num) hx6
  have hc6 : (-1840875989/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-721478127/2000000000) := cos_encl2 _ (3981/2048) (isub (-1840875989/5000000000) (-721478127/2000000000) (imul_py (-3644585821/10000000000) (-455569599/1250000000) pt12.1 hd6.1 (by norm_num)) (imul_px (-37166157/10000000000) (37166157/10000000000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (9297575819/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (4663370999/5000000000) := sin_encl2 _ (3981/2048) (iadd (9297575819/10000000000) (4663370999/5000000000) (imul_nn (291003807/312500000) (9312195993/10000000000) pt12.2 hd6.1 (by norm_num)) (imul_nx (-2909201/2000000000) (2909201/2000000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-370543969/2500000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-57684403/400000000) := imul_px (-370543969/2500000000) (-57684403/400000000) hp6 hc6 (by norm_num)
  have hi6 : (929212353/2500000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (938674853/2500000000) := imul_nn (929212353/2500000000) (938674853/2500000000) hp6 hs6 (by norm_num)
  have hS6 : (476754527/312500000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (7714132233/5000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (1150796451/500000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (5794353869/2500000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (6198223/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (3122761/8388608) := rpow_mid 7 (by norm_num) rp101 rp102 h1 h2
  have hx7 : (17261/8192) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (17331/8192) := imul_nn (17261/8192) (17331/8192) hT hL7 (by norm_num)
  have hd7 := dtrig _ (1081/512) (35/8192) (by norm_num) hx7
  have hc7 : (-5182554051/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-5109239919/10000000000) := cos_encl2 _ (1081/512) (isub (-5182554051/10000000000) (-5109239919/10000000000) (imul_py (-5145920469/10000000000) (-5145873501/10000000000) pt15.1 hd7.1 (by norm_num)) (imul_px (-18316791/5000000000) (18316791/5000000000) pt15.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (8552287431/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (429816859/500000000) := sin_encl2 _ (1081/512) (iadd (8552287431/10000000000) (429816859/500000000) (imul_nn (1071784147/1250000000) (1714870287/2000000000) pt15.2 hd7.1 (by norm_num)) (imul_nx (-4397149/2000000000) (4397149/2000000000) pt15.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-24115857/125000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-1887572311/10000000000) := imul_px (-24115857/125000000) (-1887572311/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (31595817/100000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (640018141/2000000000) := imul_nn (31595817/100000000) (640018141/2000000000) hp7 hs7 (by norm_num)
  have hS7 : (832929769/625000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (2708138431/2000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (81798471/31250000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (26377506181/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5788841/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (5836059/16777216) := rpow_mid 8 (by norm_num) rp103 rp104 h1 h2
  have hx8 : (2361021/1048576) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (2370883/1048576) := imul_nn (2361021/1048576) (2370883/1048576) hT hL8 (by norm_num)
  have hd8 := dtrig _ (4621/2048) (4931/1048576) (by norm_num) hx8
  have hc8 : (-6367399929/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-251781103/400000000) := cos_encl2 _ (4621/2048) (isub (-6367399929/10000000000) (-251781103/400000000) (imul_py (-3165499377/5000000000) (-5064743/8000000) pt18.1 hd8.1 (by norm_num)) (imul_px (-1456047/400000000) (1456047/400000000) pt18.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8 : (3855421819/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (1554094627/2000000000) := sin_encl2 _ (4621/2048) (iadd (3855421819/5000000000) (1554094627/2000000000) (imul_nn (7740615591/10000000000) (3870350591/5000000000) pt18.2 hd8.1 (by norm_num)) (imul_nx (-29771953/10000000000) (29771953/10000000000) pt18.1 hd8.2 (by norm_num)) (by norm_num))
  have hr8 : (-1107469847/5000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-542968799/2500000000) := imul_px (-1107469847/5000000000) (-542968799/2500000000) hp8 hc8 (by norm_num)
  have hi8 : (5196413/19531250) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (2703007441/10000000000) := imul_nn (5196413/19531250) (2703007441/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (1111193661/1000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (11368816959/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (450563659/156250000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (14540256811/5000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (1362561/4194304) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (5497229/16777216) := rpow_mid 9 (by norm_num) rp105 rp106 h1 h2
  have hx9 : (1247257/524288) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (1252327/524288) := imul_nn (1247257/524288) (1252327/524288) hT hL9 (by norm_num)
  have hd9 := dtrig _ (2441/1024) (2535/524288) (by norm_num) hx9
  have hc9 : (-3648353663/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-903769507/1250000000) := cos_encl2 _ (2441/1024) (isub (-3648353663/5000000000) (-903769507/1250000000) (imul_py (-226983567/312500000) (-3631694619/5000000000) pt21.1 hd9.1 (by norm_num)) (imul_px (-16616591/5000000000) (16616591/5000000000) pt21.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9 : (3419038653/5000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (6908397317/10000000000) := sin_encl2 _ (2441/1024) (iadd (3419038653/5000000000) (6908397317/10000000000) (imul_nn (6873197139/10000000000) (1718319371/2500000000) pt21.2 hd9.1 (by norm_num)) (imul_nx (-35119833/10000000000) (35119833/10000000000) pt21.1 hd9.2 (by norm_num)) (by norm_num))
  have hr9 : (-2390841909/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-1174393733/5000000000) := imul_px (-2390841909/10000000000) (-1174393733/5000000000) hp9 hc9 (by norm_num)
  have hi9 : (2221416819/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (2263608103/10000000000) := imul_nn (2221416819/10000000000) (2263608103/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (8721094701/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (9020029493/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (6211498199/2000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (1253764869/400000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (5164175/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (2605419/8388608) := rpow_mid 10 (by norm_num) rp107 rp108 h1 h2
  have hx10 : (653507/262144) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (656189/262144) := imul_nn (653507/262144) (656189/262144) hT hL10 (by norm_num)
  have hd10 := dtrig _ (1279/512) (1341/262144) (by norm_num) hx10
  have hc10 : (-8030426857/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (-7968932419/10000000000) := cos_encl2 _ (1279/512) (isub (-8030426857/10000000000) (-7968932419/10000000000) (imul_py (-3999865987/5000000000) (-3999813651/5000000000) pt24.1 hd10.1 (by norm_num)) (imul_px (-30694883/10000000000) (30694883/10000000000) pt24.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10 : (297967807/500000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (1208256011/2000000000) := sin_encl2 _ (1279/512) (iadd (297967807/500000000) (1208256011/2000000000) (imul_nn (3000139421/5000000000) (6000357353/10000000000) pt24.2 hd10.1 (by norm_num)) (imul_nx (-20461351/5000000000) (20461351/5000000000) pt24.1 hd10.2 (by norm_num)) (by norm_num))
  have hr10 : (-1247085733/5000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (-306613457/1250000000) := imul_px (-1247085733/5000000000) (-306613457/1250000000) hp10 hc10 (by norm_num)
  have hi10 : (45858559/250000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (1876362067/10000000000) := imul_nn (45858559/250000000) (1876362067/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (1245384647/2000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (6567121837/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (6578366671/2000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (2076280237/625000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (4918351/16777216) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4964641/16777216) := rpow_mid 11 (by norm_num) rp109 rp110 h1 h2
  have hx11 : (1361235/524288) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (1366701/524288) := imul_nn (1361235/524288) (1366701/524288) hT hL11 (by norm_num)
  have hd11 := dtrig _ (333/128) (2733/524288) (by norm_num) hx11
  have hc11 : (-4301866963/5000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-4275006551/5000000000) := cos_encl2 _ (333/128) (isub (-4301866963/5000000000) (-4275006551/5000000000) (imul_py (-428846589/500000000) (-536050953/625000000) pt27.1 hd11.1 (by norm_num)) (imul_px (-13401073/5000000000) (13401073/5000000000) pt27.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11 : (1019367799/2000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (5186328237/10000000000) := sin_encl2 _ (333/128) (iadd (1019367799/2000000000) (5186328237/10000000000) (imul_nn (5141548687/10000000000) (1028323709/2000000000) pt27.2 hd11.1 (by norm_num)) (imul_nx (-11177423/2500000000) (11177423/2500000000) pt27.1 hd11.2 (by norm_num)) (by norm_num))
  have hr11 : (-159123727/625000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-501298493/2000000000) := imul_px (-159123727/625000000) (-501298493/2000000000) hp11 hc11 (by norm_num)
  have hi11 : (46692869/312500000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (1534715761/10000000000) := imul_nn (46692869/312500000) (1534715761/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (3680943603/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (1015157343/2500000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (34386005163/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (34755199553/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (4704163/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (1187513/4194304) := rpow_mid 12 (by norm_num) rp111 rp112 h1 h2
  have hx12 : (2820917/1048576) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (2832587/1048576) := imul_nn (2820917/1048576) (2832587/1048576) hT hL12 (by norm_num)
  have hd12 := dtrig _ (5521/2048) (5835/1048576) (by norm_num) hx12
  have hc12 : (-113083607/125000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-8998562037/10000000000) := cos_encl2 _ (5521/2048) (isub (-113083607/125000000) (-8998562037/10000000000) (imul_py (-2255673787/2500000000) (-9022555449/10000000000) pt30.1 hd12.1 (by norm_num)) (imul_px (-5998353/2500000000) (5998353/2500000000) pt30.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12 : (4261449719/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (1090483369/2500000000) := sin_encl2 _ (5521/2048) (iadd (4261449719/10000000000) (1090483369/2500000000) (imul_nn (2155829109/5000000000) (4311724977/10000000000) pt30.2 hd12.1 (by norm_num)) (imul_nx (-50208499/10000000000) (50208499/10000000000) pt30.1 hd12.2 (by norm_num)) (by norm_num))
  have hr12 : (-1280672583/5000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-252310649/1000000000) := imul_px (-1280672583/5000000000) (-252310649/1000000000) hp12 hc12 (by norm_num)
  have hi12 : (238973547/2000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (1234973123/10000000000) := imul_nn (238973547/2000000000) (1234973123/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (1119598437/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (768761441/5000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (17790436449/5000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (8997543169/2500000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (282211/1048576) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (2280425/8388608) := rpow_mid 13 (by norm_num) rp113 rp114 h1 h2
  have hx13 : (2911947/1048576) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (2923829/1048576) := imul_nn (2911947/1048576) (2923829/1048576) hT hL13 (by norm_num)
  have hd13 := dtrig _ (5699/2048) (5941/1048576) (by norm_num) hx13
  have hc13 : (-9382815093/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-4671432843/5000000000) := cos_encl2 _ (5699/2048) (isub (-9382815093/10000000000) (-4671432843/5000000000) (imul_py (-936291553/1000000000) (-9362765249/10000000000) pt33.1 hd13.1 (by norm_num)) (imul_px (-19899563/10000000000) (19899563/10000000000) pt33.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13 : (864783247/2500000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (3565285787/10000000000) := sin_encl2 _ (5699/2048) (iadd (864783247/2500000000) (3565285787/10000000000) (imul_nn (8780453/25000000) (140489503/400000000) pt33.2 hd13.1 (by norm_num)) (imul_nx (-13262053/2500000000) (13262053/2500000000) pt33.1 hd13.2 (by norm_num)) (by norm_num))
  have hr13 : (-510139611/2000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-502902883/2000000000) := imul_px (-510139611/2000000000) (-502902883/2000000000) hp13 hc13 (by norm_num)
  have hi13 : (465490999/5000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (193843051/2000000000) := imul_nn (465490999/5000000000) (193843051/2000000000) hp13 hs13 (by norm_num)
  have hS13 : (-715549809/5000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-976991533/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (2281990931/625000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (36959387931/10000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have e1 := imul_nx (238523323/5000000000) (11005771/156250000) hM hS13 (by norm_num)
  have e2 := imul_nn (39535492879/10000000000) (8035779423/2000000000) hT hI13 (by norm_num)
  have e3 := icmul (-6631814943/2000000000) (-6537737479/2000000000) (((13:ℕ)):ℝ) (by positivity) hr13 (by norm_num)
  have hPR : (685346481/1000000000) ≤ PRe 13 σ t ∧ PRe 13 σ t ≤ (1024322383/1250000000) := iadd (685346481/1000000000) (1024322383/1250000000) (iadd (1600501581/400000000) (40883266459/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-388940453/2500000000) (-264474661/2500000000) hT hS13 (by norm_num)
  have f2 := imul_py (-4547737187/2500000000) (-4457013537/2500000000) hM hI13 (by norm_num)
  have f3 := icmul (6051382987/5000000000) (2519959663/2000000000) (((13:ℕ)):ℝ) (by positivity) hi13 (by norm_num)
  have hPI : (3672494021/10000000000) ≤ PIm 13 σ t ∧ PIm 13 σ t ≤ (503028413/1000000000) := isub (3672494021/10000000000) (503028413/1000000000) (isub (1017018271/625000000) (2141631263/1250000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (685346481/1000000000)^2 ≤ PRe 13 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (3672494021/10000000000)^2 ≤ PIm 13 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 13 σ t (65/128) (131/256) (2783/2560) (2280425/8388608) (685346481/1000000000) (3672494021/10000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp13.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx5 (σ t : ℝ) (h1 : (131/256) ≤ σ) (h2 : σ ≤ (33/64)) (h3 : (693/640) ≤ t) (h4 : t ≤ (2783/2560)) : ZC σ t := by
  refine ⟨11, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (693/640) ≤ t ∧ t ≤ (2783/2560) := ⟨h3, h4⟩
  have hM : (-125/256) ≤ σ - 1 ∧ σ - 1 ≤ (-31/64) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (5867745/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11767313/16777216) := rpow_mid 2 (by norm_num) rp115 rp116 h1 h2
  have hx2 : (786829/1048576) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (790131/1048576) := imul_nn (786829/1048576) (790131/1048576) hT hL2 (by norm_num)
  have hd2 := dtrig _ (385/512) (1651/1048576) (by norm_num) hx2
  have hc2 : (1823199359/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (7314316479/10000000000) := cos_encl2 _ (385/512) (isub (1823199359/2500000000) (7314316479/10000000000) (imul_nn (730355243/1000000000) (1460712297/2000000000) pt0.1 hd2.1 (by norm_num)) (imul_px (-5377497/5000000000) (5377497/5000000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (213098667/312500000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (3421082483/5000000000) := sin_encl2 _ (385/512) (iadd (213098667/312500000) (3421082483/5000000000) (imul_nn (6830656921/10000000000) (6830665389/10000000000) pt0.2 hd2.1 (by norm_num)) (imul_px (-11499577/10000000000) (11499577/10000000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (5101236783/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (2565081459/5000000000) := imul_nn (5101236783/10000000000) (2565081459/5000000000) hp2 hc2 (by norm_num)
  have hi2 : (4769930411/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (599875277/1250000000) := imul_nn (4769930411/10000000000) (599875277/1250000000) hp2 hs2 (by norm_num)
  have hS2 : (15101236783/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (7565081459/5000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (4769930411/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (599875277/1250000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9521473/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9562427/16777216) := rpow_mid 3 (by norm_num) rp117 rp118 h1 h2
  have hx3 : (1247257/1048576) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (1252327/1048576) := imul_nn (1247257/1048576) (1252327/1048576) hT hL3 (by norm_num)
  have hd3 := dtrig _ (2441/2048) (2535/1048576) (by norm_num) hx3
  have hc3 : (3676532113/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (930366181/2500000000) := cos_encl2 _ (2441/2048) (isub (3676532113/10000000000) (930366181/2500000000) (imul_nn (3698993013/10000000000) (231187739/625000000) pt3.1 hd3.1 (by norm_num)) (imul_px (-224609/100000000) (224609/100000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (1160218061/1250000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (11624571/12500000) := sin_encl2 _ (2441/2048) (iadd (1160218061/1250000000) (11624571/12500000) (imul_nn (2322671767/2500000000) (464535711/500000000) pt3.2 hd3.1 (by norm_num)) (imul_px (-447129/500000000) (447129/500000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (2086520269/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (1060552441/5000000000) := imul_nn (2086520269/10000000000) (1060552441/5000000000) hp3 hc3 (by norm_num)
  have hi3 : (2633806453/5000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (5300479489/10000000000) := imul_nn (2633806453/5000000000) (5300479489/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (4296939263/2500000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (86256339/50000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (10037543317/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (2019896341/2000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (8208855/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (8253433/16777216) := rpow_mid 4 (by norm_num) rp119 rp120 h1 h2
  have hx4 : (1573659/1048576) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1580261/1048576) := imul_nn (1573659/1048576) (1580261/1048576) hT hL4 (by norm_num)
  have hd4 := dtrig _ (385/256) (3301/1048576) (by norm_num) hx4
  have hc4 : (636988369/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (699812461/10000000000) := cos_encl2 _ (385/256) (isub (636988369/10000000000) (699812461/10000000000) (imul_nn (334199379/5000000000) (83550259/1250000000) pt6.1 hd4.1 (by norm_num)) (imul_px (-31410389/10000000000) (31410389/10000000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (9975483303/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (1247467639/1250000000) := sin_encl2 _ (385/256) (iadd (9975483303/10000000000) (1247467639/1250000000) (imul_nn (4988793743/5000000000) (9977636929/10000000000) pt6.2 hd4.1 (by norm_num)) (imul_px (-2104183/10000000000) (2104183/10000000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (155834709/5000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (172133901/5000000000) := imul_nn (155834709/5000000000) (172133901/5000000000) hp4 hc4 (by norm_num)
  have hi4 : (4880863189/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (981892641/2000000000) := imul_nn (4880863189/10000000000) (981892641/2000000000) hp4 hs4 (by norm_num)
  have hS4 : (1749942647/1000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (8797767801/5000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (7459203253/5000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (1500894491/1000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (1829167/4194304) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (7362817/16777216) := rpow_mid 5 (by norm_num) rp121 rp122 h1 h2
  have hx5 : (913599/524288) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (917313/524288) := imul_nn (913599/524288) (917313/524288) hT hL5 (by norm_num)
  have hd5 := dtrig _ (447/256) (1857/524288) (by norm_num) hx5
  have hc5 : (-444721689/2500000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-1709122513/10000000000) := cos_encl2 _ (447/256) (isub (-444721689/2500000000) (-1709122513/10000000000) (imul_py (-348802021/2000000000) (-435999791/2500000000) pt9.1 hd5.1 (by norm_num)) (imul_px (-34876651/10000000000) (34876651/10000000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (4920254079/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (9852924307/10000000000) := sin_encl2 _ (447/256) (iadd (4920254079/5000000000) (9852924307/10000000000) (imul_nn (9846685349/10000000000) (2461686779/2500000000) pt9.2 hd5.1 (by norm_num)) (imul_nx (-6177191/10000000000) (6177191/10000000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-12198107/156250000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-74536097/1000000000) := imul_px (-12198107/156250000) (-74536097/1000000000) hp5 hc5 (by norm_num)
  have hi5 : (2145759199/5000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (4324035561/10000000000) := imul_nn (2145759199/5000000000) (4324035561/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (8359373811/5000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (2106271829/1250000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (2401240613/1250000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (19332980471/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (6660173/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (1676739/4194304) := rpow_mid 6 (by norm_num) rp123 rp124 h1 h2
  have hx6 : (2034087/1048576) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (2042457/1048576) := imul_nn (2034087/1048576) (2042457/1048576) hT hL6 (by norm_num)
  have hd6 := dtrig _ (3981/2048) (4185/1048576) (by norm_num) hx6
  have hc6 : (-1840875989/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-721478127/2000000000) := cos_encl2 _ (3981/2048) (isub (-1840875989/5000000000) (-721478127/2000000000) (imul_py (-3644585821/10000000000) (-455569599/1250000000) pt12.1 hd6.1 (by norm_num)) (imul_px (-37166157/10000000000) (37166157/10000000000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (9297575819/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (4663370999/5000000000) := sin_encl2 _ (3981/2048) (iadd (9297575819/10000000000) (4663370999/5000000000) (imul_nn (291003807/312500000) (9312195993/10000000000) pt12.2 hd6.1 (by norm_num)) (imul_nx (-2909201/2000000000) (2909201/2000000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-1471838267/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-716025999/5000000000) := imul_px (-1471838267/10000000000) (-716025999/5000000000) hp6 hc6 (by norm_num)
  have hi6 : (3690926041/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (3728511823/10000000000) := imul_nn (3690926041/10000000000) (3728511823/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (3049381871/2000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (7709061317/5000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (4580170189/2000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (11530746147/5000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (768911/2097152) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (1549557/4194304) := rpow_mid 7 (by norm_num) rp125 rp126 h1 h2
  have hx7 : (17261/8192) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (17331/8192) := imul_nn (17261/8192) (17331/8192) hT hL7 (by norm_num)
  have hd7 := dtrig _ (1081/512) (35/8192) (by norm_num) hx7
  have hc7 : (-5182554051/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-5109239919/10000000000) := cos_encl2 _ (1081/512) (isub (-5182554051/10000000000) (-5109239919/10000000000) (imul_py (-5145920469/10000000000) (-5145873501/10000000000) pt15.1 hd7.1 (by norm_num)) (imul_px (-18316791/5000000000) (18316791/5000000000) pt15.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (8552287431/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (429816859/500000000) := sin_encl2 _ (1081/512) (iadd (8552287431/10000000000) (429816859/500000000) (imul_nn (1071784147/1250000000) (1714870287/2000000000) pt15.2 hd7.1 (by norm_num)) (imul_nx (-4397149/2000000000) (4397149/2000000000) pt15.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-47866481/250000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-1873278987/10000000000) := imul_px (-47866481/250000000) (-1873278987/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (31356563/100000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (3175858129/10000000000) := imul_nn (31356563/100000000) (3175858129/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (2666450023/2000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (13544843647/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (5207301449/2000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (26237350423/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (2871005/8388608) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (2894423/8388608) := rpow_mid 8 (by norm_num) rp127 rp128 h1 h2
  have hx8 : (2361021/1048576) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (2370883/1048576) := imul_nn (2361021/1048576) (2370883/1048576) hT hL8 (by norm_num)
  have hd8 := dtrig _ (4621/2048) (4931/1048576) (by norm_num) hx8
  have hc8 : (-6367399929/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-251781103/400000000) := cos_encl2 _ (4621/2048) (isub (-6367399929/10000000000) (-251781103/400000000) (imul_py (-3165499377/5000000000) (-5064743/8000000) pt18.1 hd8.1 (by norm_num)) (imul_px (-1456047/400000000) (1456047/400000000) pt18.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8 : (3855421819/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (1554094627/2000000000) := sin_encl2 _ (4621/2048) (iadd (3855421819/5000000000) (1554094627/2000000000) (imul_nn (7740615591/10000000000) (3870350591/5000000000) pt18.2 hd8.1 (by norm_num)) (imul_nx (-29771953/10000000000) (29771953/10000000000) pt18.1 hd8.2 (by norm_num)) (by norm_num))
  have hr8 : (-137313819/625000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-2154304997/10000000000) := imul_px (-137313819/625000000) (-2154304997/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (2639039831/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (2681140443/10000000000) := imul_nn (2639039831/10000000000) (2681140443/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (11135229011/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (227810773/200000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (7168886769/2500000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (14459245433/5000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (5403665/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (5450249/16777216) := rpow_mid 9 (by norm_num) rp129 rp130 h1 h2
  have hx9 : (1247257/524288) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (1252327/524288) := imul_nn (1247257/524288) (1252327/524288) hT hL9 (by norm_num)
  have hd9 := dtrig _ (2441/1024) (2535/524288) (by norm_num) hx9
  have hc9 : (-3648353663/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-903769507/1250000000) := cos_encl2 _ (2441/1024) (isub (-3648353663/5000000000) (-903769507/1250000000) (imul_py (-226983567/312500000) (-3631694619/5000000000) pt21.1 hd9.1 (by norm_num)) (imul_px (-16616591/5000000000) (16616591/5000000000) pt21.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9 : (3419038653/5000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (6908397317/10000000000) := sin_encl2 _ (2441/1024) (iadd (3419038653/5000000000) (6908397317/10000000000) (imul_nn (6873197139/10000000000) (1718319371/2500000000) pt21.2 hd9.1 (by norm_num)) (imul_nx (-35119833/10000000000) (35119833/10000000000) pt21.1 hd9.2 (by norm_num)) (by norm_num))
  have hr9 : (-1185204739/5000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-465742841/2000000000) := imul_px (-1185204739/5000000000) (-465742841/2000000000) hp9 hc9 (by norm_num)
  have hi9 : (68826003/312500000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (561065757/2500000000) := imul_nn (68826003/312500000) (561065757/2500000000) hp9 hs9 (by norm_num)
  have hS9 : (8764819533/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (1812364889/2000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (7719494793/2500000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (15581376947/5000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2558967/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (1291045/4194304) := rpow_mid 10 (by norm_num) rp131 rp132 h1 h2
  have hx10 : (653507/262144) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (656189/262144) := imul_nn (653507/262144) (656189/262144) hT hL10 (by norm_num)
  have hd10 := dtrig _ (1279/512) (1341/262144) (by norm_num) hx10
  have hc10 : (-8030426857/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (-7968932419/10000000000) := cos_encl2 _ (1279/512) (isub (-8030426857/10000000000) (-7968932419/10000000000) (imul_py (-3999865987/5000000000) (-3999813651/5000000000) pt24.1 hd10.1 (by norm_num)) (imul_px (-30694883/10000000000) (30694883/10000000000) pt24.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10 : (297967807/500000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (1208256011/2000000000) := sin_encl2 _ (1279/512) (iadd (297967807/500000000) (1208256011/2000000000) (imul_nn (3000139421/5000000000) (6000357353/10000000000) pt24.2 hd10.1 (by norm_num)) (imul_nx (-20461351/5000000000) (20461351/5000000000) pt24.1 hd10.2 (by norm_num)) (by norm_num))
  have hr10 : (-123591929/500000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (-151933991/625000000) := imul_px (-123591929/500000000) (-151933991/625000000) hp10 hc10 (by norm_num)
  have hi10 : (1817917311/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (232445133/1250000000) := imul_nn (1817917311/10000000000) (232445133/1250000000) hp10 hs10 (by norm_num)
  have hS10 : (6292980953/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (6630880589/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (32695896483/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (16511157479/5000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (4872497/16777216) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (1229589/4194304) := rpow_mid 11 (by norm_num) rp133 rp134 h1 h2
  have hx11 : (1361235/524288) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (1366701/524288) := imul_nn (1361235/524288) (1366701/524288) hT hL11 (by norm_num)
  have hd11 := dtrig _ (333/128) (2733/524288) (by norm_num) hx11
  have hc11 : (-4301866963/5000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-4275006551/5000000000) := cos_encl2 _ (333/128) (isub (-4301866963/5000000000) (-4275006551/5000000000) (imul_py (-428846589/500000000) (-536050953/625000000) pt27.1 hd11.1 (by norm_num)) (imul_px (-13401073/5000000000) (13401073/5000000000) pt27.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11 : (1019367799/2000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (5186328237/10000000000) := sin_encl2 _ (333/128) (iadd (1019367799/2000000000) (5186328237/10000000000) (imul_nn (5141548687/10000000000) (1028323709/2000000000) pt27.2 hd11.1 (by norm_num)) (imul_nx (-11177423/2500000000) (11177423/2500000000) pt27.1 hd11.2 (by norm_num)) (by norm_num))
  have hr11 : (-1261121821/5000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-2483124327/10000000000) := imul_px (-1261121821/5000000000) (-2483124327/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (1480241579/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (1520407713/10000000000) := imul_nn (1480241579/10000000000) (1520407713/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (3770737311/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (2073878131/5000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (17088069031/5000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (34542722671/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have e1 := imul_py (-2025271613/10000000000) (-365290177/2000000000) hM hS11 (by norm_num)
  have e2 := imul_nn (7401269899/2000000000) (18775858827/5000000000) hT hI11 (by norm_num)
  have e3 := icmul (-13872340031/5000000000) (-27314367597/10000000000) (((11:ℕ)):ℝ) (by positivity) hr11 (by norm_num)
  have hPR : (361819891/500000000) ≤ PRe 11 σ t ∧ PRe 11 σ t ≤ (2102724793/2500000000) := iadd (361819891/500000000) (2102724793/2500000000) (iadd (17490538941/5000000000) (35725266769/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (2041500747/5000000000) (2254532359/5000000000) hT hS11 (by norm_num)
  have f2 := imul_py (-3373312761/2000000000) (-16554066873/10000000000) hM hI11 (by norm_num)
  have f3 := icmul (16282657369/10000000000) (16724484843/10000000000) (((11:ℕ)):ℝ) (by positivity) hi11 (by norm_num)
  have hPI : (978145881/2500000000) ≤ PIm 11 σ t ∧ PIm 11 σ t ≤ (2546485577/5000000000) := isub (978145881/2500000000) (2546485577/5000000000) (isub (20637068367/10000000000) (21375628523/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (361819891/500000000)^2 ≤ PRe 11 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (978145881/2500000000)^2 ≤ PIm 11 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 11 σ t (131/256) (33/64) (2783/2560) (1229589/4194304) (361819891/500000000) (978145881/2500000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp11.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx6 (σ t : ℝ) (h1 : (65/128) ≤ σ) (h2 : σ ≤ (131/256)) (h3 : (2783/2560) ≤ t) (h4 : t ≤ (1397/1280)) : ZC σ t := by
  refine ⟨13, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (2783/2560) ≤ t ∧ t ≤ (1397/1280) := ⟨h3, h4⟩
  have hM : (-63/128) ≤ σ - 1 ∧ σ - 1 ≤ (-125/256) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2941827/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11799217/16777216) := rpow_mid 2 (by norm_num) rp91 rp92 h1 h2
  have hx2 : (394925/524288) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (396627/524288) := imul_nn (394925/524288) (396627/524288) hT hL2 (by norm_num)
  have hd2 := dtrig _ (773/1024) (851/524288) (by norm_num) hx2
  have hc2 : (1818096739/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (3647320179/5000000000) := cos_encl2 _ (773/1024) (isub (1818096739/2500000000) (3647320179/5000000000) (imul_nn (7283508859/10000000000) (1456703691/2000000000) pt71.1 hd2.1 (by norm_num)) (imul_px (-11121903/10000000000) (11121903/10000000000) pt71.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (6840201899/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (6863855467/10000000000) := sin_encl2 _ (773/1024) (iadd (6840201899/10000000000) (6863855467/10000000000) (imul_nn (6852024169/10000000000) (6852033197/10000000000) pt71.2 hd2.1 (by norm_num)) (imul_px (-1182227/1000000000) (1182227/1000000000) pt71.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (1275187987/2500000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (1026046807/2000000000) := imul_nn (1275187987/2500000000) (1026046807/2000000000) hp2 hc2 (by norm_num)
  have hi2 : (1199405827/2500000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (4827268131/10000000000) := imul_nn (1199405827/2500000000) (4827268131/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (3775187987/2500000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (3026046807/2000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (1199405827/2500000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (4827268131/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (4781211/8388608) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (300111/524288) := rpow_mid 3 (by norm_num) rp93 rp94 h1 h2
  have hx3 : (626163/524288) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (628749/524288) := imul_nn (626163/524288) (628749/524288) hT hL3 (by norm_num)
  have hd3 := dtrig _ (2451/2048) (1293/524288) (by norm_num) hx3
  have hc3 : (1815313467/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (183827607/500000000) := cos_encl2 _ (2451/2048) (isub (1815313467/5000000000) (183827607/500000000) (imul_nn (3653583981/10000000000) (3653595093/10000000000) pt72.1 hd3.1 (by norm_num)) (imul_px (-22957047/10000000000) (22957047/10000000000) pt72.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (2324906531/2500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (116470943/125000000) := sin_encl2 _ (2451/2048) (iadd (2324906531/2500000000) (116470943/125000000) (imul_nn (9308636627/10000000000) (9308664937/10000000000) pt72.2 hd3.1 (by norm_num)) (imul_px (-9010503/10000000000) (9010503/10000000000) pt72.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (258666179/1250000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (1052259197/5000000000) := imul_nn (258666179/1250000000) (1052259197/5000000000) hp3 hc3 (by norm_num)
  have hi3 : (165639351/312500000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (666698669/1250000000) := imul_nn (165639351/312500000) (666698669/1250000000) hp3 hs3 (by norm_num)
  have hS3 : (858504069/500000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (17234752429/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (504904127/500000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (10160857483/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (2063357/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (8298249/16777216) := rpow_mid 4 (by norm_num) rp95 rp96 h1 h2
  have hx4 : (395065/262144) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (396743/262144) := imul_nn (395065/262144) (396743/262144) hT hL4 (by norm_num)
  have hd4 := dtrig _ (3093/2048) (839/262144) (by norm_num) hx4
  have hc4 : (573104649/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (127400219/2000000000) := cos_encl2 _ (3093/2048) (isub (573104649/10000000000) (127400219/2000000000) (imul_nn (302525661/5000000000) (302527211/5000000000) pt73.1 hd4.1 (by norm_num)) (imul_px (-31946673/10000000000) (31946673/10000000000) pt73.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (9979691053/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (998361517/1000000000) := sin_encl2 _ (3093/2048) (iadd (9979691053/10000000000) (998361517/1000000000) (imul_nn (9981627549/10000000000) (4990839337/5000000000) pt73.2 hd4.1 (by norm_num)) (imul_px (-121031/625000000) (121031/625000000) pt73.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (35241827/1250000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (315069777/10000000000) := imul_nn (35241827/1250000000) (315069777/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (1227358901/2500000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (493803767/1000000000) := imul_nn (1227358901/2500000000) (493803767/1000000000) hp4 hs4 (by norm_num)
  have hS4 : (4363003999/2500000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (8774911103/5000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (234492471/156250000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (15098895153/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (1840703/4194304) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (1852313/4194304) := rpow_mid 5 (by norm_num) rp97 rp98 h1 h2
  have hx5 : (1834283/1048576) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1841877/1048576) := imul_nn (1834283/1048576) (1841877/1048576) hT hL5 (by norm_num)
  have hd5 := dtrig _ (1795/1024) (3797/1048576) (by norm_num) hx5
  have hc5 : (-1846892647/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-443914159/2500000000) := cos_encl2 _ (1795/1024) (isub (-1846892647/10000000000) (-443914159/2500000000) (imul_py (-90564029/500000000) (-1811268703/10000000000) pt74.1 hd5.1 (by norm_num)) (imul_px (-35612067/10000000000) (35612067/10000000000) pt74.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (4913985943/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (9841154027/10000000000) := sin_encl2 _ (1795/1024) (iadd (4913985943/5000000000) (9841154027/10000000000) (imul_nn (9834530717/10000000000) (2458648799/2500000000) pt74.2 hd5.1 (by norm_num)) (imul_nx (-6558831/10000000000) (6558831/10000000000) pt74.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-163127101/2000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-779260753/10000000000) := imul_px (-163127101/2000000000) (-779260753/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (4313082059/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (86922157/200000000) := imul_nn (4313082059/10000000000) (86922157/200000000) hp5 hs5 (by norm_num)
  have hS5 : (16636380491/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (16770561453/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (19320600203/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (19445003003/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (6706951/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6754063/16777216) := rpow_mid 6 (by norm_num) rp99 rp100 h1 h2
  have hx6 : (1021199/524288) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (1025265/524288) := imul_nn (1021199/524288) (1025265/524288) hT hL6 (by norm_num)
  have hd6 := dtrig _ (3997/2048) (2033/524288) (by norm_num) hx6
  have hc6 : (-187661161/500000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-460149951/1250000000) := cos_encl2 _ (3997/2048) (isub (-187661161/500000000) (-460149951/1250000000) (imul_py (-929306347/2500000000) (-5808121/15625000) pt75.1 hd6.1 (by norm_num)) (imul_px (-4499729/1250000000) (4499729/1250000000) pt75.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (1853790983/2000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (4648926417/5000000000) := sin_encl2 _ (3997/2048) (iadd (1853790983/2000000000) (4648926417/5000000000) (imul_nn (9283368977/10000000000) (2320859693/2500000000) pt75.2 hd6.1 (by norm_num)) (imul_nx (-7207031/5000000000) (7207031/5000000000) pt75.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-755474153/5000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-1471616351/10000000000) := imul_px (-755474153/5000000000) (-1471616351/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (926351941/2500000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (3743069399/10000000000) := imul_nn (926351941/2500000000) (3743069399/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (3025086437/2000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (7649472551/5000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (23026007967/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (11594036201/5000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (6198223/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (3122761/8388608) := rpow_mid 7 (by norm_num) rp101 rp102 h1 h2
  have hx7 : (2218175/1048576) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (2227009/1048576) := imul_nn (2218175/1048576) (2227009/1048576) hT hL7 (by norm_num)
  have hd7 := dtrig _ (4341/2048) (4417/1048576) (by norm_num) hx7
  have hc7 : (-656606679/1250000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-103618653/200000000) := cos_encl2 _ (4341/2048) (isub (-656606679/1250000000) (-103618653/200000000) (imul_py (-652114523/1250000000) (-2608434949/5000000000) pt76.1 hd7.1 (by norm_num)) (imul_px (-1123039/312500000) (1123039/312500000) pt76.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (1701858009/2000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (8553316999/10000000000) := sin_encl2 _ (4341/2048) (iadd (1701858009/2000000000) (8553316999/10000000000) (imul_nn (2132816419/2500000000) (1066417671/1250000000) pt76.2 hd7.1 (by norm_num)) (imul_nx (-21975631/10000000000) (21975631/10000000000) pt76.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-488859589/2500000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-47851467/250000000) := imul_px (-488859589/2500000000) (-47851467/250000000) hp7 hc7 (by norm_num)
  have hi7 : (1571848311/5000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (1592037961/5000000000) := imul_nn (1571848311/5000000000) (1592037961/5000000000) hp7 hs7 (by norm_num)
  have hS7 : (13169993829/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (6692443211/5000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (26169704589/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (6593037081/2500000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5788841/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (5836059/16777216) := rpow_mid 8 (by norm_num) rp103 rp104 h1 h2
  have hx8 : (1185195/524288) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (1189973/524288) := imul_nn (1185195/524288) (1189973/524288) hT hL8 (by norm_num)
  have hd8 := dtrig _ (4639/2048) (2389/524288) (by norm_num) hx8
  have hc8 : (-402112729/625000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-6363703623/10000000000) := cos_encl2 _ (4639/2048) (isub (-402112729/625000000) (-6363703623/10000000000) (imul_py (-6398786859/10000000000) (-1599680107/2500000000) pt77.1 hd8.1 (by norm_num)) (imul_px (-7003361/2000000000) (7003361/2000000000) pt77.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8 : (765552253/1000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (7713916451/10000000000) := sin_encl2 _ (4639/2048) (iadd (765552253/1000000000) (7713916451/10000000000) (imul_nn (19211699/25000000) (7684759381/10000000000) pt77.2 hd8.1 (by norm_num)) (imul_nx (-2915707/1000000000) (2915707/1000000000) pt77.1 hd8.2 (by norm_num)) (by norm_num))
  have hr8 : (-1119019323/5000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-87829753/400000000) := imul_px (-1119019323/5000000000) (-87829753/400000000) hp8 hc8 (by norm_num)
  have hi8 : (2641475361/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (1341666923/5000000000) := imul_nn (2641475361/10000000000) (1341666923/5000000000) hp8 hs8 (by norm_num)
  have hS8 : (10931955183/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (11189142597/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (576223599/200000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (2905548217/1000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (1362561/4194304) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (5497229/16777216) := rpow_mid 9 (by norm_num) rp105 rp106 h1 h2
  have hx9 : (2504653/1048576) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (2514995/1048576) := imul_nn (2504653/1048576) (2514995/1048576) hT hL9 (by norm_num)
  have hd9 := dtrig _ (2451/1024) (5171/1048576) (by norm_num) hx9
  have hc9 : (-1472758479/2000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-7296615633/10000000000) := cos_encl2 _ (2451/1024) (isub (-1472758479/2000000000) (-7296615633/10000000000) (imul_py (-7330248581/10000000000) (-7330159447/10000000000) pt78.1 hd9.1 (by norm_num)) (imul_px (-16771907/5000000000) (16771907/5000000000) pt78.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9 : (6765787041/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (341908363/500000000) := sin_encl2 _ (2451/1024) (iadd (6765787041/10000000000) (341908363/500000000) (imul_nn (1360387159/2000000000) (3401009253/5000000000) pt78.2 hd9.1 (by norm_num)) (imul_nx (-18074377/5000000000) (18074377/5000000000) pt78.1 hd9.2 (by norm_num)) (by norm_num))
  have hr9 : (-603205757/2500000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-474075503/2000000000) := imul_px (-603205757/2500000000) (-474075503/2000000000) hp9 hc9 (by norm_num)
  have hi9 : (1098966307/5000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (140037281/625000000) := imul_nn (1098966307/5000000000) (140037281/625000000) hp9 hs9 (by norm_num)
  have hS9 : (1703826431/2000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (4409382541/5000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (7752278141/2500000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (15648039333/5000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (5164175/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (2605419/8388608) := rpow_mid 10 (by norm_num) rp107 rp108 h1 h2
  have hx10 : (2624755/1048576) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (2635533/1048576) := imul_nn (2624755/1048576) (2635533/1048576) hT hL10 (by norm_num)
  have hd10 := dtrig _ (5137/2048) (5389/1048576) (by norm_num) hx10
  have hc10 : (-40456261/50000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (-8030316233/10000000000) := cos_encl2 _ (5137/2048) (isub (-40456261/50000000) (-8030316233/10000000000) (imul_py (-1612167489/2000000000) (-2015182747/2500000000) pt79.1 hd10.1 (by norm_num)) (imul_px (-6082951/2000000000) (6082951/2000000000) pt79.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10 : (2938254607/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (2979721159/5000000000) := sin_encl2 _ (5137/2048) (iadd (2938254607/5000000000) (2979721159/5000000000) (imul_nn (5917936687/10000000000) (1183602969/2000000000) pt79.2 hd10.1 (by norm_num)) (imul_nx (-41427473/10000000000) (41427473/10000000000) pt79.1 hd10.2 (by norm_num)) (by norm_num))
  have hr10 : (-2513063219/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (-494360427/2000000000) := imul_px (-2513063219/10000000000) (-494360427/2000000000) hp10 hc10 (by norm_num)
  have hi10 : (361768269/2000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (231368009/1250000000) := imul_nn (361768269/2000000000) (231368009/1250000000) hp10 hs10 (by norm_num)
  have hS10 : (750758617/1250000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (6346962947/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (32817953909/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (16573511369/5000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (4918351/16777216) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4964641/16777216) := rpow_mid 11 (by norm_num) rp109 rp110 h1 h2
  have hx11 : (1366585/524288) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (1372103/524288) := imul_nn (1366585/524288) (1372103/524288) hT hL11 (by norm_num)
  have hd11 := dtrig _ (5349/2048) (2759/524288) (by norm_num) hx11
  have hc11 : (-4327897267/5000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-34409957/40000000) := cos_encl2 _ (5349/2048) (isub (-4327897267/5000000000) (-34409957/40000000) (imul_py (-4314600817/5000000000) (-172581643/200000000) pt80.1 hd11.1 (by norm_num)) (imul_px (-265929/100000000) (265929/100000000) pt80.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11 : (2503961333/5000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (2549406413/5000000000) := sin_encl2 _ (5349/2048) (iadd (2503961333/5000000000) (2549406413/5000000000) (imul_nn (126333319/250000000) (1263350683/2500000000) pt80.2 hd11.1 (by norm_num)) (imul_nx (-22705047/5000000000) (22705047/5000000000) pt80.1 hd11.2 (by norm_num)) (by norm_num))
  have hr11 : (-2561385181/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-78808631/312500000) := imul_px (-2561385181/10000000000) (-78808631/312500000) hp11 hc11 (by norm_num)
  have hi11 : (734052701/5000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (75440929/500000000) := imul_nn (734052701/5000000000) (75440929/500000000) hp11 hs11 (by norm_num)
  have hS11 : (688936751/2000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (765017351/2000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (34286059311/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (17327920659/5000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (4704163/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (1187513/4194304) := rpow_mid 12 (by norm_num) rp111 rp112 h1 h2
  have hx12 : (2832249/1048576) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (2843783/1048576) := imul_nn (2832249/1048576) (2843783/1048576) hT hL12 (by norm_num)
  have hd12 := dtrig _ (5543/2048) (5767/1048576) (by norm_num) hx12
  have hc12 : (-909167041/1000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-4522587253/5000000000) := cos_encl2 _ (5543/2048) (isub (-909167041/1000000000) (-4522587253/5000000000) (imul_py (-1813698207/2000000000) (-9068353881/10000000000) pt81.1 hd12.1 (by norm_num)) (imul_px (-37087/16000000) (37087/16000000) pt81.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12 : (832923119/2000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (2132214917/5000000000) := sin_encl2 _ (5543/2048) (iadd (832923119/2000000000) (2132214917/5000000000) (imul_nn (4214490843/10000000000) (2107277293/5000000000) pt81.2 hd12.1 (by norm_num)) (imul_nx (-3117203/625000000) (3117203/625000000) pt81.1 hd12.2 (by norm_num)) (by norm_num))
  have hr12 : (-2574080659/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-2536176159/10000000000) := imul_px (-2574080659/10000000000) (-2536176159/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (1167716419/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (1207367389/10000000000) := imul_nn (1167716419/10000000000) (1207367389/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (108825387/1250000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (322227649/2500000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (3545377573/1000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (35863208707/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (282211/1048576) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (2280425/8388608) := rpow_mid 13 (by norm_num) rp113 rp114 h1 h2
  have hx13 : (730957/262144) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (733875/262144) := imul_nn (730957/262144) (733875/262144) hT hL13 (by norm_num)
  have hd13 := dtrig _ (2861/1024) (1459/262144) (by norm_num) hx13
  have hc13 : (-1884145951/2000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-9382661307/10000000000) := cos_encl2 _ (2861/1024) (isub (-1884145951/2000000000) (-9382661307/10000000000) (imul_py (-470088417/500000000) (-4700811361/5000000000) pt82.1 hd13.1 (by norm_num)) (imul_px (-3792283/2000000000) (3792283/2000000000) pt82.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13 : (419311089/1250000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (172959763/500000000) := sin_encl2 _ (2861/1024) (iadd (419311089/1250000000) (172959763/500000000) (imul_nn (1703407801/5000000000) (340686837/1000000000) pt82.2 hd13.1 (by norm_num)) (imul_nx (-5232689/1000000000) (5232689/1000000000) pt82.1 hd13.2 (by norm_num)) (by norm_num))
  have hr13 : (-1280502537/5000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-505044981/2000000000) := imul_px (-1280502537/5000000000) (-505044981/2000000000) hp13 hc13 (by norm_num)
  have hi13 : (902818311/10000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (470187387/5000000000) := imul_nn (902818311/10000000000) (470187387/5000000000) hp13 hs13 (by norm_num)
  have hS13 : (-845200989/5000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-1236314309/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (36356594041/10000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (36803583481/10000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have e1 := imul_nx (75458637/1250000000) (207998681/2500000000) hM hS13 (by norm_num)
  have e2 := imul_nn (1580943769/400000000) (20083830517/5000000000) hT hI13 (by norm_num)
  have e3 := icmul (-16646532981/5000000000) (-6565584753/2000000000) (((13:ℕ)):ℝ) (by positivity) hr13 (by norm_num)
  have hPR : (6834197359/10000000000) ≤ PRe 13 σ t ∧ PRe 13 σ t ≤ (8171731993/10000000000) := iadd (6834197359/10000000000) (8171731993/10000000000) (iadd (40127263321/10000000000) (20499827879/5000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-461228821/2500000000) (-10752071/80000000) hT hS13 (by norm_num)
  have f2 := imul_py (-3622852749/2000000000) (-1109515199/625000000) hM hI13 (by norm_num)
  have f3 := icmul (11736638043/10000000000) (6112436031/5000000000) (((13:ℕ)):ℝ) (by positivity) hi13 (by norm_num)
  have hPI : (1841227919/5000000000) ≤ PIm 13 σ t ∧ PIm 13 σ t ≤ (5033616827/10000000000) := isub (1841227919/5000000000) (5033616827/10000000000) (isub (159073279/100000000) (1677025487/1000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (6834197359/10000000000)^2 ≤ PRe 13 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (1841227919/5000000000)^2 ≤ PIm 13 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 13 σ t (65/128) (131/256) (1397/1280) (2280425/8388608) (6834197359/10000000000) (1841227919/5000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp13.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx7 (σ t : ℝ) (h1 : (131/256) ≤ σ) (h2 : σ ≤ (33/64)) (h3 : (2783/2560) ≤ t) (h4 : t ≤ (1397/1280)) : ZC σ t := by
  refine ⟨12, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (2783/2560) ≤ t ∧ t ≤ (1397/1280) := ⟨h3, h4⟩
  have hM : (-125/256) ≤ σ - 1 ∧ σ - 1 ≤ (-31/64) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (5867745/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11767313/16777216) := rpow_mid 2 (by norm_num) rp115 rp116 h1 h2
  have hx2 : (394925/524288) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (396627/524288) := imul_nn (394925/524288) (396627/524288) hT hL2 (by norm_num)
  have hd2 := dtrig _ (773/1024) (851/524288) (by norm_num) hx2
  have hc2 : (1818096739/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (3647320179/5000000000) := cos_encl2 _ (773/1024) (isub (1818096739/2500000000) (3647320179/5000000000) (imul_nn (7283508859/10000000000) (1456703691/2000000000) pt71.1 hd2.1 (by norm_num)) (imul_px (-11121903/10000000000) (11121903/10000000000) pt71.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (6840201899/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (6863855467/10000000000) := sin_encl2 _ (773/1024) (iadd (6840201899/10000000000) (6863855467/10000000000) (imul_nn (6852024169/10000000000) (6852033197/10000000000) pt71.2 hd2.1 (by norm_num)) (imul_px (-1182227/1000000000) (1182227/1000000000) pt71.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (2543479931/5000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (5116362353/10000000000) := imul_nn (2543479931/5000000000) (5116362353/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (4784650861/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (4814215641/10000000000) := imul_nn (4784650861/10000000000) (4814215641/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (7543479931/5000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (15116362353/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (4784650861/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (4814215641/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9521473/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9562427/16777216) := rpow_mid 3 (by norm_num) rp117 rp118 h1 h2
  have hx3 : (626163/524288) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (628749/524288) := imul_nn (626163/524288) (628749/524288) hT hL3 (by norm_num)
  have hd3 := dtrig _ (2451/2048) (1293/524288) (by norm_num) hx3
  have hc3 : (1815313467/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (183827607/500000000) := cos_encl2 _ (2451/2048) (isub (1815313467/5000000000) (183827607/500000000) (imul_nn (3653583981/10000000000) (3653595093/10000000000) pt72.1 hd3.1 (by norm_num)) (imul_px (-22957047/10000000000) (22957047/10000000000) pt72.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (2324906531/2500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (116470943/125000000) := sin_encl2 _ (2451/2048) (iadd (2324906531/2500000000) (116470943/125000000) (imul_nn (9308636627/10000000000) (9308664937/10000000000) pt72.2 hd3.1 (by norm_num)) (imul_px (-9010503/10000000000) (9010503/10000000000) pt72.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (2060467977/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (1047753139/5000000000) := imul_nn (2060467977/10000000000) (1047753139/5000000000) hp3 hc3 (by norm_num)
  have hi3 : (1319440291/2500000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (1327687371/2500000000) := imul_nn (1319440291/2500000000) (1327687371/2500000000) hp3 hs3 (by norm_num)
  have hS3 : (17147427839/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (17211868631/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (402496481/400000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (80999721/80000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (8208855/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (8253433/16777216) := rpow_mid 4 (by norm_num) rp119 rp120 h1 h2
  have hx4 : (395065/262144) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (396743/262144) := imul_nn (395065/262144) (396743/262144) hT hL4 (by norm_num)
  have hd4 := dtrig _ (3093/2048) (839/262144) (by norm_num) hx4
  have hc4 : (573104649/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (127400219/2000000000) := cos_encl2 _ (3093/2048) (isub (573104649/10000000000) (127400219/2000000000) (imul_nn (302525661/5000000000) (302527211/5000000000) pt73.1 hd4.1 (by norm_num)) (imul_px (-31946673/10000000000) (31946673/10000000000) pt73.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (9979691053/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (998361517/1000000000) := sin_encl2 _ (3093/2048) (iadd (9979691053/10000000000) (998361517/1000000000) (imul_nn (9981627549/10000000000) (4990839337/5000000000) pt73.2 hd4.1 (by norm_num)) (imul_px (-121031/625000000) (121031/625000000) pt73.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (17525751/625000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (313368193/10000000000) := imul_nn (17525751/625000000) (313368193/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (4882921981/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (245568451/500000000) := imul_nn (4882921981/10000000000) (245568451/500000000) hp4 hs4 (by norm_num)
  have hS4 : (3485567971/2000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (2190654603/1250000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (7472667003/5000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (3007266829/2000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (1829167/4194304) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (7362817/16777216) := rpow_mid 5 (by norm_num) rp121 rp122 h1 h2
  have hx5 : (1834283/1048576) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1841877/1048576) := imul_nn (1834283/1048576) (1841877/1048576) hT hL5 (by norm_num)
  have hd5 := dtrig _ (1795/1024) (3797/1048576) (by norm_num) hx5
  have hc5 : (-1846892647/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-443914159/2500000000) := cos_encl2 _ (1795/1024) (isub (-1846892647/10000000000) (-443914159/2500000000) (imul_py (-90564029/500000000) (-1811268703/10000000000) pt74.1 hd5.1 (by norm_num)) (imul_px (-35612067/10000000000) (35612067/10000000000) pt74.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (4913985943/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (9841154027/10000000000) := sin_encl2 _ (1795/1024) (iadd (4913985943/5000000000) (9841154027/10000000000) (imul_nn (9834530717/10000000000) (2458648799/2500000000) pt74.2 hd5.1 (by norm_num)) (imul_nx (-6558831/10000000000) (6558831/10000000000) pt74.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-810523783/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-774376993/10000000000) := imul_px (-810523783/10000000000) (-774376993/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (4286051237/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (2159435039/5000000000) := imul_nn (4286051237/10000000000) (2159435039/5000000000) hp5 hs5 (by norm_num)
  have hS5 : (2077164509/1250000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (16750859831/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (19231385243/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (19355204223/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (6660173/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (1676739/4194304) := rpow_mid 6 (by norm_num) rp123 rp124 h1 h2
  have hx6 : (1021199/524288) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (1025265/524288) := imul_nn (1021199/524288) (1025265/524288) hT hL6 (by norm_num)
  have hd6 := dtrig _ (3997/2048) (2033/524288) (by norm_num) hx6
  have hc6 : (-187661161/500000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-460149951/1250000000) := cos_encl2 _ (3997/2048) (isub (-187661161/500000000) (-460149951/1250000000) (imul_py (-929306347/2500000000) (-5808121/15625000) pt75.1 hd6.1 (by norm_num)) (imul_px (-4499729/1250000000) (4499729/1250000000) pt75.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (1853790983/2000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (4648926417/5000000000) := sin_encl2 _ (3997/2048) (iadd (1853790983/2000000000) (4648926417/5000000000) (imul_nn (9283368977/10000000000) (2320859693/2500000000) pt75.2 hd6.1 (by norm_num)) (imul_nx (-7207031/5000000000) (7207031/5000000000) pt75.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-1500410021/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-1461352481/10000000000) := imul_px (-1500410021/10000000000) (-1461352481/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (3679564193/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (148678517/400000000) := imul_nn (3679564193/10000000000) (148678517/400000000) hp6 hs6 (by norm_num)
  have hS6 : (15116906051/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (305790147/200000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (5727737359/2500000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (5768041787/2500000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (768911/2097152) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (1549557/4194304) := rpow_mid 7 (by norm_num) rp125 rp126 h1 h2
  have hx7 : (2218175/1048576) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (2227009/1048576) := imul_nn (2218175/1048576) (2227009/1048576) hT hL7 (by norm_num)
  have hd7 := dtrig _ (4341/2048) (4417/1048576) (by norm_num) hx7
  have hc7 : (-656606679/1250000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-103618653/200000000) := cos_encl2 _ (4341/2048) (isub (-656606679/1250000000) (-103618653/200000000) (imul_py (-652114523/1250000000) (-2608434949/5000000000) pt76.1 hd7.1 (by norm_num)) (imul_px (-1123039/312500000) (1123039/312500000) pt76.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (1701858009/2000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (8553316999/10000000000) := sin_encl2 _ (4341/2048) (iadd (1701858009/2000000000) (8553316999/10000000000) (imul_nn (2132816419/2500000000) (1066417671/1250000000) pt76.2 hd7.1 (by norm_num)) (imul_nx (-21975631/10000000000) (21975631/10000000000) pt76.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-1940630867/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-1899564793/10000000000) := imul_px (-1940630867/10000000000) (-1899564793/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (779972877/2500000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (3159964617/10000000000) := imul_nn (779972877/2500000000) (3159964617/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (823517199/625000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (13389942557/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (1626927559/625000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (5246426353/2000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (2871005/8388608) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (2894423/8388608) := rpow_mid 8 (by norm_num) rp127 rp128 h1 h2
  have hx8 : (1185195/524288) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (1189973/524288) := imul_nn (1185195/524288) (1189973/524288) hT hL8 (by norm_num)
  have hd8 := dtrig _ (4639/2048) (2389/524288) (by norm_num) hx8
  have hc8 : (-402112729/625000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-6363703623/10000000000) := cos_encl2 _ (4639/2048) (isub (-402112729/625000000) (-6363703623/10000000000) (imul_py (-6398786859/10000000000) (-1599680107/2500000000) pt77.1 hd8.1 (by norm_num)) (imul_px (-7003361/2000000000) (7003361/2000000000) pt77.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8 : (765552253/1000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (7713916451/10000000000) := sin_encl2 _ (4639/2048) (iadd (765552253/1000000000) (7713916451/10000000000) (imul_nn (19211699/25000000) (7684759381/10000000000) pt77.2 hd8.1 (by norm_num)) (imul_nx (-2915707/1000000000) (2915707/1000000000) pt77.1 hd8.2 (by norm_num)) (by norm_num))
  have hr8 : (-2219933189/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-544495133/2500000000) := imul_px (-2219933189/10000000000) (-544495133/2500000000) hp8 hc8 (by norm_num)
  have hi8 : (655026539/2500000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (532325201/2000000000) := imul_nn (655026539/2500000000) (532325201/2000000000) hp8 hs8 (by norm_num)
  have hS8 : (2191268399/2000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (448478481/400000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (286509471/100000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (2889375777/1000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (5403665/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (5450249/16777216) := rpow_mid 9 (by norm_num) rp129 rp130 h1 h2
  have hx9 : (2504653/1048576) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (2514995/1048576) := imul_nn (2504653/1048576) (2514995/1048576) hT hL9 (by norm_num)
  have hd9 := dtrig _ (2451/1024) (5171/1048576) (by norm_num) hx9
  have hc9 : (-1472758479/2000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-7296615633/10000000000) := cos_encl2 _ (2451/1024) (isub (-1472758479/2000000000) (-7296615633/10000000000) (imul_py (-7330248581/10000000000) (-7330159447/10000000000) pt78.1 hd9.1 (by norm_num)) (imul_px (-16771907/5000000000) (16771907/5000000000) pt78.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9 : (6765787041/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (341908363/500000000) := sin_encl2 _ (2451/1024) (iadd (6765787041/10000000000) (341908363/500000000) (imul_nn (1360387159/2000000000) (3401009253/5000000000) pt78.2 hd9.1 (by norm_num)) (imul_nx (-18074377/5000000000) (18074377/5000000000) pt78.1 hd9.2 (by norm_num)) (by norm_num))
  have hr9 : (-299025343/1250000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-117505987/500000000) := imul_px (-299025343/1250000000) (-117505987/500000000) hp9 hc9 (by norm_num)
  have hi9 : (136196787/625000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (27768101/125000000) := imul_nn (136196787/625000000) (27768101/125000000) hp9 hs9 (by norm_num)
  have hS9 : (8564139251/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (1772368457/2000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (7707523923/2500000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (622304117/200000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2558967/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (1291045/4194304) := rpow_mid 10 (by norm_num) rp131 rp132 h1 h2
  have hx10 : (2624755/1048576) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (2635533/1048576) := imul_nn (2624755/1048576) (2635533/1048576) hT hL10 (by norm_num)
  have hd10 := dtrig _ (5137/2048) (5389/1048576) (by norm_num) hx10
  have hc10 : (-40456261/50000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (-8030316233/10000000000) := cos_encl2 _ (5137/2048) (isub (-40456261/50000000) (-8030316233/10000000000) (imul_py (-1612167489/2000000000) (-2015182747/2500000000) pt79.1 hd10.1 (by norm_num)) (imul_px (-6082951/2000000000) (6082951/2000000000) pt79.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10 : (2938254607/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (2979721159/5000000000) := sin_encl2 _ (5137/2048) (iadd (2938254607/5000000000) (2979721159/5000000000) (imul_nn (5917936687/10000000000) (1183602969/2000000000) pt79.2 hd10.1 (by norm_num)) (imul_nx (-41427473/10000000000) (41427473/10000000000) pt79.1 hd10.2 (by norm_num)) (by norm_num))
  have hr10 : (-99622447/400000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (-2449669151/10000000000) := imul_px (-99622447/400000000) (-2449669151/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (896322319/5000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (1834370663/10000000000) := imul_nn (896322319/5000000000) (1834370663/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (1518394519/2500000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (3206086567/5000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (3262274033/1000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (32949576513/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (4872497/16777216) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (1229589/4194304) := rpow_mid 11 (by norm_num) rp133 rp134 h1 h2
  have hx11 : (1366585/524288) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (1372103/524288) := imul_nn (1366585/524288) (1372103/524288) hT hL11 (by norm_num)
  have hd11 := dtrig _ (5349/2048) (2759/524288) (by norm_num) hx11
  have hc11 : (-4327897267/5000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-34409957/40000000) := cos_encl2 _ (5349/2048) (isub (-4327897267/5000000000) (-34409957/40000000) (imul_py (-4314600817/5000000000) (-172581643/200000000) pt80.1 hd11.1 (by norm_num)) (imul_px (-265929/100000000) (265929/100000000) pt80.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11 : (2503961333/5000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (2549406413/5000000000) := sin_encl2 _ (5349/2048) (iadd (2503961333/5000000000) (2549406413/5000000000) (imul_nn (126333319/250000000) (1263350683/2500000000) pt80.2 hd11.1 (by norm_num)) (imul_nx (-22705047/5000000000) (22705047/5000000000) pt80.1 hd11.2 (by norm_num)) (by norm_num))
  have hr11 : (-1268752783/5000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-2498364631/10000000000) := imul_px (-1268752783/5000000000) (-2498364631/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (90901137/625000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (149475197/1000000000) := imul_nn (90901137/625000000) (149475197/1000000000) hp11 hs11 (by norm_num)
  have hS11 : (353607251/1000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (3913808503/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (17038579261/5000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (34444328483/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (2329361/8388608) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (588021/2097152) := rpow_mid 12 (by norm_num) rp135 rp136 h1 h2
  have hx12 : (2832249/1048576) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (2843783/1048576) := imul_nn (2832249/1048576) (2843783/1048576) hT hL12 (by norm_num)
  have hd12 := dtrig _ (5543/2048) (5767/1048576) (by norm_num) hx12
  have hc12 : (-909167041/1000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-4522587253/5000000000) := cos_encl2 _ (5543/2048) (isub (-909167041/1000000000) (-4522587253/5000000000) (imul_py (-1813698207/2000000000) (-9068353881/10000000000) pt81.1 hd12.1 (by norm_num)) (imul_px (-37087/16000000) (37087/16000000) pt81.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12 : (832923119/2000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (2132214917/5000000000) := sin_encl2 _ (5543/2048) (iadd (832923119/2000000000) (2132214917/5000000000) (imul_nn (4214490843/10000000000) (2107277293/5000000000) pt81.2 hd12.1 (by norm_num)) (imul_nx (-3117203/625000000) (3117203/625000000) pt81.1 hd12.2 (by norm_num)) (by norm_num))
  have hr12 : (-1274607927/5000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-313959669/1250000000) := imul_px (-1274607927/5000000000) (-313959669/1250000000) hp12 hc12 (by norm_num)
  have hi12 : (57821829/500000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (597852301/5000000000) := imul_nn (57821829/500000000) (597852301/5000000000) hp12 hs12 (by norm_num)
  have hS12 : (61678541/625000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (1402131151/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (17616797551/5000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (7128006617/2000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have e1 := imul_py (-42789647/625000000) (-119502173/2500000000) hM hS12 (by norm_num)
  have e2 := imul_nn (766055431/200000000) (1944887743/500000000) hT hI12 (by norm_num)
  have e3 := icmul (-3823823781/1250000000) (-941879007/312500000) (((12:ℕ)):ℝ) (by positivity) hr12 (by norm_num)
  have hPR : (140550939/200000000) ≤ PRe 12 σ t ∧ PRe 12 σ t ≤ (1034952243/1250000000) := iadd (140550939/200000000) (1034952243/1250000000) (iadd (18809068599/5000000000) (4802468271/1250000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (536410561/5000000000) (765147351/5000000000) hT hS12 (by norm_num)
  have f2 := imul_py (-3480471981/2000000000) (-17066272627/10000000000) hM hI12 (by norm_num)
  have f3 := icmul (173465487/125000000) (1793556903/1250000000) (((12:ℕ)):ℝ) (by positivity) hi12 (by norm_num)
  have hPI : (151625541/400000000) ≤ PIm 12 σ t ∧ PIm 12 σ t ≤ (5055415647/10000000000) := isub (151625541/400000000) (5055415647/10000000000) (isub (18139093749/10000000000) (18932654607/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (140550939/200000000)^2 ≤ PRe 12 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (151625541/400000000)^2 ≤ PIm 12 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 12 σ t (131/256) (33/64) (1397/1280) (588021/2097152) (140550939/200000000) (151625541/400000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp12.2 hdR hdI (by norm_num)

theorem cover (σ t : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (33/64)) (h3 : (693/640) ≤ t) (h4 : t ≤ (1397/1280)) : ZC σ t := by
  rcases le_total σ (65/128) with g1 | g1
  · 
    rcases le_total t (2783/2560) with g2 | g2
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
    rcases le_total t (2783/2560) with g5 | g5
    · 
      rcases le_total σ (131/256) with g6 | g6
      · 
        exact bx4 σ t g1 g6 h3 g5
      · 
        exact bx5 σ t g6 h2 h3 g5
    · 
      rcases le_total σ (131/256) with g7 | g7
      · 
        exact bx6 σ t g1 g7 g5 h4
      · 
        exact bx7 σ t g7 h2 g5 h4

theorem zeta_ne_zero_rect (s : ℂ) : (1/2) ≤ s.re → s.re ≤ (33/64) → (693/640) ≤ |s.im| → |s.im| ≤ (1397/1280) → riemannZeta s ≠ 0 := by
  intro h1 h2 h0 h3
  exact zeta_of_ZC s (by linarith) (by linarith) (cover s.re |s.im| h1 h2 h0 h3)

end RB_T110_c38
end EM

#print axioms EM.RB_T110_c38.zeta_ne_zero_rect
