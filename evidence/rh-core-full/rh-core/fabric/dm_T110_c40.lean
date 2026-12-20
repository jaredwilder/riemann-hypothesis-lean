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

namespace RB_T110_c40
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

theorem pt0 : ((1825890371/2500000000) ≤ Real.cos (385/512) ∧ Real.cos (385/512) ≤ (1460712297/2000000000)) ∧ ((1707666347/2500000000) ≤ Real.sin (385/512) ∧ Real.sin (385/512) ≤ (6830665389/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp1 : (11672111/16777216) ≤ (((2:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 2 (by norm_num) (67/128) 67 128 (11672111/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp2 : (((2:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (11735495/16777216) :=
  rpow_hi 2 (by norm_num) (33/64) 66 128 (11735495/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt3 : ((3699003823/10000000000) ≤ Real.cos (2441/2048) ∧ Real.cos (2441/2048) ≤ (231187739/625000000)) ∧ ((9290714219/10000000000) ≤ Real.sin (2441/2048) ∧ Real.sin (2441/2048) ≤ (464535711/500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp4 : (9440101/16777216) ≤ (((3:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 3 (by norm_num) (67/128) 67 128 (9440101/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp5 : (((3:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (4760739/8388608) :=
  rpow_hi 3 (by norm_num) (33/64) 66 128 (4760739/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt6 : ((668402071/10000000000) ≤ Real.cos (385/256) ∧ Real.cos (385/256) ≤ (83550259/1250000000)) ∧ ((155900577/156250000) ≤ Real.sin (385/256) ∧ Real.sin (385/256) ≤ (9977636929/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp7 : (8120429/16777216) ≤ (((4:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 4 (by norm_num) (67/128) 67 128 (8120429/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp8 : (((4:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (2052215/4194304) :=
  rpow_hi 4 (by norm_num) (33/64) 66 128 (2052215/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt9 : ((-348802021/2000000000) ≤ Real.cos (447/256) ∧ Real.cos (447/256) ≤ (-218001263/1250000000)) ∧ ((1969349423/2000000000) ≤ Real.sin (447/256) ∧ Real.sin (447/256) ≤ (2461686779/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp10 : (3612623/8388608) ≤ (((5:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 5 (by norm_num) (67/128) 67 128 (3612623/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp11 : (((5:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (7316673/16777216) :=
  rpow_hi 5 (by norm_num) (33/64) 66 128 (7316673/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt12 : ((-3644585821/10000000000) ≤ Real.cos (3981/2048) ∧ Real.cos (3981/2048) ≤ (-182229291/500000000)) ∧ ((1164024499/1250000000) ≤ Real.sin (3981/2048) ∧ Real.sin (3981/2048) ≤ (9312195993/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp13 : (820949/2097152) ≤ (((6:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 6 (by norm_num) (67/128) 67 128 (820949/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp14 : (((6:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (3330089/8388608) :=
  rpow_hi 6 (by norm_num) (33/64) 66 128 (3330089/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt15 : ((-5145920469/10000000000) ≤ Real.cos (1081/512) ∧ Real.cos (1081/512) ≤ (-1286480117/2500000000)) ∧ ((4287175717/5000000000) ≤ Real.sin (1081/512) ∧ Real.sin (1081/512) ≤ (1714870287/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp16 : (378655/1048576) ≤ (((7:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 7 (by norm_num) (67/128) 67 128 (378655/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp17 : (((7:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (6151293/16777216) :=
  rpow_hi 7 (by norm_num) (33/64) 66 128 (6151293/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt18 : ((-3165499377/5000000000) ≤ Real.cos (4621/2048) ∧ Real.cos (4621/2048) ≤ (-6330998753/10000000000)) ∧ ((7740701181/10000000000) ≤ Real.sin (4621/2048) ∧ Real.sin (4621/2048) ≤ (3870350591/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp19 : (5649481/16777216) ≤ (((8:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 8 (by norm_num) (67/128) 67 128 (5649481/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp20 : (((8:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (5742015/16777216) :=
  rpow_hi 8 (by norm_num) (33/64) 66 128 (5742015/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt21 : ((-226983567/312500000) ≤ Real.cos (2441/1024) ∧ Real.cos (2441/1024) ≤ (-7263474143/10000000000)) ∧ ((6873277483/10000000000) ≤ Real.sin (2441/1024) ∧ Real.sin (2441/1024) ≤ (1718319371/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp22 : (2655849/8388608) ≤ (((9:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 9 (by norm_num) (67/128) 67 128 (2655849/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp23 : (((9:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (2701835/8388608) :=
  rpow_hi 9 (by norm_num) (33/64) 66 128 (2701835/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt24 : ((-3999865987/5000000000) ≤ Real.cos (1279/512) ∧ Real.cos (1279/512) ≤ (-7999731973/10000000000)) ∧ ((750044669/1250000000) ≤ Real.sin (1279/512) ∧ Real.sin (1279/512) ≤ (6000357353/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp25 : (5026691/16777216) ≤ (((10:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 10 (by norm_num) (67/128) 67 128 (5026691/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp26 : (((10:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (5117939/16777216) :=
  rpow_hi 10 (by norm_num) (33/64) 66 128 (5117939/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt27 : ((-428846589/500000000) ≤ Real.cos (333/128) ∧ Real.cos (333/128) ≤ (-8576931779/10000000000)) ∧ ((321351159/625000000) ≤ Real.sin (333/128) ∧ Real.sin (333/128) ≤ (1028323709/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp28 : (4782067/16777216) ≤ (((11:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 11 (by norm_num) (67/128) 67 128 (4782067/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp29 : (((11:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (2436251/8388608) :=
  rpow_hi 11 (by norm_num) (33/64) 66 128 (2436251/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt30 : ((-2255673787/2500000000) ≤ Real.cos (5521/2048) ∧ Real.cos (5521/2048) ≤ (-9022695147/10000000000)) ∧ ((269482811/625000000) ≤ Real.sin (5521/2048) ∧ Real.sin (5521/2048) ≤ (4311724977/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp31 : (4569153/16777216) ≤ (((12:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 12 (by norm_num) (67/128) 67 128 (4569153/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp32 : (((12:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (4658727/16777216) :=
  rpow_hi 12 (by norm_num) (33/64) 66 128 (4658727/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt33 : ((-936291553/1000000000) ≤ Real.cos (5699/2048) ∧ Real.cos (5699/2048) ≤ (-9362915529/10000000000)) ∧ ((1756118787/5000000000) ≤ Real.sin (5699/2048) ∧ Real.sin (5699/2048) ≤ (140489503/400000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp34 : (4381673/16777216) ≤ (((13:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 13 (by norm_num) (67/128) 67 128 (4381673/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp35 : (((13:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (2235183/8388608) :=
  rpow_hi 13 (by norm_num) (33/64) 66 128 (2235183/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt36 : ((-9615207211/10000000000) ≤ Real.cos (733/256) ∧ Real.cos (733/256) ≤ (-961520721/1000000000)) ∧ ((549464841/2000000000) ≤ Real.sin (733/256) ∧ Real.sin (733/256) ≤ (1373662103/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp37 : (2107479/8388608) ≤ (((14:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 14 (by norm_num) (67/128) 67 128 (2107479/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp38 : (((14:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (268923/1048576) :=
  rpow_hi 14 (by norm_num) (33/64) 66 128 (268923/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt39 : ((3641759227/5000000000) ≤ Real.cos (773/1024) ∧ Real.cos (773/1024) ≤ (1456703691/2000000000)) ∧ ((1713008299/2500000000) ≤ Real.sin (773/1024) ∧ Real.sin (773/1024) ≤ (6852033197/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt40 : ((913398773/2500000000) ≤ Real.cos (2451/2048) ∧ Real.cos (2451/2048) ≤ (3653595093/10000000000)) ∧ ((1163583117/1250000000) ≤ Real.sin (2451/2048) ∧ Real.sin (2451/2048) ≤ (9308664937/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt41 : ((605054421/10000000000) ≤ Real.cos (3093/2048) ∧ Real.cos (3093/2048) ≤ (302527211/5000000000)) ∧ ((9981678673/10000000000) ≤ Real.sin (3093/2048) ∧ Real.sin (3093/2048) ≤ (4990839337/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt42 : ((-90564029/500000000) ≤ Real.cos (1795/1024) ∧ Real.cos (1795/1024) ≤ (-1811280579/10000000000)) ∧ ((1966919039/2000000000) ≤ Real.sin (1795/1024) ∧ Real.sin (1795/1024) ≤ (2458648799/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt43 : ((-929306347/2500000000) ≤ Real.cos (3997/2048) ∧ Real.cos (3997/2048) ≤ (-3717225387/10000000000)) ∧ ((9283438771/10000000000) ≤ Real.sin (3997/2048) ∧ Real.sin (3997/2048) ≤ (2320859693/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt44 : ((-652114523/1250000000) ≤ Real.cos (4341/2048) ∧ Real.cos (4341/2048) ≤ (-5216916183/10000000000)) ∧ ((8531341367/10000000000) ≤ Real.sin (4341/2048) ∧ Real.sin (4341/2048) ≤ (1066417671/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt45 : ((-6398786859/10000000000) ≤ Real.cos (4639/2048) ∧ Real.cos (4639/2048) ≤ (-3199393429/5000000000)) ∧ ((384237969/500000000) ≤ Real.sin (4639/2048) ∧ Real.sin (4639/2048) ≤ (7684759381/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt46 : ((-7330248581/10000000000) ≤ Real.cos (2451/1024) ∧ Real.cos (2451/1024) ≤ (-366512429/500000000)) ∧ ((1360403701/2000000000) ≤ Real.sin (2451/1024) ∧ Real.sin (2451/1024) ≤ (3401009253/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt47 : ((-1612167489/2000000000) ≤ Real.cos (5137/2048) ∧ Real.cos (5137/2048) ≤ (-2015209361/2500000000)) ∧ ((1479503711/2500000000) ≤ Real.sin (5137/2048) ∧ Real.sin (5137/2048) ≤ (1183602969/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt48 : ((-4314600817/5000000000) ≤ Real.cos (5349/2048) ∧ Real.cos (5349/2048) ≤ (-8629201633/10000000000)) ∧ ((5053402731/10000000000) ≤ Real.sin (5349/2048) ∧ Real.sin (5349/2048) ≤ (1263350683/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt49 : ((-1813698207/2000000000) ≤ Real.cos (5543/2048) ∧ Real.cos (5543/2048) ≤ (-4534245517/5000000000)) ∧ ((842910917/2000000000) ≤ Real.sin (5543/2048) ∧ Real.sin (5543/2048) ≤ (2107277293/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt50 : ((-470088417/500000000) ≤ Real.cos (2861/1024) ∧ Real.cos (2861/1024) ≤ (-9401768339/10000000000)) ∧ ((3406868369/10000000000) ≤ Real.sin (2861/1024) ∧ Real.sin (2861/1024) ≤ (340686837/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt51 : ((-2411363489/2500000000) ≤ Real.cos (5887/2048) ∧ Real.cos (5887/2048) ≤ (-1929090791/2000000000)) ∧ ((1319584971/5000000000) ≤ Real.sin (5887/2048) ∧ Real.sin (5887/2048) ≤ (2639169943/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt52 : ((-981646373/1000000000) ≤ Real.cos (6041/2048) ∧ Real.cos (6041/2048) ≤ (-9816463729/10000000000)) ∧ ((238387809/1250000000) ≤ Real.sin (6041/2048) ∧ Real.sin (6041/2048) ≤ (1907102473/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp53 : (4065457/16777216) ≤ (((15:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 15 (by norm_num) (67/128) 67 128 (4065457/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp54 : (((15:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (2076195/8388608) :=
  rpow_hi 15 (by norm_num) (33/64) 66 128 (2076195/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt55 : ((3646773897/5000000000) ≤ Real.cos (1543/2048) ∧ Real.cos (1543/2048) ≤ (1458709559/2000000000)) ∧ ((855169579/1250000000) ≤ Real.sin (1543/2048) ∧ Real.sin (1543/2048) ≤ (6841356633/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp56 : (11609075/16777216) ≤ (((2:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 2 (by norm_num) (17/32) 68 128 (11609075/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp57 : (((2:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (2918029/4194304) :=
  rpow_hi 2 (by norm_num) (67/128) 67 128 (2918029/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt58 : ((3676310413/10000000000) ≤ Real.cos (1223/1024) ∧ Real.cos (1223/1024) ≤ (1838155207/5000000000)) ∧ ((9299717293/10000000000) ≤ Real.sin (1223/1024) ∧ Real.sin (1223/1024) ≤ (4649858647/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp59 : (146241/262144) ≤ (((3:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 3 (by norm_num) (17/32) 68 128 (146241/262144) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp60 : (((3:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (4720053/8388608) :=
  rpow_hi 3 (by norm_num) (67/128) 67 128 (4720053/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt61 : ((319583943/5000000000) ≤ Real.cos (1543/1024) ∧ Real.cos (1543/1024) ≤ (639167887/10000000000)) ∧ ((1995910463/2000000000) ≤ Real.sin (1543/1024) ∧ Real.sin (1543/1024) ≤ (2494888079/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp62 : (2008239/4194304) ≤ (((4:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 4 (by norm_num) (17/32) 68 128 (2008239/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp63 : (((4:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (4060217/8388608) :=
  rpow_hi 4 (by norm_num) (67/128) 67 128 (4060217/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt64 : ((-888827863/5000000000) ≤ Real.cos (3583/2048) ∧ Real.cos (3583/2048) ≤ (-71106229/400000000)) ∧ ((9840728637/10000000000) ≤ Real.sin (3583/2048) ∧ Real.sin (3583/2048) ≤ (4920364319/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp65 : (3567483/8388608) ≤ (((5:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 5 (by norm_num) (17/32) 68 128 (3567483/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp66 : (((5:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (7225251/16777216) :=
  rpow_hi 5 (by norm_num) (67/128) 67 128 (7225251/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt67 : ((-460116711/1250000000) ≤ Real.cos (3989/2048) ∧ Real.cos (3989/2048) ≤ (-3680933687/10000000000)) ∧ ((4648944159/5000000000) ≤ Real.sin (3989/2048) ∧ Real.sin (3989/2048) ≤ (9297888319/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp68 : (6476299/16777216) ≤ (((6:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 6 (by norm_num) (17/32) 68 128 (6476299/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp69 : (((6:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (6567597/16777216) :=
  rpow_hi 6 (by norm_num) (67/128) 67 128 (6567597/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt70 : ((-1294843671/2500000000) ≤ Real.cos (1083/512) ∧ Real.cos (1083/512) ≤ (-5179374683/10000000000)) ∧ ((8554184817/10000000000) ≤ Real.sin (1083/512) ∧ Real.sin (1083/512) ≤ (4277092409/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp71 : (5967073/16777216) ≤ (((7:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 7 (by norm_num) (17/32) 68 128 (5967073/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp72 : (((7:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (6058485/16777216) :=
  rpow_hi 7 (by norm_num) (67/128) 67 128 (6058485/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt73 : ((-3182477133/5000000000) ≤ Real.cos (2315/1024) ∧ Real.cos (2315/1024) ≤ (-1272990853/2000000000)) ∧ ((1542560951/2000000000) ≤ Real.sin (2315/1024) ∧ Real.sin (2315/1024) ≤ (1928201189/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp74 : (5558443/16777216) ≤ (((8:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 8 (by norm_num) (17/32) 68 128 (5558443/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp75 : (((8:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (2824743/8388608) :=
  rpow_hi 8 (by norm_num) (67/128) 67 128 (2824743/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt76 : ((-7296948349/10000000000) ≤ Real.cos (1223/512) ∧ Real.cos (1223/512) ≤ (-1824237087/2500000000)) ∧ ((3418864753/5000000000) ≤ Real.sin (1223/512) ∧ Real.sin (1223/512) ≤ (6837729507/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp77 : (326331/1048576) ≤ (((9:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 9 (by norm_num) (17/32) 68 128 (326331/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp78 : (((9:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (5311703/16777216) :=
  rpow_hi 9 (by norm_num) (67/128) 67 128 (5311703/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt79 : ((-8028935113/10000000000) ≤ Real.cos (2563/1024) ∧ Real.cos (2563/1024) ≤ (-1003616889/1250000000)) ∧ ((2980612393/5000000000) ≤ Real.sin (2563/1024) ∧ Real.sin (2563/1024) ≤ (5961224787/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp80 : (2468537/8388608) ≤ (((10:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 10 (by norm_num) (17/32) 68 128 (2468537/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp81 : (((10:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (628337/2097152) :=
  rpow_hi 10 (by norm_num) (67/128) 67 128 (628337/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt82 : ((-4302212023/5000000000) ≤ Real.cos (5339/2048) ∧ Real.cos (5339/2048) ≤ (-1720884809/2000000000)) ∧ ((636934637/1250000000) ≤ Real.sin (5339/2048) ∧ Real.sin (5339/2048) ≤ (5095477097/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp83 : (1173329/4194304) ≤ (((11:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 11 (by norm_num) (17/32) 68 128 (1173329/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp84 : (((11:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (597759/2097152) :=
  rpow_hi 11 (by norm_num) (67/128) 67 128 (597759/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt85 : ((-904572357/1000000000) ≤ Real.cos (1383/512) ∧ Real.cos (1383/512) ≤ (-9045723569/10000000000)) ∧ ((2131600637/5000000000) ≤ Real.sin (1383/512) ∧ Real.sin (1383/512) ≤ (170528051/400000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp86 : (2240653/8388608) ≤ (((12:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 12 (by norm_num) (17/32) 68 128 (2240653/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp87 : (((12:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (2284579/8388608) :=
  rpow_hi 12 (by norm_num) (67/128) 67 128 (2284579/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt88 : ((-1876666841/2000000000) ≤ Real.cos (5711/2048) ∧ Real.cos (5711/2048) ≤ (-2345833551/2500000000)) ∧ ((864329191/2500000000) ≤ Real.sin (5711/2048) ∧ Real.sin (5711/2048) ≤ (691463353/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp89 : (536843/2097152) ≤ (((13:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 13 (by norm_num) (17/32) 68 128 (536843/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp90 : (((13:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (2190839/8388608) :=
  rpow_hi 13 (by norm_num) (67/128) 67 128 (2190839/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt91 : ((-9631139667/10000000000) ≤ Real.cos (1469/512) ∧ Real.cos (1469/512) ≤ (-4815569833/5000000000)) ∧ ((1345469131/5000000000) ≤ Real.sin (1469/512) ∧ Real.sin (1469/512) ≤ (2690938263/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp92 : (4128945/16777216) ≤ (((14:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 14 (by norm_num) (17/32) 68 128 (4128945/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp93 : (((14:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (4214963/16777216) :=
  rpow_hi 14 (by norm_num) (67/128) 67 128 (4214963/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt94 : ((-1961024171/2000000000) ≤ Real.cos (6029/2048) ∧ Real.cos (6029/2048) ≤ (-4902560427/5000000000)) ∧ ((491146937/2500000000) ≤ Real.sin (6029/2048) ∧ Real.sin (6029/2048) ≤ (1964587749/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp95 : (3980349/16777216) ≤ (((15:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 15 (by norm_num) (17/32) 68 128 (3980349/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp96 : (((15:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (2032731/8388608) :=
  rpow_hi 15 (by norm_num) (67/128) 67 128 (2032731/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt97 : ((-2479728653/2500000000) ≤ Real.cos (6173/2048) ∧ Real.cos (6173/2048) ≤ (-9918914611/10000000000)) ∧ ((1270878803/10000000000) ≤ Real.sin (6173/2048) ∧ Real.sin (6173/2048) ≤ (317719701/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp98 : (3846191/16777216) ≤ (((16:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 16 (by norm_num) (17/32) 68 128 (3846191/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp99 : (((16:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (3930417/16777216) :=
  rpow_hi 16 (by norm_num) (67/128) 67 128 (3930417/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt100 : ((-499054289/500000000) ≤ Real.cos (1577/512) ∧ Real.cos (1577/512) ≤ (-9981085779/10000000000)) ∧ ((614757403/10000000000) ≤ Real.sin (1577/512) ∧ Real.sin (1577/512) ≤ (153689351/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp101 : (3724291/16777216) ≤ (((17:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 17 (by norm_num) (17/32) 68 128 (3724291/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp102 : (((17:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (1903825/8388608) :=
  rpow_hi 17 (by norm_num) (67/128) 67 128 (1903825/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt103 : ((-1999999753/2000000000) ≤ Real.cos (6435/2048) ∧ Real.cos (6435/2048) ≤ (-2499999691/2500000000)) ∧ ((-2485951/5000000000) ≤ Real.sin (6435/2048) ∧ Real.sin (6435/2048) ≤ (-4971901/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp104 : (3612901/16777216) ≤ (((18:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 18 (by norm_num) (17/32) 68 128 (3612901/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp105 : (((18:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (3695417/16777216) :=
  rpow_hi 18 (by norm_num) (67/128) 67 128 (3695417/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt106 : ((7263412909/10000000000) ≤ Real.cos (97/128) ∧ Real.cos (97/128) ≤ (726341291/1000000000)) ∧ ((6873342193/10000000000) ≤ Real.sin (97/128) ∧ Real.sin (97/128) ≤ (3436671097/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt107 : ((1806326363/5000000000) ≤ Real.cos (615/512) ∧ Real.cos (615/512) ≤ (3612652727/10000000000)) ∧ ((4662315419/5000000000) ≤ Real.sin (615/512) ∧ Real.sin (615/512) ≤ (9324630839/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt108 : ((54655797/1000000000) ≤ Real.cos (3105/2048) ∧ Real.cos (3105/2048) ≤ (546557971/10000000000)) ∧ ((9985052547/10000000000) ≤ Real.sin (3105/2048) ∧ Real.sin (3105/2048) ≤ (2496263137/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt109 : ((-939233207/5000000000) ≤ Real.cos (901/512) ∧ Real.cos (901/512) ≤ (-1878466413/10000000000)) ∧ ((4910991853/5000000000) ≤ Real.sin (901/512) ∧ Real.sin (901/512) ≤ (9821983707/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt110 : ((-947409519/2500000000) ≤ Real.cos (4013/2048) ∧ Real.cos (4013/2048) ≤ (-151585523/400000000)) ∧ ((1156764367/1250000000) ≤ Real.sin (4013/2048) ∧ Real.sin (4013/2048) ≤ (9254114937/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt111 : ((-132188811/250000000) ≤ Real.cos (2179/1024) ∧ Real.cos (2179/1024) ≤ (-5287552439/10000000000)) ∧ ((8487743469/10000000000) ≤ Real.sin (2179/1024) ∧ Real.sin (2179/1024) ≤ (848774347/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt112 : ((-1616520169/2500000000) ≤ Real.cos (4657/2048) ∧ Real.cos (4657/2048) ≤ (-258643227/400000000)) ∧ ((3814111977/5000000000) ≤ Real.sin (4657/2048) ∧ Real.sin (4657/2048) ≤ (1525644791/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt113 : ((-924129611/1250000000) ≤ Real.cos (4921/2048) ∧ Real.cos (4921/2048) ≤ (-7393036887/10000000000)) ∧ ((269348861/400000000) ≤ Real.sin (4921/2048) ∧ Real.sin (4921/2048) ≤ (3366860763/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt114 : ((-1014780659/1250000000) ≤ Real.cos (5157/2048) ∧ Real.cos (5157/2048) ≤ (-8118245271/10000000000)) ∧ ((5839014789/10000000000) ≤ Real.sin (5157/2048) ∧ Real.sin (5157/2048) ≤ (583901479/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt115 : ((-8680564199/10000000000) ≤ Real.cos (2685/1024) ∧ Real.cos (2685/1024) ≤ (-4340282099/5000000000)) ∧ ((1241163899/2500000000) ≤ Real.sin (2685/1024) ∧ Real.sin (2685/1024) ≤ (4964655597/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt116 : ((-4556620239/5000000000) ≤ Real.cos (5565/2048) ∧ Real.cos (5565/2048) ≤ (-9113240477/10000000000)) ∧ ((4116897861/10000000000) ≤ Real.sin (5565/2048) ∧ Real.sin (5565/2048) ≤ (2058448931/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt117 : ((-2359455601/2500000000) ≤ Real.cos (359/128) ∧ Real.cos (359/128) ≤ (-9437822403/10000000000)) ∧ ((826419547/2500000000) ≤ Real.sin (359/128) ∧ Real.sin (359/128) ≤ (3305678189/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt118 : ((-2418621049/2500000000) ≤ Real.cos (2955/1024) ∧ Real.cos (2955/1024) ≤ (-1934896839/2000000000)) ∧ ((2530682821/10000000000) ≤ Real.sin (2955/1024) ∧ Real.sin (2955/1024) ≤ (1265341411/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt119 : ((-9838138041/10000000000) ≤ Real.cos (6065/2048) ∧ Real.cos (6065/2048) ≤ (-245953451/250000000)) ∧ ((27999023/156250000) ≤ Real.sin (6065/2048) ∧ Real.sin (6065/2048) ≤ (1791937473/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt120 : ((-4969860371/5000000000) ≤ Real.cos (6209/2048) ∧ Real.cos (6209/2048) ≤ (-9939720741/10000000000)) ∧ ((1096335521/10000000000) ≤ Real.sin (6209/2048) ∧ Real.sin (6209/2048) ≤ (548167761/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp121 : (982603/4194304) ≤ (((16:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 16 (by norm_num) (67/128) 67 128 (982603/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp122 : (((16:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (2008241/8388608) :=
  rpow_hi 16 (by norm_num) (33/64) 66 128 (2008241/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt123 : ((3621622511/5000000000) ≤ Real.cos (779/1024) ∧ Real.cos (779/1024) ≤ (7243245023/10000000000)) ∧ ((1378918439/2000000000) ≤ Real.sin (779/1024) ∧ Real.sin (779/1024) ≤ (1723648049/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt124 : ((445884927/1250000000) ≤ Real.cos (1235/1024) ∧ Real.cos (1235/1024) ≤ (3567079417/10000000000)) ∧ ((2335539879/2500000000) ≤ Real.sin (1235/1024) ∧ Real.sin (1235/1024) ≤ (9342159517/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt125 : ((122010689/2500000000) ≤ Real.cos (3117/2048) ∧ Real.cos (3117/2048) ≤ (488042757/10000000000)) ∧ ((9988083613/10000000000) ≤ Real.sin (3117/2048) ∧ Real.sin (3117/2048) ≤ (4994041807/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt126 : ((-1950353743/10000000000) ≤ Real.cos (3619/2048) ∧ Real.cos (3619/2048) ≤ (-975176871/5000000000)) ∧ ((1961592417/2000000000) ≤ Real.sin (3619/2048) ∧ Real.sin (3619/2048) ≤ (4903981043/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt127 : ((-3861819463/10000000000) ≤ Real.cos (4029/2048) ∧ Real.cos (4029/2048) ≤ (-1930909731/5000000000)) ∧ ((4612113139/5000000000) ≤ Real.sin (4029/2048) ∧ Real.sin (4029/2048) ≤ (9224226279/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt128 : ((-5357824369/10000000000) ≤ Real.cos (4375/2048) ∧ Real.cos (4375/2048) ≤ (-334864023/625000000)) ∧ ((8443560743/10000000000) ≤ Real.sin (4375/2048) ∧ Real.sin (4375/2048) ≤ (1055445093/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt129 : ((-6532875007/10000000000) ≤ Real.cos (4675/2048) ∧ Real.cos (4675/2048) ≤ (-3266437503/5000000000)) ∧ ((7571099269/10000000000) ≤ Real.sin (4675/2048) ∧ Real.sin (4675/2048) ≤ (757109927/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt130 : ((-7455188887/10000000000) ≤ Real.cos (1235/512) ∧ Real.cos (1235/512) ≤ (-3727594443/5000000000)) ∧ ((833105623/1250000000) ≤ Real.sin (1235/512) ∧ Real.sin (1235/512) ≤ (1332968997/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt131 : ((-817487889/1000000000) ≤ Real.cos (5177/2048) ∧ Real.cos (5177/2048) ≤ (-8174878889/10000000000)) ∧ ((2879728943/5000000000) ≤ Real.sin (5177/2048) ∧ Real.sin (5177/2048) ≤ (5759457887/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt132 : ((-2182753519/2500000000) ≤ Real.cos (5391/2048) ∧ Real.cos (5391/2048) ≤ (-349240563/400000000)) ∧ ((1218846617/2500000000) ≤ Real.sin (5391/2048) ∧ Real.sin (5391/2048) ≤ (4875386469/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt133 : ((-1144617289/1250000000) ≤ Real.cos (5587/2048) ∧ Real.cos (5587/2048) ≤ (-9156938311/10000000000)) ∧ ((160750643/400000000) ≤ Real.sin (5587/2048) ∧ Real.sin (5587/2048) ≤ (1004691519/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt134 : ((-473717539/500000000) ≤ Real.cos (5767/2048) ∧ Real.cos (5767/2048) ≤ (-9474350779/10000000000)) ∧ ((3199480787/10000000000) ≤ Real.sin (5767/2048) ∧ Real.sin (5767/2048) ≤ (799870197/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt135 : ((-970347567/1000000000) ≤ Real.cos (2967/1024) ∧ Real.cos (2967/1024) ≤ (-9703475669/10000000000)) ∧ ((604284697/2500000000) ≤ Real.sin (2967/1024) ∧ Real.sin (2967/1024) ≤ (2417138789/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt136 : ((-1232307663/1250000000) ≤ Real.cos (6089/2048) ∧ Real.cos (6089/2048) ≤ (-9858461303/10000000000)) ∧ ((1676526389/10000000000) ≤ Real.sin (6089/2048) ∧ Real.sin (6089/2048) ≤ (167652639/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt137 : ((-4976181427/5000000000) ≤ Real.cos (3117/1024) ∧ Real.cos (3117/1024) ≤ (-9952362853/10000000000)) ∧ ((974922371/10000000000) ≤ Real.sin (3117/1024) ∧ Real.sin (3117/1024) ≤ (243730593/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

set_option maxHeartbeats 4000000 in
theorem bx0 (σ t : ℝ) (h1 : (33/64) ≤ σ) (h2 : σ ≤ (67/128)) (h3 : (693/640) ≤ t) (h4 : t ≤ (2783/2560)) : ZC σ t := by
  refine ⟨14, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (693/640) ≤ t ∧ t ≤ (2783/2560) := ⟨h3, h4⟩
  have hM : (-31/64) ≤ σ - 1 ∧ σ - 1 ≤ (-61/128) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11672111/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11735495/16777216) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2 : (786829/1048576) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (790131/1048576) := imul_nn (786829/1048576) (790131/1048576) hT hL2 (by norm_num)
  have hd2 := dtrig _ (385/512) (1651/1048576) (by norm_num) hx2
  have hc2 : (1823199359/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (7314316479/10000000000) := cos_encl2 _ (385/512) (isub (1823199359/2500000000) (7314316479/10000000000) (imul_nn (730355243/1000000000) (1460712297/2000000000) pt0.1 hd2.1 (by norm_num)) (imul_px (-5377497/5000000000) (5377497/5000000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (213098667/312500000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (3421082483/5000000000) := sin_encl2 _ (385/512) (iadd (213098667/312500000) (3421082483/5000000000) (imul_nn (6830656921/10000000000) (6830665389/10000000000) pt0.2 hd2.1 (by norm_num)) (imul_px (-11499577/10000000000) (11499577/10000000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (1268421727/2500000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (5116291313/10000000000) := imul_nn (1268421727/2500000000) (5116291313/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (2372084899/5000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (2393013023/5000000000) := imul_nn (2372084899/5000000000) (2393013023/5000000000) hp2 hs2 (by norm_num)
  have hS2 : (3768421727/2500000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (15116291313/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (2372084899/5000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (2393013023/5000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9440101/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4760739/8388608) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3 : (1247257/1048576) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (1252327/1048576) := imul_nn (1247257/1048576) (1252327/1048576) hT hL3 (by norm_num)
  have hd3 := dtrig _ (2441/2048) (2535/1048576) (by norm_num) hx3
  have hc3 : (3676532113/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (930366181/2500000000) := cos_encl2 _ (2441/2048) (isub (3676532113/10000000000) (930366181/2500000000) (imul_nn (3698993013/10000000000) (231187739/625000000) pt3.1 hd3.1 (by norm_num)) (imul_px (-224609/100000000) (224609/100000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (1160218061/1250000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (11624571/12500000) := sin_encl2 _ (2441/2048) (iadd (1160218061/1250000000) (11624571/12500000) (imul_nn (2322671767/2500000000) (464535711/500000000) pt3.2 hd3.1 (by norm_num)) (imul_px (-447129/500000000) (447129/500000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (103434427/500000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (422404343/2000000000) := imul_nn (103434427/500000000) (422404343/2000000000) hp3 hc3 (by norm_num)
  have hi3 : (5222595061/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (2638890673/5000000000) := imul_nn (5222595061/10000000000) (2638890673/5000000000) hp3 hs3 (by norm_num)
  have hS3 : (2142796931/1250000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (4307078257/2500000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (9966764859/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (314493981/312500000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (8120429/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (2052215/4194304) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4 : (1573659/1048576) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1580261/1048576) := imul_nn (1573659/1048576) (1580261/1048576) hT hL4 (by norm_num)
  have hd4 := dtrig _ (385/256) (3301/1048576) (by norm_num) hx4
  have hc4 : (636988369/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (699812461/10000000000) := cos_encl2 _ (385/256) (isub (636988369/10000000000) (699812461/10000000000) (imul_nn (334199379/5000000000) (83550259/1250000000) pt6.1 hd4.1 (by norm_num)) (imul_px (-31410389/10000000000) (31410389/10000000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (9975483303/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (1247467639/1250000000) := sin_encl2 _ (385/256) (iadd (9975483303/10000000000) (1247467639/1250000000) (imul_nn (4988793743/5000000000) (9977636929/10000000000) pt6.2 hd4.1 (by norm_num)) (imul_px (-2104183/10000000000) (2104183/10000000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (308312107/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (342408569/10000000000) := imul_nn (308312107/10000000000) (342408569/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (4828286403/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (97658989/200000000) := imul_nn (4828286403/10000000000) (97658989/200000000) hp4 hs4 (by norm_num)
  have hS4 : (3490137511/2000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (17570721597/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (7397525631/5000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (7473378421/5000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (3612623/8388608) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (7316673/16777216) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5 : (913599/524288) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (917313/524288) := imul_nn (913599/524288) (917313/524288) hT hL5 (by norm_num)
  have hd5 := dtrig _ (447/256) (1857/524288) (by norm_num) hx5
  have hc5 : (-444721689/2500000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-1709122513/10000000000) := cos_encl2 _ (447/256) (isub (-444721689/2500000000) (-1709122513/10000000000) (imul_py (-348802021/2000000000) (-435999791/2500000000) pt9.1 hd5.1 (by norm_num)) (imul_px (-34876651/10000000000) (34876651/10000000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (4920254079/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (9852924307/10000000000) := sin_encl2 _ (447/256) (iadd (4920254079/5000000000) (9852924307/10000000000) (imul_nn (9846685349/10000000000) (2461686779/2500000000) pt9.2 hd5.1 (by norm_num)) (imul_nx (-6177191/10000000000) (6177191/10000000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-193946551/2500000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-736047661/10000000000) := imul_px (-193946551/2500000000) (-736047661/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (4237895739/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (429693611/1000000000) := imul_nn (4237895739/10000000000) (429693611/1000000000) hp5 hs5 (by norm_num)
  have hS5 : (16674901351/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (1052167121/625000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (19032947001/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (2405461619/1250000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (820949/2097152) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (3330089/8388608) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6 : (2034087/1048576) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (2042457/1048576) := imul_nn (2034087/1048576) (2042457/1048576) hT hL6 (by norm_num)
  have hd6 := dtrig _ (3981/2048) (4185/1048576) (by norm_num) hx6
  have hc6 : (-1840875989/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-721478127/2000000000) := cos_encl2 _ (3981/2048) (isub (-1840875989/5000000000) (-721478127/2000000000) (imul_py (-3644585821/10000000000) (-455569599/1250000000) pt12.1 hd6.1 (by norm_num)) (imul_px (-37166157/10000000000) (37166157/10000000000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (9297575819/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (4663370999/5000000000) := sin_encl2 _ (3981/2048) (iadd (9297575819/10000000000) (4663370999/5000000000) (imul_nn (291003807/312500000) (9312195993/10000000000) pt12.2 hd6.1 (by norm_num)) (imul_nx (-2909201/2000000000) (2909201/2000000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-730786429/5000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-1412145487/10000000000) := imul_px (-730786429/5000000000) (-1412145487/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (1819809811/5000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (3702507131/10000000000) := imul_nn (1819809811/5000000000) (3702507131/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (15213328493/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (15422528449/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (22672566623/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (22946200083/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (378655/1048576) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (6151293/16777216) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7 : (17261/8192) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (17331/8192) := imul_nn (17261/8192) (17331/8192) hT hL7 (by norm_num)
  have hd7 := dtrig _ (1081/512) (35/8192) (by norm_num) hx7
  have hc7 : (-5182554051/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-5109239919/10000000000) := cos_encl2 _ (1081/512) (isub (-5182554051/10000000000) (-5109239919/10000000000) (imul_py (-5145920469/10000000000) (-5145873501/10000000000) pt15.1 hd7.1 (by norm_num)) (imul_px (-18316791/5000000000) (18316791/5000000000) pt15.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (8552287431/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (429816859/500000000) := sin_encl2 _ (1081/512) (iadd (8552287431/10000000000) (429816859/500000000) (imul_nn (1071784147/1250000000) (1714870287/2000000000) pt15.2 hd7.1 (by norm_num)) (imul_nx (-4397149/2000000000) (4397149/2000000000) pt15.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-1900160817/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-461253939/2500000000) := imul_px (-1900160817/10000000000) (-461253939/2500000000) hp7 hc7 (by norm_num)
  have hi7 : (154417343/500000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (3151809497/10000000000) := imul_nn (154417343/500000000) (3151809497/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (3328291919/2500000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (13577512693/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (25760913483/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (1304900479/500000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5649481/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (5742015/16777216) := rpow_mid 8 (by norm_num) rp19 rp20 h1 h2
  have hx8 : (2361021/1048576) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (2370883/1048576) := imul_nn (2361021/1048576) (2370883/1048576) hT hL8 (by norm_num)
  have hd8 := dtrig _ (4621/2048) (4931/1048576) (by norm_num) hx8
  have hc8 : (-6367399929/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-251781103/400000000) := cos_encl2 _ (4621/2048) (isub (-6367399929/10000000000) (-251781103/400000000) (imul_py (-3165499377/5000000000) (-5064743/8000000) pt18.1 hd8.1 (by norm_num)) (imul_px (-1456047/400000000) (1456047/400000000) pt18.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8 : (3855421819/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (1554094627/2000000000) := sin_encl2 _ (4621/2048) (iadd (3855421819/5000000000) (1554094627/2000000000) (imul_nn (7740615591/10000000000) (3870350591/5000000000) pt18.2 hd8.1 (by norm_num)) (imul_nx (-29771953/10000000000) (29771953/10000000000) pt18.1 hd8.2 (by norm_num)) (by norm_num))
  have hr8 : (-2179247493/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-1059794841/5000000000) := imul_px (-2179247493/10000000000) (-1059794841/5000000000) hp8 hc8 (by norm_num)
  have hi8 : (649128327/2500000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (265945037/1000000000) := imul_nn (649128327/2500000000) (265945037/1000000000) hp8 hs8 (by norm_num)
  have hS8 : (11133920183/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (11457923011/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (28357426791/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (575149199/200000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (2655849/8388608) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (2701835/8388608) := rpow_mid 9 (by norm_num) rp22 rp23 h1 h2
  have hx9 : (1247257/524288) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (1252327/524288) := imul_nn (1247257/524288) (1252327/524288) hT hL9 (by norm_num)
  have hd9 := dtrig _ (2441/1024) (2535/524288) (by norm_num) hx9
  have hc9 : (-3648353663/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-903769507/1250000000) := cos_encl2 _ (2441/1024) (isub (-3648353663/5000000000) (-903769507/1250000000) (imul_py (-226983567/312500000) (-3631694619/5000000000) pt21.1 hd9.1 (by norm_num)) (imul_px (-16616591/5000000000) (16616591/5000000000) pt21.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9 : (3419038653/5000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (6908397317/10000000000) := sin_encl2 _ (2441/1024) (iadd (3419038653/5000000000) (6908397317/10000000000) (imul_nn (6873197139/10000000000) (1718319371/2500000000) pt21.2 hd9.1 (by norm_num)) (imul_nx (-35119833/10000000000) (35119833/10000000000) pt21.1 hd9.2 (by norm_num)) (by norm_num))
  have hr9 : (-2350151449/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-457816189/2000000000) := imul_px (-2350151449/10000000000) (-457816189/2000000000) hp9 hc9 (by norm_num)
  have hi9 : (1082474039/5000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (2225083073/10000000000) := imul_nn (1082474039/5000000000) (2225083073/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (4391884367/5000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (4584421033/5000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (30522374869/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (30982543023/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (5026691/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (5117939/16777216) := rpow_mid 10 (by norm_num) rp25 rp26 h1 h2
  have hx10 : (653507/262144) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (656189/262144) := imul_nn (653507/262144) (656189/262144) hT hL10 (by norm_num)
  have hd10 := dtrig _ (1279/512) (1341/262144) (by norm_num) hx10
  have hc10 : (-8030426857/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (-7968932419/10000000000) := cos_encl2 _ (1279/512) (isub (-8030426857/10000000000) (-7968932419/10000000000) (imul_py (-3999865987/5000000000) (-3999813651/5000000000) pt24.1 hd10.1 (by norm_num)) (imul_px (-30694883/10000000000) (30694883/10000000000) pt24.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10 : (297967807/500000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (1208256011/2000000000) := sin_encl2 _ (1279/512) (iadd (297967807/500000000) (1208256011/2000000000) (imul_nn (3000139421/5000000000) (6000357353/10000000000) pt24.2 hd10.1 (by norm_num)) (imul_nx (-20461351/5000000000) (20461351/5000000000) pt24.1 hd10.2 (by norm_num)) (by norm_num))
  have hr10 : (-2449705291/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (-477520953/2000000000) := imul_px (-2449705291/10000000000) (-477520953/2000000000) hp10 hc10 (by norm_num)
  have hi10 : (1785507313/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (1842910219/10000000000) := imul_nn (1785507313/10000000000) (1842910219/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (6334063443/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (6781237301/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (16153941091/5000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (16412726621/5000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (4782067/16777216) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (2436251/8388608) := rpow_mid 11 (by norm_num) rp28 rp29 h1 h2
  have hx11 : (1361235/524288) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (1366701/524288) := imul_nn (1361235/524288) (1366701/524288) hT hL11 (by norm_num)
  have hd11 := dtrig _ (333/128) (2733/524288) (by norm_num) hx11
  have hc11 : (-4301866963/5000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-4275006551/5000000000) := cos_encl2 _ (333/128) (isub (-4301866963/5000000000) (-4275006551/5000000000) (imul_py (-428846589/500000000) (-536050953/625000000) pt27.1 hd11.1 (by norm_num)) (imul_px (-13401073/5000000000) (13401073/5000000000) pt27.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11 : (1019367799/2000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (5186328237/10000000000) := sin_encl2 _ (333/128) (iadd (1019367799/2000000000) (5186328237/10000000000) (imul_nn (5141548687/10000000000) (1028323709/2000000000) pt27.2 hd11.1 (by norm_num)) (imul_nx (-11177423/2500000000) (11177423/2500000000) pt27.1 hd11.2 (by norm_num)) (by norm_num))
  have hr11 : (-2498728679/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-487407869/2000000000) := imul_px (-2498728679/10000000000) (-487407869/2000000000) hp11 hc11 (by norm_num)
  have hi11 : (363192343/2500000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (15062329/100000000) := imul_nn (363192343/2500000000) (15062329/100000000) hp11 hs11 (by norm_num)
  have hS11 : (958833691/2500000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (1086049489/2500000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (16880325777/5000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (17165843071/5000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (4569153/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (4658727/16777216) := rpow_mid 12 (by norm_num) rp31 rp32 h1 h2
  have hx12 : (2820917/1048576) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (2832587/1048576) := imul_nn (2820917/1048576) (2832587/1048576) hT hL12 (by norm_num)
  have hd12 := dtrig _ (5521/2048) (5835/1048576) (by norm_num) hx12
  have hc12 : (-113083607/125000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-8998562037/10000000000) := cos_encl2 _ (5521/2048) (isub (-113083607/125000000) (-8998562037/10000000000) (imul_py (-2255673787/2500000000) (-9022555449/10000000000) pt30.1 hd12.1 (by norm_num)) (imul_px (-5998353/2500000000) (5998353/2500000000) pt30.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12 : (4261449719/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (1090483369/2500000000) := sin_encl2 _ (5521/2048) (iadd (4261449719/10000000000) (1090483369/2500000000) (imul_nn (2155829109/5000000000) (4311724977/10000000000) pt30.2 hd12.1 (by norm_num)) (imul_nx (-50208499/10000000000) (50208499/10000000000) pt30.1 hd12.2 (by norm_num)) (by norm_num))
  have hr12 : (-1256050237/5000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-1225346527/5000000000) := imul_px (-1256050237/5000000000) (-1225346527/5000000000) hp12 hc12 (by norm_num)
  have hi12 : (1160574899/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (6056147/50000000) := imul_nn (1160574899/10000000000) (6056147/50000000) hp12 hs12 (by norm_num)
  have hS12 : (132323429/1000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (946752451/5000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (34921226453/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (17771457771/5000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (4381673/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (2235183/8388608) := rpow_mid 13 (by norm_num) rp34 rp35 h1 h2
  have hx13 : (2911947/1048576) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (2923829/1048576) := imul_nn (2911947/1048576) (2923829/1048576) hT hL13 (by norm_num)
  have hd13 := dtrig _ (5699/2048) (5941/1048576) (by norm_num) hx13
  have hc13 : (-9382815093/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-4671432843/5000000000) := cos_encl2 _ (5699/2048) (isub (-9382815093/10000000000) (-4671432843/5000000000) (imul_py (-936291553/1000000000) (-9362765249/10000000000) pt33.1 hd13.1 (by norm_num)) (imul_px (-19899563/10000000000) (19899563/10000000000) pt33.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13 : (864783247/2500000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (3565285787/10000000000) := sin_encl2 _ (5699/2048) (iadd (864783247/2500000000) (3565285787/10000000000) (imul_nn (8780453/25000000) (140489503/400000000) pt33.2 hd13.1 (by norm_num)) (imul_nx (-13262053/2500000000) (13262053/2500000000) pt33.1 hd13.2 (by norm_num)) (by norm_num))
  have hr13 : (-2500094031/10000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-2440058131/10000000000) := imul_px (-2500094031/10000000000) (-2440058131/10000000000) hp13 hc13 (by norm_num)
  have hi13 : (903415061/10000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (474993359/5000000000) := imul_nn (903415061/10000000000) (474993359/5000000000) hp13 hs13 (by norm_num)
  have hS13 : (-1176859741/10000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-546553229/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (17912320757/5000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (1824645113/500000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (2107479/8388608) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (268923/1048576) := rpow_mid 14 (by norm_num) rp37 rp38 h1 h2
  have hx14 : (2996415/1048576) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (3008321/1048576) := imul_nn (2996415/1048576) (3008321/1048576) hT hL14 (by norm_num)
  have hd14 := dtrig _ (733/256) (5953/1048576) (by norm_num) hx14
  have hc14 : (-300962637/312500000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (-9599455083/10000000000) := cos_encl2 _ (733/256) (isub (-300962637/312500000) (-9599455083/10000000000) (imul_py (-9615207211/10000000000) (-300470383/312500000) pt36.1 hd14.1 (by norm_num)) (imul_px (-15597173/10000000000) (15597173/10000000000) pt36.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14 : (673173063/2500000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (700477971/2500000000) := sin_encl2 _ (733/256) (iadd (673173063/2500000000) (700477971/2500000000) (imul_nn (274727993/1000000000) (1373662103/5000000000) pt36.2 hd14.1 (by norm_num)) (imul_nx (-27293839/5000000000) (27293839/5000000000) pt36.1 hd14.2 (by norm_num)) (by norm_num))
  have hr14 : (-617490961/2500000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (-2411681413/10000000000) := imul_px (-617490961/2500000000) (-2411681413/10000000000) hp14 hc14 (by norm_num)
  have hi14 : (676487967/10000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (143718443/2000000000) := imul_nn (676487967/10000000000) (143718443/2000000000) hp14 hs14 (by norm_num)
  have hS14 : (-729364717/2000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-1479117321/5000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (36501129481/10000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (1488459779/400000000) := SI_step 13 hI13 hi14 (by norm_num)
  have e1 := imul_nx (88111481/625000000) (883215087/5000000000) hM hS14 (by norm_num)
  have e2 := imul_nn (19761939633/5000000000) (20226482251/5000000000) hT hI14 (by norm_num)
  have e3 := icmul (-4322436727/1250000000) (-16881769891/5000000000) (((14:ℕ)):ℝ) (by positivity) hr14 (by norm_num)
  have hPR : (3177084573/5000000000) ≤ PRe 14 σ t ∧ PRe 14 σ t ≤ (4227927447/5000000000) := iadd (3177084573/5000000000) (4227927447/5000000000) (iadd (20466831481/5000000000) (10554848669/2500000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-3964496109/10000000000) (-400401681/1250000000) hT hS14 (by norm_num)
  have f2 := imul_py (-18024317637/10000000000) (-8697534759/5000000000) hM hI14 (by norm_num)
  have f3 := icmul (4735415769/5000000000) (1006029101/1000000000) (((14:ℕ)):ℝ) (by positivity) hi14 (by norm_num)
  have hPI : (3370282399/10000000000) ≤ PIm 14 σ t ∧ PIm 14 σ t ≤ (5350272651/10000000000) := isub (3370282399/10000000000) (5350272651/10000000000) (isub (13430573409/10000000000) (14821104189/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (3177084573/5000000000)^2 ≤ PRe 14 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (3370282399/10000000000)^2 ≤ PIm 14 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 14 σ t (33/64) (67/128) (2783/2560) (268923/1048576) (3177084573/5000000000) (3370282399/10000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp14.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx1 (σ t : ℝ) (h1 : (33/64) ≤ σ) (h2 : σ ≤ (67/128)) (h3 : (2783/2560) ≤ t) (h4 : t ≤ (1397/1280)) : ZC σ t := by
  refine ⟨15, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (2783/2560) ≤ t ∧ t ≤ (1397/1280) := ⟨h3, h4⟩
  have hM : (-31/64) ≤ σ - 1 ∧ σ - 1 ≤ (-61/128) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11672111/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11735495/16777216) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2 : (394925/524288) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (396627/524288) := imul_nn (394925/524288) (396627/524288) hT hL2 (by norm_num)
  have hd2 := dtrig _ (773/1024) (851/524288) (by norm_num) hx2
  have hc2 : (1818096739/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (3647320179/5000000000) := cos_encl2 _ (773/1024) (isub (1818096739/2500000000) (3647320179/5000000000) (imul_nn (7283508859/10000000000) (1456703691/2000000000) pt39.1 hd2.1 (by norm_num)) (imul_px (-11121903/10000000000) (11121903/10000000000) pt39.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (6840201899/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (6863855467/10000000000) := sin_encl2 _ (773/1024) (iadd (6840201899/10000000000) (6863855467/10000000000) (imul_nn (6852024169/10000000000) (6852033197/10000000000) pt39.2 hd2.1 (by norm_num)) (imul_px (-1182227/1000000000) (1182227/1000000000) pt39.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (5059487091/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (5102528063/10000000000) := imul_nn (5059487091/10000000000) (5102528063/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (1189702687/2500000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (960239667/2000000000) := imul_nn (1189702687/2500000000) (960239667/2000000000) hp2 hs2 (by norm_num)
  have hS2 : (15059487091/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (15102528063/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (1189702687/2500000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (960239667/2000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9440101/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4760739/8388608) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3 : (626163/524288) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (628749/524288) := imul_nn (626163/524288) (628749/524288) hT hL3 (by norm_num)
  have hd3 := dtrig _ (2451/2048) (1293/524288) (by norm_num) hx3
  have hc3 : (1815313467/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (183827607/500000000) := cos_encl2 _ (2451/2048) (isub (1815313467/5000000000) (183827607/500000000) (imul_nn (3653583981/10000000000) (3653595093/10000000000) pt40.1 hd3.1 (by norm_num)) (imul_px (-22957047/10000000000) (22957047/10000000000) pt40.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (2324906531/2500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (116470943/125000000) := sin_encl2 _ (2451/2048) (iadd (2324906531/2500000000) (116470943/125000000) (imul_nn (9308636627/10000000000) (9308664937/10000000000) pt40.2 hd3.1 (by norm_num)) (imul_px (-9010503/10000000000) (9010503/10000000000) pt40.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (408571779/2000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (2086532731/10000000000) := imul_nn (408571779/2000000000) (2086532731/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (523265659/1000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (2644003681/5000000000) := imul_nn (523265659/1000000000) (2644003681/5000000000) hp3 hs3 (by norm_num)
  have hS3 : (8551172993/5000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (8594530397/5000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (4995733669/5000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (10089205697/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (8120429/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (2052215/4194304) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4 : (395065/262144) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (396743/262144) := imul_nn (395065/262144) (396743/262144) hT hL4 (by norm_num)
  have hd4 := dtrig _ (3093/2048) (839/262144) (by norm_num) hx4
  have hc4 : (573104649/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (127400219/2000000000) := cos_encl2 _ (3093/2048) (isub (573104649/10000000000) (127400219/2000000000) (imul_nn (302525661/5000000000) (302527211/5000000000) pt41.1 hd4.1 (by norm_num)) (imul_px (-31946673/10000000000) (31946673/10000000000) pt41.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (9979691053/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (998361517/1000000000) := sin_encl2 _ (3093/2048) (iadd (9979691053/10000000000) (998361517/1000000000) (imul_nn (9981627549/10000000000) (4990839337/5000000000) pt41.2 hd4.1 (by norm_num)) (imul_px (-121031/625000000) (121031/625000000) pt41.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (27739141/1000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (77918959/2500000000) := imul_nn (27739141/1000000000) (77918959/2500000000) hp4 hc4 (by norm_num)
  have hi4 : (2415161509/5000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (4884844973/10000000000) := imul_nn (2415161509/5000000000) (4884844973/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (4344934349/2500000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (1750073663/1000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (3705447589/2500000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (1497405067/1000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (3612623/8388608) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (7316673/16777216) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5 : (1834283/1048576) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1841877/1048576) := imul_nn (1834283/1048576) (1841877/1048576) hT hL5 (by norm_num)
  have hd5 := dtrig _ (1795/1024) (3797/1048576) (by norm_num) hx5
  have hc5 : (-1846892647/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-443914159/2500000000) := cos_encl2 _ (1795/1024) (isub (-1846892647/10000000000) (-443914159/2500000000) (imul_py (-90564029/500000000) (-1811268703/10000000000) pt42.1 hd5.1 (by norm_num)) (imul_px (-35612067/10000000000) (35612067/10000000000) pt42.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (4913985943/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (9841154027/10000000000) := sin_encl2 _ (1795/1024) (iadd (4913985943/5000000000) (9841154027/10000000000) (imul_nn (9834530717/10000000000) (2458648799/2500000000) pt42.2 hd5.1 (by norm_num)) (imul_nx (-6558831/10000000000) (6558831/10000000000) pt42.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-1573133/19531250) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-95587641/1250000000) := imul_px (-1573133/19531250) (-95587641/1250000000) hp5 hc5 (by norm_num)
  have hi5 : (423249689/1000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (4291803/10000000) := imul_nn (423249689/1000000000) (4291803/10000000) hp5 hs5 (by norm_num)
  have hS5 : (165742933/100000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (8368017751/5000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (9527143623/5000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (1926585367/1000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (820949/2097152) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (3330089/8388608) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6 : (1021199/524288) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (1025265/524288) := imul_nn (1021199/524288) (1025265/524288) hT hL6 (by norm_num)
  have hd6 := dtrig _ (3997/2048) (2033/524288) (by norm_num) hx6
  have hc6 : (-187661161/500000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-460149951/1250000000) := cos_encl2 _ (3997/2048) (isub (-187661161/500000000) (-460149951/1250000000) (imul_py (-929306347/2500000000) (-5808121/15625000) pt43.1 hd6.1 (by norm_num)) (imul_px (-4499729/1250000000) (4499729/1250000000) pt43.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (1853790983/2000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (4648926417/5000000000) := sin_encl2 _ (3997/2048) (iadd (1853790983/2000000000) (4648926417/5000000000) (imul_nn (9283368977/10000000000) (2320859693/2500000000) pt43.2 hd6.1 (by norm_num)) (imul_nx (-7207031/5000000000) (7207031/5000000000) pt43.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-186243167/1250000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-1441038673/10000000000) := imul_px (-186243167/1250000000) (-1441038673/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (113387991/312500000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (3691038781/10000000000) := imul_nn (113387991/312500000) (3691038781/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (3771086991/2500000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (15294996829/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (11341351479/5000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (22956892451/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (378655/1048576) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (6151293/16777216) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7 : (2218175/1048576) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (2227009/1048576) := imul_nn (2218175/1048576) (2227009/1048576) hT hL7 (by norm_num)
  have hd7 := dtrig _ (4341/2048) (4417/1048576) (by norm_num) hx7
  have hc7 : (-656606679/1250000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-103618653/200000000) := cos_encl2 _ (4341/2048) (isub (-656606679/1250000000) (-103618653/200000000) (imul_py (-652114523/1250000000) (-2608434949/5000000000) pt44.1 hd7.1 (by norm_num)) (imul_px (-1123039/312500000) (1123039/312500000) pt44.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (1701858009/2000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (8553316999/10000000000) := sin_encl2 _ (4341/2048) (iadd (1701858009/2000000000) (8553316999/10000000000) (imul_nn (2132816419/2500000000) (1066417671/1250000000) pt44.2 hd7.1 (by norm_num)) (imul_nx (-21975631/10000000000) (21975631/10000000000) pt44.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-962967889/5000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-467726243/2500000000) := imul_px (-962967889/5000000000) (-467726243/2500000000) hp7 hc7 (by norm_num)
  have hi7 : (3072819921/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (196002271/625000000) := imul_nn (3072819921/10000000000) (196002271/625000000) hp7 hs7 (by norm_num)
  have hS7 : (6579206093/5000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (13424091857/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (25755522879/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (26092928787/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5649481/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (5742015/16777216) := rpow_mid 8 (by norm_num) rp19 rp20 h1 h2
  have hx8 : (1185195/524288) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (1189973/524288) := imul_nn (1185195/524288) (1189973/524288) hT hL8 (by norm_num)
  have hd8 := dtrig _ (4639/2048) (2389/524288) (by norm_num) hx8
  have hc8 : (-402112729/625000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-6363703623/10000000000) := cos_encl2 _ (4639/2048) (isub (-402112729/625000000) (-6363703623/10000000000) (imul_py (-6398786859/10000000000) (-1599680107/2500000000) pt45.1 hd8.1 (by norm_num)) (imul_px (-7003361/2000000000) (7003361/2000000000) pt45.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8 : (765552253/1000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (7713916451/10000000000) := sin_encl2 _ (4639/2048) (iadd (765552253/1000000000) (7713916451/10000000000) (imul_nn (19211699/25000000) (7684759381/10000000000) pt45.2 hd8.1 (by norm_num)) (imul_nx (-2915707/1000000000) (2915707/1000000000) pt45.1 hd8.2 (by norm_num)) (by norm_num))
  have hr8 : (-1100987111/5000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-21428837/100000000) := imul_px (-1100987111/5000000000) (-21428837/100000000) hp8 hc8 (by norm_num)
  have hi8 : (1288942369/5000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (1320046901/5000000000) := imul_nn (1288942369/5000000000) (1320046901/5000000000) hp8 hs8 (by norm_num)
  have hS8 : (2739109491/2500000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (11281208157/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (28333407617/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (28733022589/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (2655849/8388608) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (2701835/8388608) := rpow_mid 9 (by norm_num) rp22 rp23 h1 h2
  have hx9 : (2504653/1048576) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (2514995/1048576) := imul_nn (2504653/1048576) (2514995/1048576) hT hL9 (by norm_num)
  have hd9 := dtrig _ (2451/1024) (5171/1048576) (by norm_num) hx9
  have hc9 : (-1472758479/2000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-7296615633/10000000000) := cos_encl2 _ (2451/1024) (isub (-1472758479/2000000000) (-7296615633/10000000000) (imul_py (-7330248581/10000000000) (-7330159447/10000000000) pt46.1 hd9.1 (by norm_num)) (imul_px (-16771907/5000000000) (16771907/5000000000) pt46.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9 : (6765787041/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (341908363/500000000) := sin_encl2 _ (2451/1024) (iadd (6765787041/10000000000) (341908363/500000000) (imul_nn (1360387159/2000000000) (3401009253/5000000000) pt46.2 hd9.1 (by norm_num)) (imul_nx (-18074377/5000000000) (18074377/5000000000) pt46.1 hd9.2 (by norm_num)) (by norm_num))
  have hr9 : (-474351693/2000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-2310122171/10000000000) := imul_px (-474351693/2000000000) (-2310122171/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (428412169/2000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (2202463107/10000000000) := imul_nn (428412169/2000000000) (2202463107/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (8584679499/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (4485542993/5000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (15237734231/5000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (120841741/39062500) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (5026691/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (5117939/16777216) := rpow_mid 10 (by norm_num) rp25 rp26 h1 h2
  have hx10 : (2624755/1048576) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (2635533/1048576) := imul_nn (2624755/1048576) (2635533/1048576) hT hL10 (by norm_num)
  have hd10 := dtrig _ (5137/2048) (5389/1048576) (by norm_num) hx10
  have hc10 : (-40456261/50000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (-8030316233/10000000000) := cos_encl2 _ (5137/2048) (isub (-40456261/50000000) (-8030316233/10000000000) (imul_py (-1612167489/2000000000) (-2015182747/2500000000) pt47.1 hd10.1 (by norm_num)) (imul_px (-6082951/2000000000) (6082951/2000000000) pt47.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10 : (2938254607/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (2979721159/5000000000) := sin_encl2 _ (5137/2048) (iadd (2938254607/5000000000) (2979721159/5000000000) (imul_nn (5917936687/10000000000) (1183602969/2000000000) pt47.2 hd10.1 (by norm_num)) (imul_nx (-41427473/10000000000) (41427473/10000000000) pt47.1 hd10.2 (by norm_num)) (by norm_num))
  have hr10 : (-2468260241/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (-2405996223/10000000000) := imul_px (-2468260241/10000000000) (-2405996223/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (440171301/2500000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (1817945377/10000000000) := imul_nn (440171301/2500000000) (1817945377/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (3058209629/5000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (6565089763/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (16118076833/5000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (32753431073/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (4782067/16777216) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (2436251/8388608) := rpow_mid 11 (by norm_num) rp28 rp29 h1 h2
  have hx11 : (1366585/524288) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (1372103/524288) := imul_nn (1366585/524288) (1372103/524288) hT hL11 (by norm_num)
  have hd11 := dtrig _ (5349/2048) (2759/524288) (by norm_num) hx11
  have hc11 : (-4327897267/5000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-34409957/40000000) := cos_encl2 _ (5349/2048) (isub (-4327897267/5000000000) (-34409957/40000000) (imul_py (-4314600817/5000000000) (-172581643/200000000) pt48.1 hd11.1 (by norm_num)) (imul_px (-265929/100000000) (265929/100000000) pt48.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11 : (2503961333/5000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (2549406413/5000000000) := sin_encl2 _ (5349/2048) (iadd (2503961333/5000000000) (2549406413/5000000000) (imul_nn (126333319/250000000) (1263350683/2500000000) pt48.2 hd11.1 (by norm_num)) (imul_nx (-22705047/5000000000) (22705047/5000000000) pt48.1 hd11.2 (by norm_num)) (by norm_num))
  have hr11 : (-628462079/2500000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-766249/3125000) := imul_px (-628462079/2500000000) (-766249/3125000) hp11 hc11 (by norm_num)
  have hi11 : (44607039/312500000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (740408173/5000000000) := imul_nn (44607039/312500000) (740408173/5000000000) hp11 hs11 (by norm_num)
  have hS11 : (1801285471/5000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (4113092963/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (16831789457/5000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (34234247419/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (4569153/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (4658727/16777216) := rpow_mid 12 (by norm_num) rp31 rp32 h1 h2
  have hx12 : (2832249/1048576) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (2843783/1048576) := imul_nn (2832249/1048576) (2843783/1048576) hT hL12 (by norm_num)
  have hd12 := dtrig _ (5543/2048) (5767/1048576) (by norm_num) hx12
  have hc12 : (-909167041/1000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-4522587253/5000000000) := cos_encl2 _ (5543/2048) (isub (-909167041/1000000000) (-4522587253/5000000000) (imul_py (-1813698207/2000000000) (-9068353881/10000000000) pt49.1 hd12.1 (by norm_num)) (imul_px (-37087/16000000) (37087/16000000) pt49.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12 : (832923119/2000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (2132214917/5000000000) := sin_encl2 _ (5543/2048) (iadd (832923119/2000000000) (2132214917/5000000000) (imul_nn (4214490843/10000000000) (2107277293/5000000000) pt49.2 hd12.1 (by norm_num)) (imul_nx (-3117203/625000000) (3117203/625000000) pt49.1 hd12.2 (by norm_num)) (by norm_num))
  have hr12 : (-2524591113/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-1231693811/5000000000) := imul_px (-2524591113/10000000000) (-1231693811/5000000000) hp12 hc12 (by norm_num)
  have hi12 : (283550707/2500000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (74009651/625000000) := imul_nn (283550707/2500000000) (74009651/625000000) hp12 hs12 (by norm_num)
  have hS12 : (1077979829/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (1649705341/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (17398890871/5000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (7083680367/2000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (4381673/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (2235183/8388608) := rpow_mid 13 (by norm_num) rp34 rp35 h1 h2
  have hx13 : (730957/262144) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (733875/262144) := imul_nn (730957/262144) (733875/262144) hT hL13 (by norm_num)
  have hd13 := dtrig _ (2861/1024) (1459/262144) (by norm_num) hx13
  have hc13 : (-1884145951/2000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-9382661307/10000000000) := cos_encl2 _ (2861/1024) (isub (-1884145951/2000000000) (-9382661307/10000000000) (imul_py (-470088417/500000000) (-4700811361/5000000000) pt50.1 hd13.1 (by norm_num)) (imul_px (-3792283/2000000000) (3792283/2000000000) pt50.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13 : (419311089/1250000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (172959763/500000000) := sin_encl2 _ (2861/1024) (iadd (419311089/1250000000) (172959763/500000000) (imul_nn (1703407801/5000000000) (340686837/1000000000) pt50.2 hd13.1 (by norm_num)) (imul_nx (-5232689/1000000000) (5232689/1000000000) pt50.1 hd13.2 (by norm_num)) (by norm_num))
  have hr13 : (-2510196567/10000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-612612869/2500000000) := imul_px (-2510196567/10000000000) (-612612869/2500000000) hp13 hc13 (by norm_num)
  have hi13 : (438042659/5000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (230429603/2500000000) := imul_nn (438042659/5000000000) (230429603/2500000000) hp13 hs13 (by norm_num)
  have hS13 : (-716108369/5000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-160149227/2000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (1783693353/500000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (36340120247/10000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (2107479/8388608) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (268923/1048576) := rpow_mid 14 (by norm_num) rp37 rp38 h1 h2
  have hx14 : (3008091/1048576) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (3020197/1048576) := imul_nn (3008091/1048576) (3020197/1048576) hT hL14 (by norm_num)
  have hd14 := dtrig _ (5887/2048) (6053/1048576) (by norm_num) hx14
  have hc14 : (-2415172201/2500000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (-12037573/12500000) := cos_encl2 _ (5887/2048) (isub (-2415172201/2500000000) (-12037573/12500000) (imul_py (-2411363489/2500000000) (-150707707/156250000) pt51.1 hd14.1 (by norm_num)) (imul_px (-476089/312500000) (476089/312500000) pt51.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14 : (2583446711/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (2694849201/10000000000) := sin_encl2 _ (5887/2048) (iadd (2583446711/10000000000) (2694849201/10000000000) (imul_nn (2639125969/10000000000) (2639169943/10000000000) pt51.2 hd14.1 (by norm_num)) (imul_nx (-27839629/5000000000) (27839629/5000000000) pt51.1 hd14.2 (by norm_num)) (by norm_num))
  have hr14 : (-2477628151/10000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (-2419369917/10000000000) := imul_px (-2477628151/10000000000) (-2419369917/10000000000) hp14 hc14 (by norm_num)
  have hi14 : (162260523/2500000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (172783597/2500000000) := imul_nn (162260523/2500000000) (172783597/2500000000) hp14 hs14 (by norm_num)
  have hS14 : (-3909844889/10000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-805029013/2500000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (1135090911/312500000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (7406250927/2000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (4065457/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (2076195/8388608) := rpow_mid 15 (by norm_num) rp53 rp54 h1 h2
  have hx15 : (1543415/524288) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (1549577/524288) := imul_nn (1543415/524288) (1549577/524288) hT hL15 (by norm_num)
  have hd15 := dtrig _ (6041/2048) (3081/524288) (by norm_num) hx15
  have hc15 : (-9827670897/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (-4902543531/5000000000) := cos_encl2 _ (6041/2048) (isub (-9827670897/10000000000) (-4902543531/5000000000) (imul_py (-981646373/1000000000) (-9816294229/10000000000) pt52.1 hd15.1 (by norm_num)) (imul_px (-11207167/10000000000) (11207167/10000000000) pt52.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15 : (1849382689/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (982394663/5000000000) := sin_encl2 _ (6041/2048) (iadd (1849382689/10000000000) (982394663/5000000000) (imul_nn (953534771/5000000000) (1907102473/10000000000) pt52.2 hd15.1 (by norm_num)) (imul_nx (-57686853/10000000000) (57686853/10000000000) pt52.1 hd15.2 (by norm_num)) (by norm_num))
  have hr15 : (-1216182779/5000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (-593992469/2500000000) := imul_px (-1216182779/5000000000) (-593992469/2500000000) hp15 hc15 (by norm_num)
  have hi15 : (89628527/2000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (12157219/250000000) := imul_nn (89628527/2000000000) (12157219/250000000) hp15 hs15 (by norm_num)
  have hS15 : (-6342210447/10000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (-699510741/1250000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (36771051787/10000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (7503508679/2000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have e1 := imul_nx (26668847/100000000) (1536004093/5000000000) hM hS15 (by norm_num)
  have e2 := imul_nn (19987077563/5000000000) (20473440673/5000000000) hT hI15 (by norm_num)
  have e3 := icmul (-3648548337/1000000000) (-1781977407/500000000) (((15:ℕ)):ℝ) (by positivity) hr15 (by norm_num)
  have hPR : (769444557/1250000000) ≤ PRe 15 σ t ∧ PRe 15 σ t ≤ (523708837/625000000) := iadd (769444557/1250000000) (523708837/625000000) (iadd (21320519913/5000000000) (11004722383/2500000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-6921928121/10000000000) (-243342299/400000000) hT hS15 (by norm_num)
  have f2 := imul_py (-9086280041/5000000000) (-17523704367/10000000000) hM hI15 (by norm_num)
  have f3 := icmul (268885581/400000000) (36471657/50000000) (((15:ℕ)):ℝ) (by positivity) hi15 (by norm_num)
  have hPI : (1653722423/5000000000) ≤ PIm 15 σ t ∧ PIm 15 σ t ≤ (2683431541/5000000000) := isub (1653722423/5000000000) (2683431541/5000000000) (isub (5300888123/5000000000) (12089002607/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (769444557/1250000000)^2 ≤ PRe 15 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (1653722423/5000000000)^2 ≤ PIm 15 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 15 σ t (33/64) (67/128) (1397/1280) (2076195/8388608) (769444557/1250000000) (1653722423/5000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp15.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx2 (σ t : ℝ) (h1 : (67/128) ≤ σ) (h2 : σ ≤ (17/32)) (h3 : (693/640) ≤ t) (h4 : t ≤ (1397/1280)) : ZC σ t := by
  refine ⟨18, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (693/640) ≤ t ∧ t ≤ (1397/1280) := ⟨h3, h4⟩
  have hM : (-61/128) ≤ σ - 1 ∧ σ - 1 ≤ (-15/32) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11609075/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (2918029/4194304) := rpow_mid 2 (by norm_num) rp56 rp57 h1 h2
  have hx2 : (393389/524288) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (396627/524288) := imul_nn (393389/524288) (396627/524288) hT hL2 (by norm_num)
  have hd2 := dtrig _ (1543/2048) (1619/524288) (by norm_num) hx2
  have hc2 : (7272386927/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (7314673887/10000000000) := cos_encl2 _ (1543/2048) (isub (7272386927/10000000000) (7314673887/10000000000) (imul_nn (7293513019/10000000000) (1458709559/2000000000) pt55.1 hd2.1 (by norm_num)) (imul_px (-5281523/2500000000) (5281523/2500000000) pt55.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (1704700389/2500000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (686387909/1000000000) := sin_encl2 _ (1543/2048) (iadd (1704700389/2500000000) (686387909/1000000000) (imul_nn (6841324013/10000000000) (6841356633/10000000000) pt55.2 hd2.1 (by norm_num)) (imul_px (-22522457/10000000000) (22522457/10000000000) pt55.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (251608149/500000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (5088908799/10000000000) := imul_nn (251608149/500000000) (5088908799/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (4718302409/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (4775285301/10000000000) := imul_nn (4718302409/10000000000) (4775285301/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (751608149/500000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (15088908799/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (4718302409/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (4775285301/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (146241/262144) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4720053/8388608) := rpow_mid 3 (by norm_num) rp59 rp60 h1 h2
  have hx3 : (77961/65536) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (78583/65536) := imul_nn (77961/65536) (78583/65536) hT hL3 (by norm_num)
  have hd3 := dtrig _ (1223/1024) (311/65536) (by norm_num) hx3
  have hc3 : (3632137363/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (3720442069/10000000000) := cos_encl2 _ (1223/1024) (isub (3632137363/10000000000) (3720442069/10000000000) (imul_nn (1838134509/5000000000) (1838155207/5000000000) pt58.1 hd3.1 (by norm_num)) (imul_px (-8826331/2000000000) (8826331/2000000000) pt58.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (2320541677/2500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (1863432633/2000000000) := sin_encl2 _ (1223/1024) (iadd (2320541677/2500000000) (1863432633/2000000000) (imul_nn (9299612579/10000000000) (4649858647/5000000000) pt58.2 hd3.1 (by norm_num)) (imul_px (-17445871/10000000000) (17445871/10000000000) pt58.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (506560707/2500000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (1046698317/5000000000) := imul_nn (506560707/2500000000) (1046698317/5000000000) hp3 hc3 (by norm_num)
  have hi3 : (647274657/1250000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (2621263501/5000000000) := imul_nn (647274657/1250000000) (2621263501/5000000000) hp3 hs3 (by norm_num)
  have hS3 : (1066150363/625000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (17182305433/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (1979299933/2000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (10017812303/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (2008239/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (4060217/8388608) := rpow_mid 4 (by norm_num) rp62 rp63 h1 h2
  have hx4 : (1573557/1048576) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1586507/1048576) := imul_nn (1573557/1048576) (1586507/1048576) hT hL4 (by norm_num)
  have hd4 := dtrig _ (1543/1024) (6475/1048576) (by norm_num) hx4
  have hc4 : (18047861/312500000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (350396017/5000000000) := cos_encl2 _ (1543/1024) (isub (18047861/312500000) (350396017/5000000000) (imul_nn (639155699/10000000000) (639167887/10000000000) pt61.1 hd4.1 (by norm_num)) (imul_px (-61624147/10000000000) (61624147/10000000000) pt61.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (249385379/250000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (1996699841/2000000000) := sin_encl2 _ (1543/1024) (iadd (249385379/250000000) (1996699841/2000000000) (imul_nn (9979362049/10000000000) (2494888079/2500000000) pt61.2 hd4.1 (by norm_num)) (imul_px (-3946889/10000000000) (3946889/10000000000) pt61.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (138261483/5000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (169597133/5000000000) := imul_nn (138261483/5000000000) (169597133/5000000000) hp4 hc4 (by norm_num)
  have hi4 : (477624363/1000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (2416084599/5000000000) := imul_nn (477624363/1000000000) (2416084599/5000000000) hp4 hs4 (by norm_num)
  have hS4 : (8667464387/5000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (17521499699/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (2934548659/2000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (14849981501/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (3567483/8388608) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (7225251/16777216) := rpow_mid 5 (by norm_num) rp65 rp66 h1 h2
  have hx5 : (1827115/1048576) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1841877/1048576) := imul_nn (1827115/1048576) (1841877/1048576) hT hL5 (by norm_num)
  have hd5 := dtrig _ (3583/2048) (7381/1048576) (by norm_num) hx5
  have hc5 : (-923462653/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-213542763/1250000000) := cos_encl2 _ (3583/2048) (isub (-923462653/5000000000) (-213542763/1250000000) (imul_py (-888827863/5000000000) (-444402921/2500000000) pt64.1 hd5.1 (by norm_num)) (imul_px (-3463479/500000000) (3463479/500000000) pt64.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (2456992949/2500000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (4926620841/5000000000) := sin_encl2 _ (3583/2048) (iadd (2456992949/2500000000) (4926620841/5000000000) (imul_nn (246012121/250000000) (4920364319/5000000000) pt64.2 hd5.1 (by norm_num)) (imul_nx (-3128261/2500000000) (3128261/2500000000) pt64.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-397697059/5000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-726518799/10000000000) := imul_px (-397697059/5000000000) (-726518799/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (4179611481/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (4243382473/10000000000) := imul_nn (4179611481/10000000000) (4243382473/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (258430229/156250000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (167949809/100000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (2356544347/1250000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (9546681987/5000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (6476299/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6567597/16777216) := rpow_mid 6 (by norm_num) rp68 rp69 h1 h2
  have hx6 : (1017103/524288) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (1025265/524288) := imul_nn (1017103/524288) (1025265/524288) hT hL6 (by norm_num)
  have hd6 := dtrig _ (3989/2048) (4081/524288) (by norm_num) hx6
  have hc6 : (-1876653713/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-3608448437/10000000000) := cos_encl2 _ (3989/2048) (isub (-1876653713/5000000000) (-3608448437/10000000000) (imul_py (-460116711/1250000000) (-147232887/400000000) pt67.1 hd6.1 (by norm_num)) (imul_px (-36186869/5000000000) (36186869/5000000000) pt67.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (463447733/500000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (4663270151/5000000000) := sin_encl2 _ (3989/2048) (iadd (463447733/500000000) (4663270151/5000000000) (imul_nn (9297606643/10000000000) (9297888319/10000000000) pt67.2 hd6.1 (by norm_num)) (imul_nx (-28651983/10000000000) (28651983/10000000000) pt67.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-734633523/5000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-1392924249/10000000000) := imul_px (-734633523/5000000000) (-1392924249/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (1788989359/5000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (365096081/1000000000) := imul_nn (1788989359/5000000000) (365096081/1000000000) hp6 hs6 (by norm_num)
  have hS6 : (1507026761/1000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (15402056651/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (11215166747/5000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (1421520299/625000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (5967073/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (6058485/16777216) := rpow_mid 7 (by norm_num) rp71 rp72 h1 h2
  have hx7 : (8629/4096) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (8699/4096) := imul_nn (8629/4096) (8699/4096) hT hL7 (by norm_num)
  have hd7 := dtrig _ (1083/512) (35/4096) (by norm_num) hx7
  have hc7 : (-210098781/400000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-2553045377/5000000000) := cos_encl2 _ (1083/512) (isub (-210098781/400000000) (-2553045377/5000000000) (imul_py (-1294843671/2500000000) (-1035837119/2000000000) pt70.1 hd7.1 (by norm_num)) (imul_px (-73094841/10000000000) (73094841/10000000000) pt70.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (8509615169/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (8598442171/10000000000) := sin_encl2 _ (1083/512) (iadd (8509615169/10000000000) (8598442171/10000000000) (imul_nn (4276936261/5000000000) (4277092409/5000000000) pt70.2 hd7.1 (by norm_num)) (imul_nx (-44257353/10000000000) (44257353/10000000000) pt70.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-1896739473/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-227007391/1250000000) := imul_px (-1896739473/10000000000) (-227007391/1250000000) hp7 hc7 (by norm_num)
  have hi7 : (3026574547/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (124200661/400000000) := imul_nn (3026574547/10000000000) (124200661/400000000) hp7 hs7 (by norm_num)
  have hS7 : (13173528137/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (13585997523/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (25456908041/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (25849341309/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5558443/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (2824743/8388608) := rpow_mid 8 (by norm_num) rp74 rp75 h1 h2
  have hx8 : (2361021/1048576) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (2380099/1048576) := imul_nn (2361021/1048576) (2380099/1048576) hT hL8 (by norm_num)
  have hd8 := dtrig _ (2315/1024) (9539/1048576) (by norm_num) hx8
  have hc8 : (-6435118417/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-6294526741/10000000000) := cos_encl2 _ (2315/1024) (isub (-6435118417/10000000000) (-6294526741/10000000000) (imul_py (-3182477133/5000000000) (-1591172723/2500000000) pt73.1 hd8.1 (by norm_num)) (imul_px (-70164151/10000000000) (70164151/10000000000) pt73.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8 : (7654582987/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (3885353689/5000000000) := sin_encl2 _ (2315/1024) (iadd (7654582987/10000000000) (3885353689/5000000000) (imul_nn (7712485609/10000000000) (1928201189/2500000000) pt73.2 hd8.1 (by norm_num)) (imul_nx (-28951311/5000000000) (28951311/5000000000) pt73.1 hd8.2 (by norm_num)) (by norm_num))
  have hr8 : (-1083466751/5000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-2085433489/10000000000) := imul_px (-1083466751/5000000000) (-2085433489/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (2536032391/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (130833693/500000000) := imul_nn (2536032391/10000000000) (130833693/500000000) hp8 hs8 (by norm_num)
  have hS8 : (2201318927/2000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (5750282017/5000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (1749558777/625000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (28466015169/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (326331/1048576) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (5311703/16777216) := rpow_mid 9 (by norm_num) rp77 rp78 h1 h2
  have hx9 : (2494753/1048576) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (2514655/1048576) := imul_nn (2494753/1048576) (2514655/1048576) hT hL9 (by norm_num)
  have hd9 := dtrig _ (1223/512) (9951/1048576) (by norm_num) hx9
  have hc9 : (-1840459623/2500000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-3615864811/5000000000) := cos_encl2 _ (1223/512) (isub (-1840459623/2500000000) (-3615864811/5000000000) (imul_py (-7296948349/10000000000) (-1459323953/2000000000) pt76.1 hd9.1 (by norm_num)) (imul_px (-64890143/10000000000) (64890143/10000000000) pt76.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9 : (1353634693/2000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (6906977643/10000000000) := sin_encl2 _ (1223/512) (iadd (1353634693/2000000000) (6906977643/10000000000) (imul_nn (6837421601/10000000000) (6837729507/10000000000) pt76.2 hd9.1 (by norm_num)) (imul_nx (-8656017/1250000000) (8656017/1250000000) pt76.1 hd9.2 (by norm_num)) (by norm_num))
  have hr9 : (-1165387023/5000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-1125305919/5000000000) := imul_px (-1165387023/5000000000) (-1125305919/5000000000) hp9 hc9 (by norm_num)
  have hi9 : (2106346907/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (1093382057/5000000000) := imul_nn (2106346907/10000000000) (1093382057/5000000000) hp9 hs9 (by norm_num)
  have hS9 : (8675820589/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (2312488049/2500000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (30099287339/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (30652779283/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2468537/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (628337/2097152) := rpow_mid 10 (by norm_num) rp80 rp81 h1 h2
  have hx10 : (1306947/524288) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (1317565/524288) := imul_nn (1306947/524288) (1317565/524288) hT hL10 (by norm_num)
  have hd10 := dtrig _ (2563/1024) (5309/524288) (by norm_num) hx10
  have hc10 : (-1617859831/2000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (-7968159433/10000000000) := cos_encl2 _ (2563/1024) (isub (-1617859831/2000000000) (-7968159433/10000000000) (imul_py (-8028935113/10000000000) (-321140939/400000000) pt79.1 hd10.1 (by norm_num)) (imul_px (-30182021/5000000000) (30182021/5000000000) pt79.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10 : (5879617247/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (6042526699/10000000000) := sin_encl2 _ (2563/1024) (iadd (5879617247/10000000000) (6042526699/10000000000) (imul_nn (5960919159/10000000000) (5961224787/10000000000) pt79.2 hd10.1 (by norm_num)) (imul_nx (-10162739/1250000000) (10162739/1250000000) pt79.1 hd10.2 (by norm_num)) (by norm_num))
  have hr10 : (-75739711/312500000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (-2344810531/10000000000) := imul_px (-75739711/312500000) (-2344810531/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (1730209913/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (181042819/1000000000) := imul_nn (1730209913/10000000000) (181042819/1000000000) hp10 hs10 (by norm_num)
  have hS10 : (6252149837/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (1381028333/2000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (7957374313/2500000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (32463207473/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1173329/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (597759/2097152) := rpow_mid 11 (by norm_num) rp83 rp84 h1 h2
  have hx11 : (2722597/1048576) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (2744539/1048576) := imul_nn (2722597/1048576) (2744539/1048576) hT hL11 (by norm_num)
  have hd11 := dtrig _ (5339/2048) (10971/1048576) (by norm_num) hx11
  have hc11 : (-1731547361/2000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-342025613/400000000) := cos_encl2 _ (5339/2048) (isub (-1731547361/2000000000) (-342025613/400000000) (imul_py (-4302212023/5000000000) (-2150988271/2500000000) pt82.1 hd11.1 (by norm_num)) (imul_px (-53312759/10000000000) (53312759/10000000000) pt82.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11 : (1251293041/2500000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (5185503129/10000000000) := sin_encl2 _ (5339/2048) (iadd (1251293041/2500000000) (5185503129/10000000000) (imul_nn (1273799549/2500000000) (5095477097/10000000000) pt82.2 hd11.1 (by norm_num)) (imul_nx (-5626627/625000000) (5626627/625000000) pt82.1 hd11.2 (by norm_num)) (by norm_num))
  have hr11 : (-123387339/500000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-1195992739/5000000000) := imul_px (-123387339/500000000) (-1195992739/5000000000) hp11 hc11 (by norm_num)
  have hi11 : (1400164043/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (1478043159/10000000000) := imul_nn (1400164043/10000000000) (1478043159/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (3784403057/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (4513156187/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (6645932259/2000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (4242656329/1250000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (2240653/8388608) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (2284579/8388608) := rpow_mid 12 (by norm_num) rp86 rp87 h1 h2
  have hx12 : (2820985/1048576) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (2843783/1048576) := imul_nn (2820985/1048576) (2843783/1048576) hT hL12 (by norm_num)
  have hd12 := dtrig _ (1383/512) (11399/1048576) (by norm_num) hx12
  have hc12 : (-2273017137/2500000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-8998844091/10000000000) := cos_encl2 _ (1383/512) (isub (-2273017137/2500000000) (-8998844091/10000000000) (imul_py (-904572357/1000000000) (-9045189069/10000000000) pt85.1 hd12.1 (by norm_num)) (imul_px (-23172489/5000000000) (23172489/5000000000) pt85.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12 : (4164613907/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (872307347/2000000000) := sin_encl2 _ (1383/512) (iadd (4164613907/10000000000) (872307347/2000000000) (imul_nn (4262949367/10000000000) (170528051/400000000) pt85.2 hd12.1 (by norm_num)) (imul_nx (-4916773/500000000) (4916773/500000000) pt85.1 hd12.2 (by norm_num)) (by norm_num))
  have hr12 : (-154760099/625000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-2403651119/10000000000) := imul_px (-154760099/625000000) (-2403651119/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (556198039/5000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (296958543/2500000000) := imul_nn (556198039/5000000000) (296958543/2500000000) hp12 hs12 (by norm_num)
  have hS12 : (1308241473/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (527376267/2500000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (34342057373/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (8782271201/2500000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (536843/2097152) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (2190839/8388608) := rpow_mid 13 (by norm_num) rp89 rp90 h1 h2
  have hx13 : (182017/65536) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (183487/65536) := imul_nn (182017/65536) (183487/65536) hT hL13 (by norm_num)
  have hd13 := dtrig _ (5711/2048) (735/65536) (by norm_num) hx13
  have hc13 : (-9422108739/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-9343969547/10000000000) := cos_encl2 _ (5711/2048) (isub (-9422108739/10000000000) (-9343969547/10000000000) (imul_py (-1876666841/2000000000) (-9382744081/10000000000) pt88.1 hd13.1 (by norm_num)) (imul_px (-19387267/5000000000) (19387267/5000000000) pt88.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13 : (3351863267/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (3562552829/10000000000) := sin_encl2 _ (5711/2048) (iadd (3351863267/10000000000) (3562552829/10000000000) (imul_nn (3457099331/10000000000) (691463353/2000000000) pt88.2 hd13.1 (by norm_num)) (imul_nx (-3288627/312500000) (3288627/312500000) pt88.1 hd13.2 (by norm_num)) (by norm_num))
  have hr13 : (-1230378347/5000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-7474787/31250000) := imul_px (-1230378347/5000000000) (-7474787/31250000) hp13 hc13 (by norm_num)
  have hi13 : (3351689/39062500) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (930426083/10000000000) := imul_nn (3351689/39062500) (930426083/10000000000) hp13 hs13 (by norm_num)
  have hS13 : (-1152515221/10000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-70606693/2500000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (35200089757/10000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (36059510887/10000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (4128945/16777216) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (4214963/16777216) := rpow_mid 14 (by norm_num) rp92 rp93 h1 h2
  have hx14 : (2996415/1048576) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (3020609/1048576) := imul_nn (2996415/1048576) (3020609/1048576) hT hL14 (by norm_num)
  have hd14 := dtrig _ (1469/512) (12097/1048576) (by norm_num) hx14
  have hc14 : (-9662183941/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (-1199931809/1250000000) := cos_encl2 _ (1469/512) (isub (-9662183941/10000000000) (-1199931809/1250000000) (imul_py (-9631139667/10000000000) (-4815249373/5000000000) pt91.1 hd14.1 (by norm_num)) (imul_px (-15522137/5000000000) (15522137/5000000000) pt91.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14 : (12898243/50000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (700512213/2500000000) := sin_encl2 _ (1469/512) (iadd (12898243/50000000) (700512213/2500000000) (imul_nn (2690759189/10000000000) (2690938263/10000000000) pt91.2 hd14.1 (by norm_num)) (imul_nx (-111110589/10000000000) (111110589/10000000000) pt91.1 hd14.2 (by norm_num)) (by norm_num))
  have hr14 : (-606860933/2500000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (-2362467023/10000000000) := imul_px (-606860933/2500000000) (-2362467023/10000000000) hp14 hc14 (by norm_num)
  have hi14 : (634862613/10000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (703962579/10000000000) := imul_nn (634862613/10000000000) (703962579/10000000000) hp14 hs14 (by norm_num)
  have hS14 : (-3579958953/10000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-528978759/2000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (3583495237/1000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (18381736733/5000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (3980349/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (2032731/8388608) := rpow_mid 15 (by norm_num) rp95 rp96 h1 h2
  have hx15 : (1537271/524288) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (1549577/524288) := imul_nn (1537271/524288) (1549577/524288) hT hL15 (by norm_num)
  have hd15 := dtrig _ (6029/2048) (6153/524288) (by norm_num) hx15
  have hc15 : (-9828177093/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (-9781389377/10000000000) := cos_encl2 _ (6029/2048) (isub (-9828177093/10000000000) (-9781389377/10000000000) (imul_py (-1961024171/2000000000) (-1960889123/2000000000) pt94.1 hd15.1 (by norm_num)) (imul_px (-11528119/5000000000) (11528119/5000000000) pt94.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15 : (1849380377/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (1039829913/5000000000) := sin_encl2 _ (6029/2048) (iadd (1849380377/10000000000) (1039829913/5000000000) (imul_nn (982226227/5000000000) (1964587749/10000000000) pt94.2 hd15.1 (by norm_num)) (imul_nx (-115072077/10000000000) (115072077/10000000000) pt94.1 hd15.2 (by norm_num)) (by norm_num))
  have hr15 : (-476313597/2000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (-290076013/1250000000) := imul_px (-476313597/2000000000) (-290076013/1250000000) hp15 hc15 (by norm_num)
  have hi15 : (438760479/10000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (12598601/250000000) := imul_nn (438760479/10000000000) (12598601/250000000) hp15 hs15 (by norm_num)
  have hS15 : (-2980763469/5000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (-4965501899/10000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (36273712849/10000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (18633708753/5000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (3846191/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (3930417/16777216) := rpow_mid 16 (by norm_num) rp98 rp99 h1 h2
  have hx16 : (787007/262144) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (793281/262144) := imul_nn (787007/262144) (793281/262144) hT hL16 (by norm_num)
  have hd16 := dtrig _ (6173/2048) (3137/262144) (by norm_num) hx16
  have hc16 : (-1986824569/2000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (-9902996173/10000000000) := cos_encl2 _ (6173/2048) (isub (-1986824569/2000000000) (-9902996173/10000000000) (imul_py (-2479728653/2500000000) (-4959102203/5000000000) pt97.1 hd16.1 (by norm_num)) (imul_px (-15208233/10000000000) (15208233/10000000000) pt97.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16 : (1152091077/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (1389575533/10000000000) := sin_encl2 _ (6173/2048) (iadd (1152091077/10000000000) (1389575533/10000000000) (imul_nn (635393903/5000000000) (317719701/2500000000) pt97.2 hd16.1 (by norm_num)) (imul_nx (-118696729/10000000000) (118696729/10000000000) pt97.1 hd16.2 (by norm_num)) (by norm_num))
  have hr16 : (-2327277977/10000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (-2270270273/10000000000) := imul_px (-2327277977/10000000000) (-2270270273/10000000000) hp16 hc16 (by norm_num)
  have hi16 : (8253683/312500000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (162768701/5000000000) := imul_nn (8253683/312500000) (162768701/5000000000) hp16 hs16 (by norm_num)
  have hS16 : (-1657760983/2000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (-1808943043/2500000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (7307566141/2000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (9398238727/2500000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (3724291/16777216) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (1903825/8388608) := rpow_mid 17 (by norm_num) rp101 rp102 h1 h2
  have hx17 : (1608431/524288) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (1621265/524288) := imul_nn (1608431/524288) (1621265/524288) hT hL17 (by norm_num)
  have hd17 := dtrig _ (1577/512) (6417/524288) (by norm_num) hx17
  have hc17 : (-9988610077/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-9972813877/10000000000) := cos_encl2 _ (1577/512) (isub (-9988610077/10000000000) (-9972813877/10000000000) (imul_py (-499054289/500000000) (-4990169087/5000000000) pt100.1 hd17.1 (by norm_num)) (imul_px (-7524297/10000000000) (7524297/10000000000) pt100.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17 : (492548293/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (736920467/10000000000) := sin_encl2 _ (1577/512) (iadd (492548293/10000000000) (736920467/10000000000) (imul_nn (153677839/2500000000) (153689351/2500000000) pt100.2 hd17.1 (by norm_num)) (imul_nx (-122163063/10000000000) (122163063/10000000000) pt100.1 hd17.2 (by norm_num)) (by norm_num))
  have hr17 : (-2266951273/10000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-553453877/2500000000) := imul_px (-2266951273/10000000000) (-553453877/2500000000) hp17 hc17 (by norm_num)
  have hi17 : (109338353/10000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (41811693/2500000000) := imul_nn (109338353/10000000000) (41811693/2500000000) hp17 hs17 (by norm_num)
  have hS17 : (-2638939047/2500000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (-59059923/62500000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (18323584529/5000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (472002521/125000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (3612901/16777216) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (3695417/16777216) := rpow_mid 18 (by norm_num) rp104 rp105 h1 h2
  have hx18 : (3281633/1048576) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (3307807/1048576) := imul_nn (3281633/1048576) (3307807/1048576) hT hL18 (by norm_num)
  have hd18 := dtrig _ (6435/2048) (13087/1048576) (by norm_num) hx18
  have hc18 : (-5000030409/5000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-9999157867/10000000000) := cos_encl2 _ (6435/2048) (isub (-5000030409/5000000000) (-9999157867/10000000000) (imul_py (-1999999753/2000000000) (-124990249/125000000) pt103.1 hd18.1 (by norm_num)) (imul_nx (-62053/10000000000) (62053/10000000000) pt103.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18 : (-25955849/2000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (11983583/1000000000) := sin_encl2 _ (6435/2048) (iadd (-25955849/2000000000) (11983583/1000000000) (imul_py (-2485951/5000000000) (-4971513/10000000000) pt103.2 hd18.1 (by norm_num)) (imul_nx (-124807343/10000000000) (124807343/10000000000) pt103.1 hd18.2 (by norm_num)) (by norm_num))
  have hr18 : (-550663393/2500000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-2153275457/10000000000) := imul_px (-550663393/2500000000) (-2153275457/10000000000) hp18 hc18 (by norm_num)
  have hi18 : (-14292849/5000000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (13197761/5000000000) := imul_px (-14292849/5000000000) (13197761/5000000000) hp18 hs18 (by norm_num)
  have hS18 : (-79740061/62500000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (-11602863137/10000000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (114433073/31250000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (18893298601/5000000000) := SI_step 17 hI17 hi18 (by norm_num)
  have e1 := imul_nx (1087768419/2000000000) (1520044913/2500000000) hM hS18 (by norm_num)
  have e2 := imul_nn (19825529897/5000000000) (41240528353/10000000000) hT hI18 (by norm_num)
  have e3 := icmul (-4955970537/1250000000) (-19379479113/5000000000) (((18:ℕ)):ℝ) (by positivity) hr18 (by norm_num)
  have hPR : (5442137593/10000000000) ≤ PRe 18 σ t ∧ PRe 18 σ t ≤ (8561749779/10000000000) := iadd (5442137593/10000000000) (8561749779/10000000000) (iadd (45089901889/10000000000) (9464141601/2000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-13924608153/10000000000) (-314093131/250000000) hT hS18 (by norm_num)
  have f2 := imul_py (-1800767523/1000000000) (-343299219/200000000) hM hI18 (by norm_num)
  have f3 := icmul (-128635641/2500000000) (118779849/2500000000) (((18:ℕ)):ℝ) (by positivity) hi18 (by norm_num)
  have hPI : (2765233401/10000000000) ≤ PIm 18 σ t ∧ PIm 18 σ t ≤ (2979246277/5000000000) := isub (2765233401/10000000000) (2979246277/5000000000) (isub (3240352797/10000000000) (544394999/1000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (5442137593/10000000000)^2 ≤ PRe 18 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (2765233401/10000000000)^2 ≤ PIm 18 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 18 σ t (67/128) (17/32) (1397/1280) (3695417/16777216) (5442137593/10000000000) (2765233401/10000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp18.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx3 (σ t : ℝ) (h1 : (33/64) ≤ σ) (h2 : σ ≤ (67/128)) (h3 : (1397/1280) ≤ t) (h4 : t ≤ (561/512)) : ZC σ t := by
  refine ⟨16, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (1397/1280) ≤ t ∧ t ≤ (561/512) := ⟨h3, h4⟩
  have hM : (-31/64) ≤ σ - 1 ∧ σ - 1 ≤ (-61/128) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11672111/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11735495/16777216) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2 : (792871/1048576) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (796377/1048576) := imul_nn (792871/1048576) (796377/1048576) hT hL2 (by norm_num)
  have hd2 := dtrig _ (97/128) (1753/1048576) (by norm_num) hx2
  have hc2 : (1450382393/2000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (7274903703/10000000000) := cos_encl2 _ (97/128) (isub (1450382393/2000000000) (7274903703/10000000000) (imul_nn (3631701379/5000000000) (726341291/1000000000) pt106.1 hd2.1 (by norm_num)) (imul_px (-11490793/10000000000) (11490793/10000000000) pt106.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (3430594839/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (6885485103/10000000000) := sin_encl2 _ (97/128) (iadd (3430594839/5000000000) (6885485103/10000000000) (imul_nn (6873332587/10000000000) (3436671097/5000000000) pt106.2 hd2.1 (by norm_num)) (imul_px (-12142909/10000000000) (12142909/10000000000) pt106.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (2522621197/5000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (508872247/1000000000) := imul_nn (2522621197/5000000000) (508872247/1000000000) hp2 hc2 (by norm_num)
  have hi2 : (2386706099/5000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (4816328049/10000000000) := imul_nn (2386706099/5000000000) (4816328049/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (7522621197/5000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (1508872247/1000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (2386706099/5000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (4816328049/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9440101/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4760739/8388608) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3 : (1256813/1048576) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (1262227/1048576) := imul_nn (1256813/1048576) (1262227/1048576) hT hL3 (by norm_num)
  have hd3 := dtrig _ (615/512) (2707/1048576) (by norm_num) hx3
  have hc3 : (3588568253/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (3636725161/10000000000) := cos_encl2 _ (615/512) (isub (3588568253/10000000000) (3636725161/10000000000) (imul_nn (3612640687/10000000000) (3612652727/10000000000) pt107.1 hd3.1 (by norm_num)) (imul_px (-12036217/5000000000) (12036217/5000000000) pt107.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (9315273353/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (9333957251/10000000000) := sin_encl2 _ (615/512) (iadd (9315273353/10000000000) (9333957251/10000000000) (imul_nn (1864919953/2000000000) (9324630839/10000000000) pt107.2 hd3.1 (by norm_num)) (imul_px (-2331603/2500000000) (2331603/2500000000) pt107.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (80767743/400000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (64497811/312500000) := imul_nn (80767743/400000000) (64497811/312500000) hp3 hc3 (by norm_num)
  have hi3 : (5241460877/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (2648623843/5000000000) := imul_nn (5241460877/10000000000) (2648623843/5000000000) hp3 hs3 (by norm_num)
  have hS3 : (17064435969/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (8576326211/5000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (400594923/400000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (2022715147/2000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (8120429/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (2052215/4194304) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4 : (793253/524288) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (796507/524288) := imul_nn (793253/524288) (796507/524288) hT hL4 (by norm_num)
  have hd4 := dtrig _ (3105/2048) (1627/524288) (by norm_num) hx4
  have hc4 : (515569161/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (144386037/2500000000) := cos_encl2 _ (3105/2048) (isub (515569161/10000000000) (144386037/2500000000) (imul_nn (273277669/5000000000) (546557971/10000000000) pt108.1 hd4.1 (by norm_num)) (imul_px (-30986177/10000000000) (30986177/10000000000) pt108.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (9983308357/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (4993374329/5000000000) := sin_encl2 _ (3105/2048) (iadd (9983308357/10000000000) (4993374329/5000000000) (imul_nn (9985004467/10000000000) (2496263137/2500000000) pt108.2 hd4.1 (by norm_num)) (imul_px (-169611/1000000000) (169611/1000000000) pt108.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (124771677/5000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (282584373/10000000000) := imul_nn (124771677/5000000000) (282584373/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (4832073849/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (977275629/2000000000) := imul_nn (4832073849/10000000000) (977275629/2000000000) hp4 hs4 (by norm_num)
  have hS4 : (17313979323/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (3487047359/2000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (3711736731/2500000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (374998847/250000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (3612623/8388608) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (7316673/16777216) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5 : (1841367/1048576) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1849129/1048576) := imul_nn (1841367/1048576) (1849129/1048576) hT hL5 (by norm_num)
  have hd5 := dtrig _ (901/512) (3881/1048576) (by norm_num) hx5
  have hc5 : (-1914819639/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-1842100321/10000000000) := cos_encl2 _ (901/512) (isub (-1914819639/10000000000) (-1842100321/10000000000) (imul_py (-939233207/5000000000) (-939226773/5000000000) pt109.1 hd5.1 (by norm_num)) (imul_px (-1454129/400000000) (1454129/400000000) pt109.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (9814963831/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (4914468153/5000000000) := sin_encl2 _ (901/512) (iadd (9814963831/10000000000) (4914468153/5000000000) (imul_nn (982191643/1000000000) (9821983707/10000000000) pt109.2 hd5.1 (by norm_num)) (imul_nx (-6952599/10000000000) (6952599/10000000000) pt109.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-41753379/500000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-793315647/10000000000) := imul_px (-41753379/500000000) (-793315647/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (845378973/2000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (2143237379/5000000000) := imul_nn (845378973/2000000000) (2143237379/5000000000) hp5 hs5 (by norm_num)
  have hS5 : (16478911743/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (4160480287/2500000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (19073841789/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (9643214319/5000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (820949/2097152) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (3330089/8388608) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6 : (2050529/1048576) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (2058783/1048576) := imul_nn (2050529/1048576) (2058783/1048576) hT hL6 (by norm_num)
  have hd6 := dtrig _ (4013/2048) (4127/1048576) (by norm_num) hx6
  have hc6 : (-3826060551/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-469148281/1250000000) := cos_encl2 _ (4013/2048) (isub (-3826060551/10000000000) (-469148281/1250000000) (imul_py (-947409519/2500000000) (-3789608723/10000000000) pt110.1 hd6.1 (by norm_num)) (imul_px (-1456899/400000000) (1456899/400000000) pt110.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (2309781987/2500000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (1158628781/1250000000) := sin_encl2 _ (4013/2048) (iadd (2309781987/2500000000) (1158628781/1250000000) (imul_nn (9254043259/10000000000) (9254114937/10000000000) pt110.2 hd6.1 (by norm_num)) (imul_nx (-14915311/10000000000) (14915311/10000000000) pt110.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-1518860121/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-1469218491/10000000000) := imul_px (-1518860121/10000000000) (-1469218491/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (1808369839/5000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (1839798431/5000000000) := imul_nn (1808369839/5000000000) (1839798431/5000000000) hp6 hs6 (by norm_num)
  have hS6 : (7480025811/5000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (15172702657/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (22690581467/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (45932051/20000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (378655/1048576) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (6151293/16777216) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7 : (2226881/1048576) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (2235711/1048576) := imul_nn (2226881/1048576) (2235711/1048576) hT hL7 (by norm_num)
  have hd7 := dtrig _ (2179/1024) (4415/1048576) (by norm_num) hx7
  have hc7 : (-665411231/1250000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-5251768161/10000000000) := cos_encl2 _ (2179/1024) (isub (-665411231/1250000000) (-5251768161/10000000000) (imul_py (-132188811/250000000) (-5287505569/10000000000) pt111.1 hd7.1 (by norm_num)) (imul_px (-558397/156250000) (558397/156250000) pt111.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (423270257/500000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (8510006563/10000000000) := sin_encl2 _ (2179/1024) (iadd (423270257/500000000) (8510006563/10000000000) (imul_nn (8487668233/10000000000) (848774347/1000000000) pt111.2 hd7.1 (by norm_num)) (imul_nx (-22263093/10000000000) (22263093/10000000000) pt111.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-1951760983/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-379296927/2000000000) := imul_px (-1951760983/10000000000) (-379296927/2000000000) hp7 hc7 (by norm_num)
  have hi7 : (3056972487/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (1560078377/5000000000) := imul_nn (3056972487/10000000000) (1560078377/5000000000) hp7 hs7 (by norm_num)
  have hS7 : (13008290639/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (6638109011/5000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (12873776977/5000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (13043091127/5000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5649481/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (5742015/16777216) := rpow_mid 8 (by norm_num) rp19 rp20 h1 h2
  have hx8 : (2379639/1048576) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (2389129/1048576) := imul_nn (2379639/1048576) (2389129/1048576) hT hL8 (by norm_num)
  have hd8 := dtrig _ (4657/2048) (4745/1048576) (by norm_num) hx8
  have hc8 : (-3250299899/5000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-6431495349/10000000000) := cos_encl2 _ (4657/2048) (isub (-3250299899/5000000000) (-6431495349/10000000000) (imul_py (-1616520169/2500000000) (-6466014471/10000000000) pt112.1 hd8.1 (by norm_num)) (imul_px (-17259561/5000000000) (17259561/5000000000) pt112.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8 : (3799442821/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (1914371041/2500000000) := sin_encl2 _ (4657/2048) (iadd (3799442821/5000000000) (1914371041/2500000000) (imul_nn (7628145851/10000000000) (1525644791/2000000000) pt112.2 hd8.1 (by norm_num)) (imul_nx (-29260209/10000000000) (29260209/10000000000) pt112.1 hd8.2 (by norm_num)) (by norm_num))
  have hr8 : (-8899341/40000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-135356973/625000000) := imul_px (-8899341/40000000) (-135356973/625000000) hp8 hc8 (by norm_num)
  have hi8 : (1279406549/5000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (2620779809/10000000000) := imul_nn (1279406549/5000000000) (2620779809/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (10783455389/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (5555253227/5000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (7076591763/2500000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (28706962063/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (2655849/8388608) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (2701835/8388608) := rpow_mid 9 (by norm_num) rp22 rp23 h1 h2
  have hx9 : (2514553/1048576) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (2524551/1048576) := imul_nn (2514553/1048576) (2524551/1048576) hT hL9 (by norm_num)
  have hd9 := dtrig _ (4921/2048) (4999/1048576) (by norm_num) hx9
  have hc9 : (-7425139353/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-3680425203/5000000000) := cos_encl2 _ (4921/2048) (isub (-7425139353/10000000000) (-3680425203/5000000000) (imul_py (-924129611/1250000000) (-7392952871/10000000000) pt113.1 hd9.1 (by norm_num)) (imul_px (-6420493/2000000000) (6420493/2000000000) pt113.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9 : (1339679861/2000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (6768967223/10000000000) := sin_encl2 _ (4921/2048) (iadd (1339679861/2000000000) (6768967223/10000000000) (imul_nn (3366822501/5000000000) (3366860763/5000000000) pt113.2 hd9.1 (by norm_num)) (imul_nx (-35245697/10000000000) (35245697/10000000000) pt113.1 hd9.2 (by norm_num)) (by norm_num))
  have hr9 : (-149469833/625000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-2330459021/10000000000) := imul_px (-149469833/625000000) (-2330459021/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (1060362881/5000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (1090087447/5000000000) := imul_nn (1060362881/5000000000) (1090087447/5000000000) hp9 hs9 (by norm_num)
  have hS9 : (8391938061/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (8780047433/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (15213546407/5000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (30887136957/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (5026691/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (5117939/16777216) := rpow_mid 10 (by norm_num) rp25 rp26 h1 h2
  have hx10 : (2635129/1048576) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (2645639/1048576) := imul_nn (2635129/1048576) (2645639/1048576) hT hL10 (by norm_num)
  have hd10 := dtrig _ (5157/2048) (5255/1048576) (by norm_num) hx10
  have hc10 : (-8147507837/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (-4044440379/5000000000) := cos_encl2 _ (5157/2048) (isub (-8147507837/10000000000) (-4044440379/5000000000) (imul_py (-1014780659/1250000000) (-8118143323/10000000000) pt114.1 hd10.1 (by norm_num)) (imul_px (-5852513/2000000000) (5852513/2000000000) pt114.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10 : (5798256401/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (1469924963/2500000000) := sin_encl2 _ (5157/2048) (iadd (5798256401/10000000000) (1469924963/2500000000) (imul_nn (5838941463/10000000000) (583901479/1000000000) pt114.2 hd10.1 (by norm_num)) (imul_nx (-20342531/5000000000) (20342531/5000000000) pt114.1 hd10.2 (by norm_num)) (by norm_num))
  have hr10 : (-621355297/2500000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (-1211771491/5000000000) := imul_px (-621355297/2500000000) (-1211771491/5000000000) hp10 hc10 (by norm_num)
  have hi10 : (347447911/2000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (224202463/1250000000) := imul_nn (347447911/2000000000) (224202463/1250000000) hp10 hs10 (by norm_num)
  have hS10 : (5906516873/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (6356504451/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (32164332369/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (32680756661/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (4782067/16777216) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (2436251/8388608) := rpow_mid 11 (by norm_num) rp28 rp29 h1 h2
  have hx11 : (1371935/524288) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (1377505/524288) := imul_nn (1371935/524288) (1377505/524288) hT hL11 (by norm_num)
  have hd11 := dtrig _ (2685/1024) (2785/524288) (by norm_num) hx11
  have hc11 : (-8706936281/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-4327034823/5000000000) := cos_encl2 _ (2685/1024) (isub (-8706936281/10000000000) (-4327034823/5000000000) (imul_py (-8680564199/10000000000) (-67815951/78125000) pt115.1 hd11.1 (by norm_num)) (imul_px (-13186041/5000000000) (13186041/5000000000) pt115.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11 : (491847469/1000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (5010766459/10000000000) := sin_encl2 _ (2685/1024) (iadd (491847469/1000000000) (5010766459/10000000000) (imul_nn (310286597/625000000) (4964655597/10000000000) pt115.2 hd11.1 (by norm_num)) (imul_nx (-23055431/5000000000) (23055431/5000000000) pt115.1 hd11.2 (by norm_num)) (by norm_num))
  have hr11 : (-1264350547/5000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-308337367/1250000000) := imul_px (-1264350547/5000000000) (-308337367/1250000000) hp11 hc11 (by norm_num)
  have hi11 : (1401929587/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (145524559/1000000000) := imul_nn (1401929587/10000000000) (145524559/1000000000) hp11 hs11 (by norm_num)
  have hS11 : (3377815779/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (777961103/2000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (8391565489/2500000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (34136002251/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (4569153/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (4658727/16777216) := rpow_mid 12 (by norm_num) rp31 rp32 h1 h2
  have hx12 : (2843581/1048576) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (2854979/1048576) := imul_nn (2843581/1048576) (2854979/1048576) hT hL12 (by norm_num)
  have hd12 := dtrig _ (5565/2048) (5699/1048576) (by norm_num) hx12
  have hc12 : (-9135615777/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-9090730579/10000000000) := cos_encl2 _ (5565/2048) (isub (-9135615777/10000000000) (-9090730579/10000000000) (imul_py (-4556620239/5000000000) (-4556552939/5000000000) pt116.1 hd12.1 (by norm_num)) (imul_px (-22375299/10000000000) (22375299/10000000000) pt116.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12 : (813461337/2000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (4166428233/10000000000) := sin_encl2 _ (5565/2048) (iadd (813461337/2000000000) (4166428233/10000000000) (imul_nn (64325579/156250000) (2058448931/5000000000) pt116.2 hd12.1 (by norm_num)) (imul_nx (-49530371/10000000000) (49530371/10000000000) pt116.1 hd12.2 (by norm_num)) (by norm_num))
  have hr12 : (-2536793941/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-309474311/1250000000) := imul_px (-2536793941/10000000000) (-309474311/1250000000) hp12 hc12 (by norm_num)
  have hi12 : (1107701453/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (578470579/5000000000) := imul_nn (1107701453/10000000000) (578470579/5000000000) hp12 hs12 (by norm_num)
  have hS12 : (420510919/5000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (1414011027/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (34673963409/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (35292943409/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (4381673/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (2235183/8388608) := rpow_mid 13 (by norm_num) rp34 rp35 h1 h2
  have hx13 : (2934913/1048576) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (2946943/1048576) := imul_nn (2934913/1048576) (2946943/1048576) hT hL13 (by norm_num)
  have hd13 := dtrig _ (359/128) (6015/1048576) (by norm_num) hx13
  have hc13 : (-1891356987/2000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-588669037/625000000) := cos_encl2 _ (359/128) (isub (-1891356987/2000000000) (-588669037/625000000) (imul_py (-2359455601/2500000000) (-9437667123/10000000000) pt117.1 hd13.1 (by norm_num)) (imul_px (-18962531/10000000000) (18962531/10000000000) pt117.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13 : (3251485137/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (839954213/2500000000) := sin_encl2 _ (359/128) (iadd (3251485137/10000000000) (839954213/2500000000) (imul_nn (16528119/50000000) (3305678189/10000000000) pt117.2 hd13.1 (by norm_num)) (imul_nx (-54138663/10000000000) (54138663/10000000000) pt117.1 hd13.2 (by norm_num)) (by norm_num))
  have hr13 : (-1259901817/5000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-2459864831/10000000000) := imul_px (-1259901817/5000000000) (-2459864831/10000000000) hp13 hc13 (by norm_num)
  have hi13 : (424592037/5000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (44761929/500000000) := imul_nn (424592037/5000000000) (44761929/500000000) hp13 hs13 (by norm_num)
  have hS13 : (-419695449/2500000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-261463451/2500000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (35523147483/10000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (36188181989/10000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (2107479/8388608) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (268923/1048576) := rpow_mid 14 (by norm_num) rp37 rp38 h1 h2
  have hx14 : (3019753/1048576) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (3032087/1048576) := imul_nn (3019753/1048576) (3032087/1048576) hT hL14 (by norm_num)
  have hd14 := dtrig _ (2955/1024) (6167/1048576) (by norm_num) hx14
  have hc14 : (-387574717/400000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (-4829716573/5000000000) := cos_encl2 _ (2955/1024) (isub (-387574717/400000000) (-4829716573/5000000000) (imul_py (-2418621049/2500000000) (-15478907/16000000) pt118.1 hd14.1 (by norm_num)) (imul_px (-14883729/10000000000) (14883729/10000000000) pt118.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14 : (2473740417/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (1293790729/5000000000) := sin_encl2 _ (2955/1024) (iadd (2473740417/10000000000) (1293790729/5000000000) (imul_nn (2530639053/10000000000) (1265341411/5000000000) pt118.2 hd14.1 (by norm_num)) (imul_nx (-14224659/2500000000) (14224659/2500000000) pt118.1 hd14.2 (by norm_num)) (by norm_num))
  have hr14 : (-124249167/500000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (-1213374883/5000000000) := imul_px (-124249167/500000000) (-1213374883/5000000000) hp14 hc14 (by norm_num)
  have hi14 : (310740231/5000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (663623971/10000000000) := imul_nn (310740231/5000000000) (663623971/10000000000) hp14 hs14 (by norm_num)
  have hS14 : (-260235321/625000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-347260357/1000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (7228925589/2000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (921295149/250000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (4065457/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (2076195/8388608) := rpow_mid 15 (by norm_num) rp53 rp54 h1 h2
  have hx15 : (3099153/1048576) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (3111407/1048576) := imul_nn (3099153/1048576) (3111407/1048576) hT hL15 (by norm_num)
  have hd15 := dtrig _ (6065/2048) (6127/1048576) (by norm_num) hx15
  have hc15 : (-9848608623/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (-2456874877/2500000000) := cos_encl2 _ (6065/2048) (isub (-9848608623/10000000000) (-2456874877/2500000000) (imul_py (-9838138041/10000000000) (-983797009/1000000000) pt119.1 hd15.1 (by norm_num)) (imul_px (-5235291/5000000000) (5235291/5000000000) pt119.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15 : (1734421041/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (1849423313/10000000000) := sin_encl2 _ (6065/2048) (iadd (1734421041/10000000000) (1849423313/10000000000) (imul_nn (1791906881/10000000000) (1791937473/10000000000) pt119.2 hd15.1 (by norm_num)) (imul_nx (-718573/125000000) (718573/125000000) pt119.1 hd15.2 (by norm_num)) (by norm_num))
  have hr15 : (-1218773841/5000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (-2381400863/10000000000) := imul_px (-1218773841/5000000000) (-2381400863/10000000000) hp15 hc15 (by norm_num)
  have hi15 : (84057023/2000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (28608467/625000000) := imul_nn (84057023/2000000000) (28608467/625000000) hp15 hs15 (by norm_num)
  have hS15 : (-3300656409/5000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (-5854004433/10000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (1828245653/500000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (4663692679/1250000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (982603/4194304) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (2008241/8388608) := rpow_mid 16 (by norm_num) rp121 rp122 h1 h2
  have hx16 : (3172511/1048576) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (3185505/1048576) := imul_nn (3172511/1048576) (3185505/1048576) hT hL16 (by norm_num)
  have hd16 := dtrig _ (6209/2048) (6497/1048576) (by norm_num) hx16
  have hc16 : (-4973256831/5000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (-19399877/19531250) := cos_encl2 _ (6209/2048) (isub (-4973256831/5000000000) (-19399877/19531250) (imul_py (-4969860371/5000000000) (-1242441243/1250000000) pt120.1 hd16.1 (by norm_num)) (imul_px (-169823/250000000) (169823/250000000) pt120.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16 : (1034727747/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (1157922251/10000000000) := sin_encl2 _ (6209/2048) (iadd (1034727747/10000000000) (1157922251/10000000000) (imul_nn (274078619/2500000000) (548167761/5000000000) pt120.2 hd16.1 (by norm_num)) (imul_nx (-61586729/10000000000) (61586729/10000000000) pt120.1 hd16.2 (by norm_num)) (by norm_num))
  have hr16 : (-2381205147/10000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (-1163475179/5000000000) := imul_px (-2381205147/10000000000) (-1163475179/5000000000) hp16 hc16 (by norm_num)
  have hi16 : (60601627/2500000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (11088309/400000000) := imul_nn (60601627/2500000000) (11088309/400000000) hp16 hs16 (by norm_num)
  have hS16 : (-1796503593/2000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (-8180954791/10000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (2300457473/625000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (37586749157/10000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have e1 := imul_nx (3898736267/10000000000) (217545357/500000000) hM hS16 (by norm_num)
  have e2 := imul_nn (20085869311/5000000000) (4118391851/1000000000) hT hI16 (by norm_num)
  have e3 := icmul (-2381205147/625000000) (-1163475179/312500000) (((16:ℕ)):ℝ) (by positivity) hr16 (by norm_num)
  have hPR : (5971192537/10000000000) ≤ PRe 16 σ t ∧ PRe 16 σ t ≤ (4151809961/5000000000) := iadd (5971192537/10000000000) (4151809961/5000000000) (iadd (44070474889/10000000000) (910696513/200000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-1968434601/2000000000) (-8928745189/10000000000) hT hS16 (by norm_num)
  have f2 := imul_py (-18206081623/10000000000) (-17540988231/10000000000) hM hI16 (by norm_num)
  have f3 := icmul (60601627/156250000) (11088309/25000000) (((16:ℕ)):ℝ) (by positivity) hi16 (by norm_num)
  have hPI : (1631745813/5000000000) ≤ PIm 16 σ t ∧ PIm 16 σ t ≤ (2699416153/5000000000) := isub (1631745813/5000000000) (2699416153/5000000000) (isub (3849407613/5000000000) (4638668217/5000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (5971192537/10000000000)^2 ≤ PRe 16 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (1631745813/5000000000)^2 ≤ PIm 16 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 16 σ t (33/64) (67/128) (561/512) (2008241/8388608) (5971192537/10000000000) (1631745813/5000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp16.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx4 (σ t : ℝ) (h1 : (33/64) ≤ σ) (h2 : σ ≤ (67/128)) (h3 : (561/512) ≤ t) (h4 : t ≤ (11/10)) : ZC σ t := by
  refine ⟨16, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (561/512) ≤ t ∧ t ≤ (11/10) := ⟨h3, h4⟩
  have hM : (-31/64) ≤ σ - 1 ∧ σ - 1 ≤ (-61/128) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11672111/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11735495/16777216) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2 : (198973/262144) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (199875/262144) := imul_nn (198973/262144) (199875/262144) hT hL2 (by norm_num)
  have hd2 := dtrig _ (779/1024) (451/262144) (by norm_num) hx2
  have hc2 : (7231372649/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (1813776669/2500000000) := cos_encl2 _ (779/1024) (isub (7231372649/10000000000) (1813776669/2500000000) (imul_nn (3621617151/5000000000) (7243245023/10000000000) pt123.1 hd2.1 (by norm_num)) (imul_px (-11861653/10000000000) (11861653/10000000000) pt123.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (3441060253/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (6907053681/10000000000) := sin_encl2 _ (779/1024) (iadd (3441060253/5000000000) (6907053681/10000000000) (imul_nn (6894581991/10000000000) (1723648049/2500000000) pt123.2 hd2.1 (by norm_num)) (imul_px (-2492297/2000000000) (2492297/2000000000) pt123.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (314434559/625000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (5074874647/10000000000) := imul_nn (314434559/625000000) (5074874647/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (4787974027/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (2415707527/5000000000) := imul_nn (4787974027/10000000000) (2415707527/5000000000) hp2 hs2 (by norm_num)
  have hS2 : (939434559/625000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (15074874647/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (4787974027/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (2415707527/5000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9440101/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4760739/8388608) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3 : (1262103/1048576) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (1267177/1048576) := imul_nn (1262103/1048576) (1267177/1048576) hT hL3 (by norm_num)
  have hd3 := dtrig _ (1235/1024) (2537/1048576) (by norm_num) hx3
  have hc3 : (886116471/2500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (897420627/2500000000) := cos_encl2 _ (1235/1024) (isub (886116471/2500000000) (897420627/2500000000) (imul_nn (142682759/400000000) (3567079417/10000000000) pt124.1 hd3.1 (by norm_num)) (imul_px (-22603091/10000000000) (22603091/10000000000) pt124.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (2333375431/2500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (1870157993/2000000000) := sin_encl2 _ (1235/1024) (iadd (2333375431/2500000000) (1870157993/2000000000) (imul_nn (2335533043/2500000000) (9342159517/10000000000) pt124.2 hd3.1 (by norm_num)) (imul_px (-539403/625000000) (539403/625000000) pt124.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (498594581/2500000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (2037232103/10000000000) := imul_nn (498594581/2500000000) (2037232103/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (1050343501/2000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (265340033/500000000) := imul_nn (1050343501/2000000000) (265340033/500000000) hp3 hs3 (by norm_num)
  have hS3 : (4256332817/2500000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (68448427/40000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (2509922883/2500000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (5069107857/5000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (8120429/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (2052215/4194304) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4 : (99547/65536) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (99941/65536) := imul_nn (99547/65536) (99941/65536) hT hL4 (by norm_num)
  have hd4 := dtrig _ (3117/2048) (197/65536) (by norm_num) hx4
  have hc4 : (114504139/2500000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (8094793/156250000) := cos_encl2 _ (3117/2048) (isub (114504139/2500000000) (8094793/156250000) (imul_nn (488040551/10000000000) (488042757/10000000000) pt125.1 hd4.1 (by norm_num)) (imul_px (-6004799/2000000000) (6004799/2000000000) pt125.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (9986571439/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (4994775331/5000000000) := sin_encl2 _ (3117/2048) (iadd (9986571439/10000000000) (4994775331/5000000000) (imul_nn (9988038487/10000000000) (4994041807/5000000000) pt125.2 hd4.1 (by norm_num)) (imul_px (-183381/1250000000) (183381/1250000000) pt125.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (110843507/5000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (50696581/2000000000) := imul_nn (110843507/5000000000) (50696581/2000000000) hp4 hc4 (by norm_num)
  have hi4 : (483365323/1000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (4887749127/10000000000) := imul_nn (483365323/1000000000) (4887749127/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (8623509141/5000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (3473117931/2000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (7436672381/5000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (15025964841/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (3612623/8388608) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (7316673/16777216) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5 : (231141/131072) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (232091/131072) := imul_nn (231141/131072) (232091/131072) hT hL5 (by norm_num)
  have hd5 := dtrig _ (3619/2048) (475/131072) (by norm_num) hx5
  have hc5 : (-1985897429/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-29918707/156250000) := cos_encl2 _ (3619/2048) (isub (-1985897429/10000000000) (-29918707/156250000) (imul_py (-1950353743/10000000000) (-975170467/5000000000) pt126.1 hd5.1 (by norm_num)) (imul_px (-17771843/5000000000) (17771843/5000000000) pt126.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (9800829671/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (1963006019/2000000000) := sin_encl2 _ (3619/2048) (iadd (9800829671/10000000000) (1963006019/2000000000) (imul_nn (122598721/125000000) (4903981043/5000000000) pt126.2 hd5.1 (by norm_num)) (imul_nx (-7068009/10000000000) (7068009/10000000000) pt126.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-866065151/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-103077897/1250000000) := imul_px (-866065151/10000000000) (-103077897/1250000000) hp5 hc5 (by norm_num)
  have hi5 : (65950123/156250000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (4280410153/10000000000) := imul_nn (65950123/156250000) (4280410153/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (16380953131/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (16540966479/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (9547076317/5000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (9653187497/5000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (820949/2097152) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (3330089/8388608) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6 : (1029301/524288) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (1033547/524288) := imul_nn (1029301/524288) (1033547/524288) hT hL6 (by norm_num)
  have hd6 := dtrig _ (4029/2048) (2123/524288) (by norm_num) hx6
  have hc6 : (-1949585567/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-382443613/1000000000) := cos_encl2 _ (4029/2048) (isub (-1949585567/5000000000) (-382443613/1000000000) (imul_py (-3861819463/10000000000) (-3861787801/10000000000) pt127.1 hd6.1 (by norm_num)) (imul_px (-37351671/10000000000) (37351671/10000000000) pt127.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (9208512983/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (9239863949/10000000000) := sin_encl2 _ (4029/2048) (iadd (9208512983/10000000000) (9239863949/10000000000) (imul_nn (9224150653/10000000000) (9224226279/10000000000) pt127.2 hd6.1 (by norm_num)) (imul_nx (-1563767/1000000000) (1563767/1000000000) pt127.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-77394169/500000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-1497109897/10000000000) := imul_px (-77394169/500000000) (-1497109897/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (144190207/400000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (57312789/156250000) := imul_nn (144190207/400000000) (57312789/156250000) hp6 hs6 (by norm_num)
  have hS6 : (14833069751/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (7521928291/5000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (22698907809/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (2297439349/1000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (378655/1048576) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (6151293/16777216) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7 : (2235521/1048576) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (2244479/1048576) := imul_nn (2235521/1048576) (2244479/1048576) hT hL7 (by norm_num)
  have hd7 := dtrig _ (4375/2048) (4479/1048576) (by norm_num) hx7
  have hc7 : (-5393891101/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-5321708757/10000000000) := cos_encl2 _ (4375/2048) (isub (-5393891101/10000000000) (-5321708757/10000000000) (imul_py (-5357824369/10000000000) (-5357775489/10000000000) pt128.1 hd7.1 (by norm_num)) (imul_px (-9016683/2500000000) (9016683/2500000000) pt128.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (8420597727/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (846644673/1000000000) := sin_encl2 _ (4375/2048) (iadd (8420597727/10000000000) (846644673/1000000000) (imul_nn (8443483713/10000000000) (1055445093/1250000000) pt128.2 hd7.1 (by norm_num)) (imul_nx (-11442993/5000000000) (11442993/5000000000) pt128.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-61801457/312500000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-480435283/2500000000) := imul_px (-61801457/312500000) (-480435283/2500000000) hp7 hc7 (by norm_num)
  have hi7 : (3040791923/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (3104185731/10000000000) := imul_nn (3040791923/10000000000) (3104185731/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (12855423127/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (262442309/200000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (6434924933/2500000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (26078579221/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5649481/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (5742015/16777216) := rpow_mid 8 (by norm_num) rp19 rp20 h1 h2
  have hx8 : (1194351/524288) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (1199249/524288) := imul_nn (1194351/524288) (1199249/524288) hT hL8 (by norm_num)
  have hd8 := dtrig _ (4675/2048) (2449/524288) (by norm_num) hx8
  have hc8 : (-1313648069/2000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-6497438397/10000000000) := cos_encl2 _ (4675/2048) (isub (-1313648069/2000000000) (-6497438397/10000000000) (imul_py (-6532875007/10000000000) (-1306560747/2000000000) pt129.1 hd8.1 (by norm_num)) (imul_px (-17682669/5000000000) (17682669/5000000000) pt129.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8 : (7540500979/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (3800807481/5000000000) := sin_encl2 _ (4675/2048) (iadd (7540500979/10000000000) (3800807481/5000000000) (imul_nn (7571016671/10000000000) (757109927/1000000000) pt129.2 hd8.1 (by norm_num)) (imul_nx (-7628923/2500000000) (7628923/2500000000) pt129.1 hd8.2 (by norm_num)) (by norm_num))
  have hr8 : (-2247985279/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-54697923/250000000) := imul_px (-2247985279/10000000000) (-54697923/250000000) hp8 hc8 (by norm_num)
  have hi8 : (63478823/250000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (650414633/2500000000) := imul_nn (63478823/250000000) (650414633/2500000000) hp8 hs8 (by norm_num)
  have hS8 : (1325929731/1250000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (1093419853/1000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (7069713163/2500000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (28680237753/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (2655849/8388608) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (2701835/8388608) := rpow_mid 9 (by norm_num) rp22 rp23 h1 h2
  have hx9 : (2524207/1048576) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (2534353/1048576) := imul_nn (2524207/1048576) (2534353/1048576) hT hL9 (by norm_num)
  have hd9 := dtrig _ (1235/512) (5073/1048576) (by norm_num) hx9
  have hc9 : (-374371667/500000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-231964287/312500000) := cos_encl2 _ (1235/512) (isub (-374371667/500000000) (-231964287/312500000) (imul_py (-7455188887/10000000000) (-7455101637/10000000000) pt130.1 hd9.1 (by norm_num)) (imul_px (-32244453/10000000000) (32244453/10000000000) pt130.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9 : (828587357/1250000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (6700913113/10000000000) := sin_encl2 _ (1235/512) (iadd (828587357/1250000000) (6700913113/10000000000) (imul_nn (833095873/1250000000) (1332968997/2000000000) pt130.2 hd9.1 (by norm_num)) (imul_nx (-1127129/312500000) (1127129/312500000) pt130.1 hd9.2 (by norm_num)) (by norm_num))
  have hr9 : (-1205790607/5000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-2350090483/10000000000) := imul_px (-1205790607/5000000000) (-2350090483/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (2098658469/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (1079127883/5000000000) := imul_nn (2098658469/10000000000) (1079127883/5000000000) hp9 hs9 (by norm_num)
  have hS9 : (4097928317/5000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (8584108047/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (30377511121/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (30838493519/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (5026691/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (5117939/16777216) := rpow_mid 10 (by norm_num) rp25 rp26 h1 h2
  have hx10 : (330671/131072) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (331985/131072) := imul_nn (330671/131072) (331985/131072) hT hL10 (by norm_num)
  have hd10 := dtrig _ (5177/2048) (657/131072) (by norm_num) hx10
  have hc10 : (-8203748243/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (-8145906837/10000000000) := cos_encl2 _ (5177/2048) (isub (-8203748243/10000000000) (-8145906837/10000000000) (imul_py (-817487889/1000000000) (-817477619/1000000000) pt131.1 hd10.1 (by norm_num)) (imul_px (-28869353/10000000000) (28869353/10000000000) pt131.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10 : (5718408851/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (725054321/1250000000) := sin_encl2 _ (5177/2048) (iadd (5718408851/10000000000) (725054321/1250000000) (imul_nn (1439846383/2500000000) (5759457887/10000000000) pt131.2 hd10.1 (by norm_num)) (imul_nx (-40976681/10000000000) (40976681/10000000000) pt131.1 hd10.2 (by norm_num)) (by norm_num))
  have hr10 : (-2502577489/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (-2440628801/10000000000) := imul_px (-2502577489/10000000000) (-2440628801/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (1713316101/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (442359899/2500000000) := imul_nn (1713316101/10000000000) (442359899/2500000000) hp10 hs10 (by norm_num)
  have hS10 : (1138655829/2000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (3071739623/5000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (16045413611/5000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (6521586623/2000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (4782067/16777216) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (2436251/8388608) := rpow_mid 11 (by norm_num) rp28 rp29 h1 h2
  have hx11 : (2754571/1048576) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (2765813/1048576) := imul_nn (2754571/1048576) (2765813/1048576) hT hL11 (by norm_num)
  have hd11 := dtrig _ (5391/2048) (5621/1048576) (by norm_num) hx11
  have hc11 : (-8757149089/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-4352376807/5000000000) := cos_encl2 _ (5391/2048) (isub (-8757149089/10000000000) (-4352376807/5000000000) (imul_py (-2182753519/2500000000) (-8730888627/10000000000) pt132.1 hd11.1 (by norm_num)) (imul_px (-26135013/10000000000) (26135013/10000000000) pt132.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11 : (2414256457/5000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (4922189973/10000000000) := sin_encl2 _ (5391/2048) (iadd (2414256457/5000000000) (4922189973/10000000000) (imul_nn (2437658209/5000000000) (4875386469/10000000000) pt132.2 hd11.1 (by norm_num)) (imul_nx (-2925219/625000000) (2925219/625000000) pt132.1 hd11.2 (by norm_num)) (by norm_num))
  have hr11 : (-1271642043/5000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-62028639/250000000) := imul_px (-1271642043/5000000000) (-62028639/250000000) hp11 hc11 (by norm_num)
  have hi11 : (344071869/2500000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (11436167/80000000) := imul_nn (344071869/2500000000) (11436167/80000000) hp11 hs11 (by norm_num)
  have hS11 : (3149995059/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (1831166843/5000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (16733557349/5000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (3403745399/1000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (4569153/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (4658727/16777216) := rpow_mid 12 (by norm_num) rp31 rp32 h1 h2
  have hx12 : (2854913/1048576) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (2866175/1048576) := imul_nn (2854913/1048576) (2866175/1048576) hT hL12 (by norm_num)
  have hd12 := dtrig _ (5587/2048) (5631/1048576) (by norm_num) hx12
  have hc12 : (-9178519649/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-4567612469/5000000000) := cos_encl2 _ (5587/2048) (isub (-9178519649/10000000000) (-4567612469/5000000000) (imul_py (-1144617289/1250000000) (-366272251/400000000) pt133.1 hd12.1 (by norm_num)) (imul_px (-21581337/10000000000) (21581337/10000000000) pt133.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12 : (793906817/2000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (2033970059/5000000000) := sin_encl2 _ (5587/2048) (iadd (793906817/2000000000) (2033970059/5000000000) (imul_nn (4018708127/10000000000) (1004691519/2500000000) pt133.2 hd12.1 (by norm_num)) (imul_nx (-24587021/5000000000) (24587021/5000000000) pt133.1 hd12.2 (by norm_num)) (by norm_num))
  have hr12 : (-637176891/2500000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-2487912203/10000000000) := imul_px (-637176891/2500000000) (-2487912203/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (216214759/2000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (282398201/2500000000) := imul_nn (216214759/2000000000) (282398201/2500000000) hp12 hs12 (by norm_num)
  have hS12 : (120257499/2000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (1174421483/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (34548188493/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (17583523397/5000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (4381673/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (2235183/8388608) := rpow_mid 13 (by norm_num) rp34 rp35 h1 h2
  have hx13 : (2946909/1048576) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (2958499/1048576) := imul_nn (2946909/1048576) (2958499/1048576) hT hL13 (by norm_num)
  have hd13 := dtrig _ (5767/2048) (5795/1048576) (by norm_num) hx13
  have hc13 : (-593252053/625000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-1182065503/1250000000) := cos_encl2 _ (5767/2048) (isub (-593252053/625000000) (-1182065503/1250000000) (imul_py (-473717539/500000000) (-2368551523/2500000000) pt134.1 hd13.1 (by norm_num)) (imul_px (-4420517/2500000000) (4420517/2500000000) pt134.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13 : (1573535761/5000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (406480149/1250000000) := sin_encl2 _ (5767/2048) (iadd (1573535761/5000000000) (406480149/1250000000) (imul_nn (1599715963/5000000000) (799870197/2500000000) pt134.2 hd13.1 (by norm_num)) (imul_nx (-13090101/2500000000) (13090101/2500000000) pt134.1 hd13.2 (by norm_num)) (by norm_num))
  have hr13 : (-1264597801/5000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-2469742059/10000000000) := imul_px (-1264597801/5000000000) (-2469742059/10000000000) hp13 hc13 (by norm_num)
  have hi13 : (205478643/2500000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (866467971/10000000000) := imul_nn (205478643/2500000000) (866467971/10000000000) hp13 hs13 (by norm_num)
  have hS13 : (-1927908107/10000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-2529923/19531250) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (7074020613/2000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (7206702953/2000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (2107479/8388608) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (268923/1048576) := rpow_mid 14 (by norm_num) rp37 rp38 h1 h2
  have hx14 : (1516043/524288) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (1522165/524288) := imul_nn (1516043/524288) (1522165/524288) hT hL14 (by norm_num)
  have hd14 := dtrig _ (2967/1024) (3061/524288) (by norm_num) hx14
  have hc14 : (-242939697/250000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (-4844599039/5000000000) := cos_encl2 _ (2967/1024) (isub (-242939697/250000000) (-4844599039/5000000000) (imul_py (-970347567/1000000000) (-606456893/625000000) pt135.1 hd14.1 (by norm_num)) (imul_px (-1411221/1000000000) (1411221/1000000000) pt135.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14 : (18883559/80000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (494758301/2000000000) := sin_encl2 _ (2967/1024) (iadd (18883559/80000000) (494758301/2000000000) (imul_nn (2417097591/10000000000) (2417138789/10000000000) pt135.2 hd14.1 (by norm_num)) (imul_nx (-14163179/2500000000) (14163179/2500000000) pt135.1 hd14.2 (by norm_num)) (by norm_num))
  have hr14 : (-249222077/1000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (-1217113821/5000000000) := imul_px (-249222077/1000000000) (-1217113821/5000000000) hp14 hc14 (by norm_num)
  have hi14 : (593017101/10000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (126888167/2000000000) := imul_nn (593017101/10000000000) (126888167/2000000000) hp14 hs14 (by norm_num)
  have hS14 : (-4420128877/10000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-1864774109/5000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (17981560083/5000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (91669889/25000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (4065457/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (2076195/8388608) := rpow_mid 15 (by norm_num) rp53 rp54 h1 h2
  have hx15 : (1555677/524288) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (1561891/524288) := imul_nn (1555677/524288) (1561891/524288) hT hL15 (by norm_num)
  have hd15 := dtrig _ (6089/2048) (3107/524288) (by norm_num) hx15
  have hc15 : (-4934198311/5000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (-78786823/80000000) := cos_encl2 _ (6089/2048) (isub (-4934198311/5000000000) (-78786823/80000000) (imul_py (-1232307663/1250000000) (-9858288193/10000000000) pt136.1 hd15.1 (by norm_num)) (imul_px (-4967659/5000000000) (4967659/5000000000) pt136.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15 : (404518601/2500000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (346989787/2000000000) := sin_encl2 _ (6089/2048) (iadd (404518601/2500000000) (346989787/2000000000) (imul_nn (1676496949/10000000000) (167652639/1000000000) pt136.2 hd15.1 (by norm_num)) (imul_nx (-11684509/2000000000) (11684509/2000000000) pt136.1 hd15.2 (by norm_num)) (by norm_num))
  have hr15 : (-1221222623/5000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (-2386454053/10000000000) := imul_px (-1221222623/5000000000) (-2386454053/10000000000) hp15 hc15 (by norm_num)
  have hi15 : (24505749/625000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (85880573/2000000000) := imul_nn (24505749/625000000) (85880573/2000000000) hp15 hs15 (by norm_num)
  have hS15 : (-6862574123/10000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (-6116002271/10000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (727104243/200000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (7419471693/2000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (982603/4194304) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (2008241/8388608) := rpow_mid 16 (by norm_num) rp121 rp122 h1 h2
  have hx16 : (99547/32768) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (99941/32768) := imul_nn (99547/32768) (99941/32768) hT hL16 (by norm_num)
  have hd16 := dtrig _ (3117/1024) (197/32768) (by norm_num) hx16
  have hc16 : (-2489556013/2500000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (-9946321797/10000000000) := cos_encl2 _ (3117/1024) (isub (-2489556013/2500000000) (-9946321797/10000000000) (imul_py (-4976181427/5000000000) (-1990436599/2000000000) pt137.1 hd16.1 (by norm_num)) (imul_px (-2930599/5000000000) (2930599/5000000000) pt137.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16 : (183014303/2000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (1034755609/10000000000) := sin_encl2 _ (3117/1024) (iadd (183014303/2000000000) (1034755609/10000000000) (imul_nn (60931547/625000000) (243730593/2500000000) pt137.2 hd16.1 (by norm_num)) (imul_nx (-59833237/10000000000) (59833237/10000000000) pt137.1 hd16.2 (by norm_num)) (by norm_num))
  have hr16 : (-1192004313/5000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (-1165066437/5000000000) := imul_px (-1192004313/5000000000) (-1165066437/5000000000) hp16 hc16 (by norm_num)
  have hi16 : (107187273/5000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (24772151/1000000000) := imul_nn (107187273/5000000000) (24772151/1000000000) hp16 hs16 (by norm_num)
  have hS16 : (-9246582749/10000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (-1689227029/2000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (4571198337/1250000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (1493803199/400000000) := SI_step 15 hI15 hi16 (by norm_num)
  have e1 := imul_nx (50313891/125000000) (55985169/125000000) hM hS16 (by norm_num)
  have e2 := imul_nn (20034705211/5000000000) (41079587973/10000000000) hT hI16 (by norm_num)
  have e3 := icmul (-1192004313/312500000) (-1165066437/312500000) (((16:ℕ)):ℝ) (by positivity) hr16 (by norm_num)
  have hPR : (2975191843/5000000000) ≤ PRe 16 σ t ∧ PRe 16 σ t ≤ (8276275509/10000000000) := iadd (2975191843/5000000000) (8276275509/10000000000) (iadd (22047260851/5000000000) (45558401493/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-158925641/156250000) (-289201771/312500000) hT hS16 (by norm_num)
  have f2 := imul_py (-18089023113/10000000000) (-17427693659/10000000000) hM hI16 (by norm_num)
  have f3 := icmul (107187273/312500000) (24772151/62500000) (((16:ℕ)):ℝ) (by positivity) hi16 (by norm_num)
  have hPI : (131716339/400000000) ≤ PIm 16 σ t ∧ PIm 16 σ t ≤ (1080914741/2000000000) := isub (131716339/400000000) (1080914741/2000000000) (isub (1451290527/2000000000) (8834566441/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (2975191843/5000000000)^2 ≤ PRe 16 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (131716339/400000000)^2 ≤ PIm 16 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 16 σ t (33/64) (67/128) (11/10) (2008241/8388608) (2975191843/5000000000) (131716339/400000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp16.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx5 (σ t : ℝ) (h1 : (67/128) ≤ σ) (h2 : σ ≤ (17/32)) (h3 : (1397/1280) ≤ t) (h4 : t ≤ (561/512)) : ZC σ t := by
  refine ⟨12, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (1397/1280) ≤ t ∧ t ≤ (561/512) := ⟨h3, h4⟩
  have hM : (-61/128) ≤ σ - 1 ∧ σ - 1 ≤ (-15/32) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11609075/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (2918029/4194304) := rpow_mid 2 (by norm_num) rp56 rp57 h1 h2
  have hx2 : (792871/1048576) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (796377/1048576) := imul_nn (792871/1048576) (796377/1048576) hT hL2 (by norm_num)
  have hd2 := dtrig _ (97/128) (1753/1048576) (by norm_num) hx2
  have hc2 : (1450382393/2000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (7274903703/10000000000) := cos_encl2 _ (97/128) (isub (1450382393/2000000000) (7274903703/10000000000) (imul_nn (3631701379/5000000000) (726341291/1000000000) pt106.1 hd2.1 (by norm_num)) (imul_px (-11490793/10000000000) (11490793/10000000000) pt106.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (3430594839/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (6885485103/10000000000) := sin_encl2 _ (97/128) (iadd (3430594839/5000000000) (6885485103/10000000000) (imul_nn (6873332587/10000000000) (3436671097/5000000000) pt106.2 hd2.1 (by norm_num)) (imul_px (-12142909/10000000000) (12142909/10000000000) pt106.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (156812351/312500000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (5061240191/10000000000) := imul_nn (156812351/312500000) (5061240191/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (4747633073/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (4790316871/10000000000) := imul_nn (4747633073/10000000000) (4790316871/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (469312351/312500000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (15061240191/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (4747633073/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (4790316871/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (146241/262144) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4720053/8388608) := rpow_mid 3 (by norm_num) rp59 rp60 h1 h2
  have hx3 : (1256813/1048576) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (1262227/1048576) := imul_nn (1256813/1048576) (1262227/1048576) hT hL3 (by norm_num)
  have hd3 := dtrig _ (615/512) (2707/1048576) (by norm_num) hx3
  have hc3 : (3588568253/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (3636725161/10000000000) := cos_encl2 _ (615/512) (isub (3588568253/10000000000) (3636725161/10000000000) (imul_nn (3612640687/10000000000) (3612652727/10000000000) pt107.1 hd3.1 (by norm_num)) (imul_px (-12036217/5000000000) (12036217/5000000000) pt107.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (9315273353/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (9333957251/10000000000) := sin_encl2 _ (615/512) (iadd (9315273353/10000000000) (9333957251/10000000000) (imul_nn (1864919953/2000000000) (9324630839/10000000000) pt107.2 hd3.1 (by norm_num)) (imul_px (-2331603/2500000000) (2331603/2500000000) pt107.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (100096857/500000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (2046291293/10000000000) := imul_nn (100096857/500000000) (2046291293/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (5196666299/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (5251976601/10000000000) := imul_nn (5196666299/10000000000) (5251976601/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (4254983093/2500000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (4276882871/2500000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (2486074843/2500000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (313821671/312500000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (2008239/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (4060217/8388608) := rpow_mid 4 (by norm_num) rp62 rp63 h1 h2
  have hx4 : (793253/524288) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (796507/524288) := imul_nn (793253/524288) (796507/524288) hT hL4 (by norm_num)
  have hd4 := dtrig _ (3105/2048) (1627/524288) (by norm_num) hx4
  have hc4 : (515569161/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (144386037/2500000000) := cos_encl2 _ (3105/2048) (isub (515569161/10000000000) (144386037/2500000000) (imul_nn (273277669/5000000000) (546557971/10000000000) pt108.1 hd4.1 (by norm_num)) (imul_px (-30986177/10000000000) (30986177/10000000000) pt108.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (9983308357/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (4993374329/5000000000) := sin_encl2 _ (3105/2048) (iadd (9983308357/10000000000) (4993374329/5000000000) (imul_nn (9985004467/10000000000) (2496263137/2500000000) pt108.2 hd4.1 (by norm_num)) (imul_px (-169611/1000000000) (169611/1000000000) pt108.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (246855281/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (279540369/10000000000) := imul_nn (246855281/10000000000) (279540369/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (956004581/2000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (151054437/312500000) := imul_nn (956004581/2000000000) (151054437/312500000) hp4 hs4 (by norm_num)
  have hS4 : (17266787653/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (17387071853/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (14724322277/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (116219027/78125000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (3567483/8388608) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (7225251/16777216) := rpow_mid 5 (by norm_num) rp65 rp66 h1 h2
  have hx5 : (1841367/1048576) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1849129/1048576) := imul_nn (1841367/1048576) (1849129/1048576) hT hL5 (by norm_num)
  have hd5 := dtrig _ (901/512) (3881/1048576) (by norm_num) hx5
  have hc5 : (-1914819639/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-1842100321/10000000000) := cos_encl2 _ (901/512) (isub (-1914819639/10000000000) (-1842100321/10000000000) (imul_py (-939233207/5000000000) (-939226773/5000000000) pt109.1 hd5.1 (by norm_num)) (imul_px (-1454129/400000000) (1454129/400000000) pt109.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (9814963831/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (4914468153/5000000000) := sin_encl2 _ (901/512) (iadd (9814963831/10000000000) (4914468153/5000000000) (imul_nn (982191643/1000000000) (9821983707/10000000000) pt109.2 hd5.1 (by norm_num)) (imul_nx (-6952599/10000000000) (6952599/10000000000) pt109.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-824633391/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-195850777/2500000000) := imul_px (-824633391/10000000000) (-195850777/2500000000) hp5 hc5 (by norm_num)
  have hi5 : (4174079491/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (1058228789/2500000000) := imul_nn (4174079491/10000000000) (1058228789/2500000000) hp5 hs5 (by norm_num)
  have hS5 : (8221077131/5000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (3320733749/2000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (2362300221/1250000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (4777237653/2500000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (6476299/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6567597/16777216) := rpow_mid 6 (by norm_num) rp68 rp69 h1 h2
  have hx6 : (2050529/1048576) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (2058783/1048576) := imul_nn (2050529/1048576) (2058783/1048576) hT hL6 (by norm_num)
  have hd6 := dtrig _ (4013/2048) (4127/1048576) (by norm_num) hx6
  have hc6 : (-3826060551/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-469148281/1250000000) := cos_encl2 _ (4013/2048) (isub (-3826060551/10000000000) (-469148281/1250000000) (imul_py (-947409519/2500000000) (-3789608723/10000000000) pt110.1 hd6.1 (by norm_num)) (imul_px (-1456899/400000000) (1456899/400000000) pt110.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (2309781987/2500000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (1158628781/1250000000) := sin_encl2 _ (4013/2048) (iadd (2309781987/2500000000) (1158628781/1250000000) (imul_nn (9254043259/10000000000) (9254114937/10000000000) pt110.2 hd6.1 (by norm_num)) (imul_nx (-14915311/10000000000) (14915311/10000000000) pt110.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-1497746933/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-1448795577/10000000000) := imul_px (-1497746933/10000000000) (-1448795577/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (713293017/2000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (725689593/2000000000) := imul_nn (713293017/2000000000) (725689593/2000000000) hp6 hs6 (by norm_num)
  have hS6 : (14944407329/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (947179573/625000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (22464866853/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (22737398577/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (5967073/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (6058485/16777216) := rpow_mid 7 (by norm_num) rp71 rp72 h1 h2
  have hx7 : (2226881/1048576) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (2235711/1048576) := imul_nn (2226881/1048576) (2235711/1048576) hT hL7 (by norm_num)
  have hd7 := dtrig _ (2179/1024) (4415/1048576) (by norm_num) hx7
  have hc7 : (-665411231/1250000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-5251768161/10000000000) := cos_encl2 _ (2179/1024) (isub (-665411231/1250000000) (-5251768161/10000000000) (imul_py (-132188811/250000000) (-5287505569/10000000000) pt111.1 hd7.1 (by norm_num)) (imul_px (-558397/156250000) (558397/156250000) pt111.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (423270257/500000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (8510006563/10000000000) := sin_encl2 _ (2179/1024) (iadd (423270257/500000000) (8510006563/10000000000) (imul_nn (8487668233/10000000000) (848774347/1000000000) pt111.2 hd7.1 (by norm_num)) (imul_nx (-22263093/10000000000) (22263093/10000000000) pt111.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-240289209/1250000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-933935761/5000000000) := imul_px (-240289209/1250000000) (-933935761/5000000000) hp7 hc7 (by norm_num)
  have hi7 : (120434023/400000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (3073081203/10000000000) := imul_nn (120434023/400000000) (3073081203/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (13022093657/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (6643500823/5000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (6368929357/2500000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (1290523989/500000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5558443/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (2824743/8388608) := rpow_mid 8 (by norm_num) rp74 rp75 h1 h2
  have hx8 : (2379639/1048576) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (2389129/1048576) := imul_nn (2379639/1048576) (2389129/1048576) hT hL8 (by norm_num)
  have hd8 := dtrig _ (4657/2048) (4745/1048576) (by norm_num) hx8
  have hc8 : (-3250299899/5000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-6431495349/10000000000) := cos_encl2 _ (4657/2048) (isub (-3250299899/5000000000) (-6431495349/10000000000) (imul_py (-1616520169/2500000000) (-6466014471/10000000000) pt112.1 hd8.1 (by norm_num)) (imul_px (-17259561/5000000000) (17259561/5000000000) pt112.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8 : (3799442821/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (1914371041/2500000000) := sin_encl2 _ (4657/2048) (iadd (3799442821/5000000000) (1914371041/2500000000) (imul_nn (7628145851/10000000000) (1525644791/2000000000) pt112.2 hd8.1 (by norm_num)) (imul_nx (-29260209/10000000000) (29260209/10000000000) pt112.1 hd8.2 (by norm_num)) (by norm_num))
  have hr8 : (-1094491707/5000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-266351553/1250000000) := imul_px (-1094491707/5000000000) (-266351553/1250000000) hp8 hc8 (by norm_num)
  have hi8 : (2517579359/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (644636893/2500000000) := imul_nn (2517579359/10000000000) (644636893/2500000000) hp8 hs8 (by norm_num)
  have hS8 : (10833110243/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (5578094611/5000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (27993296787/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (3548628419/1250000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (326331/1048576) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (5311703/16777216) := rpow_mid 9 (by norm_num) rp77 rp78 h1 h2
  have hx9 : (2514553/1048576) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (2524551/1048576) := imul_nn (2514553/1048576) (2524551/1048576) hT hL9 (by norm_num)
  have hd9 := dtrig _ (4921/2048) (4999/1048576) (by norm_num) hx9
  have hc9 : (-7425139353/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-3680425203/5000000000) := cos_encl2 _ (4921/2048) (isub (-7425139353/10000000000) (-3680425203/5000000000) (imul_py (-924129611/1250000000) (-7392952871/10000000000) pt113.1 hd9.1 (by norm_num)) (imul_px (-6420493/2000000000) (6420493/2000000000) pt113.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9 : (1339679861/2000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (6768967223/10000000000) := sin_encl2 _ (4921/2048) (iadd (1339679861/2000000000) (6768967223/10000000000) (imul_nn (3366822501/5000000000) (3366860763/5000000000) pt113.2 hd9.1 (by norm_num)) (imul_nx (-35245697/10000000000) (35245697/10000000000) pt113.1 hd9.2 (by norm_num)) (by norm_num))
  have hr9 : (-587703809/2500000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-35793687/156250000) := imul_px (-587703809/2500000000) (-35793687/156250000) hp9 hc9 (by norm_num)
  have hi9 : (2084632247/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (428613943/2000000000) := imul_nn (2084632247/10000000000) (428613943/2000000000) hp9 hs9 (by norm_num)
  have hS9 : (8482295007/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (4432696627/5000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (15038964517/5000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (30532097067/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2468537/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (628337/2097152) := rpow_mid 10 (by norm_num) rp80 rp81 h1 h2
  have hx10 : (2635129/1048576) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (2645639/1048576) := imul_nn (2635129/1048576) (2645639/1048576) hT hL10 (by norm_num)
  have hd10 := dtrig _ (5157/2048) (5255/1048576) (by norm_num) hx10
  have hc10 : (-8147507837/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (-4044440379/5000000000) := cos_encl2 _ (5157/2048) (isub (-8147507837/10000000000) (-4044440379/5000000000) (imul_py (-1014780659/1250000000) (-8118143323/10000000000) pt114.1 hd10.1 (by norm_num)) (imul_px (-5852513/2000000000) (5852513/2000000000) pt114.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10 : (5798256401/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (1469924963/2500000000) := sin_encl2 _ (5157/2048) (iadd (5798256401/10000000000) (1469924963/2500000000) (imul_nn (5838941463/10000000000) (583901479/1000000000) pt114.2 hd10.1 (by norm_num)) (imul_nx (-20342531/5000000000) (20342531/5000000000) pt114.1 hd10.2 (by norm_num)) (by norm_num))
  have hr10 : (-2441110913/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (-1190167751/5000000000) := imul_px (-2441110913/10000000000) (-1190167751/5000000000) hp10 hc10 (by norm_num)
  have hi10 : (34125353/200000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (1761642917/10000000000) := imul_nn (34125353/200000000) (1761642917/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (3020592047/5000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (810632219/1250000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (7946049171/2500000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (2018358749/625000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1173329/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (597759/2097152) := rpow_mid 11 (by norm_num) rp83 rp84 h1 h2
  have hx11 : (1371935/524288) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (1377505/524288) := imul_nn (1371935/524288) (1377505/524288) hT hL11 (by norm_num)
  have hd11 := dtrig _ (2685/1024) (2785/524288) (by norm_num) hx11
  have hc11 : (-8706936281/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-4327034823/5000000000) := cos_encl2 _ (2685/1024) (isub (-8706936281/10000000000) (-4327034823/5000000000) (imul_py (-8680564199/10000000000) (-67815951/78125000) pt115.1 hd11.1 (by norm_num)) (imul_px (-13186041/5000000000) (13186041/5000000000) pt115.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11 : (491847469/1000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (5010766459/10000000000) := sin_encl2 _ (2685/1024) (iadd (491847469/1000000000) (5010766459/10000000000) (imul_nn (310286597/625000000) (4964655597/10000000000) pt115.2 hd11.1 (by norm_num)) (imul_nx (-23055431/5000000000) (23055431/5000000000) pt115.1 hd11.2 (by norm_num)) (by norm_num))
  have hr11 : (-2481770289/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-151307447/625000000) := imul_px (-2481770289/10000000000) (-151307447/625000000) hp11 hc11 (by norm_num)
  have hi11 : (687955497/5000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (714118659/5000000000) := imul_nn (687955497/5000000000) (714118659/5000000000) hp11 hs11 (by norm_num)
  have hS11 : (711882761/2000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (20320693/50000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (16580053839/5000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (16860988651/5000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (2240653/8388608) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (2284579/8388608) := rpow_mid 12 (by norm_num) rp86 rp87 h1 h2
  have hx12 : (2843581/1048576) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (2854979/1048576) := imul_nn (2843581/1048576) (2854979/1048576) hT hL12 (by norm_num)
  have hd12 := dtrig _ (5565/2048) (5699/1048576) (by norm_num) hx12
  have hc12 : (-9135615777/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-9090730579/10000000000) := cos_encl2 _ (5565/2048) (isub (-9135615777/10000000000) (-9090730579/10000000000) (imul_py (-4556620239/5000000000) (-4556552939/5000000000) pt116.1 hd12.1 (by norm_num)) (imul_px (-22375299/10000000000) (22375299/10000000000) pt116.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12 : (813461337/2000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (4166428233/10000000000) := sin_encl2 _ (5565/2048) (iadd (813461337/2000000000) (4166428233/10000000000) (imul_nn (64325579/156250000) (2058448931/5000000000) pt116.2 hd12.1 (by norm_num)) (imul_nx (-49530371/10000000000) (49530371/10000000000) pt116.1 hd12.2 (by norm_num)) (by norm_num))
  have hr12 : (-2488021369/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-2428194611/10000000000) := imul_px (-2488021369/10000000000) (-2428194611/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (16975073/156250000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (1134697729/10000000000) := imul_nn (16975073/156250000) (1134697729/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (267848109/2500000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (1635943989/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (684930247/200000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (34856675031/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have e1 := imul_py (-389814779/5000000000) (-125553801/2500000000) hM hS12 (by norm_num)
  have e2 := imul_nn (37376857619/10000000000) (38192567759/10000000000) hT hI12 (by norm_num)
  have e3 := icmul (-7464064107/2500000000) (-7284583833/2500000000) (((12:ℕ)):ℝ) (by positivity) hr12 (by norm_num)
  have hPR : (6740971633/10000000000) ≤ PRe 12 σ t ∧ PRe 12 σ t ≤ (8552017223/10000000000) := iadd (6740971633/10000000000) (8552017223/10000000000) (iadd (36597228061/10000000000) (7538070511/2000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (2923311/25000000) (896254471/5000000000) hT hS12 (by norm_num)
  have f2 := imul_py (-3322276839/2000000000) (-2006631583/1250000000) hM hI12 (by norm_num)
  have f3 := icmul (50925219/39062500) (3404093187/2500000000) (((12:ℕ)):ℝ) (by positivity) hi12 (by norm_num)
  have hPI : (901501079/2500000000) ≤ PIm 12 σ t ∧ PIm 12 σ t ≤ (5367037073/10000000000) := isub (901501079/2500000000) (5367037073/10000000000) (isub (2152797133/1250000000) (18403893137/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (6740971633/10000000000)^2 ≤ PRe 12 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (901501079/2500000000)^2 ≤ PIm 12 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 12 σ t (67/128) (17/32) (561/512) (2284579/8388608) (6740971633/10000000000) (901501079/2500000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp12.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx6 (σ t : ℝ) (h1 : (67/128) ≤ σ) (h2 : σ ≤ (17/32)) (h3 : (561/512) ≤ t) (h4 : t ≤ (11/10)) : ZC σ t := by
  refine ⟨12, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (561/512) ≤ t ∧ t ≤ (11/10) := ⟨h3, h4⟩
  have hM : (-61/128) ≤ σ - 1 ∧ σ - 1 ≤ (-15/32) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11609075/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (2918029/4194304) := rpow_mid 2 (by norm_num) rp56 rp57 h1 h2
  have hx2 : (198973/262144) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (199875/262144) := imul_nn (198973/262144) (199875/262144) hT hL2 (by norm_num)
  have hd2 := dtrig _ (779/1024) (451/262144) (by norm_num) hx2
  have hc2 : (7231372649/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (1813776669/2500000000) := cos_encl2 _ (779/1024) (isub (7231372649/10000000000) (1813776669/2500000000) (imul_nn (3621617151/5000000000) (7243245023/10000000000) pt123.1 hd2.1 (by norm_num)) (imul_px (-11861653/10000000000) (11861653/10000000000) pt123.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (3441060253/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (6907053681/10000000000) := sin_encl2 _ (779/1024) (iadd (3441060253/5000000000) (6907053681/10000000000) (imul_nn (6894581991/10000000000) (1723648049/2500000000) pt123.2 hd2.1 (by norm_num)) (imul_px (-2492297/2000000000) (2492297/2000000000) pt123.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (5003782953/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (1261866789/2500000000) := imul_nn (5003782953/10000000000) (1261866789/2500000000) hp2 hc2 (by norm_num)
  have hi2 : (238105813/500000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (1201330599/2500000000) := imul_nn (238105813/500000000) (1201330599/2500000000) hp2 hs2 (by norm_num)
  have hS2 : (15003782953/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (3761866789/2500000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (238105813/500000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (1201330599/2500000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (146241/262144) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4720053/8388608) := rpow_mid 3 (by norm_num) rp59 rp60 h1 h2
  have hx3 : (1262103/1048576) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (1267177/1048576) := imul_nn (1262103/1048576) (1267177/1048576) hT hL3 (by norm_num)
  have hd3 := dtrig _ (1235/1024) (2537/1048576) (by norm_num) hx3
  have hc3 : (886116471/2500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (897420627/2500000000) := cos_encl2 _ (1235/1024) (isub (886116471/2500000000) (897420627/2500000000) (imul_nn (142682759/400000000) (3567079417/10000000000) pt124.1 hd3.1 (by norm_num)) (imul_px (-22603091/10000000000) (22603091/10000000000) pt124.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (2333375431/2500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (1870157993/2000000000) := sin_encl2 _ (1235/1024) (iadd (2333375431/2500000000) (1870157993/2000000000) (imul_nn (2335533043/2500000000) (9342159517/10000000000) pt124.2 hd3.1 (by norm_num)) (imul_px (-539403/625000000) (539403/625000000) pt124.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (988666983/5000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (2019821607/10000000000) := imul_nn (988666983/5000000000) (2019821607/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (650854409/1250000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (2630723967/5000000000) := imul_nn (650854409/1250000000) (2630723967/5000000000) hp3 hs3 (by norm_num)
  have hS3 : (16981116919/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (17067288763/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (2492237883/2500000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (1006677033/1000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (2008239/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (4060217/8388608) := rpow_mid 4 (by norm_num) rp62 rp63 h1 h2
  have hx4 : (99547/65536) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (99941/65536) := imul_nn (99547/65536) (99941/65536) hT hL4 (by norm_num)
  have hd4 := dtrig _ (3117/2048) (197/65536) (by norm_num) hx4
  have hc4 : (114504139/2500000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (8094793/156250000) := cos_encl2 _ (3117/2048) (isub (114504139/2500000000) (8094793/156250000) (imul_nn (488040551/10000000000) (488042757/10000000000) pt125.1 hd4.1 (by norm_num)) (imul_px (-6004799/2000000000) (6004799/2000000000) pt125.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (9986571439/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (4994775331/5000000000) := sin_encl2 _ (3117/2048) (iadd (9986571439/10000000000) (4994775331/5000000000) (imul_nn (9988038487/10000000000) (4994041807/5000000000) pt125.2 hd4.1 (by norm_num)) (imul_px (-183381/1250000000) (183381/1250000000) pt125.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (3426547/156250000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (125376191/5000000000) := imul_nn (3426547/156250000) (125376191/5000000000) hp4 hc4 (by norm_num)
  have hi4 : (4781585273/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (2417549099/5000000000) := imul_nn (4781585273/10000000000) (2417549099/5000000000) hp4 hs4 (by norm_num)
  have hS4 : (17200415927/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (3463608229/2000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (2950107361/2000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (931366783/625000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (3567483/8388608) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (7225251/16777216) := rpow_mid 5 (by norm_num) rp65 rp66 h1 h2
  have hx5 : (231141/131072) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (232091/131072) := imul_nn (231141/131072) (232091/131072) hT hL5 (by norm_num)
  have hd5 := dtrig _ (3619/2048) (475/131072) (by norm_num) hx5
  have hc5 : (-1985897429/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-29918707/156250000) := cos_encl2 _ (3619/2048) (isub (-1985897429/10000000000) (-29918707/156250000) (imul_py (-1950353743/10000000000) (-975170467/5000000000) pt126.1 hd5.1 (by norm_num)) (imul_px (-17771843/5000000000) (17771843/5000000000) pt126.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (9800829671/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (1963006019/2000000000) := sin_encl2 _ (3619/2048) (iadd (9800829671/10000000000) (1963006019/2000000000) (imul_nn (122598721/125000000) (4903981043/5000000000) pt126.2 hd5.1 (by norm_num)) (imul_nx (-7068009/10000000000) (7068009/10000000000) pt126.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-855243647/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-814319447/10000000000) := imul_px (-855243647/10000000000) (-814319447/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (1042017139/2500000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (528365791/1250000000) := imul_nn (1042017139/2500000000) (528365791/1250000000) hp5 hs5 (by norm_num)
  have hS5 : (408629307/250000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (8251860849/5000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (18918605361/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (2391099357/1250000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (6476299/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6567597/16777216) := rpow_mid 6 (by norm_num) rp68 rp69 h1 h2
  have hx6 : (1029301/524288) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (1033547/524288) := imul_nn (1029301/524288) (1033547/524288) hT hL6 (by norm_num)
  have hd6 := dtrig _ (4029/2048) (2123/524288) (by norm_num) hx6
  have hc6 : (-1949585567/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-382443613/1000000000) := cos_encl2 _ (4029/2048) (isub (-1949585567/5000000000) (-382443613/1000000000) (imul_py (-3861819463/10000000000) (-3861787801/10000000000) pt127.1 hd6.1 (by norm_num)) (imul_px (-37351671/10000000000) (37351671/10000000000) pt127.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (9208512983/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (9239863949/10000000000) := sin_encl2 _ (4029/2048) (iadd (9208512983/10000000000) (9239863949/10000000000) (imul_nn (9224150653/10000000000) (9224226279/10000000000) pt127.2 hd6.1 (by norm_num)) (imul_nx (-1563767/1000000000) (1563767/1000000000) pt127.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-1526366749/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-738149639/5000000000) := imul_px (-1526366749/10000000000) (-738149639/5000000000) hp6 hc6 (by norm_num)
  have hi6 : (888661793/2500000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (3617030547/10000000000) := imul_nn (888661793/2500000000) (3617030547/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (14818805531/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (751371121/500000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (22473252533/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (22745825403/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (5967073/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (6058485/16777216) := rpow_mid 7 (by norm_num) rp71 rp72 h1 h2
  have hx7 : (2235521/1048576) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (2244479/1048576) := imul_nn (2235521/1048576) (2244479/1048576) hT hL7 (by norm_num)
  have hd7 := dtrig _ (4375/2048) (4479/1048576) (by norm_num) hx7
  have hc7 : (-5393891101/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-5321708757/10000000000) := cos_encl2 _ (4375/2048) (isub (-5393891101/10000000000) (-5321708757/10000000000) (imul_py (-5357824369/10000000000) (-5357775489/10000000000) pt128.1 hd7.1 (by norm_num)) (imul_px (-9016683/2500000000) (9016683/2500000000) pt128.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (8420597727/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (846644673/1000000000) := sin_encl2 _ (4375/2048) (iadd (8420597727/10000000000) (846644673/1000000000) (imul_nn (8443483713/10000000000) (1055445093/1250000000) pt128.2 hd7.1 (by norm_num)) (imul_nx (-11442993/5000000000) (11442993/5000000000) pt128.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-1947808763/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-1892746963/10000000000) := imul_px (-1947808763/10000000000) (-1892746963/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (1497457067/5000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (382168893/1250000000) := imul_nn (1497457067/5000000000) (382168893/1250000000) hp7 hs7 (by norm_num)
  have hS7 : (402218649/312500000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (13134675457/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (25468166667/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (25803176547/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5558443/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (2824743/8388608) := rpow_mid 8 (by norm_num) rp74 rp75 h1 h2
  have hx8 : (1194351/524288) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (1199249/524288) := imul_nn (1194351/524288) (1199249/524288) hT hL8 (by norm_num)
  have hd8 := dtrig _ (4675/2048) (2449/524288) (by norm_num) hx8
  have hc8 : (-1313648069/2000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-6497438397/10000000000) := cos_encl2 _ (4675/2048) (isub (-1313648069/2000000000) (-6497438397/10000000000) (imul_py (-6532875007/10000000000) (-1306560747/2000000000) pt129.1 hd8.1 (by norm_num)) (imul_px (-17682669/5000000000) (17682669/5000000000) pt129.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8 : (7540500979/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (3800807481/5000000000) := sin_encl2 _ (4675/2048) (iadd (7540500979/10000000000) (3800807481/5000000000) (imul_nn (7571016671/10000000000) (757109927/1000000000) pt129.2 hd8.1 (by norm_num)) (imul_nx (-7628923/2500000000) (7628923/2500000000) pt129.1 hd8.2 (by norm_num)) (by norm_num))
  have hr8 : (-442352079/2000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-2152659951/10000000000) := imul_px (-442352079/2000000000) (-2152659951/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (2498235993/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (2559734423/10000000000) := imul_nn (2498235993/10000000000) (2559734423/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (10659236373/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (5491007753/5000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (1398320133/500000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (2836291097/1000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (326331/1048576) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (5311703/16777216) := rpow_mid 9 (by norm_num) rp77 rp78 h1 h2
  have hx9 : (2524207/1048576) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (2534353/1048576) := imul_nn (2524207/1048576) (2534353/1048576) hT hL9 (by norm_num)
  have hd9 := dtrig _ (1235/512) (5073/1048576) (by norm_num) hx9
  have hc9 : (-374371667/500000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-231964287/312500000) := cos_encl2 _ (1235/512) (isub (-374371667/500000000) (-231964287/312500000) (imul_py (-7455188887/10000000000) (-7455101637/10000000000) pt130.1 hd9.1 (by norm_num)) (imul_px (-32244453/10000000000) (32244453/10000000000) pt130.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9 : (828587357/1250000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (6700913113/10000000000) := sin_encl2 _ (1235/512) (iadd (828587357/1250000000) (6700913113/10000000000) (imul_nn (833095873/1250000000) (1332968997/2000000000) pt130.2 hd9.1 (by norm_num)) (imul_nx (-1127129/312500000) (1127129/312500000) pt130.1 hd9.2 (by norm_num)) (by norm_num))
  have hr9 : (-2370537647/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-1155046657/5000000000) := imul_px (-2370537647/10000000000) (-1155046657/5000000000) hp9 hc9 (by norm_num)
  have hi9 : (2062940527/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (530380909/2500000000) := imul_nn (2062940527/10000000000) (530380909/2500000000) hp9 hs9 (by norm_num)
  have hS9 : (4144349363/5000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (541995137/625000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (30029343187/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (15242217303/5000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2468537/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (628337/2097152) := rpow_mid 10 (by norm_num) rp80 rp81 h1 h2
  have hx10 : (330671/131072) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (331985/131072) := imul_nn (330671/131072) (331985/131072) hT hL10 (by norm_num)
  have hd10 := dtrig _ (5177/2048) (657/131072) (by norm_num) hx10
  have hc10 : (-8203748243/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (-8145906837/10000000000) := cos_encl2 _ (5177/2048) (isub (-8203748243/10000000000) (-8145906837/10000000000) (imul_py (-817487889/1000000000) (-817477619/1000000000) pt131.1 hd10.1 (by norm_num)) (imul_px (-28869353/10000000000) (28869353/10000000000) pt131.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10 : (5718408851/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (725054321/1250000000) := sin_encl2 _ (5177/2048) (iadd (5718408851/10000000000) (725054321/1250000000) (imul_nn (1439846383/2500000000) (5759457887/10000000000) pt131.2 hd10.1 (by norm_num)) (imul_nx (-40976681/10000000000) (40976681/10000000000) pt131.1 hd10.2 (by norm_num)) (by norm_num))
  have hr10 : (-49159227/200000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (-2397116711/10000000000) := imul_px (-49159227/200000000) (-2397116711/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (420692677/2500000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (868946947/5000000000) := imul_nn (420692677/2500000000) (868946947/5000000000) hp10 hs10 (by norm_num)
  have hS10 : (182210543/312500000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (6274805481/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (6342422779/2000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (64444657/20000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1173329/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (597759/2097152) := rpow_mid 11 (by norm_num) rp83 rp84 h1 h2
  have hx11 : (2754571/1048576) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (2765813/1048576) := imul_nn (2754571/1048576) (2765813/1048576) hT hL11 (by norm_num)
  have hd11 := dtrig _ (5391/2048) (5621/1048576) (by norm_num) hx11
  have hc11 : (-8757149089/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-4352376807/5000000000) := cos_encl2 _ (5391/2048) (isub (-8757149089/10000000000) (-4352376807/5000000000) (imul_py (-2182753519/2500000000) (-8730888627/10000000000) pt132.1 hd11.1 (by norm_num)) (imul_px (-26135013/10000000000) (26135013/10000000000) pt132.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11 : (2414256457/5000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (4922189973/10000000000) := sin_encl2 _ (5391/2048) (iadd (2414256457/5000000000) (4922189973/10000000000) (imul_nn (2437658209/5000000000) (4875386469/10000000000) pt132.2 hd11.1 (by norm_num)) (imul_nx (-2925219/625000000) (2925219/625000000) pt132.1 hd11.2 (by norm_num)) (by norm_num))
  have hr11 : (-312010329/1250000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-2435097659/10000000000) := imul_px (-312010329/1250000000) (-2435097659/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (675372389/5000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (280598007/2000000000) := imul_nn (675372389/5000000000) (280598007/2000000000) hp11 hs11 (by norm_num)
  have hS11 : (416831843/1250000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (1919853911/5000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (33062858673/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (6725063707/2000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (2240653/8388608) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (2284579/8388608) := rpow_mid 12 (by norm_num) rp86 rp87 h1 h2
  have hx12 : (2854913/1048576) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (2866175/1048576) := imul_nn (2854913/1048576) (2866175/1048576) hT hL12 (by norm_num)
  have hd12 := dtrig _ (5587/2048) (5631/1048576) (by norm_num) hx12
  have hc12 : (-9178519649/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-4567612469/5000000000) := cos_encl2 _ (5587/2048) (isub (-9178519649/10000000000) (-4567612469/5000000000) (imul_py (-1144617289/1250000000) (-366272251/400000000) pt133.1 hd12.1 (by norm_num)) (imul_px (-21581337/10000000000) (21581337/10000000000) pt133.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12 : (793906817/2000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (2033970059/5000000000) := sin_encl2 _ (5587/2048) (iadd (793906817/2000000000) (2033970059/5000000000) (imul_nn (4018708127/10000000000) (1004691519/2500000000) pt133.2 hd12.1 (by norm_num)) (imul_nx (-24587021/5000000000) (24587021/5000000000) pt133.1 hd12.2 (by norm_num)) (by norm_num))
  have hr12 : (-124985297/500000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-48801587/200000000) := imul_px (-124985297/500000000) (-48801587/200000000) hp12 hc12 (by norm_num)
  have hi12 : (3313403/31250000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (1107875177/10000000000) := imul_nn (3313403/31250000) (1107875177/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (208737201/2500000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (174953559/1250000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (34123147633/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (2170824607/625000000) := SI_step 11 hI11 hi12 (by norm_num)
  have e1 := imul_py (-166752611/2500000000) (-391382251/10000000000) hM hS12 (by norm_num)
  have e2 := imul_nn (4673604937/1250000000) (9551628271/2500000000) hT hI12 (by norm_num)
  have e3 := icmul (-374955891/125000000) (-146404761/50000000) (((12:ℕ)):ℝ) (by positivity) hr12 (by norm_num)
  have hPR : (1681339443/2500000000) ≤ PRe 12 σ t ∧ PRe 12 σ t ≤ (8534178633/10000000000) := iadd (1681339443/2500000000) (8534178633/10000000000) (iadd (9180457263/2500000000) (37815130833/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (914856013/10000000000) (38489783/250000000) hT hS12 (by norm_num)
  have f2 := imul_py (-16552537629/10000000000) (-3998806363/2500000000) hM hI12 (by norm_num)
  have f3 := icmul (9940209/7812500) (3323625531/2500000000) (((12:ℕ)):ℝ) (by positivity) hi12 (by norm_num)
  have hPI : (3615579341/10000000000) ≤ PIm 12 σ t ∧ PIm 12 σ t ≤ (5368661429/10000000000) := isub (3615579341/10000000000) (5368661429/10000000000) (isub (3382016293/2000000000) (18092128949/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (1681339443/2500000000)^2 ≤ PRe 12 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (3615579341/10000000000)^2 ≤ PIm 12 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 12 σ t (67/128) (17/32) (11/10) (2284579/8388608) (1681339443/2500000000) (3615579341/10000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp12.2 hdR hdI (by norm_num)

theorem cover (σ t : ℝ) (h1 : (33/64) ≤ σ) (h2 : σ ≤ (17/32)) (h3 : (693/640) ≤ t) (h4 : t ≤ (11/10)) : ZC σ t := by
  rcases le_total t (1397/1280) with g1 | g1
  · 
    rcases le_total σ (67/128) with g2 | g2
    · 
      rcases le_total t (2783/2560) with g3 | g3
      · 
        exact bx0 σ t h1 g2 h3 g3
      · 
        exact bx1 σ t h1 g2 g3 g1
    · 
      exact bx2 σ t g2 h2 h3 g1
  · 
    rcases le_total σ (67/128) with g4 | g4
    · 
      rcases le_total t (561/512) with g5 | g5
      · 
        exact bx3 σ t h1 g4 g1 g5
      · 
        exact bx4 σ t h1 g4 g5 h4
    · 
      rcases le_total t (561/512) with g6 | g6
      · 
        exact bx5 σ t g4 h2 g1 g6
      · 
        exact bx6 σ t g4 h2 g6 h4

theorem zeta_ne_zero_rect (s : ℂ) : (33/64) ≤ s.re → s.re ≤ (17/32) → (693/640) ≤ |s.im| → |s.im| ≤ (11/10) → riemannZeta s ≠ 0 := by
  intro h1 h2 h0 h3
  exact zeta_of_ZC s (by linarith) (by linarith) (cover s.re |s.im| h1 h2 h0 h3)

end RB_T110_c40
end EM

#print axioms EM.RB_T110_c40.zeta_ne_zero_rect
