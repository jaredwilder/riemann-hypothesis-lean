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

namespace RB_T110_c42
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

theorem pt0 : ((3646773897/5000000000) ≤ Real.cos (1543/2048) ∧ Real.cos (1543/2048) ≤ (1458709559/2000000000)) ∧ ((855169579/1250000000) ≤ Real.sin (1543/2048) ∧ Real.sin (1543/2048) ≤ (6841356633/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp1 : (11546379/16777216) ≤ (((2:ℕ)):ℝ)^(-((69/128):ℝ)) :=
  rpow_lo 2 (by norm_num) (69/128) 69 128 (11546379/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp2 : (((2:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (1451135/2097152) :=
  rpow_hi 2 (by norm_num) (17/32) 68 128 (1451135/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt3 : ((3676310413/10000000000) ≤ Real.cos (1223/1024) ∧ Real.cos (1223/1024) ≤ (1838155207/5000000000)) ∧ ((9299717293/10000000000) ≤ Real.sin (1223/1024) ∧ Real.sin (1223/1024) ≤ (4649858647/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp4 : (2319859/4194304) ≤ (((3:ℕ)):ℝ)^(-((69/128):ℝ)) :=
  rpow_lo 3 (by norm_num) (69/128) 69 128 (2319859/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp5 : (((3:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (9359429/16777216) :=
  rpow_hi 3 (by norm_num) (17/32) 68 128 (9359429/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt6 : ((319583943/5000000000) ≤ Real.cos (1543/1024) ∧ Real.cos (1543/1024) ≤ (639167887/10000000000)) ∧ ((1995910463/2000000000) ≤ Real.sin (1543/1024) ∧ Real.sin (1543/1024) ≤ (2494888079/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp7 : (7946425/16777216) ≤ (((4:ℕ)):ℝ)^(-((69/128):ℝ)) :=
  rpow_lo 4 (by norm_num) (69/128) 69 128 (7946425/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp8 : (((4:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (8032961/16777216) :=
  rpow_hi 4 (by norm_num) (17/32) 68 128 (8032961/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt9 : ((-888827863/5000000000) ≤ Real.cos (3583/2048) ∧ Real.cos (3583/2048) ≤ (-71106229/400000000)) ∧ ((9840728637/10000000000) ≤ Real.sin (3583/2048) ∧ Real.sin (3583/2048) ≤ (4920364319/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp10 : (7045815/16777216) ≤ (((5:ℕ)):ℝ)^(-((69/128):ℝ)) :=
  rpow_lo 5 (by norm_num) (69/128) 69 128 (7045815/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp11 : (((5:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (7134971/16777216) :=
  rpow_hi 5 (by norm_num) (17/32) 68 128 (7134971/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt12 : ((-460116711/1250000000) ≤ Real.cos (3989/2048) ∧ Real.cos (3989/2048) ≤ (-3680933687/10000000000)) ∧ ((4648944159/5000000000) ≤ Real.sin (3989/2048) ∧ Real.sin (3989/2048) ≤ (9297888319/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp13 : (3193137/8388608) ≤ (((6:ℕ)):ℝ)^(-((69/128):ℝ)) :=
  rpow_lo 6 (by norm_num) (69/128) 69 128 (3193137/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp14 : (((6:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (404769/1048576) :=
  rpow_hi 6 (by norm_num) (17/32) 68 128 (404769/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt15 : ((-1294843671/2500000000) ≤ Real.cos (1083/512) ∧ Real.cos (1083/512) ≤ (-5179374683/10000000000)) ∧ ((8554184817/10000000000) ≤ Real.sin (1083/512) ∧ Real.sin (1083/512) ≤ (4277092409/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp16 : (5877045/16777216) ≤ (((7:ℕ)):ℝ)^(-((69/128):ℝ)) :=
  rpow_lo 7 (by norm_num) (69/128) 69 128 (5877045/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp17 : (((7:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (2983539/8388608) :=
  rpow_hi 7 (by norm_num) (17/32) 68 128 (2983539/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt18 : ((-3182477133/5000000000) ≤ Real.cos (2315/1024) ∧ Real.cos (2315/1024) ≤ (-1272990853/2000000000)) ∧ ((1542560951/2000000000) ≤ Real.sin (2315/1024) ∧ Real.sin (2315/1024) ≤ (1928201189/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp19 : (683609/2097152) ≤ (((8:ℕ)):ℝ)^(-((69/128):ℝ)) :=
  rpow_lo 8 (by norm_num) (69/128) 69 128 (683609/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp20 : (((8:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (347403/1048576) :=
  rpow_hi 8 (by norm_num) (17/32) 68 128 (347403/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt21 : ((-7296948349/10000000000) ≤ Real.cos (1223/512) ∧ Real.cos (1223/512) ≤ (-1824237087/2500000000)) ∧ ((3418864753/5000000000) ≤ Real.sin (1223/512) ∧ Real.sin (1223/512) ≤ (6837729507/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp22 : (2566217/8388608) ≤ (((9:ℕ)):ℝ)^(-((69/128):ℝ)) :=
  rpow_lo 9 (by norm_num) (69/128) 69 128 (2566217/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp23 : (((9:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (5221301/16777216) :=
  rpow_hi 9 (by norm_num) (17/32) 68 128 (5221301/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt24 : ((-8028935113/10000000000) ≤ Real.cos (2563/1024) ∧ Real.cos (2563/1024) ≤ (-1003616889/1250000000)) ∧ ((2980612393/5000000000) ≤ Real.sin (2563/1024) ∧ Real.sin (2563/1024) ≤ (5961224787/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp25 : (151533/524288) ≤ (((10:ℕ)):ℝ)^(-((69/128):ℝ)) :=
  rpow_lo 10 (by norm_num) (69/128) 69 128 (151533/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp26 : (((10:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (4937079/16777216) :=
  rpow_hi 10 (by norm_num) (17/32) 68 128 (4937079/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt27 : ((-4302212023/5000000000) ≤ Real.cos (5339/2048) ∧ Real.cos (5339/2048) ≤ (-1720884809/2000000000)) ∧ ((636934637/1250000000) ≤ Real.sin (5339/2048) ∧ Real.sin (5339/2048) ≤ (5095477097/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp28 : (1151553/4194304) ≤ (((11:ℕ)):ℝ)^(-((69/128):ℝ)) :=
  rpow_lo 11 (by norm_num) (69/128) 69 128 (1151553/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp29 : (((11:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (4693321/16777216) :=
  rpow_hi 11 (by norm_num) (17/32) 68 128 (4693321/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt30 : ((-904572357/1000000000) ≤ Real.cos (1383/512) ∧ Real.cos (1383/512) ≤ (-9045723569/10000000000)) ∧ ((2131600637/5000000000) ≤ Real.sin (1383/512) ∧ Real.sin (1383/512) ≤ (170528051/400000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp31 : (1098787/4194304) ≤ (((12:ℕ)):ℝ)^(-((69/128):ℝ)) :=
  rpow_lo 12 (by norm_num) (69/128) 69 128 (1098787/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp32 : (((12:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (4481311/16777216) :=
  rpow_hi 12 (by norm_num) (17/32) 68 128 (4481311/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp33 : (5742011/8388608) ≤ (((2:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 2 (by norm_num) (35/64) 70 128 (5742011/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp34 : (((2:ℕ)):ℝ)^(-((69/128):ℝ)) ≤ (721649/1048576) :=
  rpow_hi 2 (by norm_num) (69/128) 69 128 (721649/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp35 : (9200133/16777216) ≤ (((3:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 3 (by norm_num) (35/64) 70 128 (9200133/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp36 : (((3:ℕ)):ℝ)^(-((69/128):ℝ)) ≤ (9279441/16777216) :=
  rpow_hi 3 (by norm_num) (69/128) 69 128 (9279441/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp37 : (3930413/8388608) ≤ (((4:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 4 (by norm_num) (35/64) 70 128 (3930413/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp38 : (((4:ℕ)):ℝ)^(-((69/128):ℝ)) ≤ (3973215/8388608) :=
  rpow_hi 4 (by norm_num) (69/128) 69 128 (3973215/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp39 : (6957777/16777216) ≤ (((5:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 5 (by norm_num) (35/64) 70 128 (6957777/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp40 : (((5:ℕ)):ℝ)^(-((69/128):ℝ)) ≤ (1761455/4194304) :=
  rpow_hi 5 (by norm_num) (69/128) 69 128 (1761455/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp41 : (6297501/16777216) ≤ (((6:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 6 (by norm_num) (35/64) 70 128 (6297501/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp42 : (((6:ℕ)):ℝ)^(-((69/128):ℝ)) ≤ (6386279/16777216) :=
  rpow_hi 6 (by norm_num) (69/128) 69 128 (6386279/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp43 : (723547/2097152) ≤ (((7:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 7 (by norm_num) (35/64) 70 128 (723547/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp44 : (((7:ℕ)):ℝ)^(-((69/128):ℝ)) ≤ (2938525/8388608) :=
  rpow_hi 7 (by norm_num) (69/128) 69 128 (2938525/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp45 : (672593/2097152) ≤ (((8:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 8 (by norm_num) (35/64) 70 128 (672593/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp46 : (((8:ℕ)):ℝ)^(-((69/128):ℝ)) ≤ (5468877/16777216) :=
  rpow_hi 8 (by norm_num) (69/128) 69 128 (5468877/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp47 : (5045083/16777216) ≤ (((9:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 9 (by norm_num) (35/64) 70 128 (5045083/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp48 : (((9:ℕ)):ℝ)^(-((69/128):ℝ)) ≤ (5132439/16777216) :=
  rpow_hi 9 (by norm_num) (69/128) 69 128 (5132439/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt49 : ((1813334187/2500000000) ≤ Real.cos (1555/2048) ∧ Real.cos (1555/2048) ≤ (7253336749/10000000000)) ∧ ((6883974579/10000000000) ≤ Real.sin (1555/2048) ∧ Real.sin (1555/2048) ≤ (344198729/500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt50 : ((358987677/1000000000) ≤ Real.cos (2465/2048) ∧ Real.cos (2465/2048) ≤ (3589876771/10000000000)) ∧ ((9333422993/10000000000) ≤ Real.sin (2465/2048) ∧ Real.sin (2465/2048) ≤ (4666711497/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt51 : ((517302583/10000000000) ≤ Real.cos (3111/2048) ∧ Real.cos (3111/2048) ≤ (64662823/1250000000)) ∧ ((4993305469/5000000000) ≤ Real.sin (3111/2048) ∧ Real.sin (3111/2048) ≤ (9986610939/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt52 : ((-479204777/2500000000) ≤ Real.cos (903/512) ∧ Real.cos (903/512) ≤ (-1916819107/10000000000)) ∧ ((981457103/1000000000) ≤ Real.sin (903/512) ∧ Real.sin (903/512) ≤ (9814571031/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt53 : ((-1912878979/5000000000) ≤ Real.cos (4021/2048) ∧ Real.cos (4021/2048) ≤ (-3825757957/10000000000)) ∧ ((9239241097/10000000000) ≤ Real.sin (4021/2048) ∧ Real.sin (4021/2048) ≤ (4619620549/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt54 : ((-5324800917/10000000000) ≤ Real.cos (4367/2048) ∧ Real.cos (4367/2048) ≤ (-1331200229/2500000000)) ∧ ((1058053159/1250000000) ≤ Real.sin (4367/2048) ∧ Real.sin (4367/2048) ≤ (8464425273/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt55 : ((-6499540601/10000000000) ≤ Real.cos (2333/1024) ∧ Real.cos (2333/1024) ≤ (-32497703/50000000)) ∧ ((3799867497/5000000000) ≤ Real.sin (2333/1024) ∧ Real.sin (2333/1024) ≤ (1519946999/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt56 : ((-475253/640000) ≤ Real.cos (4931/2048) ∧ Real.cos (4931/2048) ≤ (-1856457031/2500000000)) ∧ ((837192823/1250000000) ≤ Real.sin (4931/2048) ∧ Real.sin (4931/2048) ≤ (1339508517/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt57 : ((-2036664799/2500000000) ≤ Real.cos (5167/2048) ∧ Real.cos (5167/2048) ≤ (-1629331839/2000000000)) ∧ ((579930547/1000000000) ≤ Real.sin (5167/2048) ∧ Real.sin (5167/2048) ≤ (5799305471/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt58 : ((-8707104491/10000000000) ≤ Real.cos (5381/2048) ∧ Real.cos (5381/2048) ≤ (-870710449/1000000000)) ∧ ((1229490021/2500000000) ≤ Real.sin (5381/2048) ∧ Real.sin (5381/2048) ≤ (983592017/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt59 : ((-2283805291/2500000000) ≤ Real.cos (697/256) ∧ Real.cos (697/256) ≤ (-9135221163/10000000000)) ∧ ((1016972661/2500000000) ≤ Real.sin (697/256) ∧ Real.sin (697/256) ≤ (813578129/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt60 : ((-9457029491/10000000000) ≤ Real.cos (1439/512) ∧ Real.cos (1439/512) ≤ (-945702949/1000000000)) ∧ ((1625161009/5000000000) ≤ Real.sin (1439/512) ∧ Real.sin (1439/512) ≤ (3250322019/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp61 : (4209539/16777216) ≤ (((13:ℕ)):ℝ)^(-((69/128):ℝ)) :=
  rpow_lo 13 (by norm_num) (69/128) 69 128 (4209539/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp62 : (((13:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (4294749/16777216) :=
  rpow_hi 13 (by norm_num) (17/32) 68 128 (4294749/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt63 : ((-4844573129/5000000000) ≤ Real.cos (2961/1024) ∧ Real.cos (2961/1024) ≤ (-9689146257/10000000000)) ∧ ((309244159/1250000000) ≤ Real.sin (2961/1024) ∧ Real.sin (2961/1024) ≤ (2473953273/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp64 : (252793/1048576) ≤ (((14:ℕ)):ℝ)^(-((69/128):ℝ)) :=
  rpow_lo 14 (by norm_num) (69/128) 69 128 (252793/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp65 : (((14:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (2064475/8388608) :=
  rpow_hi 14 (by norm_num) (17/32) 68 128 (2064475/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp66 : (2381303/8388608) ≤ (((10:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 10 (by norm_num) (35/64) 70 128 (2381303/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp67 : (((10:ℕ)):ℝ)^(-((69/128):ℝ)) ≤ (4849061/16777216) :=
  rpow_hi 10 (by norm_num) (69/128) 69 128 (4849061/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp68 : (5711001/8388608) ≤ (((2:ℕ)):ℝ)^(-((71/128):ℝ)) :=
  rpow_lo 2 (by norm_num) (71/128) 71 128 (5711001/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp69 : (((2:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (11484027/16777216) :=
  rpow_hi 2 (by norm_num) (35/64) 70 128 (11484027/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp70 : (9121507/16777216) ≤ (((3:ℕ)):ℝ)^(-((71/128):ℝ)) :=
  rpow_lo 3 (by norm_num) (71/128) 71 128 (9121507/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp71 : (((3:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (4600069/8388608) :=
  rpow_hi 3 (by norm_num) (35/64) 70 128 (4600069/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp72 : (3888075/8388608) ≤ (((4:ℕ)):ℝ)^(-((71/128):ℝ)) :=
  rpow_lo 4 (by norm_num) (71/128) 71 128 (3888075/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp73 : (((4:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (7860831/16777216) :=
  rpow_hi 4 (by norm_num) (35/64) 70 128 (7860831/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp74 : (858855/2097152) ≤ (((5:ℕ)):ℝ)^(-((71/128):ℝ)) :=
  rpow_lo 5 (by norm_num) (71/128) 71 128 (858855/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp75 : (((5:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (3478891/8388608) :=
  rpow_hi 5 (by norm_num) (35/64) 70 128 (3478891/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp76 : (3104981/8388608) ≤ (((6:ℕ)):ℝ)^(-((71/128):ℝ)) :=
  rpow_lo 6 (by norm_num) (71/128) 71 128 (3104981/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp77 : (((6:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (3148753/8388608) :=
  rpow_hi 6 (by norm_num) (35/64) 70 128 (3148753/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp78 : (1425261/4194304) ≤ (((7:ℕ)):ℝ)^(-((71/128):ℝ)) :=
  rpow_lo 7 (by norm_num) (71/128) 71 128 (1425261/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp79 : (((7:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (5788381/16777216) :=
  rpow_hi 7 (by norm_num) (35/64) 70 128 (5788381/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp80 : (5294037/16777216) ≤ (((8:ℕ)):ℝ)^(-((71/128):ℝ)) :=
  rpow_lo 8 (by norm_num) (71/128) 71 128 (5294037/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp81 : (((8:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (5380749/16777216) :=
  rpow_hi 8 (by norm_num) (35/64) 70 128 (5380749/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp82 : (2840079/4194304) ≤ (((2:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 2 (by norm_num) (9/16) 72 128 (2840079/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp83 : (((2:ℕ)):ℝ)^(-((71/128):ℝ)) ≤ (11422007/16777216) :=
  rpow_hi 2 (by norm_num) (71/128) 71 128 (11422007/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp84 : (9043553/16777216) ≤ (((3:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 3 (by norm_num) (9/16) 72 128 (9043553/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp85 : (((3:ℕ)):ℝ)^(-((71/128):ℝ)) ≤ (1140189/2097152) :=
  rpow_hi 3 (by norm_num) (71/128) 71 128 (1140189/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp86 : (7692385/16777216) ≤ (((4:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 4 (by norm_num) (9/16) 72 128 (7692385/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp87 : (((4:ℕ)):ℝ)^(-((71/128):ℝ)) ≤ (7776155/16777216) :=
  rpow_hi 4 (by norm_num) (71/128) 71 128 (7776155/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp88 : (1696247/4194304) ≤ (((5:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 5 (by norm_num) (9/16) 72 128 (1696247/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp89 : (((5:ℕ)):ℝ)^(-((71/128):ℝ)) ≤ (6870845/16777216) :=
  rpow_hi 5 (by norm_num) (71/128) 71 128 (6870845/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp90 : (765455/2097152) ≤ (((6:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 6 (by norm_num) (9/16) 72 128 (765455/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp91 : (((6:ℕ)):ℝ)^(-((71/128):ℝ)) ≤ (6209967/16777216) :=
  rpow_hi 6 (by norm_num) (71/128) 71 128 (6209967/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp92 : (2807515/8388608) ≤ (((7:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 7 (by norm_num) (9/16) 72 128 (2807515/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp93 : (((7:ℕ)):ℝ)^(-((71/128):ℝ)) ≤ (5701049/16777216) :=
  rpow_hi 7 (by norm_num) (71/128) 71 128 (5701049/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx0 (σ t : ℝ) (h1 : (17/32) ≤ σ) (h2 : σ ≤ (69/128)) (h3 : (693/640) ≤ t) (h4 : t ≤ (1397/1280)) : ZC σ t := by
  refine ⟨12, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (693/640) ≤ t ∧ t ≤ (1397/1280) := ⟨h3, h4⟩
  have hM : (-15/32) ≤ σ - 1 ∧ σ - 1 ≤ (-59/128) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11546379/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (1451135/2097152) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2 : (393389/524288) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (396627/524288) := imul_nn (393389/524288) (396627/524288) hT hL2 (by norm_num)
  have hd2 := dtrig _ (1543/2048) (1619/524288) (by norm_num) hx2
  have hc2 : (7272386927/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (7314673887/10000000000) := cos_encl2 _ (1543/2048) (isub (7272386927/10000000000) (7314673887/10000000000) (imul_nn (7293513019/10000000000) (1458709559/2000000000) pt0.1 hd2.1 (by norm_num)) (imul_px (-5281523/2500000000) (5281523/2500000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (1704700389/2500000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (686387909/1000000000) := sin_encl2 _ (1543/2048) (iadd (1704700389/2500000000) (686387909/1000000000) (imul_nn (6841324013/10000000000) (6841356633/10000000000) pt0.2 hd2.1 (by norm_num)) (imul_px (-22522457/10000000000) (22522457/10000000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (5004986267/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (202457033/400000000) := imul_nn (5004986267/10000000000) (202457033/400000000) hp2 hc2 (by norm_num)
  have hi2 : (4692820733/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (4749496071/10000000000) := imul_nn (4692820733/10000000000) (4749496071/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (15004986267/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (602457033/400000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (4692820733/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (4749496071/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (2319859/4194304) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9359429/16777216) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3 : (77961/65536) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (78583/65536) := imul_nn (77961/65536) (78583/65536) hT hL3 (by norm_num)
  have hd3 := dtrig _ (1223/1024) (311/65536) (by norm_num) hx3
  have hc3 : (3632137363/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (3720442069/10000000000) := cos_encl2 _ (1223/1024) (isub (3632137363/10000000000) (3720442069/10000000000) (imul_nn (1838134509/5000000000) (1838155207/5000000000) pt3.1 hd3.1 (by norm_num)) (imul_px (-8826331/2000000000) (8826331/2000000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (2320541677/2500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (1863432633/2000000000) := sin_encl2 _ (1223/1024) (iadd (2320541677/2500000000) (1863432633/2000000000) (imul_nn (9299612579/10000000000) (4649858647/5000000000) pt3.2 hd3.1 (by norm_num)) (imul_px (-17445871/10000000000) (17445871/10000000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (1004463023/5000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (415101211/2000000000) := imul_nn (1004463023/5000000000) (415101211/2000000000) hp3 hc3 (by norm_num)
  have hi3 : (205357723/400000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (5197723337/10000000000) := imul_nn (205357723/400000000) (5197723337/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (17013912313/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (428423297/250000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (307086369/312500000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (621701213/625000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (7946425/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (8032961/16777216) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4 : (1573557/1048576) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1586507/1048576) := imul_nn (1573557/1048576) (1586507/1048576) hT hL4 (by norm_num)
  have hd4 := dtrig _ (1543/1024) (6475/1048576) (by norm_num) hx4
  have hc4 : (18047861/312500000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (350396017/5000000000) := cos_encl2 _ (1543/1024) (isub (18047861/312500000) (350396017/5000000000) (imul_nn (639155699/10000000000) (639167887/10000000000) pt6.1 hd4.1 (by norm_num)) (imul_px (-61624147/10000000000) (61624147/10000000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (249385379/250000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (1996699841/2000000000) := sin_encl2 _ (1543/1024) (iadd (249385379/250000000) (1996699841/2000000000) (imul_nn (9979362049/10000000000) (2494888079/2500000000) pt6.2 hd4.1 (by norm_num)) (imul_px (-3946889/10000000000) (3946889/10000000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (273544261/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (335540479/10000000000) := imul_nn (273544261/10000000000) (335540479/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (944958787/2000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (4780117259/10000000000) := imul_nn (944958787/2000000000) (4780117259/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (8643728287/5000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (17472472359/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (14551557743/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (14727336667/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (7045815/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (7134971/16777216) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5 : (1827115/1048576) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1841877/1048576) := imul_nn (1827115/1048576) (1841877/1048576) hT hL5 (by norm_num)
  have hd5 := dtrig _ (3583/2048) (7381/1048576) (by norm_num) hx5
  have hc5 : (-923462653/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-213542763/1250000000) := cos_encl2 _ (3583/2048) (isub (-923462653/5000000000) (-213542763/1250000000) (imul_py (-888827863/5000000000) (-444402921/2500000000) pt9.1 hd5.1 (by norm_num)) (imul_px (-3463479/500000000) (3463479/500000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (2456992949/2500000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (4926620841/5000000000) := sin_encl2 _ (3583/2048) (iadd (2456992949/2500000000) (4926620841/5000000000) (imul_nn (246012121/250000000) (4920364319/5000000000) pt9.2 hd5.1 (by norm_num)) (imul_nx (-3128261/2500000000) (3128261/2500000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-157091123/2000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-717440987/10000000000) := imul_px (-157091123/2000000000) (-717440987/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (4127387469/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (2095180561/5000000000) := imul_nn (4127387469/10000000000) (2095180561/5000000000) hp5 hs5 (by norm_num)
  have hS5 : (16502000959/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (4188757843/2500000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (4669736303/2500000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (18917697789/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (3193137/8388608) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (404769/1048576) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6 : (1017103/524288) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (1025265/524288) := imul_nn (1017103/524288) (1025265/524288) hT hL6 (by norm_num)
  have hd6 := dtrig _ (3989/2048) (4081/524288) (by norm_num) hx6
  have hc6 : (-1876653713/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-3608448437/10000000000) := cos_encl2 _ (3989/2048) (isub (-1876653713/5000000000) (-3608448437/10000000000) (imul_py (-460116711/1250000000) (-147232887/400000000) pt12.1 hd6.1 (by norm_num)) (imul_px (-36186869/5000000000) (36186869/5000000000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (463447733/500000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (4663270151/5000000000) := sin_encl2 _ (3989/2048) (iadd (463447733/500000000) (4663270151/5000000000) (imul_nn (9297606643/10000000000) (9297888319/10000000000) pt12.2 hd6.1 (by norm_num)) (imul_nx (-28651983/10000000000) (28651983/10000000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-1448843473/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-686780823/5000000000) := imul_px (-1448843473/10000000000) (-686780823/5000000000) hp6 hc6 (by norm_num)
  have hi6 : (1764121179/5000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (900052641/2500000000) := imul_nn (1764121179/5000000000) (900052641/2500000000) hp6 hs6 (by norm_num)
  have hS6 : (7526578743/5000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (7690734863/5000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (2220718757/1000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (22517908353/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (5877045/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (2983539/8388608) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7 : (8629/4096) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (8699/4096) := imul_nn (8629/4096) (8699/4096) hT hL7 (by norm_num)
  have hd7 := dtrig _ (1083/512) (35/4096) (by norm_num) hx7
  have hc7 : (-210098781/400000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-2553045377/5000000000) := cos_encl2 _ (1083/512) (isub (-210098781/400000000) (-2553045377/5000000000) (imul_py (-1294843671/2500000000) (-1035837119/2000000000) pt15.1 hd7.1 (by norm_num)) (imul_px (-73094841/10000000000) (73094841/10000000000) pt15.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (8509615169/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (8598442171/10000000000) := sin_encl2 _ (1083/512) (iadd (8509615169/10000000000) (8598442171/10000000000) (imul_nn (4276936261/5000000000) (4277092409/5000000000) pt15.2 hd7.1 (by norm_num)) (imul_nx (-44257353/10000000000) (44257353/10000000000) pt15.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-1868122539/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-1788659401/10000000000) := imul_px (-1868122539/10000000000) (-1788659401/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (745227803/2500000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (3058169789/10000000000) := imul_nn (745227803/2500000000) (3058169789/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (13185034947/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (543712413/400000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (12594049391/5000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (12788039071/5000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (683609/2097152) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (347403/1048576) := rpow_mid 8 (by norm_num) rp19 rp20 h1 h2
  have hx8 : (2361021/1048576) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (2380099/1048576) := imul_nn (2361021/1048576) (2380099/1048576) hT hL8 (by norm_num)
  have hd8 := dtrig _ (2315/1024) (9539/1048576) (by norm_num) hx8
  have hc8 : (-6435118417/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-6294526741/10000000000) := cos_encl2 _ (2315/1024) (isub (-6435118417/10000000000) (-6294526741/10000000000) (imul_py (-3182477133/5000000000) (-1591172723/2500000000) pt18.1 hd8.1 (by norm_num)) (imul_px (-70164151/10000000000) (70164151/10000000000) pt18.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8 : (7654582987/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (3885353689/5000000000) := sin_encl2 _ (2315/1024) (iadd (7654582987/10000000000) (3885353689/5000000000) (imul_nn (7712485609/10000000000) (1928201189/2500000000) pt18.2 hd8.1 (by norm_num)) (imul_nx (-28951311/5000000000) (28951311/5000000000) pt18.1 hd8.2 (by norm_num)) (by norm_num))
  have hr8 : (-1066007349/5000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-2051827969/10000000000) := imul_px (-1066007349/5000000000) (-2051827969/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (2495165739/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (1287253883/5000000000) := imul_nn (2495165739/10000000000) (1287253883/5000000000) hp8 hs8 (by norm_num)
  have hS8 : (11053020249/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (2885245589/2500000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (27683264521/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (7037646477/2500000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (2566217/8388608) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (5221301/16777216) := rpow_mid 9 (by norm_num) rp22 rp23 h1 h2
  have hx9 : (2494753/1048576) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (2514655/1048576) := imul_nn (2494753/1048576) (2514655/1048576) hT hL9 (by norm_num)
  have hd9 := dtrig _ (1223/512) (9951/1048576) (by norm_num) hx9
  have hc9 : (-1840459623/2500000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-3615864811/5000000000) := cos_encl2 _ (1223/512) (isub (-1840459623/2500000000) (-3615864811/5000000000) (imul_py (-7296948349/10000000000) (-1459323953/2000000000) pt21.1 hd9.1 (by norm_num)) (imul_px (-64890143/10000000000) (64890143/10000000000) pt21.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9 : (1353634693/2000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (6906977643/10000000000) := sin_encl2 _ (1223/512) (iadd (1353634693/2000000000) (6906977643/10000000000) (imul_nn (6837421601/10000000000) (6837729507/10000000000) pt21.2 hd9.1 (by norm_num)) (imul_nx (-8656017/1250000000) (8656017/1250000000) pt21.1 hd9.2 (by norm_num)) (by norm_num))
  have hr9 : (-2291105669/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-1106154173/5000000000) := imul_px (-2291105669/10000000000) (-1106154173/5000000000) hp9 hc9 (by norm_num)
  have hi9 : (2070498681/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (21495467/100000000) := imul_nn (2070498681/10000000000) (21495467/100000000) hp9 hs9 (by norm_num)
  have hS9 : (438095729/500000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (932867401/1000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (14876881601/5000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (118359893/39062500) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (151533/524288) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (4937079/16777216) := rpow_mid 10 (by norm_num) rp25 rp26 h1 h2
  have hx10 : (1306947/524288) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (1317565/524288) := imul_nn (1306947/524288) (1317565/524288) hT hL10 (by norm_num)
  have hd10 := dtrig _ (2563/1024) (5309/524288) (by norm_num) hx10
  have hc10 : (-1617859831/2000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (-7968159433/10000000000) := cos_encl2 _ (2563/1024) (isub (-1617859831/2000000000) (-7968159433/10000000000) (imul_py (-8028935113/10000000000) (-321140939/400000000) pt24.1 hd10.1 (by norm_num)) (imul_px (-30182021/5000000000) (30182021/5000000000) pt24.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10 : (5879617247/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (6042526699/10000000000) := sin_encl2 _ (2563/1024) (iadd (5879617247/10000000000) (6042526699/10000000000) (imul_nn (5960919159/10000000000) (5961224787/10000000000) pt24.2 hd10.1 (by norm_num)) (imul_nx (-10162739/1250000000) (10162739/1250000000) pt24.1 hd10.2 (by norm_num)) (by norm_num))
  have hr10 : (-2380461037/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (-1151503661/5000000000) := imul_px (-2380461037/10000000000) (-1151503661/5000000000) hp10 hc10 (by norm_num)
  have hi10 : (339872757/2000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (1778151493/10000000000) := imul_nn (339872757/2000000000) (1778151493/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (6381453543/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (54888021/78125000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (31453126987/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (32078284101/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1151553/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4693321/16777216) := rpow_mid 11 (by norm_num) rp28 rp29 h1 h2
  have hx11 : (2722597/1048576) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (2744539/1048576) := imul_nn (2722597/1048576) (2744539/1048576) hT hL11 (by norm_num)
  have hd11 := dtrig _ (5339/2048) (10971/1048576) (by norm_num) hx11
  have hc11 : (-1731547361/2000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-342025613/400000000) := cos_encl2 _ (5339/2048) (isub (-1731547361/2000000000) (-342025613/400000000) (imul_py (-4302212023/5000000000) (-2150988271/2500000000) pt27.1 hd11.1 (by norm_num)) (imul_px (-53312759/10000000000) (53312759/10000000000) pt27.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11 : (1251293041/2500000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (5185503129/10000000000) := sin_encl2 _ (5339/2048) (iadd (1251293041/2500000000) (5185503129/10000000000) (imul_nn (1273799549/2500000000) (5095477097/10000000000) pt27.2 hd11.1 (by norm_num)) (imul_nx (-5626627/625000000) (5626627/625000000) pt27.1 hd11.2 (by norm_num)) (by norm_num))
  have hr11 : (-2421947597/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-1173796119/5000000000) := imul_px (-2421947597/10000000000) (-1173796119/5000000000) hp11 hc11 (by norm_num)
  have hi11 : (10735767/78125000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (1450611993/10000000000) := imul_nn (10735767/78125000) (1450611993/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (1979752973/5000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (93561489/200000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (32827305163/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (16764448047/5000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (1098787/4194304) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (4481311/16777216) := rpow_mid 12 (by norm_num) rp31 rp32 h1 h2
  have hx12 : (2820985/1048576) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (2843783/1048576) := imul_nn (2820985/1048576) (2843783/1048576) hT hL12 (by norm_num)
  have hd12 := dtrig _ (1383/512) (11399/1048576) (by norm_num) hx12
  have hc12 : (-2273017137/2500000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-8998844091/10000000000) := cos_encl2 _ (1383/512) (isub (-2273017137/2500000000) (-8998844091/10000000000) (imul_py (-904572357/1000000000) (-9045189069/10000000000) pt30.1 hd12.1 (by norm_num)) (imul_px (-23172489/5000000000) (23172489/5000000000) pt30.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12 : (4164613907/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (872307347/2000000000) := sin_encl2 _ (1383/512) (iadd (4164613907/10000000000) (872307347/2000000000) (imul_nn (4262949367/10000000000) (170528051/400000000) pt30.2 hd12.1 (by norm_num)) (imul_nx (-4916773/500000000) (4916773/500000000) pt30.1 hd12.2 (by norm_num)) (by norm_num))
  have hr12 : (-1214277351/5000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-1178719151/5000000000) := imul_px (-1214277351/5000000000) (-1178719151/5000000000) hp12 hc12 (by norm_num)
  have hi12 : (1091009049/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (145624597/1250000000) := imul_nn (1091009049/10000000000) (145624597/1250000000) hp12 hs12 (by norm_num)
  have hS12 : (382737811/2500000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (580159037/2500000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (8479578553/2500000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (3469389287/1000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have e1 := imul_py (-217559639/2000000000) (-705672839/10000000000) hM hS12 (by norm_num)
  have e2 := imul_nn (36727174607/10000000000) (9466282879/2500000000) hT hI12 (by norm_num)
  have e3 := icmul (-3642832053/1250000000) (-3536157453/1250000000) (((12:ℕ)):ℝ) (by positivity) hr12 (by norm_num)
  have hPR : (1624179997/2500000000) ≤ PRe 12 σ t ∧ PRe 12 σ t ≤ (8870199053/10000000000) := iadd (1624179997/2500000000) (8870199053/10000000000) (iadd (8909844103/2500000000) (37159458677/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (1657733143/10000000000) (633189199/2500000000) hT hS12 (by norm_num)
  have f2 := imul_py (-16262762283/10000000000) (-15634222957/10000000000) hM hI12 (by norm_num)
  have f3 := icmul (3273027147/2500000000) (436873791/312500000) (((12:ℕ)):ℝ) (by positivity) hi12 (by norm_num)
  have hPI : (827998697/2500000000) ≤ PIm 12 σ t ∧ PIm 12 σ t ≤ (5703410491/10000000000) := isub (827998697/2500000000) (5703410491/10000000000) (isub (172919561/100000000) (18795519079/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (1624179997/2500000000)^2 ≤ PRe 12 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (827998697/2500000000)^2 ≤ PIm 12 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 12 σ t (17/32) (69/128) (1397/1280) (4481311/16777216) (1624179997/2500000000) (827998697/2500000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp12.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx1 (σ t : ℝ) (h1 : (69/128) ≤ σ) (h2 : σ ≤ (35/64)) (h3 : (693/640) ≤ t) (h4 : t ≤ (1397/1280)) : ZC σ t := by
  refine ⟨9, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (693/640) ≤ t ∧ t ≤ (1397/1280) := ⟨h3, h4⟩
  have hM : (-59/128) ≤ σ - 1 ∧ σ - 1 ≤ (-29/64) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (5742011/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (721649/1048576) := rpow_mid 2 (by norm_num) rp33 rp34 h1 h2
  have hx2 : (393389/524288) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (396627/524288) := imul_nn (393389/524288) (396627/524288) hT hL2 (by norm_num)
  have hd2 := dtrig _ (1543/2048) (1619/524288) (by norm_num) hx2
  have hc2 : (7272386927/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (7314673887/10000000000) := cos_encl2 _ (1543/2048) (isub (7272386927/10000000000) (7314673887/10000000000) (imul_nn (7293513019/10000000000) (1458709559/2000000000) pt0.1 hd2.1 (by norm_num)) (imul_px (-5281523/2500000000) (5281523/2500000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (1704700389/2500000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (686387909/1000000000) := sin_encl2 _ (1543/2048) (iadd (1704700389/2500000000) (686387909/1000000000) (imul_nn (6841324013/10000000000) (6841356633/10000000000) pt0.2 hd2.1 (by norm_num)) (imul_px (-22522457/10000000000) (22522457/10000000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (4977956501/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (314630693/625000000) := imul_nn (4977956501/10000000000) (314630693/625000000) hp2 hc2 (by norm_num)
  have hi2 : (4667476837/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (4723845941/10000000000) := imul_nn (4667476837/10000000000) (4723845941/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (14977956501/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (939630693/625000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (4667476837/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (4723845941/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9200133/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9279441/16777216) := rpow_mid 3 (by norm_num) rp35 rp36 h1 h2
  have hx3 : (77961/65536) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (78583/65536) := imul_nn (77961/65536) (78583/65536) hT hL3 (by norm_num)
  have hd3 := dtrig _ (1223/1024) (311/65536) (by norm_num) hx3
  have hc3 : (3632137363/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (3720442069/10000000000) := cos_encl2 _ (1223/1024) (isub (3632137363/10000000000) (3720442069/10000000000) (imul_nn (1838134509/5000000000) (1838155207/5000000000) pt3.1 hd3.1 (by norm_num)) (imul_px (-8826331/2000000000) (8826331/2000000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (2320541677/2500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (1863432633/2000000000) := sin_encl2 _ (1223/1024) (iadd (2320541677/2500000000) (1863432633/2000000000) (imul_nn (9299612579/10000000000) (4649858647/5000000000) pt3.2 hd3.1 (by norm_num)) (imul_px (-17445871/10000000000) (17445871/10000000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (49793939/250000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (1028884133/5000000000) := imul_nn (49793939/250000000) (1028884133/5000000000) hp3 hc3 (by norm_num)
  have hi3 : (5090067877/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (1030660461/2000000000) := imul_nn (5090067877/10000000000) (1030660461/2000000000) hp3 hs3 (by norm_num)
  have hS3 : (16969714061/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (8545929677/5000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (4878772357/5000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (4938574123/5000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (3930413/8388608) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (3973215/8388608) := rpow_mid 4 (by norm_num) rp37 rp38 h1 h2
  have hx4 : (1573557/1048576) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1586507/1048576) := imul_nn (1573557/1048576) (1586507/1048576) hT hL4 (by norm_num)
  have hd4 := dtrig _ (1543/1024) (6475/1048576) (by norm_num) hx4
  have hc4 : (18047861/312500000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (350396017/5000000000) := cos_encl2 _ (1543/1024) (isub (18047861/312500000) (350396017/5000000000) (imul_nn (639155699/10000000000) (639167887/10000000000) pt6.1 hd4.1 (by norm_num)) (imul_px (-61624147/10000000000) (61624147/10000000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (249385379/250000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (1996699841/2000000000) := sin_encl2 _ (1543/1024) (iadd (249385379/250000000) (1996699841/2000000000) (imul_nn (9979362049/10000000000) (2494888079/2500000000) pt6.2 hd4.1 (by norm_num)) (imul_px (-3946889/10000000000) (3946889/10000000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (270597639/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (331926039/10000000000) := imul_nn (270597639/10000000000) (331926039/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (4673898389/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (472862587/1000000000) := imul_nn (4673898389/10000000000) (472862587/1000000000) hp4 hs4 (by norm_num)
  have hS4 : (172403117/100000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (17423785393/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (14431443103/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (3651443529/2500000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (6957777/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (1761455/4194304) := rpow_mid 5 (by norm_num) rp39 rp40 h1 h2
  have hx5 : (1827115/1048576) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1841877/1048576) := imul_nn (1827115/1048576) (1841877/1048576) hT hL5 (by norm_num)
  have hd5 := dtrig _ (3583/2048) (7381/1048576) (by norm_num) hx5
  have hc5 : (-923462653/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-213542763/1250000000) := cos_encl2 _ (3583/2048) (isub (-923462653/5000000000) (-213542763/1250000000) (imul_py (-888827863/5000000000) (-444402921/2500000000) pt9.1 hd5.1 (by norm_num)) (imul_px (-3463479/500000000) (3463479/500000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (2456992949/2500000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (4926620841/5000000000) := sin_encl2 _ (3583/2048) (iadd (2456992949/2500000000) (4926620841/5000000000) (imul_nn (246012121/250000000) (4920364319/5000000000) pt9.2 hd5.1 (by norm_num)) (imul_nx (-3128261/2500000000) (3128261/2500000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-387820699/5000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-708476507/10000000000) := imul_px (-387820699/5000000000) (-708476507/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (2037907723/5000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (258625177/625000000) := imul_nn (2037907723/5000000000) (258625177/625000000) hp5 hs5 (by norm_num)
  have hS5 : (8232335151/5000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (8357654443/5000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (18507258549/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (4685944237/2500000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (6297501/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6386279/16777216) := rpow_mid 6 (by norm_num) rp41 rp42 h1 h2
  have hx6 : (1017103/524288) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (1025265/524288) := imul_nn (1017103/524288) (1025265/524288) hT hL6 (by norm_num)
  have hd6 := dtrig _ (3989/2048) (4081/524288) (by norm_num) hx6
  have hc6 : (-1876653713/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-3608448437/10000000000) := cos_encl2 _ (3989/2048) (isub (-1876653713/5000000000) (-3608448437/10000000000) (imul_py (-460116711/1250000000) (-147232887/400000000) pt12.1 hd6.1 (by norm_num)) (imul_px (-36186869/5000000000) (36186869/5000000000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (463447733/500000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (4663270151/5000000000) := sin_encl2 _ (3989/2048) (iadd (463447733/500000000) (4663270151/5000000000) (imul_nn (9297606643/10000000000) (9297888319/10000000000) pt12.2 hd6.1 (by norm_num)) (imul_nx (-28651983/10000000000) (28651983/10000000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-1428703571/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-338617081/2500000000) := imul_px (-1428703571/10000000000) (-338617081/2500000000) hp6 hc6 (by norm_num)
  have hi6 : (695839539/2000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (710033041/2000000000) := imul_nn (695839539/2000000000) (710033041/2000000000) hp6 hs6 (by norm_num)
  have hS6 : (15035966731/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (7680420281/5000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (5496614061/2500000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (22293942153/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (723547/2097152) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (2938525/8388608) := rpow_mid 7 (by norm_num) rp43 rp44 h1 h2
  have hx7 : (8629/4096) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (8699/4096) := imul_nn (8629/4096) (8699/4096) hT hL7 (by norm_num)
  have hd7 := dtrig _ (1083/512) (35/4096) (by norm_num) hx7
  have hc7 : (-210098781/400000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-2553045377/5000000000) := cos_encl2 _ (1083/512) (isub (-210098781/400000000) (-2553045377/5000000000) (imul_py (-1294843671/2500000000) (-1035837119/2000000000) pt15.1 hd7.1 (by norm_num)) (imul_px (-73094841/10000000000) (73094841/10000000000) pt15.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (8509615169/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (8598442171/10000000000) := sin_encl2 _ (1083/512) (iadd (8509615169/10000000000) (8598442171/10000000000) (imul_nn (4276936261/5000000000) (4277092409/5000000000) pt15.2 hd7.1 (by norm_num)) (imul_nx (-44257353/10000000000) (44257353/10000000000) pt15.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-1839937331/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-880836641/5000000000) := imul_px (-1839937331/10000000000) (-880836641/5000000000) hp7 hc7 (by norm_num)
  have hi7 : (1467968589/5000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (3012029801/10000000000) := imul_nn (1467968589/5000000000) (3012029801/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (65980147/50000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (169989591/125000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (12461196711/5000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (12652985977/5000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (672593/2097152) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (5468877/16777216) := rpow_mid 8 (by norm_num) rp45 rp46 h1 h2
  have hx8 : (2361021/1048576) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (2380099/1048576) := imul_nn (2361021/1048576) (2380099/1048576) hT hL8 (by norm_num)
  have hd8 := dtrig _ (2315/1024) (9539/1048576) (by norm_num) hx8
  have hc8 : (-6435118417/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-6294526741/10000000000) := cos_encl2 _ (2315/1024) (isub (-6435118417/10000000000) (-6294526741/10000000000) (imul_py (-3182477133/5000000000) (-1591172723/2500000000) pt18.1 hd8.1 (by norm_num)) (imul_px (-70164151/10000000000) (70164151/10000000000) pt18.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8 : (7654582987/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (3885353689/5000000000) := sin_encl2 _ (2315/1024) (iadd (7654582987/10000000000) (3885353689/5000000000) (imul_nn (7712485609/10000000000) (1928201189/2500000000) pt18.2 hd8.1 (by norm_num)) (imul_nx (-28951311/5000000000) (28951311/5000000000) pt18.1 hd8.2 (by norm_num)) (by norm_num))
  have hr8 : (-2097658581/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-2018763839/10000000000) := imul_px (-2097658581/10000000000) (-2018763839/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (1227478727/5000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (316627643/1250000000) := imul_nn (1227478727/5000000000) (316627643/1250000000) hp8 hs8 (by norm_num)
  have hS8 : (11098370819/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (11580403441/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (6844337719/2500000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (13919496549/5000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (5045083/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (5132439/16777216) := rpow_mid 9 (by norm_num) rp47 rp48 h1 h2
  have hx9 : (2494753/1048576) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (2514655/1048576) := imul_nn (2494753/1048576) (2514655/1048576) hT hL9 (by norm_num)
  have hd9 := dtrig _ (1223/512) (9951/1048576) (by norm_num) hx9
  have hc9 : (-1840459623/2500000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-3615864811/5000000000) := cos_encl2 _ (1223/512) (isub (-1840459623/2500000000) (-3615864811/5000000000) (imul_py (-7296948349/10000000000) (-1459323953/2000000000) pt21.1 hd9.1 (by norm_num)) (imul_px (-64890143/10000000000) (64890143/10000000000) pt21.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9 : (1353634693/2000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (6906977643/10000000000) := sin_encl2 _ (1223/512) (iadd (1353634693/2000000000) (6906977643/10000000000) (imul_nn (6837421601/10000000000) (6837729507/10000000000) pt21.2 hd9.1 (by norm_num)) (imul_nx (-8656017/1250000000) (8656017/1250000000) pt21.1 hd9.2 (by norm_num)) (by norm_num))
  have hr9 : (-563028261/2500000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-2174656163/10000000000) := imul_px (-563028261/2500000000) (-2174656163/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (407052003/2000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (422592657/2000000000) := imul_nn (407052003/2000000000) (422592657/2000000000) hp9 hs9 (by norm_num)
  have hS9 : (353850311/400000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (4702873639/5000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (29412610891/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (29951956383/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have e1 := imul_py (-1083865409/2500000000) (-2004230277/5000000000) hM hS9 (by norm_num)
  have e2 := imul_nn (3184834273/1000000000) (32689752397/10000000000) hT hI9 (by norm_num)
  have e3 := icmul (-5067254349/2500000000) (-19571905467/10000000000) (((9:ℕ)):ℝ) (by positivity) hr9 (by norm_num)
  have hPR : (3621931849/5000000000) ≤ PRe 9 σ t ∧ PRe 9 σ t ≤ (1138673297/1250000000) := iadd (3621931849/5000000000) (1138673297/1250000000) (iadd (13756440547/5000000000) (28681291843/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (299338703/312500000) (5132745683/5000000000) hT hS9 (by norm_num)
  have f2 := imul_py (-1725747487/1250000000) (-13327589309/10000000000) hM hI9 (by norm_num)
  have f3 := icmul (3663468027/2000000000) (3803333913/2000000000) (((9:ℕ)):ℝ) (by positivity) hi9 (by norm_num)
  have hPI : (24310989/62500000) ≤ PIm 9 σ t ∧ PIm 9 σ t ≤ (5754131127/10000000000) := isub (24310989/62500000) (5754131127/10000000000) (isub (4581285561/2000000000) (12035735631/5000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (3621931849/5000000000)^2 ≤ PRe 9 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (24310989/62500000)^2 ≤ PIm 9 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 9 σ t (69/128) (35/64) (1397/1280) (5132439/16777216) (3621931849/5000000000) (24310989/62500000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp9.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx2 (σ t : ℝ) (h1 : (17/32) ≤ σ) (h2 : σ ≤ (69/128)) (h3 : (1397/1280) ≤ t) (h4 : t ≤ (11/10)) : ZC σ t := by
  refine ⟨14, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (1397/1280) ≤ t ∧ t ≤ (11/10) := ⟨h3, h4⟩
  have hM : (-15/32) ≤ σ - 1 ∧ σ - 1 ≤ (-59/128) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11546379/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (1451135/2097152) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2 : (198205/262144) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (199875/262144) := imul_nn (198205/262144) (199875/262144) hT hL2 (by norm_num)
  have hd2 := dtrig _ (1555/2048) (835/262144) (by norm_num) hx2
  have hc2 : (3615686309/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (3637632041/5000000000) := cos_encl2 _ (1555/2048) (isub (3615686309/5000000000) (3637632041/5000000000) (imul_nn (7253299951/10000000000) (7253336749/10000000000) pt49.1 hd2.1 (by norm_num)) (imul_px (-21927333/10000000000) (21927333/10000000000) pt49.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (6860835803/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (6907078433/10000000000) := sin_encl2 _ (1555/2048) (iadd (6860835803/10000000000) (6907078433/10000000000) (imul_nn (860492457/1250000000) (344198729/500000000) pt49.2 hd2.1 (by norm_num)) (imul_px (-23103853/10000000000) (23103853/10000000000) pt49.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (4976759489/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (503415601/1000000000) := imul_nn (4976759489/10000000000) (503415601/1000000000) hp2 hc2 (by norm_num)
  have hi2 : (4721749451/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (1194847019/2500000000) := imul_nn (4721749451/10000000000) (1194847019/2500000000) hp2 hs2 (by norm_num)
  have hS2 : (14976759489/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (1503415601/1000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (4721749451/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (1194847019/2500000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (2319859/4194304) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9359429/16777216) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3 : (1256983/1048576) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (1267177/1048576) := imul_nn (1256983/1048576) (1267177/1048576) hT hL3 (by norm_num)
  have hd3 := dtrig _ (2465/2048) (5097/1048576) (by norm_num) hx3
  have hc3 : (3544465727/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (1817622701/5000000000) := cos_encl2 _ (2465/2048) (isub (3544465727/10000000000) (1817622701/5000000000) (imul_nn (1794917179/5000000000) (3589876771/10000000000) pt50.1 hd3.1 (by norm_num)) (imul_px (-45368631/10000000000) (45368631/10000000000) pt50.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (4657931387/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (9350872947/10000000000) := sin_encl2 _ (2465/2048) (iadd (4657931387/5000000000) (9350872947/10000000000) (imul_nn (9333312727/10000000000) (4666711497/5000000000) pt50.2 hd3.1 (by norm_num)) (imul_px (-17449953/10000000000) (17449953/10000000000) pt50.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (490108771/2500000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (2027977779/10000000000) := imul_nn (490108771/2500000000) (2027977779/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (1288145071/2500000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (5216528859/10000000000) := imul_nn (1288145071/2500000000) (5216528859/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (16937194573/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (17062133789/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (1974865947/2000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (1999183387/2000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (7946425/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (8032961/16777216) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4 : (793253/524288) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (799579/524288) := imul_nn (793253/524288) (799579/524288) hT hL4 (by norm_num)
  have hd4 := dtrig _ (3111/2048) (3163/524288) (by norm_num) hx4
  have hc4 : (457044507/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (288775623/5000000000) := cos_encl2 _ (3111/2048) (isub (457044507/10000000000) (288775623/5000000000) (imul_nn (517293169/10000000000) (64662823/1250000000) pt51.1 hd4.1 (by norm_num)) (imul_px (-30124331/5000000000) (30124331/5000000000) pt51.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (9983308341/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (9989731797/10000000000) := sin_encl2 _ (3111/2048) (iadd (9983308341/10000000000) (9989731797/10000000000) (imul_nn (9986429199/10000000000) (9986610939/10000000000) pt51.2 hd4.1 (by norm_num)) (imul_px (-1560429/5000000000) (1560429/5000000000) pt51.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (43295263/2000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (276532569/10000000000) := imul_nn (43295263/2000000000) (276532569/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (1182133123/2500000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (1195775359/2500000000) := imul_nn (1182133123/2500000000) (1195775359/2500000000) hp4 hs4 (by norm_num)
  have hS4 : (2144208861/1250000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (8669333179/5000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (14602862227/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (14779018371/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (7045815/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (7134971/16777216) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5 : (460469/262144) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (464203/262144) := imul_nn (460469/262144) (464203/262144) hT hL5 (by norm_num)
  have hd5 := dtrig _ (903/512) (1867/262144) (by norm_num) hx5
  have hc5 : (-993359437/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-1846870727/10000000000) := cos_encl2 _ (903/512) (isub (-993359437/5000000000) (-1846870727/10000000000) (imul_py (-479204777/2500000000) (-1916770493/10000000000) pt52.1 hd5.1 (by norm_num)) (imul_px (-34949883/5000000000) (34949883/5000000000) pt52.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (9800670453/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (9828222693/10000000000) := sin_encl2 _ (903/512) (iadd (9800670453/10000000000) (9828222693/10000000000) (imul_nn (1962864423/2000000000) (9814571031/10000000000) pt52.2 hd5.1 (by norm_num)) (imul_nx (-6825831/5000000000) (6825831/5000000000) pt52.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-844906661/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-31024717/400000000) := imul_px (-844906661/10000000000) (-31024717/400000000) hp5 hc5 (by norm_num)
  have hi5 : (4115921907/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (4179721111/10000000000) := imul_nn (4115921907/10000000000) (4179721111/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (16308764227/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (16563048433/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (9359392067/5000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (9479369741/5000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (3193137/8388608) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (404769/1048576) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6 : (2050529/1048576) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (2066975/1048576) := imul_nn (2050529/1048576) (2066975/1048576) hT hL6 (by norm_num)
  have hd6 := dtrig _ (4021/2048) (8223/1048576) (by norm_num) hx6
  have hc6 : (-1949106339/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-1876592799/5000000000) := cos_encl2 _ (4021/2048) (isub (-1949106339/5000000000) (-1876592799/5000000000) (imul_py (-1912878979/5000000000) (-1912820159/5000000000) pt53.1 hd6.1 (by norm_num)) (imul_px (-226421/31250000) (226421/31250000) pt53.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (230223879/250000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (9269242937/10000000000) := sin_encl2 _ (4021/2048) (iadd (230223879/250000000) (9269242937/10000000000) (imul_nn (9238956999/10000000000) (4619620549/5000000000) pt53.2 hd6.1 (by norm_num)) (imul_nx (-30001839/10000000000) (30001839/10000000000) pt53.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-37619487/250000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-1428656077/10000000000) := imul_px (-37619487/250000000) (-1428656077/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (3505403453/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (3578092761/10000000000) := imul_nn (3505403453/10000000000) (3578092761/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (14803984747/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (3783598089/2500000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (22224187587/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (22536832243/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (5877045/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (2983539/8388608) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7 : (2226943/1048576) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (2244865/1048576) := imul_nn (2226943/1048576) (2244865/1048576) hT hL7 (by norm_num)
  have hd7 := dtrig _ (4367/2048) (8961/1048576) (by norm_num) hx7
  have hc7 : (-2698568421/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-105045411/200000000) := cos_encl2 _ (4367/2048) (isub (-2698568421/5000000000) (-105045411/200000000) (imul_py (-5324800917/10000000000) (-212984259/400000000) pt54.1 hd7.1 (by norm_num)) (imul_px (-2893437/400000000) (2893437/400000000) pt54.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (8418611099/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (8509930359/10000000000) := sin_encl2 _ (4367/2048) (iadd (8418611099/10000000000) (8509930359/10000000000) (imul_nn (1692823237/2000000000) (8464425273/10000000000) pt54.2 hd7.1 (by norm_num)) (imul_nx (-22752543/5000000000) (22752543/5000000000) pt54.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-959787861/5000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-114991629/625000000) := imul_px (-959787861/5000000000) (-114991629/625000000) hp7 hc7 (by norm_num)
  have hi7 : (36862907/125000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (1513344593/5000000000) := imul_nn (36862907/125000000) (1513344593/5000000000) hp7 hs7 (by norm_num)
  have hS7 : (515376361/400000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (3323631573/2500000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (25173220147/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (25563521429/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (683609/2097152) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (347403/1048576) := rpow_mid 8 (by norm_num) rp19 rp20 h1 h2
  have hx8 : (1189743/524288) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (1199249/524288) := imul_nn (1189743/524288) (1199249/524288) hT hL8 (by norm_num)
  have hd8 := dtrig _ (2333/1024) (4753/524288) (by norm_num) hx8
  have hc8 : (-1642109243/2500000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-803797143/1250000000) := cos_encl2 _ (2333/1024) (isub (-1642109243/2500000000) (-803797143/1250000000) (imul_py (-6499540601/10000000000) (-1299854703/2000000000) pt55.1 hd8.1 (by norm_num)) (imul_px (-68896371/10000000000) (68896371/10000000000) pt55.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8 : (7540500281/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (7658657413/10000000000) := sin_encl2 _ (2333/1024) (iadd (7540500281/10000000000) (7658657413/10000000000) (imul_nn (7599422699/10000000000) (1519946999/2000000000) pt55.2 hd8.1 (by norm_num)) (imul_nx (-29461209/5000000000) (29461209/5000000000) pt55.1 hd8.2 (by norm_num)) (by norm_num))
  have hr8 : (-1088092189/5000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-2096111149/10000000000) := imul_px (-1088092189/5000000000) (-2096111149/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (122898909/500000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (2537384569/10000000000) := imul_nn (122898909/500000000) (2537384569/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (10708224647/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (11198415143/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (27631198327/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (14050452999/5000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (2566217/8388608) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (5221301/16777216) := rpow_mid 9 (by norm_num) rp22 rp23 h1 h2
  have hx9 : (2514553/1048576) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (2534791/1048576) := imul_nn (2514553/1048576) (2534791/1048576) hT hL9 (by norm_num)
  have hd9 := dtrig _ (4931/2048) (10119/1048576) (by norm_num) hx9
  have hc9 : (-1498092191/2000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-7360849521/10000000000) := cos_encl2 _ (4931/2048) (isub (-1498092191/2000000000) (-7360849521/10000000000) (imul_py (-475253/640000) (-7425482351/10000000000) pt56.1 hd9.1 (by norm_num)) (imul_px (-6463283/1000000000) (6463283/1000000000) pt56.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9 : (662556977/1000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (3384601769/5000000000) := sin_encl2 _ (4931/2048) (iadd (662556977/1000000000) (3384601769/5000000000) (imul_nn (6697230723/10000000000) (1339508517/2000000000) pt56.2 hd9.1 (by norm_num)) (imul_nx (-71660953/10000000000) (71660953/10000000000) pt56.1 hd9.2 (by norm_num)) (by norm_num))
  have hr9 : (-2331134753/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-1125904153/5000000000) := imul_px (-2331134753/10000000000) (-1125904153/5000000000) hp9 hc9 (by norm_num)
  have hi9 : (10134369/50000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (1053334749/5000000000) := imul_nn (10134369/50000000) (1053334749/5000000000) hp9 hs9 (by norm_num)
  have hS9 : (4188544947/5000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (8946606837/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (29658072127/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (3775946937/1250000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (151533/524288) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (4937079/16777216) := rpow_mid 10 (by norm_num) rp25 rp26 h1 h2
  have hx10 : (329391/131072) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (331985/131072) := imul_nn (329391/131072) (331985/131072) hT hL10 (by norm_num)
  have hd10 := dtrig _ (5167/2048) (1297/131072) (by norm_num) hx10
  have hc10 : (-8204045207/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (-8088874333/10000000000) := cos_encl2 _ (5167/2048) (isub (-8204045207/10000000000) (-8088874333/10000000000) (imul_py (-2036664799/2500000000) (-1018282543/1250000000) pt57.1 hd10.1 (by norm_num)) (imul_px (-57386011/10000000000) (57386011/10000000000) pt57.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10 : (714800963/1250000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (587991931/1000000000) := sin_encl2 _ (5167/2048) (iadd (714800963/1250000000) (587991931/1000000000) (imul_nn (5799021543/10000000000) (5799305471/10000000000) pt57.2 hd10.1 (by norm_num)) (imul_nx (-80613839/10000000000) (80613839/10000000000) pt57.1 hd10.2 (by norm_num)) (by norm_num))
  have hr10 : (-2414227683/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (-2337897099/10000000000) := imul_px (-2414227683/10000000000) (-2337897099/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (1652769993/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (346060111/2000000000) := imul_nn (1652769993/10000000000) (346060111/2000000000) hp10 hs10 (by norm_num)
  have hS10 : (5962862211/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (3304354869/5000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (782771053/250000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (31937876051/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1151553/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4693321/16777216) := rpow_mid 11 (by norm_num) rp28 rp29 h1 h2
  have hx11 : (2744205/1048576) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (2765939/1048576) := imul_nn (2744205/1048576) (2765939/1048576) hT hL11 (by norm_num)
  have hd11 := dtrig _ (5381/2048) (10867/1048576) (by norm_num) hx11
  have hc11 : (-4379036079/5000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-1731133847/2000000000) := cos_encl2 _ (5381/2048) (isub (-4379036079/5000000000) (-1731133847/2000000000) (imul_py (-8707104491/10000000000) (-4353318451/5000000000) pt58.1 hd11.1 (by norm_num)) (imul_px (-50967667/10000000000) (50967667/10000000000) pt58.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11 : (301716201/625000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (5008196849/10000000000) := sin_encl2 _ (5381/2048) (iadd (301716201/625000000) (5008196849/10000000000) (imul_nn (245884799/500000000) (983592017/2000000000) pt58.2 hd11.1 (by norm_num)) (imul_nx (-22559191/2500000000) (22559191/2500000000) pt58.1 hd11.2 (by norm_num)) (by norm_num))
  have hr11 : (-2450015783/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-2376428097/10000000000) := imul_px (-2450015783/10000000000) (-2376428097/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (331346699/2500000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (1401011673/10000000000) := imul_nn (331346699/2500000000) (1401011673/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (878211607/2500000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (4232281641/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (8159057229/2500000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (8334721931/2500000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (1098787/4194304) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (4481311/16777216) := rpow_mid 12 (by norm_num) rp31 rp32 h1 h2
  have hx12 : (2843649/1048576) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (2866175/1048576) := imul_nn (2843649/1048576) (2866175/1048576) hT hL12 (by norm_num)
  have hd12 := dtrig _ (697/256) (11263/1048576) (by norm_num) hx12
  have hc12 : (-9178915329/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-4545500007/5000000000) := cos_encl2 _ (697/256) (isub (-9178915329/10000000000) (-4545500007/5000000000) (imul_py (-2283805291/2500000000) (-9134694179/10000000000) pt59.1 hd12.1 (by norm_num)) (imul_px (-8738833/2000000000) (8738833/2000000000) pt59.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12 : (248095777/625000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (260375887/625000000) := sin_encl2 _ (697/256) (iadd (248095777/625000000) (260375887/625000000) (imul_nn (4067655979/10000000000) (813578129/2000000000) pt59.2 hd12.1 (by norm_num)) (imul_nx (-98123547/10000000000) (98123547/10000000000) pt59.1 hd12.2 (by norm_num)) (by norm_num))
  have hr12 : (-2451752081/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-2381580503/10000000000) := imul_px (-2451752081/10000000000) (-2381580503/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (519951657/5000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (556385673/5000000000) := imul_nn (519951657/5000000000) (556385673/5000000000) hp12 hs12 (by norm_num)
  have hS12 : (1061094347/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (925350569/5000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (3367613223/1000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (3445165907/1000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (4209539/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (4294749/16777216) := rpow_mid 13 (by norm_num) rp61 rp62 h1 h2
  have hx13 : (2935385/1048576) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (2958759/1048576) := imul_nn (2935385/1048576) (2958759/1048576) hT hL13 (by norm_num)
  have hd13 := dtrig _ (1439/512) (11687/1048576) (by norm_num) hx13
  have hc13 : (-4746628127/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-942021533/1000000000) := cos_encl2 _ (1439/512) (isub (-4746628127/5000000000) (-942021533/1000000000) (imul_py (-9457029491/10000000000) (-9456442093/10000000000) pt60.1 hd13.1 (by norm_num)) (imul_px (-36226763/10000000000) (36226763/10000000000) pt60.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13 : (3144715943/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (3355726209/10000000000) := sin_encl2 _ (1439/512) (iadd (3144715943/10000000000) (3355726209/10000000000) (imul_nn (3250120133/10000000000) (3250322019/10000000000) pt60.2 hd13.1 (by norm_num)) (imul_nx (-10540419/1000000000) (10540419/1000000000) pt60.1 hd13.2 (by norm_num)) (by norm_num))
  have hr13 : (-7594219/31250000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-2363608111/10000000000) := imul_px (-7594219/31250000) (-2363608111/10000000000) hp13 hc13 (by norm_num)
  have hi13 : (789034629/10000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (859022247/10000000000) := imul_nn (789034629/10000000000) (859022247/10000000000) hp13 hs13 (by norm_num)
  have hS13 : (-1369055733/10000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-512906973/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (34465166859/10000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (35310681317/10000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (252793/1048576) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (2064475/8388608) := rpow_mid 14 (by norm_num) rp64 rp65 h1 h2
  have hx14 : (1510075/524288) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (1521989/524288) := imul_nn (1510075/524288) (1521989/524288) hT hL14 (by norm_num)
  have hd14 := dtrig _ (2961/1024) (5957/524288) (by norm_num) hx14
  have hc14 : (-9717255503/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (-9660411593/10000000000) := cos_encl2 _ (2961/1024) (isub (-9717255503/10000000000) (-9660411593/10000000000) (imul_py (-4844573129/5000000000) (-4844260419/5000000000) pt63.1 hd14.1 (by norm_num)) (imul_px (-5621849/2000000000) (5621849/2000000000) pt63.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14 : (2363704767/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (323005261/1250000000) := sin_encl2 _ (2961/1024) (iadd (2363704767/10000000000) (323005261/1250000000) (imul_nn (1236896791/5000000000) (2473953273/10000000000) pt63.2 hd14.1 (by norm_num)) (imul_nx (-22017763/2000000000) (22017763/2000000000) pt63.1 hd14.2 (by norm_num)) (by norm_num))
  have hr14 : (-119573063/500000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (-2328953197/10000000000) := imul_px (-119573063/500000000) (-2328953197/10000000000) hp14 hc14 (by norm_num)
  have hi14 : (4558777/80000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (1987327/31250000) := imul_nn (4558777/80000000) (1987327/31250000) hp14 hs14 (by norm_num)
  have hS14 : (-3760516993/10000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-284186017/1000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (1094844187/312500000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (35946625957/10000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have e1 := imul_nx (654959961/5000000000) (1762742341/10000000000) hM hS14 (by norm_num)
  have e2 := imul_nn (3823743323/1000000000) (39541288553/10000000000) hT hI14 (by norm_num)
  have e3 := icmul (-837011441/250000000) (-16302672379/5000000000) (((14:ℕ)):ℝ) (by positivity) hr14 (by norm_num)
  have hPR : (758361939/1250000000) ≤ PRe 14 σ t ∧ PRe 14 σ t ≤ (1087335767/1250000000) := iadd (758361939/1250000000) (1087335767/1250000000) (iadd (617927393/156250000) (20652015447/5000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-4136568693/10000000000) (-3101623951/10000000000) hT hS14 (by norm_num)
  have f2 := imul_py (-8424990459/5000000000) (-8074475879/5000000000) hM hI14 (by norm_num)
  have f3 := icmul (31911439/40000000) (13911289/15625000) (((14:ℕ)):ℝ) (by positivity) hi14 (by norm_num)
  have hPI : (621831621/2000000000) ≤ PIm 14 σ t ∧ PIm 14 σ t ≤ (5770497217/10000000000) := isub (621831621/2000000000) (5770497217/10000000000) (isub (2402476613/2000000000) (13748356967/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (758361939/1250000000)^2 ≤ PRe 14 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (621831621/2000000000)^2 ≤ PIm 14 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 14 σ t (17/32) (69/128) (11/10) (2064475/8388608) (758361939/1250000000) (621831621/2000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp14.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx3 (σ t : ℝ) (h1 : (69/128) ≤ σ) (h2 : σ ≤ (35/64)) (h3 : (1397/1280) ≤ t) (h4 : t ≤ (11/10)) : ZC σ t := by
  refine ⟨10, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (1397/1280) ≤ t ∧ t ≤ (11/10) := ⟨h3, h4⟩
  have hM : (-59/128) ≤ σ - 1 ∧ σ - 1 ≤ (-29/64) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (5742011/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (721649/1048576) := rpow_mid 2 (by norm_num) rp33 rp34 h1 h2
  have hx2 : (198205/262144) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (199875/262144) := imul_nn (198205/262144) (199875/262144) hT hL2 (by norm_num)
  have hd2 := dtrig _ (1555/2048) (835/262144) (by norm_num) hx2
  have hc2 : (3615686309/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (3637632041/5000000000) := cos_encl2 _ (1555/2048) (isub (3615686309/5000000000) (3637632041/5000000000) (imul_nn (7253299951/10000000000) (7253336749/10000000000) pt49.1 hd2.1 (by norm_num)) (imul_px (-21927333/10000000000) (21927333/10000000000) pt49.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (6860835803/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (6907078433/10000000000) := sin_encl2 _ (1555/2048) (iadd (6860835803/10000000000) (6907078433/10000000000) (imul_nn (860492457/1250000000) (344198729/500000000) pt49.2 hd2.1 (by norm_num)) (imul_px (-23103853/10000000000) (23103853/10000000000) pt49.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (4949882163/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (2503484273/5000000000) := imul_nn (4949882163/10000000000) (2503484273/5000000000) hp2 hc2 (by norm_num)
  have hi2 : (1174062331/2500000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (74274633/156250000) := imul_nn (1174062331/2500000000) (74274633/156250000) hp2 hs2 (by norm_num)
  have hS2 : (14949882163/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (7503484273/5000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (1174062331/2500000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (74274633/156250000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9200133/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9279441/16777216) := rpow_mid 3 (by norm_num) rp35 rp36 h1 h2
  have hx3 : (1256983/1048576) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (1267177/1048576) := imul_nn (1256983/1048576) (1267177/1048576) hT hL3 (by norm_num)
  have hd3 := dtrig _ (2465/2048) (5097/1048576) (by norm_num) hx3
  have hc3 : (3544465727/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (1817622701/5000000000) := cos_encl2 _ (2465/2048) (isub (3544465727/10000000000) (1817622701/5000000000) (imul_nn (1794917179/5000000000) (3589876771/10000000000) pt50.1 hd3.1 (by norm_num)) (imul_px (-45368631/10000000000) (45368631/10000000000) pt50.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (4657931387/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (9350872947/10000000000) := sin_encl2 _ (2465/2048) (iadd (4657931387/5000000000) (9350872947/10000000000) (imul_nn (9333312727/10000000000) (4666711497/5000000000) pt50.2 hd3.1 (by norm_num)) (imul_px (-17449953/10000000000) (17449953/10000000000) pt50.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (1943681007/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (2010646179/10000000000) := imul_nn (1943681007/10000000000) (2010646179/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (5108545811/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (5171947111/10000000000) := imul_nn (5108545811/10000000000) (5171947111/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (1689356317/1000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (680704589/400000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (1960959027/2000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (9925523623/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (3930413/8388608) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (3973215/8388608) := rpow_mid 4 (by norm_num) rp37 rp38 h1 h2
  have hx4 : (793253/524288) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (799579/524288) := imul_nn (793253/524288) (799579/524288) hT hL4 (by norm_num)
  have hd4 := dtrig _ (3111/2048) (3163/524288) (by norm_num) hx4
  have hc4 : (457044507/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (288775623/5000000000) := cos_encl2 _ (3111/2048) (isub (457044507/10000000000) (288775623/5000000000) (imul_nn (517293169/10000000000) (64662823/1250000000) pt51.1 hd4.1 (by norm_num)) (imul_px (-30124331/5000000000) (30124331/5000000000) pt51.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (9983308341/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (9989731797/10000000000) := sin_encl2 _ (3111/2048) (iadd (9983308341/10000000000) (9989731797/10000000000) (imul_nn (9986429199/10000000000) (9986610939/10000000000) pt51.2 hd4.1 (by norm_num)) (imul_px (-1560429/5000000000) (1560429/5000000000) pt51.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (214144429/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (136776881/5000000000) := imul_nn (214144429/10000000000) (136776881/5000000000) hp4 hc4 (by norm_num)
  have hi4 : (2338798337/5000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (47315779/100000000) := imul_nn (2338798337/5000000000) (47315779/100000000) hp4 hs4 (by norm_num)
  have hS4 : (17107707599/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (17291168487/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (14482391809/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (14657101523/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (6957777/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (1761455/4194304) := rpow_mid 5 (by norm_num) rp39 rp40 h1 h2
  have hx5 : (460469/262144) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (464203/262144) := imul_nn (460469/262144) (464203/262144) hT hL5 (by norm_num)
  have hd5 := dtrig _ (903/512) (1867/262144) (by norm_num) hx5
  have hc5 : (-993359437/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-1846870727/10000000000) := cos_encl2 _ (903/512) (isub (-993359437/5000000000) (-1846870727/10000000000) (imul_py (-479204777/2500000000) (-1916770493/10000000000) pt52.1 hd5.1 (by norm_num)) (imul_px (-34949883/5000000000) (34949883/5000000000) pt52.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (9800670453/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (9828222693/10000000000) := sin_encl2 _ (903/512) (iadd (9800670453/10000000000) (9828222693/10000000000) (imul_nn (1962864423/2000000000) (9814571031/10000000000) pt52.2 hd5.1 (by norm_num)) (imul_nx (-6825831/5000000000) (6825831/5000000000) pt52.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-104293701/1250000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-19148163/250000000) := imul_px (-104293701/1250000000) (-19148163/250000000) hp5 hc5 (by norm_num)
  have hi5 : (4064493147/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (4127495767/10000000000) := imul_nn (4064493147/10000000000) (4127495767/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (16273357991/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (16525241967/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (4636721239/2500000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (1878459729/1000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (6297501/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6386279/16777216) := rpow_mid 6 (by norm_num) rp41 rp42 h1 h2
  have hx6 : (2050529/1048576) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (2066975/1048576) := imul_nn (2050529/1048576) (2066975/1048576) hT hL6 (by norm_num)
  have hd6 := dtrig _ (4021/2048) (8223/1048576) (by norm_num) hx6
  have hc6 : (-1949106339/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-1876592799/5000000000) := cos_encl2 _ (4021/2048) (isub (-1949106339/5000000000) (-1876592799/5000000000) (imul_py (-1912878979/5000000000) (-1912820159/5000000000) pt53.1 hd6.1 (by norm_num)) (imul_px (-226421/31250000) (226421/31250000) pt53.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (230223879/250000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (9269242937/10000000000) := sin_encl2 _ (4021/2048) (iadd (230223879/250000000) (9269242937/10000000000) (imul_nn (9238956999/10000000000) (4619620549/5000000000) pt53.2 hd6.1 (by norm_num)) (imul_nx (-30001839/10000000000) (30001839/10000000000) pt53.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-1483862029/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-1408796909/10000000000) := imul_px (-1483862029/10000000000) (-1408796909/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (432084533/1250000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (705670971/2000000000) := imul_nn (432084533/1250000000) (705670971/2000000000) hp6 hs6 (by norm_num)
  have hS6 : (7394747981/5000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (7558222529/5000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (1100178061/500000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (4462590429/2000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (723547/2097152) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (2938525/8388608) := rpow_mid 7 (by norm_num) rp43 rp44 h1 h2
  have hx7 : (2226943/1048576) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (2244865/1048576) := imul_nn (2226943/1048576) (2244865/1048576) hT hL7 (by norm_num)
  have hd7 := dtrig _ (4367/2048) (8961/1048576) (by norm_num) hx7
  have hc7 : (-2698568421/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-105045411/200000000) := cos_encl2 _ (4367/2048) (isub (-2698568421/5000000000) (-105045411/200000000) (imul_py (-5324800917/10000000000) (-212984259/400000000) pt54.1 hd7.1 (by norm_num)) (imul_px (-2893437/400000000) (2893437/400000000) pt54.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (8418611099/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (8509930359/10000000000) := sin_encl2 _ (4367/2048) (iadd (8418611099/10000000000) (8509930359/10000000000) (imul_nn (1692823237/2000000000) (8464425273/10000000000) pt54.2 hd7.1 (by norm_num)) (imul_nx (-22752543/5000000000) (22752543/5000000000) pt54.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-1890614217/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-453026843/2500000000) := imul_px (-1890614217/10000000000) (-453026843/2500000000) hp7 hc7 (by norm_num)
  have hi7 : (726134873/2500000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (2981024159/10000000000) := imul_nn (726134873/2500000000) (2981024159/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (2579776349/2000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (6652168843/5000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (3113512589/1250000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (1580873519/625000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (672593/2097152) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (5468877/16777216) := rpow_mid 8 (by norm_num) rp45 rp46 h1 h2
  have hx8 : (1189743/524288) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (1199249/524288) := imul_nn (1189743/524288) (1199249/524288) hT hL8 (by norm_num)
  have hd8 := dtrig _ (2333/1024) (4753/524288) (by norm_num) hx8
  have hc8 : (-1642109243/2500000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-803797143/1250000000) := cos_encl2 _ (2333/1024) (isub (-1642109243/2500000000) (-803797143/1250000000) (imul_py (-6499540601/10000000000) (-1299854703/2000000000) pt55.1 hd8.1 (by norm_num)) (imul_px (-68896371/10000000000) (68896371/10000000000) pt55.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8 : (7540500281/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (7658657413/10000000000) := sin_encl2 _ (2333/1024) (iadd (7540500281/10000000000) (7658657413/10000000000) (imul_nn (7599422699/10000000000) (1519946999/2000000000) pt55.2 hd8.1 (by norm_num)) (imul_nx (-29461209/5000000000) (29461209/5000000000) pt55.1 hd8.2 (by norm_num)) (by norm_num))
  have hr8 : (-2141116493/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-2062333419/10000000000) := imul_px (-2141116493/10000000000) (-2062333419/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (18893509/78125000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (624124041/2500000000) := imul_nn (18893509/78125000) (624124041/2500000000) hp8 hs8 (by norm_num)
  have hS8 : (2689441313/2500000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (11242004267/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (3415808733/1250000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (6947618117/2500000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (5045083/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (5132439/16777216) := rpow_mid 9 (by norm_num) rp47 rp48 h1 h2
  have hx9 : (2514553/1048576) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (2534791/1048576) := imul_nn (2514553/1048576) (2534791/1048576) hT hL9 (by norm_num)
  have hd9 := dtrig _ (4931/2048) (10119/1048576) (by norm_num) hx9
  have hc9 : (-1498092191/2000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-7360849521/10000000000) := cos_encl2 _ (4931/2048) (isub (-1498092191/2000000000) (-7360849521/10000000000) (imul_py (-475253/640000) (-7425482351/10000000000) pt56.1 hd9.1 (by norm_num)) (imul_px (-6463283/1000000000) (6463283/1000000000) pt56.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9 : (662556977/1000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (3384601769/5000000000) := sin_encl2 _ (4931/2048) (iadd (662556977/1000000000) (3384601769/5000000000) (imul_nn (6697230723/10000000000) (1339508517/2000000000) pt56.2 hd9.1 (by norm_num)) (imul_nx (-71660953/10000000000) (71660953/10000000000) pt56.1 hd9.2 (by norm_num)) (by norm_num))
  have hr9 : (-572865217/2500000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-2213483857/10000000000) := imul_px (-572865217/2500000000) (-2213483857/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (1992377603/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (258851977/1250000000) := imul_nn (1992377603/10000000000) (258851977/1250000000) hp9 hs9 (by norm_num)
  have hS9 : (66143003/78125000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (902852041/1000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (29318847467/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (7465322071/2500000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2381303/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (4849061/16777216) := rpow_mid 10 (by norm_num) rp66 rp67 h1 h2
  have hx10 : (329391/131072) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (331985/131072) := imul_nn (329391/131072) (331985/131072) hT hL10 (by norm_num)
  have hd10 := dtrig _ (5167/2048) (1297/131072) (by norm_num) hx10
  have hc10 : (-8204045207/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (-8088874333/10000000000) := cos_encl2 _ (5167/2048) (isub (-8204045207/10000000000) (-8088874333/10000000000) (imul_py (-2036664799/2500000000) (-1018282543/1250000000) pt57.1 hd10.1 (by norm_num)) (imul_px (-57386011/10000000000) (57386011/10000000000) pt57.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10 : (714800963/1250000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (587991931/1000000000) := sin_encl2 _ (5167/2048) (iadd (714800963/1250000000) (587991931/1000000000) (imul_nn (5799021543/10000000000) (5799305471/10000000000) pt57.2 hd10.1 (by norm_num)) (imul_nx (-80613839/10000000000) (80613839/10000000000) pt57.1 hd10.2 (by norm_num)) (by norm_num))
  have hr10 : (-296398369/1250000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (-2296216573/10000000000) := imul_px (-296398369/1250000000) (-2296216573/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (1623304059/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (849726421/5000000000) := imul_nn (1623304059/10000000000) (849726421/5000000000) hp10 hs10 (by norm_num)
  have hS10 : (761889679/1250000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (6732303837/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (15471075763/5000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (15780370563/5000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have e1 := imul_py (-31031713/100000000) (-1380925043/5000000000) hM hS10 (by norm_num)
  have e2 := imul_nn (33770457563/10000000000) (34716815239/10000000000) hT hI10 (by norm_num)
  have e3 := icmul (-296398369/125000000) (-2296216573/1000000000) (((10:ℕ)):ℝ) (by positivity) hr10 (by norm_num)
  have hPR : (6955416743/10000000000) ≤ PRe 10 σ t ∧ PRe 10 σ t ≤ (8992799423/10000000000) := iadd (6955416743/10000000000) (8992799423/10000000000) (iadd (30667286263/10000000000) (31954965153/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (6652249259/10000000000) (7405534221/10000000000) hT hS10 (by norm_num)
  have f2 := imul_py (-14547529113/10000000000) (-1402066241/1000000000) hM hI10 (by norm_num)
  have f3 := icmul (1623304059/1000000000) (849726421/500000000) (((10:ℕ)):ℝ) (by positivity) hi10 (by norm_num)
  have hPI : (3678383249/10000000000) ≤ PIm 10 σ t ∧ PIm 10 σ t ≤ (715002843/1250000000) := isub (3678383249/10000000000) (715002843/1250000000) (isub (20672911669/10000000000) (10976531667/5000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (6955416743/10000000000)^2 ≤ PRe 10 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (3678383249/10000000000)^2 ≤ PIm 10 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 10 σ t (69/128) (35/64) (11/10) (4849061/16777216) (6955416743/10000000000) (3678383249/10000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp10.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx4 (σ t : ℝ) (h1 : (35/64) ≤ σ) (h2 : σ ≤ (71/128)) (h3 : (693/640) ≤ t) (h4 : t ≤ (1397/1280)) : ZC σ t := by
  refine ⟨8, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (693/640) ≤ t ∧ t ≤ (1397/1280) := ⟨h3, h4⟩
  have hM : (-29/64) ≤ σ - 1 ∧ σ - 1 ≤ (-57/128) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (5711001/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11484027/16777216) := rpow_mid 2 (by norm_num) rp68 rp69 h1 h2
  have hx2 : (393389/524288) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (396627/524288) := imul_nn (393389/524288) (396627/524288) hT hL2 (by norm_num)
  have hd2 := dtrig _ (1543/2048) (1619/524288) (by norm_num) hx2
  have hc2 : (7272386927/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (7314673887/10000000000) := cos_encl2 _ (1543/2048) (isub (7272386927/10000000000) (7314673887/10000000000) (imul_nn (7293513019/10000000000) (1458709559/2000000000) pt0.1 hd2.1 (by norm_num)) (imul_px (-5281523/2500000000) (5281523/2500000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (1704700389/2500000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (686387909/1000000000) := sin_encl2 _ (1543/2048) (iadd (1704700389/2500000000) (686387909/1000000000) (imul_nn (6841324013/10000000000) (6841356633/10000000000) pt0.2 hd2.1 (by norm_num)) (imul_px (-22522457/10000000000) (22522457/10000000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (4951072813/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (100138083/200000000) := imul_nn (4951072813/10000000000) (100138083/200000000) hp2 hc2 (by norm_num)
  have hi2 : (4642269909/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (4698334503/10000000000) := imul_nn (4642269909/10000000000) (4698334503/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (14951072813/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (300138083/200000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (4642269909/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (4698334503/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9121507/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4600069/8388608) := rpow_mid 3 (by norm_num) rp70 rp71 h1 h2
  have hx3 : (77961/65536) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (78583/65536) := imul_nn (77961/65536) (78583/65536) hT hL3 (by norm_num)
  have hd3 := dtrig _ (1223/1024) (311/65536) (by norm_num) hx3
  have hc3 : (3632137363/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (3720442069/10000000000) := cos_encl2 _ (1223/1024) (isub (3632137363/10000000000) (3720442069/10000000000) (imul_nn (1838134509/5000000000) (1838155207/5000000000) pt3.1 hd3.1 (by norm_num)) (imul_px (-8826331/2000000000) (8826331/2000000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (2320541677/2500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (1863432633/2000000000) := sin_encl2 _ (1223/1024) (iadd (2320541677/2500000000) (1863432633/2000000000) (imul_nn (9299612579/10000000000) (4649858647/5000000000) pt3.2 hd3.1 (by norm_num)) (imul_px (-17445871/10000000000) (17445871/10000000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (49368391/250000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (102009119/500000000) := imul_nn (49368391/250000000) (102009119/500000000) hp3 hc3 (by norm_num)
  have hi3 : (5046567237/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (1021852337/2000000000) := imul_nn (5046567237/10000000000) (1021852337/2000000000) hp3 hs3 (by norm_num)
  have hS3 : (16925808453/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (1704708653/1000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (4844418573/5000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (2451899047/2500000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (3888075/8388608) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (7860831/16777216) := rpow_mid 4 (by norm_num) rp72 rp73 h1 h2
  have hx4 : (1573557/1048576) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1586507/1048576) := imul_nn (1573557/1048576) (1586507/1048576) hT hL4 (by norm_num)
  have hd4 := dtrig _ (1543/1024) (6475/1048576) (by norm_num) hx4
  have hc4 : (18047861/312500000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (350396017/5000000000) := cos_encl2 _ (1543/1024) (isub (18047861/312500000) (350396017/5000000000) (imul_nn (639155699/10000000000) (639167887/10000000000) pt6.1 hd4.1 (by norm_num)) (imul_px (-61624147/10000000000) (61624147/10000000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (249385379/250000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (1996699841/2000000000) := sin_encl2 _ (1543/1024) (iadd (249385379/250000000) (1996699841/2000000000) (imul_nn (9979362049/10000000000) (2494888079/2500000000) pt6.2 hd4.1 (by norm_num)) (imul_px (-3946889/10000000000) (3946889/10000000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (267682789/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (328350529/10000000000) := imul_nn (267682789/10000000000) (328350529/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (2311775821/5000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (2338844539/5000000000) := imul_nn (2311775821/5000000000) (2338844539/5000000000) hp4 hs4 (by norm_num)
  have hS4 : (8596745621/5000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (17375437059/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (3578097197/2500000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (7242642633/5000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (858855/2097152) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3478891/8388608) := rpow_mid 5 (by norm_num) rp74 rp75 h1 h2
  have hx5 : (1827115/1048576) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1841877/1048576) := imul_nn (1827115/1048576) (1841877/1048576) hT hL5 (by norm_num)
  have hd5 := dtrig _ (3583/2048) (7381/1048576) (by norm_num) hx5
  have hc5 : (-923462653/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-213542763/1250000000) := cos_encl2 _ (3583/2048) (isub (-923462653/5000000000) (-213542763/1250000000) (imul_py (-888827863/5000000000) (-444402921/2500000000) pt9.1 hd5.1 (by norm_num)) (imul_px (-3463479/500000000) (3463479/500000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (2456992949/2500000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (4926620841/5000000000) := sin_encl2 _ (3583/2048) (iadd (2456992949/2500000000) (4926620841/5000000000) (imul_nn (246012121/250000000) (4920364319/5000000000) pt9.2 hd5.1 (by norm_num)) (imul_nx (-3128261/2500000000) (3128261/2500000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-382974853/5000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-87453017/1250000000) := imul_px (-382974853/5000000000) (-87453017/1250000000) hp5 hc5 (by norm_num)
  have hi5 : (201244419/500000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (817259641/2000000000) := imul_nn (201244419/500000000) (817259641/2000000000) hp5 hs5 (by norm_num)
  have hS5 : (513360673/312500000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (16675812923/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (1146079823/625000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (18571583471/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (3104981/8388608) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (3148753/8388608) := rpow_mid 6 (by norm_num) rp76 rp77 h1 h2
  have hx6 : (1017103/524288) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (1025265/524288) := imul_nn (1017103/524288) (1025265/524288) hT hL6 (by norm_num)
  have hd6 := dtrig _ (3989/2048) (4081/524288) (by norm_num) hx6
  have hc6 : (-1876653713/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-3608448437/10000000000) := cos_encl2 _ (3989/2048) (isub (-1876653713/5000000000) (-3608448437/10000000000) (imul_py (-460116711/1250000000) (-147232887/400000000) pt12.1 hd6.1 (by norm_num)) (imul_px (-36186869/5000000000) (36186869/5000000000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (463447733/500000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (4663270151/5000000000) := sin_encl2 _ (3989/2048) (iadd (463447733/500000000) (4663270151/5000000000) (imul_nn (9297606643/10000000000) (9297888319/10000000000) pt12.2 hd6.1 (by norm_num)) (imul_nx (-28651983/10000000000) (28651983/10000000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-704421879/5000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-133564041/1000000000) := imul_px (-704421879/5000000000) (-133564041/1000000000) hp6 hc6 (by norm_num)
  have hi6 : (3430834783/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (21880099/62500000) := imul_nn (3430834783/10000000000) (21880099/62500000) hp6 hs6 (by norm_num)
  have hS6 : (7509348889/5000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (15340172513/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (21768111951/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (22072399311/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (1425261/4194304) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (5788381/16777216) := rpow_mid 7 (by norm_num) rp78 rp79 h1 h2
  have hx7 : (8629/4096) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (8699/4096) := imul_nn (8629/4096) (8699/4096) hT hL7 (by norm_num)
  have hd7 := dtrig _ (1083/512) (35/4096) (by norm_num) hx7
  have hc7 : (-210098781/400000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-2553045377/5000000000) := cos_encl2 _ (1083/512) (isub (-210098781/400000000) (-2553045377/5000000000) (imul_py (-1294843671/2500000000) (-1035837119/2000000000) pt15.1 hd7.1 (by norm_num)) (imul_px (-73094841/10000000000) (73094841/10000000000) pt15.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (8509615169/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (8598442171/10000000000) := sin_encl2 _ (1083/512) (iadd (8509615169/10000000000) (8598442171/10000000000) (imul_nn (4276936261/5000000000) (4277092409/5000000000) pt15.2 hd7.1 (by norm_num)) (imul_nx (-44257353/10000000000) (44257353/10000000000) pt15.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-1812177587/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-1735094073/10000000000) := imul_px (-1812177587/10000000000) (-1735094073/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (2891641289/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (296658631/1000000000) := imul_nn (2891641289/10000000000) (296658631/1000000000) hp7 hs7 (by norm_num)
  have hS7 : (13206520191/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (340126961/250000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (616493831/250000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (25038985621/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5294037/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (5380749/16777216) := rpow_mid 8 (by norm_num) rp80 rp81 h1 h2
  have hx8 : (2361021/1048576) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (2380099/1048576) := imul_nn (2361021/1048576) (2380099/1048576) hT hL8 (by norm_num)
  have hd8 := dtrig _ (2315/1024) (9539/1048576) (by norm_num) hx8
  have hc8 : (-6435118417/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-6294526741/10000000000) := cos_encl2 _ (2315/1024) (isub (-6435118417/10000000000) (-6294526741/10000000000) (imul_py (-3182477133/5000000000) (-1591172723/2500000000) pt18.1 hd8.1 (by norm_num)) (imul_px (-70164151/10000000000) (70164151/10000000000) pt18.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8 : (7654582987/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (3885353689/5000000000) := sin_encl2 _ (2315/1024) (iadd (7654582987/10000000000) (3885353689/5000000000) (imul_nn (7712485609/10000000000) (1928201189/2500000000) pt18.2 hd8.1 (by norm_num)) (imul_nx (-28951311/5000000000) (28951311/5000000000) pt18.1 hd8.2 (by norm_num)) (by norm_num))
  have hr8 : (-1031927973/5000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-496558211/2500000000) := imul_px (-1031927973/5000000000) (-496558211/2500000000) hp8 hc8 (by norm_num)
  have hi8 : (1207698749/5000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (623050719/2500000000) := imul_nn (1207698749/5000000000) (623050719/2500000000) hp8 hs8 (by norm_num)
  have hS8 : (2228532849/2000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (2904711399/2500000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (13537575369/5000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (27531188497/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have e1 := imul_py (-5264789411/10000000000) (-4961967671/10000000000) hM hS8 (by norm_num)
  have e2 := imul_nn (14658655829/5000000000) (7511927799/2500000000) hT hI8 (by norm_num)
  have e3 := icmul (-1031927973/625000000) (-496558211/312500000) (((8:ℕ)):ℝ) (by positivity) hr8 (by norm_num)
  have hPR : (7541674679/10000000000) ≤ PRe 8 σ t ∧ PRe 8 σ t ≤ (9195880773/10000000000) := iadd (7541674679/10000000000) (9195880773/10000000000) (iadd (24052522247/10000000000) (1003429741/400000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (12065416127/10000000000) (6340440351/5000000000) hT hS8 (by norm_num)
  have f2 := imul_py (-3118767447/2500000000) (-12056903063/10000000000) hM hI8 (by norm_num)
  have f3 := icmul (1207698749/625000000) (623050719/312500000) (((8:ℕ)):ℝ) (by positivity) hi8 (by norm_num)
  have hPI : (2092348091/5000000000) ≤ PIm 8 σ t ∧ PIm 8 σ t ≤ (2916385253/5000000000) := isub (2092348091/5000000000) (2916385253/5000000000) (isub (2412231919/1000000000) (2515595049/1000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (7541674679/10000000000)^2 ≤ PRe 8 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (2092348091/5000000000)^2 ≤ PIm 8 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 8 σ t (35/64) (71/128) (1397/1280) (5380749/16777216) (7541674679/10000000000) (2092348091/5000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp8.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx5 (σ t : ℝ) (h1 : (71/128) ≤ σ) (h2 : σ ≤ (9/16)) (h3 : (693/640) ≤ t) (h4 : t ≤ (1397/1280)) : ZC σ t := by
  refine ⟨7, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (693/640) ≤ t ∧ t ≤ (1397/1280) := ⟨h3, h4⟩
  have hM : (-57/128) ≤ σ - 1 ∧ σ - 1 ≤ (-7/16) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2840079/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11422007/16777216) := rpow_mid 2 (by norm_num) rp82 rp83 h1 h2
  have hx2 : (393389/524288) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (396627/524288) := imul_nn (393389/524288) (396627/524288) hT hL2 (by norm_num)
  have hd2 := dtrig _ (1543/2048) (1619/524288) (by norm_num) hx2
  have hc2 : (7272386927/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (7314673887/10000000000) := cos_encl2 _ (1543/2048) (isub (7272386927/10000000000) (7314673887/10000000000) (imul_nn (7293513019/10000000000) (1458709559/2000000000) pt0.1 hd2.1 (by norm_num)) (imul_px (-5281523/2500000000) (5281523/2500000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (1704700389/2500000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (686387909/1000000000) := sin_encl2 _ (1543/2048) (iadd (1704700389/2500000000) (686387909/1000000000) (imul_nn (6841324013/10000000000) (6841356633/10000000000) pt0.2 hd2.1 (by norm_num)) (imul_px (-22522457/10000000000) (22522457/10000000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (307770869/625000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (4979864141/10000000000) := imul_nn (307770869/625000000) (4979864141/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (461719873/1000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (2336480469/5000000000) := imul_nn (461719873/1000000000) (2336480469/5000000000) hp2 hs2 (by norm_num)
  have hS2 : (932770869/625000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (14979864141/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (461719873/1000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (2336480469/5000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9043553/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (1140189/2097152) := rpow_mid 3 (by norm_num) rp84 rp85 h1 h2
  have hx3 : (77961/65536) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (78583/65536) := imul_nn (77961/65536) (78583/65536) hT hL3 (by norm_num)
  have hd3 := dtrig _ (1223/1024) (311/65536) (by norm_num) hx3
  have hc3 : (3632137363/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (3720442069/10000000000) := cos_encl2 _ (1223/1024) (isub (3632137363/10000000000) (3720442069/10000000000) (imul_nn (1838134509/5000000000) (1838155207/5000000000) pt3.1 hd3.1 (by norm_num)) (imul_px (-8826331/2000000000) (8826331/2000000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (2320541677/2500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (1863432633/2000000000) := sin_encl2 _ (1223/1024) (iadd (2320541677/2500000000) (1863432633/2000000000) (imul_nn (9299612579/10000000000) (4649858647/5000000000) pt3.2 hd3.1 (by norm_num)) (imul_px (-17445871/10000000000) (17445871/10000000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (978929601/5000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (1011373311/5000000000) := imul_nn (978929601/5000000000) (1011373311/5000000000) hp3 hc3 (by norm_num)
  have hi3 : (1250859597/2500000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (1013119407/2000000000) := imul_nn (1250859597/2500000000) (1013119407/2000000000) hp3 hs3 (by norm_num)
  have hS3 : (8441096553/5000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (17002610763/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (4810318559/5000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (9738557973/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (7692385/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (7776155/16777216) := rpow_mid 4 (by norm_num) rp86 rp87 h1 h2
  have hx4 : (1573557/1048576) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1586507/1048576) := imul_nn (1573557/1048576) (1586507/1048576) hT hL4 (by norm_num)
  have hd4 := dtrig _ (1543/1024) (6475/1048576) (by norm_num) hx4
  have hc4 : (18047861/312500000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (350396017/5000000000) := cos_encl2 _ (1543/1024) (isub (18047861/312500000) (350396017/5000000000) (imul_nn (639155699/10000000000) (639167887/10000000000) pt6.1 hd4.1 (by norm_num)) (imul_px (-61624147/10000000000) (61624147/10000000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (249385379/250000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (1996699841/2000000000) := sin_encl2 _ (1543/1024) (iadd (249385379/250000000) (1996699841/2000000000) (imul_nn (9979362049/10000000000) (2494888079/2500000000) pt6.2 hd4.1 (by norm_num)) (imul_px (-3946889/10000000000) (3946889/10000000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (264799299/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (162406787/5000000000) := imul_nn (264799299/10000000000) (162406787/5000000000) hp4 hc4 (by norm_num)
  have hi4 : (2286873279/5000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (462730153/1000000000) := imul_nn (2286873279/5000000000) (462730153/1000000000) hp4 hs4 (by norm_num)
  have hS4 : (3429398481/2000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (17327424337/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (3548595919/2500000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (14365859503/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (1696247/4194304) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (6870845/16777216) := rpow_mid 5 (by norm_num) rp88 rp89 h1 h2
  have hx5 : (1827115/1048576) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1841877/1048576) := imul_nn (1827115/1048576) (1841877/1048576) hT hL5 (by norm_num)
  have hd5 := dtrig _ (3583/2048) (7381/1048576) (by norm_num) hx5
  have hc5 : (-923462653/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-213542763/1250000000) := cos_encl2 _ (3583/2048) (isub (-923462653/5000000000) (-213542763/1250000000) (imul_py (-888827863/5000000000) (-444402921/2500000000) pt9.1 hd5.1 (by norm_num)) (imul_px (-3463479/500000000) (3463479/500000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (2456992949/2500000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (4926620841/5000000000) := sin_encl2 _ (3583/2048) (iadd (2456992949/2500000000) (4926620841/5000000000) (imul_nn (246012121/250000000) (4920364319/5000000000) pt9.2 hd5.1 (by norm_num)) (imul_nx (-3128261/2500000000) (3128261/2500000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-378189609/5000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-345441123/5000000000) := imul_px (-378189609/5000000000) (-345441123/5000000000) hp5 hc5 (by norm_num)
  have hi5 : (3974596899/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (2017620097/5000000000) := imul_nn (3974596899/10000000000) (2017620097/5000000000) hp5 hs5 (by norm_num)
  have hS5 : (16390613187/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (16636542091/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (726759223/400000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (18401099697/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (765455/2097152) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6209967/16777216) := rpow_mid 6 (by norm_num) rp90 rp91 h1 h2
  have hx6 : (1017103/524288) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (1025265/524288) := imul_nn (1017103/524288) (1025265/524288) hT hL6 (by norm_num)
  have hd6 := dtrig _ (3989/2048) (4081/524288) (by norm_num) hx6
  have hc6 : (-1876653713/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-3608448437/10000000000) := cos_encl2 _ (3989/2048) (isub (-1876653713/5000000000) (-3608448437/10000000000) (imul_py (-460116711/1250000000) (-147232887/400000000) pt12.1 hd6.1 (by norm_num)) (imul_px (-36186869/5000000000) (36186869/5000000000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (463447733/500000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (4663270151/5000000000) := sin_encl2 _ (3989/2048) (iadd (463447733/500000000) (4663270151/5000000000) (imul_nn (9297606643/10000000000) (9297888319/10000000000) pt12.2 hd6.1 (by norm_num)) (imul_nx (-28651983/10000000000) (28651983/10000000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-138926001/1000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-5268297/40000000) := imul_px (-138926001/1000000000) (-5268297/40000000) hp6 hc6 (by norm_num)
  have hi6 : (338314423/1000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (3452152461/10000000000) := imul_nn (338314423/1000000000) (3452152461/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (15001353177/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (15319467841/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (4310424961/2000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (10926626079/5000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (2807515/8388608) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (5701049/16777216) := rpow_mid 7 (by norm_num) rp92 rp93 h1 h2
  have hx7 : (8629/4096) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (8699/4096) := imul_nn (8629/4096) (8699/4096) hT hL7 (by norm_num)
  have hd7 := dtrig _ (1083/512) (35/4096) (by norm_num) hx7
  have hc7 : (-210098781/400000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-2553045377/5000000000) := cos_encl2 _ (1083/512) (isub (-210098781/400000000) (-2553045377/5000000000) (imul_py (-1294843671/2500000000) (-1035837119/2000000000) pt15.1 hd7.1 (by norm_num)) (imul_px (-73094841/10000000000) (73094841/10000000000) pt15.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (8509615169/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (8598442171/10000000000) := sin_encl2 _ (1083/512) (iadd (8509615169/10000000000) (8598442171/10000000000) (imul_nn (4276936261/5000000000) (4277092409/5000000000) pt15.2 hd7.1 (by norm_num)) (imul_nx (-44257353/10000000000) (44257353/10000000000) pt15.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-89241821/500000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-854457997/5000000000) := imul_px (-89241821/500000000) (-854457997/5000000000) hp7 hc7 (by norm_num)
  have hi7 : (569602781/2000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (73045701/250000000) := imul_nn (569602781/2000000000) (73045701/250000000) hp7 hs7 (by norm_num)
  have hS7 : (13216516757/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (13610551847/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (2440013871/1000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (12387540099/5000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have e1 := imul_py (-606094887/1000000000) (-5782226081/10000000000) hM hS7 (by norm_num)
  have e2 := imul_nn (6605193799/2500000000) (27039677373/10000000000) hT hI7 (by norm_num)
  have e3 := icmul (-624692747/500000000) (-5981205979/5000000000) (((7:ℕ)):ℝ) (by positivity) hr7 (by norm_num)
  have hPR : (3932985693/5000000000) ≤ PRe 7 σ t ∧ PRe 7 σ t ≤ (4647519667/5000000000) := iadd (3932985693/5000000000) (4647519667/5000000000) (iadd (10179913163/5000000000) (5314362823/2500000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (286220191/200000000) (1856830169/1250000000) hT hS7 (by norm_num)
  have f2 := imul_py (-11032652901/10000000000) (-2135012137/2000000000) hM hI7 (by norm_num)
  have f3 := icmul (3987219467/2000000000) (511319907/250000000) (((7:ℕ)):ℝ) (by positivity) hi7 (by norm_num)
  have hPI : (906654791/2000000000) ≤ PIm 7 σ t ∧ PIm 7 σ t ≤ (2975598459/5000000000) := isub (906654791/2000000000) (2975598459/5000000000) (isub (4997214047/2000000000) (25887294253/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (3932985693/5000000000)^2 ≤ PRe 7 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (906654791/2000000000)^2 ≤ PIm 7 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 7 σ t (71/128) (9/16) (1397/1280) (5701049/16777216) (3932985693/5000000000) (906654791/2000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp7.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx6 (σ t : ℝ) (h1 : (35/64) ≤ σ) (h2 : σ ≤ (71/128)) (h3 : (1397/1280) ≤ t) (h4 : t ≤ (11/10)) : ZC σ t := by
  refine ⟨8, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (1397/1280) ≤ t ∧ t ≤ (11/10) := ⟨h3, h4⟩
  have hM : (-29/64) ≤ σ - 1 ∧ σ - 1 ≤ (-57/128) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (5711001/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11484027/16777216) := rpow_mid 2 (by norm_num) rp68 rp69 h1 h2
  have hx2 : (198205/262144) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (199875/262144) := imul_nn (198205/262144) (199875/262144) hT hL2 (by norm_num)
  have hd2 := dtrig _ (1555/2048) (835/262144) (by norm_num) hx2
  have hc2 : (3615686309/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (3637632041/5000000000) := cos_encl2 _ (1555/2048) (isub (3615686309/5000000000) (3637632041/5000000000) (imul_nn (7253299951/10000000000) (7253336749/10000000000) pt49.1 hd2.1 (by norm_num)) (imul_px (-21927333/10000000000) (21927333/10000000000) pt49.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (6860835803/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (6907078433/10000000000) := sin_encl2 _ (1555/2048) (iadd (6860835803/10000000000) (6907078433/10000000000) (imul_nn (860492457/1250000000) (344198729/500000000) pt49.2 hd2.1 (by norm_num)) (imul_px (-23103853/10000000000) (23103853/10000000000) pt49.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (1230787523/2500000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (2489964043/5000000000) := imul_nn (1230787523/2500000000) (2489964043/5000000000) hp2 hc2 (by norm_num)
  have hi2 : (4670887009/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (18468377/39062500) := imul_nn (4670887009/10000000000) (18468377/39062500) hp2 hs2 (by norm_num)
  have hS2 : (3730787523/2500000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (7489964043/5000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (4670887009/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (18468377/39062500) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9121507/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4600069/8388608) := rpow_mid 3 (by norm_num) rp70 rp71 h1 h2
  have hx3 : (1256983/1048576) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (1267177/1048576) := imul_nn (1256983/1048576) (1267177/1048576) hT hL3 (by norm_num)
  have hd3 := dtrig _ (2465/2048) (5097/1048576) (by norm_num) hx3
  have hc3 : (3544465727/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (1817622701/5000000000) := cos_encl2 _ (2465/2048) (isub (3544465727/10000000000) (1817622701/5000000000) (imul_nn (1794917179/5000000000) (3589876771/10000000000) pt50.1 hd3.1 (by norm_num)) (imul_px (-45368631/10000000000) (45368631/10000000000) pt50.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (4657931387/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (9350872947/10000000000) := sin_encl2 _ (2465/2048) (iadd (4657931387/5000000000) (9350872947/10000000000) (imul_nn (9333312727/10000000000) (4666711497/5000000000) pt50.2 hd3.1 (by norm_num)) (imul_px (-17449953/10000000000) (17449953/10000000000) pt50.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (963534979/5000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (996731501/5000000000) := imul_nn (963534979/5000000000) (996731501/5000000000) hp3 hc3 (by norm_num)
  have hi3 : (1012977451/2000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (5127747151/10000000000) := imul_nn (1012977451/2000000000) (5127747151/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (337004401/200000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (1060836943/625000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (1216971783/1250000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (9855651663/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (3888075/8388608) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (7860831/16777216) := rpow_mid 4 (by norm_num) rp72 rp73 h1 h2
  have hx4 : (793253/524288) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (799579/524288) := imul_nn (793253/524288) (799579/524288) hT hL4 (by norm_num)
  have hd4 := dtrig _ (3111/2048) (3163/524288) (by norm_num) hx4
  have hc4 : (457044507/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (288775623/5000000000) := cos_encl2 _ (3111/2048) (isub (457044507/10000000000) (288775623/5000000000) (imul_nn (517293169/10000000000) (64662823/1250000000) pt51.1 hd4.1 (by norm_num)) (imul_px (-30124331/5000000000) (30124331/5000000000) pt51.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (9983308341/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (9989731797/10000000000) := sin_encl2 _ (3111/2048) (iadd (9983308341/10000000000) (9989731797/10000000000) (imul_nn (9986429199/10000000000) (9986610939/10000000000) pt51.2 hd4.1 (by norm_num)) (imul_px (-1560429/5000000000) (1560429/5000000000) pt51.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (211837687/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (270607039/10000000000) := imul_nn (211837687/10000000000) (270607039/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (4627210089/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (468060931/1000000000) := imul_nn (4627210089/10000000000) (468060931/1000000000) hp4 hs4 (by norm_num)
  have hS4 : (17062057737/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (17243998127/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (14362984353/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (14536260973/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (858855/2097152) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3478891/8388608) := rpow_mid 5 (by norm_num) rp74 rp75 h1 h2
  have hx5 : (460469/262144) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (464203/262144) := imul_nn (460469/262144) (464203/262144) hT hL5 (by norm_num)
  have hd5 := dtrig _ (903/512) (1867/262144) (by norm_num) hx5
  have hc5 : (-993359437/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-1846870727/10000000000) := cos_encl2 _ (903/512) (isub (-993359437/5000000000) (-1846870727/10000000000) (imul_py (-479204777/2500000000) (-1916770493/10000000000) pt52.1 hd5.1 (by norm_num)) (imul_px (-34949883/5000000000) (34949883/5000000000) pt52.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (9800670453/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (9828222693/10000000000) := sin_encl2 _ (903/512) (iadd (9800670453/10000000000) (9828222693/10000000000) (imul_nn (1962864423/2000000000) (9814571031/10000000000) pt52.2 hd5.1 (by norm_num)) (imul_nx (-6825831/5000000000) (6825831/5000000000) pt52.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-6436909/78125000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-378178157/5000000000) := imul_px (-6436909/78125000) (-378178157/5000000000) hp5 hc5 (by norm_num)
  have hi5 : (125428361/312500000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (4075922427/10000000000) := imul_nn (125428361/312500000) (4075922427/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (3247626677/2000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (16487641813/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (3675338381/2000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (93060917/50000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (3104981/8388608) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (3148753/8388608) := rpow_mid 6 (by norm_num) rp76 rp77 h1 h2
  have hx6 : (2050529/1048576) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (2066975/1048576) := imul_nn (2050529/1048576) (2066975/1048576) hT hL6 (by norm_num)
  have hd6 := dtrig _ (4021/2048) (8223/1048576) (by norm_num) hx6
  have hc6 : (-1949106339/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-1876592799/5000000000) := cos_encl2 _ (4021/2048) (isub (-1949106339/5000000000) (-1876592799/5000000000) (imul_py (-1912878979/5000000000) (-1912820159/5000000000) pt53.1 hd6.1 (by norm_num)) (imul_px (-226421/31250000) (226421/31250000) pt53.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (230223879/250000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (9269242937/10000000000) := sin_encl2 _ (4021/2048) (iadd (230223879/250000000) (9269242937/10000000000) (imul_nn (9238956999/10000000000) (4619620549/5000000000) pt53.2 hd6.1 (by norm_num)) (imul_nx (-30001839/10000000000) (30001839/10000000000) pt53.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-731617741/5000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-1389213797/10000000000) := imul_px (-731617741/5000000000) (-1389213797/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (3408626413/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (1739654333/5000000000) := imul_nn (3408626413/10000000000) (1739654333/5000000000) hp6 hs6 (by norm_num)
  have hS6 : (14774897903/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (943651751/625000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (10892659159/5000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (11045746033/5000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (1425261/4194304) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (5788381/16777216) := rpow_mid 7 (by norm_num) rp78 rp79 h1 h2
  have hx7 : (2226943/1048576) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (2244865/1048576) := imul_nn (2226943/1048576) (2244865/1048576) hT hL7 (by norm_num)
  have hd7 := dtrig _ (4367/2048) (8961/1048576) (by norm_num) hx7
  have hc7 : (-2698568421/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-105045411/200000000) := cos_encl2 _ (4367/2048) (isub (-2698568421/5000000000) (-105045411/200000000) (imul_py (-5324800917/10000000000) (-212984259/400000000) pt54.1 hd7.1 (by norm_num)) (imul_px (-2893437/400000000) (2893437/400000000) pt54.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (8418611099/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (8509930359/10000000000) := sin_encl2 _ (4367/2048) (iadd (8418611099/10000000000) (8509930359/10000000000) (imul_nn (1692823237/2000000000) (8464425273/10000000000) pt54.2 hd7.1 (by norm_num)) (imul_nx (-22752543/5000000000) (22752543/5000000000) pt54.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-931044947/5000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-44619181/250000000) := imul_px (-931044947/5000000000) (-44619181/250000000) hp7 hc7 (by norm_num)
  have hi7 : (1430358657/5000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (2936048461/10000000000) := imul_nn (1430358657/5000000000) (2936048461/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (12912808009/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (1664207597/1250000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (1540377227/625000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (25027540527/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5294037/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (5380749/16777216) := rpow_mid 8 (by norm_num) rp80 rp81 h1 h2
  have hx8 : (1189743/524288) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (1199249/524288) := imul_nn (1189743/524288) (1199249/524288) hT hL8 (by norm_num)
  have hd8 := dtrig _ (2333/1024) (4753/524288) (by norm_num) hx8
  have hc8 : (-1642109243/2500000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-803797143/1250000000) := cos_encl2 _ (2333/1024) (isub (-1642109243/2500000000) (-803797143/1250000000) (imul_py (-6499540601/10000000000) (-1299854703/2000000000) pt55.1 hd8.1 (by norm_num)) (imul_px (-68896371/10000000000) (68896371/10000000000) pt55.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8 : (7540500281/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (7658657413/10000000000) := sin_encl2 _ (2333/1024) (iadd (7540500281/10000000000) (7658657413/10000000000) (imul_nn (7599422699/10000000000) (1519946999/2000000000) pt55.2 hd8.1 (by norm_num)) (imul_nx (-29461209/5000000000) (29461209/5000000000) pt55.1 hd8.2 (by norm_num)) (by norm_num))
  have hr8 : (-2106613557/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-202910033/1000000000) := imul_px (-2106613557/10000000000) (-202910033/1000000000) hp8 hc8 (by norm_num)
  have hi8 : (297424849/1250000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (614066619/2500000000) := imul_nn (297424849/1250000000) (614066619/2500000000) hp8 hs8 (by norm_num)
  have hS8 : (2701548613/2500000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (5642280223/5000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (3378179303/1250000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (27483807003/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have e1 := imul_py (-5113316453/10000000000) (-2406066733/5000000000) hM hS8 (by norm_num)
  have e2 := imul_nn (29495728039/10000000000) (3779023463/1250000000) hT hI8 (by norm_num)
  have e3 := icmul (-2106613557/1250000000) (-202910033/125000000) (((8:ℕ)):ℝ) (by positivity) hr8 (by norm_num)
  have hPR : (752950313/1000000000) ≤ PRe 8 σ t ∧ PRe 8 σ t ≤ (4593625799/5000000000) := iadd (752950313/1000000000) (4593625799/5000000000) (iadd (12191205793/5000000000) (12710027119/5000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (11793948163/10000000000) (12413016491/10000000000) hT hS8 (by norm_num)
  have f2 := imul_py (-12453600049/10000000000) (-6017381883/5000000000) hM hI8 (by norm_num)
  have f3 := icmul (297424849/156250000) (614066619/312500000) (((8:ℕ)):ℝ) (by positivity) hi8 (by norm_num)
  have hPI : (4178580121/10000000000) ≤ PIm 8 σ t ∧ PIm 8 σ t ≤ (1457856551/2500000000) := isub (4178580121/10000000000) (1457856551/2500000000) (isub (23828711929/10000000000) (1243330827/500000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (752950313/1000000000)^2 ≤ PRe 8 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (4178580121/10000000000)^2 ≤ PIm 8 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 8 σ t (35/64) (71/128) (11/10) (5380749/16777216) (752950313/1000000000) (4178580121/10000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp8.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx7 (σ t : ℝ) (h1 : (71/128) ≤ σ) (h2 : σ ≤ (9/16)) (h3 : (1397/1280) ≤ t) (h4 : t ≤ (11/10)) : ZC σ t := by
  refine ⟨7, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (1397/1280) ≤ t ∧ t ≤ (11/10) := ⟨h3, h4⟩
  have hM : (-57/128) ≤ σ - 1 ∧ σ - 1 ≤ (-7/16) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2840079/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11422007/16777216) := rpow_mid 2 (by norm_num) rp82 rp83 h1 h2
  have hx2 : (198205/262144) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (199875/262144) := imul_nn (198205/262144) (199875/262144) hT hL2 (by norm_num)
  have hd2 := dtrig _ (1555/2048) (835/262144) (by norm_num) hx2
  have hc2 : (3615686309/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (3637632041/5000000000) := cos_encl2 _ (1555/2048) (isub (3615686309/5000000000) (3637632041/5000000000) (imul_nn (7253299951/10000000000) (7253336749/10000000000) pt49.1 hd2.1 (by norm_num)) (imul_px (-21927333/10000000000) (21927333/10000000000) pt49.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (6860835803/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (6907078433/10000000000) := sin_encl2 _ (1555/2048) (iadd (6860835803/10000000000) (6907078433/10000000000) (imul_nn (860492457/1250000000) (344198729/500000000) pt49.2 hd2.1 (by norm_num)) (imul_px (-23103853/10000000000) (23103853/10000000000) pt49.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (4896561983/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (2476516881/5000000000) := imul_nn (4896561983/10000000000) (2476516881/5000000000) hp2 hc2 (by norm_num)
  have hi2 : (4645661279/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (4702371253/10000000000) := imul_nn (4645661279/10000000000) (4702371253/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (14896561983/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (7476516881/5000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (4645661279/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (4702371253/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9043553/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (1140189/2097152) := rpow_mid 3 (by norm_num) rp84 rp85 h1 h2
  have hx3 : (1256983/1048576) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (1267177/1048576) := imul_nn (1256983/1048576) (1267177/1048576) hT hL3 (by norm_num)
  have hd3 := dtrig _ (2465/2048) (5097/1048576) (by norm_num) hx3
  have hc3 : (3544465727/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (1817622701/5000000000) := cos_encl2 _ (2465/2048) (isub (3544465727/10000000000) (1817622701/5000000000) (imul_nn (1794917179/5000000000) (3589876771/10000000000) pt50.1 hd3.1 (by norm_num)) (imul_px (-45368631/10000000000) (45368631/10000000000) pt50.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (4657931387/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (9350872947/10000000000) := sin_encl2 _ (2465/2048) (iadd (4657931387/5000000000) (9350872947/10000000000) (imul_nn (9333312727/10000000000) (4666711497/5000000000) pt50.2 hd3.1 (by norm_num)) (imul_px (-17449953/10000000000) (17449953/10000000000) pt50.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (23882511/125000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (494106629/2500000000) := imul_nn (23882511/125000000) (494106629/2500000000) hp3 hc3 (by norm_num)
  have hi3 : (62770023/125000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (127098113/250000000) := imul_nn (62770023/125000000) (127098113/250000000) hp3 hs3 (by norm_num)
  have hS3 : (16807162863/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (8464730139/5000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (9667263119/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (9786295773/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (7692385/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (7776155/16777216) := rpow_mid 4 (by norm_num) rp86 rp87 h1 h2
  have hx4 : (793253/524288) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (799579/524288) := imul_nn (793253/524288) (799579/524288) hT hL4 (by norm_num)
  have hd4 := dtrig _ (3111/2048) (3163/524288) (by norm_num) hx4
  have hc4 : (457044507/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (288775623/5000000000) := cos_encl2 _ (3111/2048) (isub (457044507/10000000000) (288775623/5000000000) (imul_nn (517293169/10000000000) (64662823/1250000000) pt51.1 hd4.1 (by norm_num)) (imul_px (-30124331/5000000000) (30124331/5000000000) pt51.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (9983308341/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (9989731797/10000000000) := sin_encl2 _ (3111/2048) (iadd (9983308341/10000000000) (9989731797/10000000000) (imul_nn (9986429199/10000000000) (9986610939/10000000000) pt51.2 hd4.1 (by norm_num)) (imul_px (-1560429/5000000000) (1560429/5000000000) pt51.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (209555763/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (26769209/1000000000) := imul_nn (209555763/10000000000) (26769209/1000000000) hp4 hc4 (by norm_num)
  have hi4 : (4577365597/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (926038061/2000000000) := imul_nn (4577365597/10000000000) (926038061/2000000000) hp4 hs4 (by norm_num)
  have hS4 : (8508359313/5000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (1074822023/625000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (3561157179/2500000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (7208243039/5000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (1696247/4194304) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (6870845/16777216) := rpow_mid 5 (by norm_num) rp88 rp89 h1 h2
  have hx5 : (460469/262144) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (464203/262144) := imul_nn (460469/262144) (464203/262144) hT hL5 (by norm_num)
  have hd5 := dtrig _ (903/512) (1867/262144) (by norm_num) hx5
  have hc5 : (-993359437/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-1846870727/10000000000) := cos_encl2 _ (903/512) (isub (-993359437/5000000000) (-1846870727/10000000000) (imul_py (-479204777/2500000000) (-1916770493/10000000000) pt52.1 hd5.1 (by norm_num)) (imul_px (-34949883/5000000000) (34949883/5000000000) pt52.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (9800670453/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (9828222693/10000000000) := sin_encl2 _ (903/512) (iadd (9800670453/10000000000) (9828222693/10000000000) (imul_nn (1962864423/2000000000) (9814571031/10000000000) pt52.2 hd5.1 (by norm_num)) (imul_nx (-6825831/5000000000) (6825831/5000000000) pt52.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-32545179/400000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-186726387/2500000000) := imul_px (-32545179/400000000) (-186726387/2500000000) hp5 hc5 (by norm_num)
  have hi5 : (1981777889/5000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (4024994061/10000000000) := imul_nn (1981777889/5000000000) (4024994061/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (16203089151/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (822512341/500000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (9104092247/5000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (18441480139/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (765455/2097152) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6209967/16777216) := rpow_mid 6 (by norm_num) rp90 rp91 h1 h2
  have hx6 : (2050529/1048576) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (2066975/1048576) := imul_nn (2050529/1048576) (2066975/1048576) hT hL6 (by norm_num)
  have hd6 := dtrig _ (4021/2048) (8223/1048576) (by norm_num) hx6
  have hc6 : (-1949106339/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-1876592799/5000000000) := cos_encl2 _ (4021/2048) (isub (-1949106339/5000000000) (-1876592799/5000000000) (imul_py (-1912878979/5000000000) (-1912820159/5000000000) pt53.1 hd6.1 (by norm_num)) (imul_px (-226421/31250000) (226421/31250000) pt53.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (230223879/250000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (9269242937/10000000000) := sin_encl2 _ (4021/2048) (iadd (230223879/250000000) (9269242937/10000000000) (imul_nn (9238956999/10000000000) (4619620549/5000000000) pt53.2 hd6.1 (by norm_num)) (imul_nx (-30001839/10000000000) (30001839/10000000000) pt53.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-1442895657/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-273980587/2000000000) := imul_px (-1442895657/10000000000) (-273980587/2000000000) hp6 hc6 (by norm_num)
  have hi6 : (3361244569/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (13723777/40000000) := imul_nn (3361244569/10000000000) (13723777/40000000) hp6 hs6 (by norm_num)
  have hS6 : (7380096747/5000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (3016068777/2000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (21569429063/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (21872424389/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (2807515/8388608) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (5701049/16777216) := rpow_mid 7 (by norm_num) rp92 rp93 h1 h2
  have hx7 : (2226943/1048576) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (2244865/1048576) := imul_nn (2226943/1048576) (2244865/1048576) hT hL7 (by norm_num)
  have hd7 := dtrig _ (4367/2048) (8961/1048576) (by norm_num) hx7
  have hc7 : (-2698568421/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-105045411/200000000) := cos_encl2 _ (4367/2048) (isub (-2698568421/5000000000) (-105045411/200000000) (imul_py (-5324800917/10000000000) (-212984259/400000000) pt54.1 hd7.1 (by norm_num)) (imul_px (-2893437/400000000) (2893437/400000000) pt54.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (8418611099/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (8509930359/10000000000) := sin_encl2 _ (4367/2048) (iadd (8418611099/10000000000) (8509930359/10000000000) (imul_nn (1692823237/2000000000) (8464425273/10000000000) pt54.2 hd7.1 (by norm_num)) (imul_nx (-22752543/5000000000) (22752543/5000000000) pt54.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-458498919/2500000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-1757839721/10000000000) := imul_px (-458498919/2500000000) (-1757839721/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (2817556493/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (289175093/1000000000) := imul_nn (2817556493/10000000000) (289175093/1000000000) hp7 hs7 (by norm_num)
  have hS7 : (6463098909/5000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (3330626041/2500000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (6096746389/2500000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (24764175319/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have e1 := imul_py (-1483169409/2500000000) (-1131042309/2000000000) hM hS7 (by norm_num)
  have e2 := imul_nn (13308054227/5000000000) (27240592851/10000000000) hT hI7 (by norm_num)
  have e3 := icmul (-3209492433/2500000000) (-12304878047/10000000000) (((7:ℕ)):ℝ) (by positivity) hr7 (by norm_num)
  have hPR : (3922730543/5000000000) ≤ PRe 7 σ t ∧ PRe 7 σ t ≤ (9280503259/10000000000) := iadd (3922730543/5000000000) (9280503259/10000000000) (iadd (10341715409/5000000000) (10792690653/5000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (14107733087/10000000000) (14654754581/10000000000) hT hS7 (by norm_num)
  have f2 := imul_py (-5513898411/5000000000) (-533465309/500000000) hM hI7 (by norm_num)
  have f3 := icmul (19722895451/10000000000) (2024225651/1000000000) (((7:ℕ)):ℝ) (by positivity) hi7 (by norm_num)
  have hPI : (4534782757/10000000000) ≤ PIm 7 σ t ∧ PIm 7 σ t ≤ (372478497/625000000) := isub (4534782757/10000000000) (372478497/625000000) (isub (24777039267/10000000000) (25682551403/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (3922730543/5000000000)^2 ≤ PRe 7 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (4534782757/10000000000)^2 ≤ PIm 7 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 7 σ t (71/128) (9/16) (11/10) (5701049/16777216) (3922730543/5000000000) (4534782757/10000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp7.2 hdR hdI (by norm_num)

theorem cover (σ t : ℝ) (h1 : (17/32) ≤ σ) (h2 : σ ≤ (9/16)) (h3 : (693/640) ≤ t) (h4 : t ≤ (11/10)) : ZC σ t := by
  rcases le_total σ (35/64) with g1 | g1
  · 
    rcases le_total t (1397/1280) with g2 | g2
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
    rcases le_total t (1397/1280) with g5 | g5
    · 
      rcases le_total σ (71/128) with g6 | g6
      · 
        exact bx4 σ t g1 g6 h3 g5
      · 
        exact bx5 σ t g6 h2 h3 g5
    · 
      rcases le_total σ (71/128) with g7 | g7
      · 
        exact bx6 σ t g1 g7 g5 h4
      · 
        exact bx7 σ t g7 h2 g5 h4

theorem zeta_ne_zero_rect (s : ℂ) : (17/32) ≤ s.re → s.re ≤ (9/16) → (693/640) ≤ |s.im| → |s.im| ≤ (11/10) → riemannZeta s ≠ 0 := by
  intro h1 h2 h0 h3
  exact zeta_of_ZC s (by linarith) (by linarith) (cover s.re |s.im| h1 h2 h0 h3)

end RB_T110_c42
end EM

#print axioms EM.RB_T110_c42.zeta_ne_zero_rect
