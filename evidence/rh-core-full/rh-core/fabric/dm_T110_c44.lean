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

namespace RB_T110_c44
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

theorem pt0 : ((1474643461/2000000000) ≤ Real.cos (1519/2048) ∧ Real.cos (1519/2048) ≤ (3686608653/5000000000)) ∧ ((6755417571/10000000000) ≤ Real.sin (1519/2048) ∧ Real.sin (1519/2048) ≤ (1688854393/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp1 : (11237943/16777216) ≤ (((2:ℕ)):ℝ)^(-((37/64):ℝ)) :=
  rpow_lo 2 (by norm_num) (37/64) 37 64 (11237943/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp2 : (((2:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (11360321/16777216) :=
  rpow_hi 2 (by norm_num) (9/16) 36 64 (11360321/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt3 : ((3852727377/10000000000) ≤ Real.cos (2407/2048) ∧ Real.cos (2407/2048) ≤ (1926363689/5000000000)) ∧ ((9228027511/10000000000) ≤ Real.sin (2407/2048) ∧ Real.sin (2407/2048) ≤ (1153503439/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp4 : (8889637/16777216) ≤ (((3:ℕ)):ℝ)^(-((37/64):ℝ)) :=
  rpow_lo 3 (by norm_num) (37/64) 37 64 (8889637/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp5 : (((3:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (4521779/8388608) :=
  rpow_hi 3 (by norm_num) (9/16) 36 64 (4521779/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt6 : ((174573337/2000000000) ≤ Real.cos (1519/1024) ∧ Real.cos (1519/1024) ≤ (436433343/5000000000)) ∧ ((2490458087/2500000000) ≤ Real.sin (1519/1024) ∧ Real.sin (1519/1024) ≤ (9961832349/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp7 : (7527553/16777216) ≤ (((4:ℕ)):ℝ)^(-((37/64):ℝ)) :=
  rpow_lo 4 (by norm_num) (37/64) 37 64 (7527553/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp8 : (((4:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (3846195/8388608) :=
  rpow_hi 4 (by norm_num) (9/16) 36 64 (3846195/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt9 : ((-753971157/5000000000) ≤ Real.cos (3527/2048) ∧ Real.cos (3527/2048) ≤ (-1507942313/10000000000)) ∧ ((4942825861/5000000000) ≤ Real.sin (3527/2048) ∧ Real.sin (3527/2048) ≤ (9885651723/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp10 : (6616491/16777216) ≤ (((5:ℕ)):ℝ)^(-((37/64):ℝ)) :=
  rpow_lo 5 (by norm_num) (37/64) 37 64 (6616491/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp11 : (((5:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (6784993/16777216) :=
  rpow_hi 5 (by norm_num) (9/16) 36 64 (6784993/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt12 : ((-13254759/39062500) ≤ Real.cos (1963/1024) ∧ Real.cos (1963/1024) ≤ (-3393218303/10000000000)) ∧ ((2351675859/2500000000) ≤ Real.sin (1963/1024) ∧ Real.sin (1963/1024) ≤ (9406703437/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp13 : (2977289/8388608) ≤ (((6:ℕ)):ℝ)^(-((37/64):ℝ)) :=
  rpow_lo 6 (by norm_num) (37/64) 37 64 (2977289/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp14 : (((6:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (6123645/16777216) :=
  rpow_hi 6 (by norm_num) (9/16) 36 64 (6123645/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt15 : ((7333508437/10000000000) ≤ Real.cos (1531/2048) ∧ Real.cos (1531/2048) ≤ (3666754219/5000000000)) ∧ ((1359700761/2000000000) ≤ Real.sin (1531/2048) ∧ Real.sin (1531/2048) ≤ (3399251903/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt16 : ((3762427643/10000000000) ≤ Real.cos (2427/2048) ∧ Real.cos (2427/2048) ≤ (940606911/2500000000)) ∧ ((9265211181/10000000000) ≤ Real.sin (2427/2048) ∧ Real.sin (2427/2048) ≤ (4632605591/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt17 : ((1890173/25000000) ≤ Real.cos (1531/1024) ∧ Real.cos (1531/1024) ≤ (756069201/10000000000)) ∧ ((2492844251/2500000000) ≤ Real.sin (1531/1024) ∧ Real.sin (1531/1024) ≤ (1994275401/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt18 : ((-205369071/1250000000) ≤ Real.cos (3555/2048) ∧ Real.cos (3555/2048) ≤ (-1642952567/10000000000)) ∧ ((4932056033/5000000000) ≤ Real.sin (3555/2048) ∧ Real.sin (3555/2048) ≤ (9864112067/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt19 : ((-3539777861/10000000000) ≤ Real.cos (1979/1024) ∧ Real.cos (1979/1024) ≤ (-176988893/500000000)) ∧ ((4676269151/5000000000) ≤ Real.sin (1979/1024) ∧ Real.sin (1979/1024) ≤ (9352538303/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt20 : ((-5036654641/10000000000) ≤ Real.cos (2149/1024) ∧ Real.cos (2149/1024) ≤ (-62958183/125000000)) ∧ ((8638987789/10000000000) ≤ Real.sin (2149/1024) ∧ Real.sin (2149/1024) ≤ (863898779/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp21 : (5446875/16777216) ≤ (((7:ℕ)):ℝ)^(-((37/64):ℝ)) :=
  rpow_lo 7 (by norm_num) (37/64) 37 64 (5446875/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp22 : (((7:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (5615035/16777216) :=
  rpow_hi 7 (by norm_num) (9/16) 36 64 (5615035/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt23 : ((1838348607/2500000000) ≤ Real.cos (1525/2048) ∧ Real.cos (1525/2048) ≤ (7353394429/10000000000)) ∧ ((1694247443/2500000000) ≤ Real.sin (1525/2048) ∧ Real.sin (1525/2048) ≤ (6776989773/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp24 : (1389611/2097152) ≤ (((2:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 2 (by norm_num) (19/32) 38 64 (1389611/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp25 : (((2:ℕ)):ℝ)^(-((37/64):ℝ)) ≤ (2809487/4194304) :=
  rpow_hi 2 (by norm_num) (37/64) 37 64 (2809487/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt26 : ((38076229/100000000) ≤ Real.cos (2417/2048) ∧ Real.cos (2417/2048) ≤ (3807622901/10000000000)) ∧ ((369869183/400000000) ≤ Real.sin (2417/2048) ∧ Real.sin (2417/2048) ≤ (1155841197/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp27 : (4369171/8388608) ≤ (((3:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 3 (by norm_num) (19/32) 38 64 (4369171/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp28 : (((3:ℕ)):ℝ)^(-((37/64):ℝ)) ≤ (4444821/8388608) :=
  rpow_hi 3 (by norm_num) (37/64) 37 64 (4444821/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt29 : ((203620481/2500000000) ≤ Real.cos (1525/1024) ∧ Real.cos (1525/1024) ≤ (32579277/400000000)) ∧ ((9966775767/10000000000) ≤ Real.sin (1525/1024) ∧ Real.sin (1525/1024) ≤ (1245846971/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp30 : (7366253/16777216) ≤ (((4:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 4 (by norm_num) (19/32) 38 64 (7366253/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp31 : (((4:ℕ)):ℝ)^(-((37/64):ℝ)) ≤ (3763779/8388608) :=
  rpow_hi 4 (by norm_num) (37/64) 37 64 (3763779/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt32 : ((-393871063/2500000000) ≤ Real.cos (3541/2048) ∧ Real.cos (3541/2048) ≤ (-1575484251/10000000000)) ∧ ((79000901/80000000) ≤ Real.sin (3541/2048) ∧ Real.sin (3541/2048) ≤ (4937556313/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp33 : (6452177/16777216) ≤ (((5:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 5 (by norm_num) (19/32) 38 64 (6452177/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp34 : (((5:ℕ)):ℝ)^(-((37/64):ℝ)) ≤ (413531/1048576) :=
  rpow_hi 5 (by norm_num) (37/64) 37 64 (413531/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt35 : ((-1733301937/5000000000) ≤ Real.cos (1971/1024) ∧ Real.cos (1971/1024) ≤ (-3466603873/10000000000)) ∧ ((117248839/125000000) ≤ Real.sin (1971/1024) ∧ Real.sin (1971/1024) ≤ (9379907121/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp36 : (5790185/16777216) ≤ (((6:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 6 (by norm_num) (19/32) 38 64 (5790185/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp37 : (((6:ℕ)):ℝ)^(-((37/64):ℝ)) ≤ (5954583/16777216) :=
  rpow_hi 6 (by norm_num) (37/64) 37 64 (5954583/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt38 : ((3646773897/5000000000) ≤ Real.cos (1543/2048) ∧ Real.cos (1543/2048) ≤ (1458709559/2000000000)) ∧ ((855169579/1250000000) ≤ Real.sin (1543/2048) ∧ Real.sin (1543/2048) ≤ (6841356633/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt39 : ((3676310413/10000000000) ≤ Real.cos (1223/1024) ∧ Real.cos (1223/1024) ≤ (1838155207/5000000000)) ∧ ((9299717293/10000000000) ≤ Real.sin (1223/1024) ∧ Real.sin (1223/1024) ≤ (4649858647/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt40 : ((319583943/5000000000) ≤ Real.cos (1543/1024) ∧ Real.cos (1543/1024) ≤ (639167887/10000000000)) ∧ ((1995910463/2000000000) ≤ Real.sin (1543/1024) ∧ Real.sin (1543/1024) ≤ (2494888079/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt41 : ((-888827863/5000000000) ≤ Real.cos (3583/2048) ∧ Real.cos (3583/2048) ≤ (-71106229/400000000)) ∧ ((9840728637/10000000000) ≤ Real.sin (3583/2048) ∧ Real.sin (3583/2048) ≤ (4920364319/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt42 : ((-460116711/1250000000) ≤ Real.cos (3989/2048) ∧ Real.cos (3989/2048) ≤ (-3680933687/10000000000)) ∧ ((4648944159/5000000000) ≤ Real.sin (3989/2048) ∧ Real.sin (3989/2048) ≤ (9297888319/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt43 : ((-1294843671/2500000000) ≤ Real.cos (1083/512) ∧ Real.cos (1083/512) ≤ (-5179374683/10000000000)) ∧ ((8554184817/10000000000) ≤ Real.sin (1083/512) ∧ Real.sin (1083/512) ≤ (4277092409/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt44 : ((1813334187/2500000000) ≤ Real.cos (1555/2048) ∧ Real.cos (1555/2048) ≤ (7253336749/10000000000)) ∧ ((6883974579/10000000000) ≤ Real.sin (1555/2048) ∧ Real.sin (1555/2048) ≤ (344198729/500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt45 : ((358987677/1000000000) ≤ Real.cos (2465/2048) ∧ Real.cos (2465/2048) ≤ (3589876771/10000000000)) ∧ ((9333422993/10000000000) ≤ Real.sin (2465/2048) ∧ Real.sin (2465/2048) ≤ (4666711497/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt46 : ((517302583/10000000000) ≤ Real.cos (3111/2048) ∧ Real.cos (3111/2048) ≤ (64662823/1250000000)) ∧ ((4993305469/5000000000) ≤ Real.sin (3111/2048) ∧ Real.sin (3111/2048) ≤ (9986610939/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt47 : ((-479204777/2500000000) ≤ Real.cos (903/512) ∧ Real.cos (903/512) ≤ (-1916819107/10000000000)) ∧ ((981457103/1000000000) ≤ Real.sin (903/512) ∧ Real.sin (903/512) ≤ (9814571031/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt48 : ((-1912878979/5000000000) ≤ Real.cos (4021/2048) ∧ Real.cos (4021/2048) ≤ (-3825757957/10000000000)) ∧ ((9239241097/10000000000) ≤ Real.sin (4021/2048) ∧ Real.sin (4021/2048) ≤ (4619620549/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt49 : ((-5324800917/10000000000) ≤ Real.cos (4367/2048) ∧ Real.cos (4367/2048) ≤ (-1331200229/2500000000)) ∧ ((1058053159/1250000000) ≤ Real.sin (4367/2048) ∧ Real.sin (4367/2048) ≤ (8464425273/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt50 : ((-6499540601/10000000000) ≤ Real.cos (2333/1024) ∧ Real.cos (2333/1024) ≤ (-32497703/50000000)) ∧ ((3799867497/5000000000) ≤ Real.sin (2333/1024) ∧ Real.sin (2333/1024) ≤ (1519946999/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp51 : (157569/524288) ≤ (((8:ℕ)):ℝ)^(-((37/64):ℝ)) :=
  rpow_lo 8 (by norm_num) (37/64) 37 64 (157569/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp52 : (((8:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (1302183/4194304) :=
  rpow_hi 8 (by norm_num) (9/16) 36 64 (1302183/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt53 : ((1454694697/2000000000) ≤ Real.cos (1549/2048) ∧ Real.cos (1549/2048) ≤ (3636736743/5000000000)) ∧ ((6862695057/10000000000) ≤ Real.sin (1549/2048) ∧ Real.sin (1549/2048) ≤ (3431347529/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt54 : ((3630857993/10000000000) ≤ Real.cos (307/256) ∧ Real.cos (307/256) ≤ (1815428997/5000000000)) ∧ ((1863511419/2000000000) ≤ Real.sin (307/256) ∧ Real.sin (307/256) ≤ (1164694637/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt55 : ((575808667/10000000000) ≤ Real.cos (3099/2048) ∧ Real.cos (3099/2048) ≤ (143952167/2500000000)) ∧ ((4991704227/5000000000) ≤ Real.sin (3099/2048) ∧ Real.sin (3099/2048) ≤ (1996681691/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt56 : ((-1844884273/10000000000) ≤ Real.cos (3597/2048) ∧ Real.cos (3597/2048) ≤ (-115305267/625000000)) ∧ ((9828346861/10000000000) ≤ Real.sin (3597/2048) ∧ Real.sin (3597/2048) ≤ (4914173431/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt57 : ((-3753460369/10000000000) ≤ Real.cos (4005/2048) ∧ Real.cos (4005/2048) ≤ (-234591273/625000000)) ∧ ((9268847569/10000000000) ≤ Real.sin (4005/2048) ∧ Real.sin (4005/2048) ≤ (926884757/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt58 : ((-5250201849/10000000000) ≤ Real.cos (4349/2048) ∧ Real.cos (4349/2048) ≤ (-656275231/1250000000)) ∧ ((8510897751/10000000000) ≤ Real.sin (4349/2048) ∧ Real.sin (4349/2048) ≤ (1063862219/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp59 : (1320939/4194304) ≤ (((7:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 7 (by norm_num) (19/32) 38 64 (1320939/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp60 : (((7:ℕ)):ℝ)^(-((37/64):ℝ)) ≤ (170215/524288) :=
  rpow_hi 7 (by norm_num) (37/64) 37 64 (170215/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt61 : ((-6432495879/10000000000) ≤ Real.cos (581/256) ∧ Real.cos (581/256) ≤ (-3216247939/5000000000)) ∧ ((3828282799/5000000000) ≤ Real.sin (581/256) ∧ Real.sin (581/256) ≤ (7656565599/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp62 : (4881013/16777216) ≤ (((8:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 8 (by norm_num) (19/32) 38 64 (4881013/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp63 : (((8:ℕ)):ℝ)^(-((37/64):ℝ)) ≤ (5042213/16777216) :=
  rpow_hi 8 (by norm_num) (37/64) 37 64 (5042213/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp64 : (10997137/16777216) ≤ (((2:ℕ)):ℝ)^(-((39/64):ℝ)) :=
  rpow_lo 2 (by norm_num) (39/64) 39 64 (10997137/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp65 : (((2:ℕ)):ℝ)^(-((19/32):ℝ)) ≤ (11116893/16777216) :=
  rpow_hi 2 (by norm_num) (19/32) 38 64 (11116893/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp66 : (8589621/16777216) ≤ (((3:ℕ)):ℝ)^(-((39/64):ℝ)) :=
  rpow_lo 3 (by norm_num) (39/64) 39 64 (8589621/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp67 : (((3:ℕ)):ℝ)^(-((19/32):ℝ)) ≤ (8738347/16777216) :=
  rpow_hi 3 (by norm_num) (19/32) 38 64 (8738347/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp68 : (7208409/16777216) ≤ (((4:ℕ)):ℝ)^(-((39/64):ℝ)) :=
  rpow_lo 4 (by norm_num) (39/64) 39 64 (7208409/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp69 : (((4:ℕ)):ℝ)^(-((19/32):ℝ)) ≤ (3683129/8388608) :=
  rpow_hi 4 (by norm_num) (19/32) 38 64 (3683129/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp70 : (786493/2097152) ≤ (((5:ℕ)):ℝ)^(-((39/64):ℝ)) :=
  rpow_lo 5 (by norm_num) (39/64) 39 64 (786493/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp71 : (((5:ℕ)):ℝ)^(-((19/32):ℝ)) ≤ (3226091/8388608) :=
  rpow_hi 5 (by norm_num) (19/32) 38 64 (3226091/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp72 : (2719669/4194304) ≤ (((2:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 2 (by norm_num) (5/8) 40 64 (2719669/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp73 : (((2:ℕ)):ℝ)^(-((39/64):ℝ)) ≤ (5498571/8388608) :=
  rpow_hi 2 (by norm_num) (39/64) 39 64 (5498571/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp74 : (8443431/16777216) ≤ (((3:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 3 (by norm_num) (5/8) 40 64 (8443431/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp75 : (((3:ℕ)):ℝ)^(-((39/64):ℝ)) ≤ (4294813/8388608) :=
  rpow_hi 3 (by norm_num) (39/64) 39 64 (4294813/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp76 : (1763487/4194304) ≤ (((4:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 4 (by norm_num) (5/8) 40 64 (1763487/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp77 : (((4:ℕ)):ℝ)^(-((39/64):ℝ)) ≤ (3604207/8388608) :=
  rpow_hi 4 (by norm_num) (39/64) 39 64 (3604207/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp78 : (6135691/16777216) ≤ (((5:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 5 (by norm_num) (5/8) 40 64 (6135691/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp79 : (((5:ℕ)):ℝ)^(-((39/64):ℝ)) ≤ (6291949/16777216) :=
  rpow_hi 5 (by norm_num) (39/64) 39 64 (6291949/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx0 (σ t : ℝ) (h1 : (9/16) ≤ σ) (h2 : σ ≤ (37/64)) (h3 : (341/320) ≤ t) (h4 : t ≤ (275/256)) : ZC σ t := by
  refine ⟨6, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (341/320) ≤ t ∧ t ≤ (275/256) := ⟨h3, h4⟩
  have hM : (-7/16) ≤ σ - 1 ∧ σ - 1 ≤ (-27/64) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11237943/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11360321/16777216) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2 : (387257/524288) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (390471/524288) := imul_nn (387257/524288) (390471/524288) hT hL2 (by norm_num)
  have hd2 := dtrig _ (1519/2048) (1607/524288) (by norm_num) hx2
  have hc2 : (229764893/312500000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (7393923399/10000000000) := cos_encl2 _ (1519/2048) (isub (229764893/312500000) (7393923399/10000000000) (imul_nn (7373182669/10000000000) (3686608653/5000000000) pt0.1 hd2.1 (by norm_num)) (imul_px (-20706093/10000000000) (20706093/10000000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (168319653/250000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (6778017289/10000000000) := sin_encl2 _ (1519/2048) (iadd (168319653/250000000) (6778017289/10000000000) (imul_nn (6755385837/10000000000) (1688854393/2500000000) pt0.2 hd2.1 (by norm_num)) (imul_px (-22599717/10000000000) (22599717/10000000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (4924935857/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (39114311/78125000) := imul_nn (4924935857/10000000000) (39114311/78125000) hp2 hc2 (by norm_num)
  have hi2 : (140932699/312500000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (2294792299/5000000000) := imul_nn (140932699/312500000) (2294792299/5000000000) hp2 hs2 (by norm_num)
  have hS2 : (14924935857/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (117239311/78125000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (140932699/312500000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (2294792299/5000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (8889637/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4521779/8388608) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3 : (1227291/1048576) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (1237477/1048576) := imul_nn (1227291/1048576) (1237477/1048576) hT hL3 (by norm_num)
  have hd3 := dtrig _ (2407/2048) (5093/1048576) (by norm_num) hx3
  have hc3 : (1903930409/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (974387123/2500000000) := cos_encl2 _ (2407/2048) (isub (1903930409/5000000000) (974387123/2500000000) (imul_nn (963170483/2500000000) (1926363689/5000000000) pt3.1 hd3.1 (by norm_num)) (imul_px (-22410557/5000000000) (22410557/5000000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (230230143/250000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (9246740453/10000000000) := sin_encl2 _ (2407/2048) (iadd (230230143/250000000) (9246740453/10000000000) (imul_nn (9227918661/10000000000) (1153503439/1250000000) pt3.2 hd3.1 (by norm_num)) (imul_px (-18712941/10000000000) (18712941/10000000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (504411763/2500000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (2100926987/10000000000) := imul_nn (504411763/2500000000) (2100926987/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (4879623407/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (996869011/2000000000) := imul_nn (4879623407/10000000000) (996869011/2000000000) hp3 hs3 (by norm_num)
  have hS3 : (16942582909/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (3421511759/2000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (375578791/400000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (9573929653/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (7527553/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (3846195/8388608) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4 : (1549029/1048576) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1561883/1048576) := imul_nn (1549029/1048576) (1561883/1048576) hT hL4 (by norm_num)
  have hd4 := dtrig _ (1519/1024) (6427/1048576) (by norm_num) hx4
  have hc4 : (40589579/500000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (186785079/2000000000) := cos_encl2 _ (1519/1024) (isub (40589579/500000000) (186785079/2000000000) (imul_nn (872850289/10000000000) (436433343/5000000000) pt6.1 hd4.1 (by norm_num)) (imul_px (-61058709/10000000000) (61058709/10000000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (9956295193/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (9967182381/10000000000) := sin_encl2 _ (1519/1024) (iadd (9956295193/10000000000) (9967182381/10000000000) (imul_nn (398465809/400000000) (9961832349/10000000000) pt6.2 hd4.1 (by norm_num)) (imul_px (-334377/625000000) (334377/625000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (36423231/1000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (53525853/1250000000) := imul_nn (36423231/1000000000) (53525853/1250000000) hp4 hc4 (by norm_num)
  have hi4 : (2233580939/5000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (913994957/2000000000) := imul_nn (2233580939/5000000000) (913994957/2000000000) hp4 hs4 (by norm_num)
  have hS4 : (17306815219/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (17535765619/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (13856631653/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (7071952219/5000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (6616491/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (6784993/16777216) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5 : (1798367/1048576) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1813281/1048576) := imul_nn (1798367/1048576) (1813281/1048576) hT hL5 (by norm_num)
  have hd5 := dtrig _ (3527/2048) (7457/1048576) (by norm_num) hx5
  have hc5 : (-315648923/2000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-35940047/250000000) := cos_encl2 _ (3527/2048) (isub (-315648923/2000000000) (-35940047/250000000) (imul_py (-753971157/5000000000) (-1507904181/10000000000) pt9.1 hd5.1 (by norm_num)) (imul_px (-70302301/10000000000) (70302301/10000000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (1974935587/2000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (989637553/1000000000) := sin_encl2 _ (3527/2048) (iadd (1974935587/2000000000) (989637553/1000000000) (imul_nn (4942700871/5000000000) (9885651723/10000000000) pt9.2 hd5.1 (by norm_num)) (imul_nx (-10723807/10000000000) (10723807/10000000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-638269107/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-283476111/5000000000) := imul_px (-638269107/10000000000) (-283476111/5000000000) hp5 hc5 (by norm_num)
  have hi5 : (3894312243/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (4002263469/10000000000) := imul_nn (3894312243/10000000000) (4002263469/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (260446033/156250000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (16968813397/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (2218867987/1250000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (18146167907/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (2977289/8388608) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6123645/16777216) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6 : (1000993/524288) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (1009119/524288) := imul_nn (1000993/524288) (1009119/524288) hT hL6 (by norm_num)
  have hd6 := dtrig _ (1963/1024) (4063/524288) (by norm_num) hx6
  have hc6 : (-1733058047/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-1660109311/5000000000) := cos_encl2 _ (1963/1024) (isub (-1733058047/5000000000) (-1660109311/5000000000) (imul_py (-13254759/39062500) (-848279103/2500000000) pt12.1 hd6.1 (by norm_num)) (imul_px (-7289779/1000000000) (7289779/1000000000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (1172515629/1250000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (4716499689/5000000000) := sin_encl2 _ (1963/1024) (iadd (1172515629/1250000000) (4716499689/5000000000) (imul_nn (9406420973/10000000000) (9406703437/10000000000) pt12.2 hd6.1 (by norm_num)) (imul_nx (-26295941/10000000000) (26295941/10000000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-1265124351/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-589206837/5000000000) := imul_px (-1265124351/10000000000) (-589206837/5000000000) hp6 hc6 (by norm_num)
  have hi6 : (3329198727/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (430377867/1250000000) := imul_nn (3329198727/10000000000) (430377867/1250000000) hp6 hs6 (by norm_num)
  have hS6 : (15403421761/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (15790399723/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (21080142623/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (21589190843/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have e1 := imul_py (-6908299879/10000000000) (-1299663711/2000000000) hM hS6 (by norm_num)
  have e2 := imul_nn (11231763491/5000000000) (23191513601/10000000000) hT hI6 (by norm_num)
  have e3 := icmul (-3795373053/5000000000) (-1767620511/2500000000) (((6:ℕ)):ℝ) (by positivity) hr6 (by norm_num)
  have hPR : (7964480997/10000000000) ≤ PRe 6 σ t ∧ PRe 6 σ t ≤ (4811356501/5000000000) := iadd (7964480997/10000000000) (4811356501/5000000000) (iadd (15555227103/10000000000) (8346597523/5000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (8207135657/5000000000) (16962343453/10000000000) hT hS6 (by norm_num)
  have f2 := imul_py (-4722635497/5000000000) (-8893185169/10000000000) hM hI6 (by norm_num)
  have f3 := icmul (9987596181/5000000000) (1291133601/625000000) (((6:ℕ)):ℝ) (by positivity) hi6 (by norm_num)
  have hPI : (4649318867/10000000000) ≤ PIm 6 σ t ∧ PIm 6 σ t ≤ (1286484417/2000000000) := isub (4649318867/10000000000) (1286484417/2000000000) (isub (25307456483/10000000000) (26407614447/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (7964480997/10000000000)^2 ≤ PRe 6 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (4649318867/10000000000)^2 ≤ PIm 6 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 6 σ t (9/16) (37/64) (275/256) (6123645/16777216) (7964480997/10000000000) (4649318867/10000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp6.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx1 (σ t : ℝ) (h1 : (9/16) ≤ σ) (h2 : σ ≤ (37/64)) (h3 : (275/256) ≤ t) (h4 : t ≤ (693/640)) : ZC σ t := by
  refine ⟨7, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (275/256) ≤ t ∧ t ≤ (693/640) := ⟨h3, h4⟩
  have hM : (-7/16) ≤ σ - 1 ∧ σ - 1 ≤ (-27/64) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11237943/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11360321/16777216) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2 : (12199/16384) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (12297/16384) := imul_nn (12199/16384) (12297/16384) hT hL2 (by norm_num)
  have hd2 := dtrig _ (1531/2048) (49/16384) (by norm_num) hx2
  have hc2 : (9141429/12500000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (3676920439/5000000000) := cos_encl2 _ (1531/2048) (isub (9141429/12500000) (3676920439/5000000000) (imul_nn (183336891/250000000) (3666754219/5000000000) pt15.1 hd2.1 (by norm_num)) (imul_px (-508311/250000000) (508311/250000000) pt15.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (677654091/1000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (852554537/1250000000) := sin_encl2 _ (1531/2048) (iadd (677654091/1000000000) (852554537/1250000000) (imul_nn (33992367/50000000) (3399251903/5000000000) pt15.2 hd2.1 (by norm_num)) (imul_px (-2193249/1000000000) (2193249/1000000000) pt15.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (61232363/125000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (995898163/2000000000) := imul_nn (61232363/125000000) (995898163/2000000000) hp2 hc2 (by norm_num)
  have hi2 : (1134788699/2500000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (4618307691/10000000000) := imul_nn (1134788699/2500000000) (4618307691/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (186232363/125000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (2995898163/2000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (1134788699/2500000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (4618307691/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (8889637/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4521779/8388608) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3 : (309369/262144) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (311943/262144) := imul_nn (309369/262144) (311943/262144) hT hL3 (by norm_num)
  have hd3 := dtrig _ (2427/2048) (1287/262144) (by norm_num) hx3
  have hc3 : (1858447301/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (3807915341/10000000000) := cos_encl2 _ (2427/2048) (isub (1858447301/5000000000) (3807915341/10000000000) (imul_nn (3762382299/10000000000) (940606911/2500000000) pt16.1 hd3.1 (by norm_num)) (imul_px (-45487697/10000000000) (45487697/10000000000) pt16.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (4623313911/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (9283682879/10000000000) := sin_encl2 _ (2427/2048) (iadd (4623313911/5000000000) (9283682879/10000000000) (imul_nn (9265099519/10000000000) (4632605591/5000000000) pt16.2 hd3.1 (by norm_num)) (imul_px (-18471697/10000000000) (18471697/10000000000) pt16.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (1969447361/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (2052611307/10000000000) := imul_nn (1969447361/10000000000) (2052611307/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (4899452019/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (5004258429/10000000000) := imul_nn (4899452019/10000000000) (5004258429/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (16868036401/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (8516051061/5000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (1887721363/2000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (240564153/250000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (7527553/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (3846195/8388608) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4 : (1561473/1048576) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1574015/1048576) := imul_nn (1561473/1048576) (1574015/1048576) hT hL4 (by norm_num)
  have hd4 := dtrig _ (1531/1024) (6271/1048576) (by norm_num) hx4
  have hc4 : (348210971/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (407851469/5000000000) := cos_encl2 _ (1531/1024) (isub (348210971/5000000000) (407851469/5000000000) (imul_nn (756055679/10000000000) (756069201/10000000000) pt17.1 hd4.1 (by norm_num)) (imul_px (-59633737/10000000000) (59633737/10000000000) pt17.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (4983338509/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (9975898671/10000000000) := sin_encl2 _ (1531/1024) (iadd (4983338509/5000000000) (9975898671/10000000000) (imul_nn (2492799671/2500000000) (1994275401/2000000000) pt17.2 hd4.1 (by norm_num)) (imul_px (-2260833/5000000000) (2260833/5000000000) pt17.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (312468593/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (37400157/1000000000) := imul_nn (312468593/10000000000) (37400157/1000000000) hp4 hc4 (by norm_num)
  have hi4 : (2235909983/5000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (4573971223/10000000000) := imul_nn (2235909983/5000000000) (4573971223/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (8590252497/5000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (4351525923/2500000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (13910426781/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (14196537343/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (6616491/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (6784993/16777216) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5 : (906435/524288) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (913725/524288) := imul_nn (906435/524288) (913725/524288) hT hL5 (by norm_num)
  have hd5 := dtrig _ (3555/2048) (3645/524288) (by norm_num) hx5
  have hc5 : (-855765347/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-314866947/2000000000) := cos_encl2 _ (3555/2048) (isub (-855765347/5000000000) (-314866947/2000000000) (imul_py (-205369071/1250000000) (-1642912861/10000000000) pt18.1 hd5.1 (by norm_num)) (imul_px (-34289063/5000000000) (34289063/5000000000) pt18.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (4926225701/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (9875534343/10000000000) := sin_encl2 _ (3555/2048) (iadd (4926225701/5000000000) (9875534343/10000000000) (imul_nn (4931936839/5000000000) (9864112067/10000000000) pt18.2 hd5.1 (by norm_num)) (imul_nx (-2855569/2500000000) (2855569/2500000000) pt18.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-173043069/2500000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-12417521/200000000) := imul_px (-173043069/2500000000) (-12417521/200000000) hp5 hc5 (by norm_num)
  have hi5 : (1942773343/5000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (499229367/1250000000) := imul_nn (1942773343/5000000000) (499229367/1250000000) hp5 hs5 (by norm_num)
  have hS5 : (8244166359/5000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (8392613821/5000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (17795973467/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (18190372279/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (2977289/8388608) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6123645/16777216) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6 : (2018237/1048576) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (2034755/1048576) := imul_nn (2018237/1048576) (2034755/1048576) hT hL6 (by norm_num)
  have hd6 := dtrig _ (1979/1024) (8259/1048576) (by norm_num) hx6
  have hc6 : (-1806721079/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-3466003763/10000000000) := cos_encl2 _ (1979/1024) (isub (-1806721079/5000000000) (-3466003763/10000000000) (imul_py (-3539777861/10000000000) (-176983403/500000000) pt19.1 hd6.1 (by norm_num)) (imul_px (-73664297/10000000000) (73664297/10000000000) pt19.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (582772969/625000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (2345104749/2500000000) := sin_encl2 _ (1979/1024) (iadd (582772969/625000000) (2345104749/2500000000) (imul_nn (9352248197/10000000000) (9352538303/10000000000) pt19.2 hd6.1 (by norm_num)) (imul_nx (-27880693/10000000000) (27880693/10000000000) pt19.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-1318898023/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-1230155811/10000000000) := imul_px (-1318898023/10000000000) (-1230155811/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (3309409237/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (1711915609/5000000000) := imul_nn (3309409237/10000000000) (1711915609/5000000000) hp6 hs6 (by norm_num)
  have hS6 : (3033886939/2000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (15555071831/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (1319086419/625000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (21614203497/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (5446875/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (5615035/16777216) := rpow_mid 7 (by norm_num) rp21 rp22 h1 h2
  have hx7 : (2191743/1048576) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (2209409/1048576) := imul_nn (2191743/1048576) (2209409/1048576) hT hL7 (by norm_num)
  have hd7 := dtrig _ (2149/1024) (8833/1048576) (by norm_num) hx7
  have hc7 : (-319339237/625000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-4963702787/10000000000) := cos_encl2 _ (2149/1024) (isub (-319339237/625000000) (-4963702787/10000000000) (imul_py (-5036654641/10000000000) (-2518237969/5000000000) pt20.1 hd7.1 (by norm_num)) (imul_px (-72773151/10000000000) (72773151/10000000000) pt20.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (8596253477/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (2170353897/2500000000) := sin_encl2 _ (2149/1024) (iadd (8596253477/10000000000) (2170353897/2500000000) (imul_nn (345547251/400000000) (863898779/1000000000) pt20.2 hd7.1 (by norm_num)) (imul_nx (-21213899/5000000000) (21213899/5000000000) pt20.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-427508591/2500000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-402877757/2500000000) := imul_px (-427508591/2500000000) (-402877757/2500000000) hp7 hc7 (by norm_num)
  have hi7 : (2790851483/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (1452757489/5000000000) := imul_nn (2790851483/10000000000) (1452757489/5000000000) hp7 hs7 (by norm_num)
  have hS7 : (13459400331/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (13943560803/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (23896234187/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (980788739/400000000) := SI_step 6 hI6 hi7 (by norm_num)
  have e1 := imul_py (-1525076963/2500000000) (-2839092257/5000000000) hM hS7 (by norm_num)
  have e2 := imul_nn (12834891409/5000000000) (13275128831/5000000000) hT hI7 (by norm_num)
  have e3 := icmul (-2992560137/2500000000) (-2820144299/2500000000) (((7:ℕ)):ℝ) (by positivity) hr7 (by norm_num)
  have hPR : (3799617209/5000000000) ≤ PRe 7 σ t ∧ PRe 7 σ t ≤ (599468497/625000000) := iadd (3799617209/5000000000) (599468497/625000000) (iadd (9784737483/5000000000) (5218018287/2500000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (14458340199/10000000000) (3774565483/2500000000) hT hS7 (by norm_num)
  have f2 := imul_py (-10727376833/10000000000) (-10081223797/10000000000) hM hI7 (by norm_num)
  have f3 := icmul (19535960381/10000000000) (10169302423/5000000000) (((7:ℕ)):ℝ) (by positivity) hi7 (by norm_num)
  have hPI : (84019183/200000000) ≤ PIm 7 σ t ∧ PIm 7 σ t ≤ (393104899/625000000) := isub (84019183/200000000) (393104899/625000000) (isub (6134890999/2500000000) (5165127753/2000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (3799617209/5000000000)^2 ≤ PRe 7 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (84019183/200000000)^2 ≤ PIm 7 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 7 σ t (9/16) (37/64) (693/640) (5615035/16777216) (3799617209/5000000000) (84019183/200000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp7.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx2 (σ t : ℝ) (h1 : (37/64) ≤ σ) (h2 : σ ≤ (19/32)) (h3 : (341/320) ≤ t) (h4 : t ≤ (693/640)) : ZC σ t := by
  refine ⟨6, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (341/320) ≤ t ∧ t ≤ (693/640) := ⟨h3, h4⟩
  have hM : (-27/64) ≤ σ - 1 ∧ σ - 1 ≤ (-13/32) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (1389611/2097152) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (2809487/4194304) := rpow_mid 2 (by norm_num) rp24 rp25 h1 h2
  have hx2 : (387257/524288) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (393543/524288) := imul_nn (387257/524288) (393543/524288) hT hL2 (by norm_num)
  have hd2 := dtrig _ (1525/2048) (3143/524288) (by norm_num) hx2
  have hc2 : (7312635619/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (3697010553/5000000000) := cos_encl2 _ (1525/2048) (isub (7312635619/10000000000) (3697010553/5000000000) (imul_nn (919157787/1250000000) (7353394429/10000000000) pt23.1 hd2.1 (by norm_num)) (imul_px (-40626677/10000000000) (40626677/10000000000) pt23.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (6732785891/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (6821071879/10000000000) := sin_encl2 _ (1525/2048) (iadd (6732785891/10000000000) (6821071879/10000000000) (imul_nn (6776867997/10000000000) (6776989773/10000000000) pt23.2 hd2.1 (by norm_num)) (imul_px (-22041053/5000000000) (22041053/5000000000) pt23.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (121137129/250000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (154773937/312500000) := imul_nn (121137129/250000000) (154773937/312500000) hp2 hc2 (by norm_num)
  have hi2 : (22306331/50000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (4568985169/10000000000) := imul_nn (22306331/50000000) (4568985169/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (371137129/250000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (467273937/312500000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (22306331/50000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (4568985169/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (4369171/8388608) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4444821/8388608) := rpow_mid 3 (by norm_num) rp27 rp28 h1 h2
  have hx3 : (1227577/1048576) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (1247431/1048576) := imul_nn (1227577/1048576) (1247431/1048576) hT hL3 (by norm_num)
  have hd3 := dtrig _ (2417/2048) (9927/1048576) (by norm_num) hx3
  have hc3 : (3719912323/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (1947581423/5000000000) := cos_encl2 _ (2417/2048) (isub (3719912323/10000000000) (1947581423/5000000000) (imul_nn (951863067/2500000000) (3807622901/10000000000) pt26.1 hd3.1 (by norm_num)) (imul_px (-17507989/2000000000) (17507989/2000000000) pt26.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (9210267957/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (4641388409/5000000000) := sin_encl2 _ (2417/2048) (iadd (9210267957/10000000000) (4641388409/5000000000) (imul_nn (9246315199/10000000000) (1155841197/1250000000) pt26.2 hd3.1 (by norm_num)) (imul_px (-18023621/5000000000) (18023621/5000000000) pt26.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (1937500601/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (1031953193/5000000000) := imul_nn (1937500601/10000000000) (1031953193/5000000000) hp3 hc3 (by norm_num)
  have hi3 : (4797129113/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (2459304413/5000000000) := imul_nn (4797129113/10000000000) (2459304413/5000000000) hp3 hs3 (by norm_num)
  have hS3 : (16782985761/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (1701667237/1000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (9258395313/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (1897518799/2000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (7366253/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (3763779/8388608) := rpow_mid 4 (by norm_num) rp30 rp31 h1 h2
  have hx4 : (1549029/1048576) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1574171/1048576) := imul_nn (1549029/1048576) (1574171/1048576) hT hL4 (by norm_num)
  have hd4 := dtrig _ (1525/1024) (12571/1048576) (by norm_num) hx4
  have hc4 : (694935307/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (93397001/1000000000) := cos_encl2 _ (1525/1024) (isub (694935307/10000000000) (93397001/1000000000) (imul_nn (25450731/312500000) (32579277/400000000) pt29.1 hd4.1 (by norm_num)) (imul_px (-23897617/2000000000) (23897617/2000000000) pt29.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (4978147493/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (9976540299/10000000000) := sin_encl2 _ (1525/1024) (iadd (4978147493/5000000000) (9976540299/10000000000) (imul_nn (9966059517/10000000000) (1245846971/1250000000) pt29.2 hd4.1 (by norm_num)) (imul_px (-9764531/10000000000) (9764531/10000000000) pt29.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (152560153/5000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (52381407/1250000000) := imul_nn (152560153/5000000000) (52381407/1250000000) hp4 hc4 (by norm_num)
  have hi4 : (1092859921/2500000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (4476248369/10000000000) := imul_nn (1092859921/2500000000) (4476248369/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (17088106067/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (8717861813/5000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (13629834997/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (3490960591/2500000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (6452177/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (413531/1048576) := rpow_mid 5 (by norm_num) rp33 rp34 h1 h2
  have hx5 : (1798367/1048576) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1827617/1048576) := imul_nn (1798367/1048576) (1827617/1048576) hT hL5 (by norm_num)
  have hd5 := dtrig _ (3541/2048) (14625/1048576) (by norm_num) hx5
  have hc5 : (-214152157/1250000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-287519601/2000000000) := cos_encl2 _ (3541/2048) (isub (-214152157/1250000000) (-287519601/2000000000) (imul_py (-393871063/2500000000) (-1575331009/10000000000) pt32.1 hd5.1 (by norm_num)) (imul_px (-34433251/2500000000) (34433251/2500000000) pt32.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (615761129/625000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (618567917/625000000) := sin_encl2 _ (3541/2048) (iadd (615761129/625000000) (618567917/625000000) (imul_nn (987415211/1000000000) (4937556313/5000000000) pt32.2 hd5.1 (by norm_num)) (imul_nx (-10987023/5000000000) (10987023/5000000000) pt32.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-675648161/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-110574207/2000000000) := imul_px (-675648161/10000000000) (-110574207/2000000000) hp5 hc5 (by norm_num)
  have hi5 : (1894473931/5000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (121973519/312500000) := imul_nn (1894473931/5000000000) (121973519/312500000) hp5 hs5 (by norm_num)
  have hS5 : (8206228953/5000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (16882852591/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (17418782859/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (4466748743/2500000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (5790185/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (5954583/16777216) := rpow_mid 6 (by norm_num) rp36 rp37 h1 h2
  have hx6 : (2002091/1048576) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (2034517/1048576) := imul_nn (2002091/1048576) (2034517/1048576) hT hL6 (by norm_num)
  have hd6 := dtrig _ (1971/1024) (16213/1048576) (by norm_num) hx6
  have hc6 : (-56431801/156250000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-33211581/100000000) := cos_encl2 _ (1971/1024) (isub (-56431801/156250000) (-33211581/100000000) (imul_py (-1733301937/5000000000) (-346618949/1000000000) pt35.1 hd6.1 (by norm_num)) (imul_px (-14503139/1000000000) (14503139/1000000000) pt35.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (932518553/1000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (9433507479/10000000000) := sin_encl2 _ (1971/1024) (iadd (932518553/1000000000) (9433507479/10000000000) (imul_nn (293087059/312500000) (9379907121/10000000000) pt35.2 hd6.1 (by norm_num)) (imul_nx (-26800179/5000000000) (26800179/5000000000) pt35.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-640922247/5000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-57310223/500000000) := imul_px (-640922247/5000000000) (-57310223/500000000) hp6 hc6 (by norm_num)
  have hi6 : (643665187/2000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (104629627/312500000) := imul_nn (643665187/2000000000) (104629627/312500000) hp6 hs6 (by norm_num)
  have hS6 : (3782653353/2500000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (15736648131/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (10318554397/5000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (5303785759/2500000000) := SI_step 5 hI5 hi6 (by norm_num)
  have e1 := imul_py (-6638898431/10000000000) (-3073405849/5000000000) hM hS6 (by norm_num)
  have e2 := imul_nn (10995709529/5000000000) (22972022069/10000000000) hT hI6 (by norm_num)
  have e3 := icmul (-1922766741/2500000000) (-171930669/250000000) (((6:ℕ)):ℝ) (by positivity) hr6 (by norm_num)
  have hPR : (7661453663/10000000000) ≤ PRe 6 σ t ∧ PRe 6 σ t ≤ (9947983611/10000000000) := iadd (7661453663/10000000000) (9947983611/10000000000) (iadd (15352520627/10000000000) (16825210371/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (16123559917/10000000000) (3407967861/2000000000) hT hS6 (by norm_num)
  have f2 := imul_py (-8950138469/10000000000) (-8383825447/10000000000) hM hI6 (by norm_num)
  have f3 := icmul (1930995561/1000000000) (313888881/156250000) (((6:ℕ)):ℝ) (by positivity) hi6 (by norm_num)
  have hPI : (220924849/500000000) ≤ PIm 6 σ t ∧ PIm 6 σ t ≤ (1670005541/2500000000) := isub (220924849/500000000) (1670005541/2500000000) (isub (6126846341/2500000000) (12994988887/5000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (7661453663/10000000000)^2 ≤ PRe 6 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (220924849/500000000)^2 ≤ PIm 6 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 6 σ t (37/64) (19/32) (693/640) (5954583/16777216) (7661453663/10000000000) (220924849/500000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp6.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx3 (σ t : ℝ) (h1 : (9/16) ≤ σ) (h2 : σ ≤ (37/64)) (h3 : (693/640) ≤ t) (h4 : t ≤ (1397/1280)) : ZC σ t := by
  refine ⟨7, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (693/640) ≤ t ∧ t ≤ (1397/1280) := ⟨h3, h4⟩
  have hM : (-7/16) ≤ σ - 1 ∧ σ - 1 ≤ (-27/64) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11237943/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11360321/16777216) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2 : (393389/524288) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (396627/524288) := imul_nn (393389/524288) (396627/524288) hT hL2 (by norm_num)
  have hd2 := dtrig _ (1543/2048) (1619/524288) (by norm_num) hx2
  have hc2 : (7272386927/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (7314673887/10000000000) := cos_encl2 _ (1543/2048) (isub (7272386927/10000000000) (7314673887/10000000000) (imul_nn (7293513019/10000000000) (1458709559/2000000000) pt38.1 hd2.1 (by norm_num)) (imul_px (-5281523/2500000000) (5281523/2500000000) pt38.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (1704700389/2500000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (686387909/1000000000) := sin_encl2 _ (1543/2048) (iadd (1704700389/2500000000) (686387909/1000000000) (imul_nn (6841324013/10000000000) (6841356633/10000000000) pt38.2 hd2.1 (by norm_num)) (imul_px (-22522457/10000000000) (22522457/10000000000) pt38.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (4871289119/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (619121219/1250000000) := imul_nn (4871289119/10000000000) (619121219/1250000000) hp2 hc2 (by norm_num)
  have hi2 : (4567462397/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (4647724019/10000000000) := imul_nn (4567462397/10000000000) (4647724019/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (14871289119/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (1869121219/1250000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (4567462397/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (4647724019/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (8889637/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4521779/8388608) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3 : (77961/65536) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (78583/65536) := imul_nn (77961/65536) (78583/65536) hT hL3 (by norm_num)
  have hd3 := dtrig _ (1223/1024) (311/65536) (by norm_num) hx3
  have hc3 : (3632137363/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (3720442069/10000000000) := cos_encl2 _ (1223/1024) (isub (3632137363/10000000000) (3720442069/10000000000) (imul_nn (1838134509/5000000000) (1838155207/5000000000) pt39.1 hd3.1 (by norm_num)) (imul_px (-8826331/2000000000) (8826331/2000000000) pt39.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (2320541677/2500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (1863432633/2000000000) := sin_encl2 _ (1223/1024) (iadd (2320541677/2500000000) (1863432633/2000000000) (imul_nn (9299612579/10000000000) (4649858647/5000000000) pt39.2 hd3.1 (by norm_num)) (imul_px (-17445871/10000000000) (17445871/10000000000) pt39.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (96226879/500000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (501364971/2500000000) := imul_nn (96226879/500000000) (501364971/2500000000) hp3 hc3 (by norm_num)
  have hi3 : (4918282783/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (5022305577/10000000000) := imul_nn (4918282783/10000000000) (5022305577/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (16795826699/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (4239607409/2500000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (474287259/500000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (2417507399/2500000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (7527553/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (3846195/8388608) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4 : (1573557/1048576) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1586507/1048576) := imul_nn (1573557/1048576) (1586507/1048576) hT hL4 (by norm_num)
  have hd4 := dtrig _ (1543/1024) (6475/1048576) (by norm_num) hx4
  have hc4 : (18047861/312500000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (350396017/5000000000) := cos_encl2 _ (1543/1024) (isub (18047861/312500000) (350396017/5000000000) (imul_nn (639155699/10000000000) (639167887/10000000000) pt40.1 hd4.1 (by norm_num)) (imul_px (-61624147/10000000000) (61624147/10000000000) pt40.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (249385379/250000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (1996699841/2000000000) := sin_encl2 _ (1543/1024) (iadd (249385379/250000000) (1996699841/2000000000) (imul_nn (9979362049/10000000000) (2494888079/2500000000) pt40.2 hd4.1 (by norm_num)) (imul_px (-3946889/10000000000) (3946889/10000000000) pt40.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (129562597/5000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (321314671/10000000000) := imul_nn (129562597/5000000000) (321314671/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (447574057/1000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (1144364021/2500000000) := imul_nn (447574057/1000000000) (1144364021/2500000000) hp4 hs4 (by norm_num)
  have hS4 : (17054951893/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (17279744307/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (55845943/40000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (178093571/125000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (6616491/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (6784993/16777216) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5 : (1827115/1048576) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1841877/1048576) := imul_nn (1827115/1048576) (1841877/1048576) hT hL5 (by norm_num)
  have hd5 := dtrig _ (3583/2048) (7381/1048576) (by norm_num) hx5
  have hc5 : (-923462653/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-213542763/1250000000) := cos_encl2 _ (3583/2048) (isub (-923462653/5000000000) (-213542763/1250000000) (imul_py (-888827863/5000000000) (-444402921/2500000000) pt41.1 hd5.1 (by norm_num)) (imul_px (-3463479/500000000) (3463479/500000000) pt41.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (2456992949/2500000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (4926620841/5000000000) := sin_encl2 _ (3583/2048) (iadd (2456992949/2500000000) (4926620841/5000000000) (imul_nn (246012121/250000000) (4920364319/5000000000) pt41.2 hd5.1 (by norm_num)) (imul_nx (-3128261/2500000000) (3128261/2500000000) pt41.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-186732043/2500000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-336862509/5000000000) := imul_px (-186732043/2500000000) (-336862509/5000000000) hp5 hc5 (by norm_num)
  have hi5 : (155035703/400000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (3984819403/10000000000) := imul_nn (155035703/400000000) (3984819403/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (16308023721/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (16606019289/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (713495133/400000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (18232305083/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (2977289/8388608) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6123645/16777216) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6 : (1017103/524288) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (1025265/524288) := imul_nn (1017103/524288) (1025265/524288) hT hL6 (by norm_num)
  have hd6 := dtrig _ (3989/2048) (4081/524288) (by norm_num) hx6
  have hc6 : (-1876653713/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-3608448437/10000000000) := cos_encl2 _ (3989/2048) (isub (-1876653713/5000000000) (-3608448437/10000000000) (imul_py (-460116711/1250000000) (-147232887/400000000) pt42.1 hd6.1 (by norm_num)) (imul_px (-36186869/5000000000) (36186869/5000000000) pt42.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (463447733/500000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (4663270151/5000000000) := sin_encl2 _ (3989/2048) (iadd (463447733/500000000) (4663270151/5000000000) (imul_nn (9297606643/10000000000) (9297888319/10000000000) pt42.2 hd6.1 (by norm_num)) (imul_nx (-28651983/10000000000) (28651983/10000000000) pt42.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-684974261/5000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-640356173/5000000000) := imul_px (-684974261/5000000000) (-640356173/5000000000) hp6 hc6 (by norm_num)
  have hi6 : (1644871041/5000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (3404165619/10000000000) := imul_nn (1644871041/5000000000) (3404165619/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (14938075199/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (15325306943/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (21127120407/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (10818235351/5000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (5446875/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (5615035/16777216) := rpow_mid 7 (by norm_num) rp21 rp22 h1 h2
  have hx7 : (8629/4096) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (8699/4096) := imul_nn (8629/4096) (8699/4096) hT hL7 (by norm_num)
  have hd7 := dtrig _ (1083/512) (35/4096) (by norm_num) hx7
  have hc7 : (-210098781/400000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-2553045377/5000000000) := cos_encl2 _ (1083/512) (isub (-210098781/400000000) (-2553045377/5000000000) (imul_py (-1294843671/2500000000) (-1035837119/2000000000) pt43.1 hd7.1 (by norm_num)) (imul_px (-73094841/10000000000) (73094841/10000000000) pt43.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (8509615169/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (8598442171/10000000000) := sin_encl2 _ (1083/512) (iadd (8509615169/10000000000) (8598442171/10000000000) (imul_nn (4276936261/5000000000) (4277092409/5000000000) pt43.2 hd7.1 (by norm_num)) (imul_nx (-44257353/10000000000) (44257353/10000000000) pt43.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-1757907881/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-165773857/1000000000) := imul_px (-1757907881/10000000000) (-165773857/1000000000) hp7 hc7 (by norm_num)
  have hi7 : (690680893/2500000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (575549051/2000000000) := imul_nn (690680893/2500000000) (575549051/2000000000) hp7 hs7 (by norm_num)
  have hS7 : (6590083659/5000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (13667568373/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (23889843979/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (24514215957/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have e1 := imul_py (-1494890291/2500000000) (-5560383087/10000000000) hM hS7 (by norm_num)
  have e2 := imul_nn (25868221683/10000000000) (2675496851/1000000000) hT hI7 (by norm_num)
  have e3 := icmul (-12305355167/10000000000) (-1160416999/1000000000) (((7:ℕ)):ℝ) (by positivity) hr7 (by norm_num)
  have hPR : (947913169/1250000000) ≤ PRe 7 σ t ∧ PRe 7 σ t ≤ (9590415433/10000000000) := iadd (947913169/1250000000) (9590415433/10000000000) (iadd (19888660519/10000000000) (21194585423/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (3567912481/2500000000) (2983373909/2000000000) hT hS7 (by norm_num)
  have f2 := imul_py (-5362484741/5000000000) (-1259815991/1250000000) hM hI7 (by norm_num)
  have f3 := icmul (4834766251/2500000000) (4028843357/2000000000) (((7:ℕ)):ℝ) (by positivity) hi7 (by norm_num)
  have hPI : (4205961067/10000000000) ≤ PIm 7 σ t ∧ PIm 7 σ t ≤ (6302774023/10000000000) := isub (4205961067/10000000000) (6302774023/10000000000) (isub (6087544463/2500000000) (25641839027/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (947913169/1250000000)^2 ≤ PRe 7 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (4205961067/10000000000)^2 ≤ PIm 7 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 7 σ t (9/16) (37/64) (1397/1280) (5615035/16777216) (947913169/1250000000) (4205961067/10000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp7.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx4 (σ t : ℝ) (h1 : (9/16) ≤ σ) (h2 : σ ≤ (37/64)) (h3 : (1397/1280) ≤ t) (h4 : t ≤ (11/10)) : ZC σ t := by
  refine ⟨8, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (1397/1280) ≤ t ∧ t ≤ (11/10) := ⟨h3, h4⟩
  have hM : (-7/16) ≤ σ - 1 ∧ σ - 1 ≤ (-27/64) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11237943/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11360321/16777216) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2 : (198205/262144) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (199875/262144) := imul_nn (198205/262144) (199875/262144) hT hL2 (by norm_num)
  have hd2 := dtrig _ (1555/2048) (835/262144) (by norm_num) hx2
  have hc2 : (3615686309/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (3637632041/5000000000) := cos_encl2 _ (1555/2048) (isub (3615686309/5000000000) (3637632041/5000000000) (imul_nn (7253299951/10000000000) (7253336749/10000000000) pt44.1 hd2.1 (by norm_num)) (imul_px (-21927333/10000000000) (21927333/10000000000) pt44.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (6860835803/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (6907078433/10000000000) := sin_encl2 _ (1555/2048) (iadd (6860835803/10000000000) (6907078433/10000000000) (imul_nn (860492457/1250000000) (344198729/500000000) pt44.2 hd2.1 (by norm_num)) (imul_px (-23103853/10000000000) (23103853/10000000000) pt44.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (4843816357/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (2463142137/5000000000) := imul_nn (4843816357/10000000000) (2463142137/5000000000) hp2 hc2 (by norm_num)
  have hi2 : (1148904587/2500000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (4676975499/10000000000) := imul_nn (1148904587/2500000000) (4676975499/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (14843816357/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (7463142137/5000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (1148904587/2500000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (4676975499/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (8889637/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4521779/8388608) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3 : (1256983/1048576) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (1267177/1048576) := imul_nn (1256983/1048576) (1267177/1048576) hT hL3 (by norm_num)
  have hd3 := dtrig _ (2465/2048) (5097/1048576) (by norm_num) hx3
  have hc3 : (3544465727/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (1817622701/5000000000) := cos_encl2 _ (2465/2048) (isub (3544465727/10000000000) (1817622701/5000000000) (imul_nn (1794917179/5000000000) (3589876771/10000000000) pt45.1 hd3.1 (by norm_num)) (imul_px (-45368631/10000000000) (45368631/10000000000) pt45.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (4657931387/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (9350872947/10000000000) := sin_encl2 _ (2465/2048) (iadd (4657931387/5000000000) (9350872947/10000000000) (imul_nn (9333312727/10000000000) (4666711497/5000000000) pt45.2 hd3.1 (by norm_num)) (imul_px (-17449953/10000000000) (17449953/10000000000) pt45.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (1878083567/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (1959535637/10000000000) := imul_nn (1878083567/10000000000) (1959535637/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (308508569/625000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (5040476433/10000000000) := imul_nn (308508569/625000000) (5040476433/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (4180474981/2500000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (16885819911/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (2382938863/2500000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (2429362983/2500000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (7527553/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (3846195/8388608) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4 : (793253/524288) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (799579/524288) := imul_nn (793253/524288) (799579/524288) hT hL4 (by norm_num)
  have hd4 := dtrig _ (3111/2048) (3163/524288) (by norm_num) hx4
  have hc4 : (457044507/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (288775623/5000000000) := cos_encl2 _ (3111/2048) (isub (457044507/10000000000) (288775623/5000000000) (imul_nn (517293169/10000000000) (64662823/1250000000) pt46.1 hd4.1 (by norm_num)) (imul_px (-30124331/5000000000) (30124331/5000000000) pt46.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (9983308341/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (9989731797/10000000000) := sin_encl2 _ (3111/2048) (iadd (9983308341/10000000000) (9989731797/10000000000) (imul_nn (9986429199/10000000000) (9986610939/10000000000) pt46.2 hd4.1 (by norm_num)) (imul_px (-1560429/5000000000) (1560429/5000000000) pt46.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (102532707/5000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (132404251/5000000000) := imul_nn (102532707/5000000000) (132404251/5000000000) hp4 hc4 (by norm_num)
  have hi4 : (223964103/500000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (4580313741/10000000000) := imul_nn (223964103/500000000) (4580313741/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (8463482669/5000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (17150628413/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (1751379689/1250000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (14297765673/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (6616491/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (6784993/16777216) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5 : (460469/262144) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (464203/262144) := imul_nn (460469/262144) (464203/262144) hT hL5 (by norm_num)
  have hd5 := dtrig _ (903/512) (1867/262144) (by norm_num) hx5
  have hc5 : (-993359437/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-1846870727/10000000000) := cos_encl2 _ (903/512) (isub (-993359437/5000000000) (-1846870727/10000000000) (imul_py (-479204777/2500000000) (-1916770493/10000000000) pt47.1 hd5.1 (by norm_num)) (imul_px (-34949883/5000000000) (34949883/5000000000) pt47.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (9800670453/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (9828222693/10000000000) := sin_encl2 _ (903/512) (iadd (9800670453/10000000000) (9828222693/10000000000) (imul_nn (1962864423/2000000000) (9814571031/10000000000) pt47.2 hd5.1 (by norm_num)) (imul_nx (-6825831/5000000000) (6825831/5000000000) pt47.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-803463081/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-728357049/10000000000) := imul_px (-803463081/10000000000) (-728357049/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (1932562823/5000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (248418831/625000000) := imul_nn (1932562823/5000000000) (248418831/625000000) hp5 hs5 (by norm_num)
  have hS5 : (16123502257/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (4105567841/2500000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (8938081579/5000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (18272466969/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (2977289/8388608) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6123645/16777216) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6 : (2050529/1048576) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (2066975/1048576) := imul_nn (2050529/1048576) (2066975/1048576) hT hL6 (by norm_num)
  have hd6 := dtrig _ (4021/2048) (8223/1048576) (by norm_num) hx6
  have hc6 : (-1949106339/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-1876592799/5000000000) := cos_encl2 _ (4021/2048) (isub (-1949106339/5000000000) (-1876592799/5000000000) (imul_py (-1912878979/5000000000) (-1912820159/5000000000) pt48.1 hd6.1 (by norm_num)) (imul_px (-226421/31250000) (226421/31250000) pt48.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (230223879/250000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (9269242937/10000000000) := sin_encl2 _ (4021/2048) (iadd (230223879/250000000) (9269242937/10000000000) (imul_nn (9238956999/10000000000) (4619620549/5000000000) pt48.2 hd6.1 (by norm_num)) (imul_nx (-30001839/10000000000) (30001839/10000000000) pt48.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-1422838603/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-1332082533/10000000000) := imul_px (-1422838603/10000000000) (-1332082533/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (3268447029/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (1691626107/5000000000) := imul_nn (3268447029/10000000000) (1691626107/5000000000) hp6 hs6 (by norm_num)
  have hS6 : (7350331827/5000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (15090188831/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (21144610187/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (21655719183/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (5446875/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (5615035/16777216) := rpow_mid 7 (by norm_num) rp21 rp22 h1 h2
  have hx7 : (2226943/1048576) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (2244865/1048576) := imul_nn (2226943/1048576) (2244865/1048576) hT hL7 (by norm_num)
  have hd7 := dtrig _ (4367/2048) (8961/1048576) (by norm_num) hx7
  have hc7 : (-2698568421/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-105045411/200000000) := cos_encl2 _ (4367/2048) (isub (-2698568421/5000000000) (-105045411/200000000) (imul_py (-5324800917/10000000000) (-212984259/400000000) pt49.1 hd7.1 (by norm_num)) (imul_px (-2893437/400000000) (2893437/400000000) pt49.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (8418611099/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (8509930359/10000000000) := sin_encl2 _ (4367/2048) (iadd (8418611099/10000000000) (8509930359/10000000000) (imul_nn (1692823237/2000000000) (8464425273/10000000000) pt49.2 hd7.1 (by norm_num)) (imul_nx (-22752543/5000000000) (22752543/5000000000) pt49.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-451581363/2500000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-426299291/2500000000) := imul_px (-451581363/2500000000) (-426299291/2500000000) hp7 hc7 (by norm_num)
  have hi7 : (2733178277/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (284812193/1000000000) := imul_nn (2733178277/10000000000) (284812193/1000000000) hp7 hs7 (by norm_num)
  have hS7 : (6447169101/5000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (13384991667/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (1492361779/625000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (24503841113/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (157569/524288) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (1302183/4194304) := rpow_mid 8 (by norm_num) rp51 rp52 h1 h2
  have hx8 : (1189743/524288) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (1199249/524288) := imul_nn (1189743/524288) (1199249/524288) hT hL8 (by norm_num)
  have hd8 := dtrig _ (2333/1024) (4753/524288) (by norm_num) hx8
  have hc8 : (-1642109243/2500000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-803797143/1250000000) := cos_encl2 _ (2333/1024) (isub (-1642109243/2500000000) (-803797143/1250000000) (imul_py (-6499540601/10000000000) (-1299854703/2000000000) pt50.1 hd8.1 (by norm_num)) (imul_px (-68896371/10000000000) (68896371/10000000000) pt50.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8 : (7540500281/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (7658657413/10000000000) := sin_encl2 _ (2333/1024) (iadd (7540500281/10000000000) (7658657413/10000000000) (imul_nn (7599422699/10000000000) (1519946999/2000000000) pt50.2 hd8.1 (by norm_num)) (imul_nx (-29461209/5000000000) (29461209/5000000000) pt50.1 hd8.2 (by norm_num)) (by norm_num))
  have hr8 : (-2039267293/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-241572403/1250000000) := imul_px (-2039267293/10000000000) (-241572403/1250000000) hp8 hc8 (by norm_num)
  have hi8 : (113310727/500000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (297217771/1250000000) := imul_nn (113310727/500000000) (297217771/1250000000) hp8 hs8 (by norm_num)
  have hS8 : (10855070909/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (11452412443/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (6536000751/2500000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (26881583281/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have e1 := imul_py (-1252607611/2500000000) (-4579483039/10000000000) hM hS8 (by norm_num)
  have e2 := imul_nn (14266864139/5000000000) (2956974161/1000000000) hT hI8 (by norm_num)
  have e3 := icmul (-2039267293/1250000000) (-241572403/156250000) (((8:ℕ)):ℝ) (by positivity) hr8 (by norm_num)
  have hPR : (720915949/1000000000) ≤ PRe 8 σ t ∧ PRe 8 σ t ≤ (9529624779/10000000000) := iadd (720915949/1000000000) (9529624779/10000000000) (iadd (11761648917/5000000000) (24990258571/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (5923646117/5000000000) (1574706711/1250000000) hT hS8 (by norm_num)
  have f2 := imul_py (-5880346343/5000000000) (-11029501267/10000000000) hM hI8 (by norm_num)
  have f3 := icmul (113310727/62500000) (297217771/156250000) (((8:ℕ)):ℝ) (by positivity) hi8 (by norm_num)
  have hPI : (3854856157/10000000000) ≤ PIm 8 σ t ∧ PIm 8 σ t ≤ (3114315027/5000000000) := isub (3854856157/10000000000) (3114315027/5000000000) (isub (22876793501/10000000000) (12179173187/5000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (720915949/1000000000)^2 ≤ PRe 8 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (3854856157/10000000000)^2 ≤ PIm 8 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 8 σ t (9/16) (37/64) (11/10) (1302183/4194304) (720915949/1000000000) (3854856157/10000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp8.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx5 (σ t : ℝ) (h1 : (37/64) ≤ σ) (h2 : σ ≤ (19/32)) (h3 : (693/640) ≤ t) (h4 : t ≤ (11/10)) : ZC σ t := by
  refine ⟨8, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (693/640) ≤ t ∧ t ≤ (11/10) := ⟨h3, h4⟩
  have hM : (-27/64) ≤ σ - 1 ∧ σ - 1 ≤ (-13/32) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (1389611/2097152) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (2809487/4194304) := rpow_mid 2 (by norm_num) rp24 rp25 h1 h2
  have hx2 : (196669/262144) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (199875/262144) := imul_nn (196669/262144) (199875/262144) hT hL2 (by norm_num)
  have hd2 := dtrig _ (1549/2048) (1603/262144) (by norm_num) hx2
  have hc2 : (7231372393/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (731543859/1000000000) := cos_encl2 _ (1549/2048) (isub (7231372393/10000000000) (731543859/1000000000) (imul_nn (7273337497/10000000000) (3636736743/5000000000) pt53.1 hd2.1 (by norm_num)) (imul_px (-2622819/625000000) (2622819/625000000) pt53.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (6818089751/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (863396507/1250000000) := sin_encl2 _ (1549/2048) (iadd (6818089751/10000000000) (863396507/1250000000) (imul_nn (6862566749/10000000000) (3431347529/5000000000) pt53.2 hd2.1 (by norm_num)) (imul_px (-22238499/5000000000) (22238499/5000000000) pt53.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (4791638671/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (4900128751/10000000000) := imul_nn (4791638671/10000000000) (4900128751/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (4517790087/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (4626657987/10000000000) := imul_nn (4517790087/10000000000) (4626657987/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (14791638671/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (14900128751/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (4517790087/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (4626657987/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (4369171/8388608) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4444821/8388608) := rpow_mid 3 (by norm_num) rp27 rp28 h1 h2
  have hx3 : (77961/65536) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (79223/65536) := imul_nn (77961/65536) (79223/65536) hT hL3 (by norm_num)
  have hd3 := dtrig _ (307/256) (631/65536) (by norm_num) hx3
  have hc3 : (1770488749/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (3720570191/10000000000) := cos_encl2 _ (307/256) (isub (1770488749/5000000000) (3720570191/10000000000) (imul_nn (726137939/2000000000) (1815428997/5000000000) pt54.1 hd3.1 (by norm_num)) (imul_px (-89712197/10000000000) (89712197/10000000000) pt54.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (9282166231/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (1169064509/1250000000) := sin_encl2 _ (307/256) (iadd (9282166231/10000000000) (1169064509/1250000000) (imul_nn (9317125207/10000000000) (1164694637/1250000000) pt54.2 hd3.1 (by norm_num)) (imul_px (-273117/78125000) (273117/78125000) pt54.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (922151577/5000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (30803063/156250000) := imul_nn (922151577/5000000000) (30803063/156250000) hp3 hc3 (by norm_num)
  have hi3 : (193383081/400000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (2477780571/5000000000) := imul_nn (193383081/400000000) (2477780571/5000000000) hp3 hs3 (by norm_num)
  have hS3 : (665437673/400000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (16871524783/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (1169045889/1250000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (9582219129/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (7366253/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (3763779/8388608) := rpow_mid 4 (by norm_num) rp30 rp31 h1 h2
  have hx4 : (787007/524288) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (799681/524288) := imul_nn (787007/524288) (799681/524288) hT hL4 (by norm_num)
  have hd4 := dtrig _ (3099/2048) (6337/524288) (by norm_num) hx4
  have hc4 : (227549231/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (174119203/2500000000) := cos_encl2 _ (3099/2048) (isub (227549231/5000000000) (174119203/2500000000) (imul_nn (287883303/5000000000) (143952167/2500000000) pt55.1 hd4.1 (by norm_num)) (imul_px (-7541759/625000000) (7541759/625000000) pt55.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (249392987/250000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (9990368179/10000000000) := sin_encl2 _ (3099/2048) (iadd (249392987/250000000) (9990368179/10000000000) (imul_nn (2495669801/2500000000) (1996681691/2000000000) pt55.2 hd4.1 (by norm_num)) (imul_px (-1739931/2500000000) (1739931/2500000000) pt55.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (199816847/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (15624671/500000000) := imul_nn (199816847/10000000000) (15624671/500000000) hp4 hc4 (by norm_num)
  have hi4 : (2189984129/5000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (2241226313/5000000000) := imul_nn (2189984129/5000000000) (2241226313/5000000000) hp4 hs4 (by norm_num)
  have hS4 : (1052234917/625000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (17184018203/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (1373233537/1000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (2812934351/2000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (6452177/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (413531/1048576) := rpow_mid 5 (by norm_num) rp33 rp34 h1 h2
  have hx5 : (456737/262144) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (464095/262144) := imul_nn (456737/262144) (464095/262144) hT hL5 (by norm_num)
  have hd5 := dtrig _ (3597/2048) (3679/262144) (by norm_num) hx5
  have hc5 : (-1982817959/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-1706768901/10000000000) := cos_encl2 _ (3597/2048) (isub (-1982817959/10000000000) (-1706768901/10000000000) (imul_py (-1844884273/10000000000) (-1844702587/10000000000) pt56.1 hd5.1 (by norm_num)) (imul_px (-68966843/5000000000) (68966843/5000000000) pt56.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (4900743677/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (9854238469/10000000000) := sin_encl2 _ (3597/2048) (iadd (4900743677/5000000000) (9854238469/10000000000) (imul_nn (9827378961/10000000000) (4914173431/5000000000) pt56.2 hd5.1 (by norm_num)) (imul_nx (-25891607/10000000000) (25891607/10000000000) pt56.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-19549291/250000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-328194351/5000000000) := imul_px (-19549291/250000000) (-328194351/5000000000) hp5 hc5 (by norm_num)
  have hi5 : (3769453243/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (777250879/2000000000) := imul_nn (3769453243/10000000000) (777250879/2000000000) hp5 hs5 (by norm_num)
  have hS5 : (2006723379/1250000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (16527629501/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (17501788613/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (359018523/200000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (5790185/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (5954583/16777216) := rpow_mid 6 (by norm_num) rp36 rp37 h1 h2
  have hx6 : (2034383/1048576) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (2066737/1048576) := imul_nn (2034383/1048576) (2066737/1048576) hT hL6 (by norm_num)
  have hd6 := dtrig _ (4005/2048) (16177/1048576) (by norm_num) hx6
  have hc6 : (-487057043/1250000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-3610017711/10000000000) := cos_encl2 _ (4005/2048) (isub (-487057043/1250000000) (-3610017711/10000000000) (imul_py (-3753460369/10000000000) (-1876506843/5000000000) pt57.1 hd6.1 (by norm_num)) (imul_px (-5719839/400000000) (5719839/400000000) pt57.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (9209837681/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (582922151/625000000) := sin_encl2 _ (4005/2048) (iadd (9209837681/10000000000) (582922151/625000000) (imul_nn (9267744527/10000000000) (926884757/1000000000) pt57.2 hd6.1 (by norm_num)) (imul_nx (-28953423/5000000000) (28953423/5000000000) pt57.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-1382933421/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-311474061/2500000000) := imul_px (-1382933421/10000000000) (-311474061/2500000000) hp6 hc6 (by norm_num)
  have hi6 : (24832163/78125000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (3310259181/10000000000) := imul_nn (24832163/78125000) (3310259181/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (14670853611/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (15281733257/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (20680305477/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (21261185331/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (1320939/4194304) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (170215/524288) := rpow_mid 7 (by norm_num) rp59 rp60 h1 h2
  have hx7 : (2208897/1048576) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (2244479/1048576) := imul_nn (2208897/1048576) (2244479/1048576) hT hL7 (by norm_num)
  have hd7 := dtrig _ (4349/2048) (17791/1048576) (by norm_num) hx7
  have hc7 : (-2697302359/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-5105043283/10000000000) := cos_encl2 _ (4349/2048) (isub (-2697302359/5000000000) (-5105043283/10000000000) (imul_py (-5250201849/10000000000) (-656180769/1250000000) pt58.1 hd7.1 (by norm_num)) (imul_px (-144402869/10000000000) (144402869/10000000000) pt58.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (8420593493/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (8599976981/10000000000) := sin_encl2 _ (4349/2048) (iadd (8420593493/10000000000) (8599976981/10000000000) (imul_nn (4254836361/5000000000) (1063862219/1250000000) pt58.2 hd7.1 (by norm_num)) (imul_nx (-89079229/10000000000) (89079229/10000000000) pt58.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-109463053/625000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-32155279/200000000) := imul_px (-109463053/625000000) (-32155279/200000000) hp7 hc7 (by norm_num)
  have hi7 : (662987849/2500000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (698015729/2500000000) := imul_nn (662987849/2500000000) (698015729/2500000000) hp7 hs7 (by norm_num)
  have hS7 : (12919444763/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (13673969307/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (23332256873/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (24053248247/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (4881013/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (5042213/16777216) := rpow_mid 8 (by norm_num) rp62 rp63 h1 h2
  have hx8 : (2361021/1048576) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (2398531/1048576) := imul_nn (2361021/1048576) (2398531/1048576) hT hL8 (by norm_num)
  have hd8 := dtrig _ (581/256) (18755/1048576) (by norm_num) hx8
  have hc8 : (-6569442451/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-314726019/500000000) := cos_encl2 _ (581/256) (isub (-6569442451/10000000000) (-314726019/500000000) (imul_py (-6432495879/10000000000) (-803933369/1250000000) pt61.1 hd8.1 (by norm_num)) (imul_px (-34236643/2500000000) (34236643/2500000000) pt61.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8 : (754028821/1000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (3885809131/5000000000) := sin_encl2 _ (581/256) (iadd (754028821/1000000000) (3885809131/5000000000) (imul_nn (7655340873/10000000000) (7656565599/10000000000) pt61.2 hd8.1 (by norm_num)) (imul_nx (-115052663/10000000000) (115052663/10000000000) pt61.1 hd8.2 (by norm_num)) (by norm_num))
  have hr8 : (-1974375733/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-915635699/5000000000) := imul_px (-1974375733/10000000000) (-915635699/5000000000) hp8 hc8 (by norm_num)
  have hi8 : (2142289/9765625) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (2335676827/10000000000) := imul_nn (2142289/9765625) (2335676827/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (1094506903/1000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (11842697909/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (25525960809/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (13194462537/5000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have e1 := imul_py (-4996138181/10000000000) (-4446434293/10000000000) hM hS8 (by norm_num)
  have e2 := imul_nn (13819914719/5000000000) (14513908791/5000000000) hT hI8 (by norm_num)
  have e3 := icmul (-1974375733/1250000000) (-915635699/625000000) (((8:ℕ)):ℝ) (by positivity) hr8 (by norm_num)
  have hPR : (6848685393/10000000000) ≤ PRe 8 σ t ∧ PRe 8 σ t ≤ (1986242421/2000000000) := iadd (6848685393/10000000000) (1986242421/2000000000) (iadd (22643691257/10000000000) (24581383289/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (11851457559/10000000000) (130269677/100000000) hT hS8 (by norm_num)
  have f2 := imul_py (-5566413883/5000000000) (-5184960789/5000000000) hM hI8 (by norm_num)
  have f3 := icmul (17138312/9765625) (2335676827/1250000000) (((8:ℕ)):ℝ) (by positivity) hi8 (by norm_num)
  have hPI : (3535964521/10000000000) ≤ PIm 8 σ t ∧ PIm 8 σ t ≤ (3305081989/5000000000) := isub (3535964521/10000000000) (3305081989/5000000000) (isub (22221379137/10000000000) (12079897733/5000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (6848685393/10000000000)^2 ≤ PRe 8 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (3535964521/10000000000)^2 ≤ PIm 8 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 8 σ t (37/64) (19/32) (11/10) (5042213/16777216) (6848685393/10000000000) (3535964521/10000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp8.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx6 (σ t : ℝ) (h1 : (19/32) ≤ σ) (h2 : σ ≤ (39/64)) (h3 : (341/320) ≤ t) (h4 : t ≤ (693/640)) : ZC σ t := by
  refine ⟨5, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (341/320) ≤ t ∧ t ≤ (693/640) := ⟨h3, h4⟩
  have hM : (-13/32) ≤ σ - 1 ∧ σ - 1 ≤ (-25/64) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (10997137/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11116893/16777216) := rpow_mid 2 (by norm_num) rp64 rp65 h1 h2
  have hx2 : (387257/524288) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (393543/524288) := imul_nn (387257/524288) (393543/524288) hT hL2 (by norm_num)
  have hd2 := dtrig _ (1525/2048) (3143/524288) (by norm_num) hx2
  have hc2 : (7312635619/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (3697010553/5000000000) := cos_encl2 _ (1525/2048) (isub (7312635619/10000000000) (3697010553/5000000000) (imul_nn (919157787/1250000000) (7353394429/10000000000) pt23.1 hd2.1 (by norm_num)) (imul_px (-40626677/10000000000) (40626677/10000000000) pt23.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (6732785891/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (6821071879/10000000000) := sin_encl2 _ (1525/2048) (iadd (6732785891/10000000000) (6821071879/10000000000) (imul_nn (6776867997/10000000000) (6776989773/10000000000) pt23.2 hd2.1 (by norm_num)) (imul_px (-22041053/5000000000) (22041053/5000000000) pt23.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (958657929/2000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (2449707433/5000000000) := imul_nn (958657929/2000000000) (2449707433/5000000000) hp2 hc2 (by norm_num)
  have hi2 : (275825593/625000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (4519768133/10000000000) := imul_nn (275825593/625000000) (4519768133/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (2958657929/2000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (7449707433/5000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (275825593/625000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (4519768133/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (8589621/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (8738347/16777216) := rpow_mid 3 (by norm_num) rp66 rp67 h1 h2
  have hx3 : (1227577/1048576) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (1247431/1048576) := imul_nn (1227577/1048576) (1247431/1048576) hT hL3 (by norm_num)
  have hd3 := dtrig _ (2417/2048) (9927/1048576) (by norm_num) hx3
  have hc3 : (3719912323/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (1947581423/5000000000) := cos_encl2 _ (2417/2048) (isub (3719912323/10000000000) (1947581423/5000000000) (imul_nn (951863067/2500000000) (3807622901/10000000000) pt26.1 hd3.1 (by norm_num)) (imul_px (-17507989/2000000000) (17507989/2000000000) pt26.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (9210267957/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (4641388409/5000000000) := sin_encl2 _ (2417/2048) (iadd (9210267957/10000000000) (4641388409/5000000000) (imul_nn (9246315199/10000000000) (1155841197/1250000000) pt26.2 hd3.1 (by norm_num)) (imul_px (-18023621/5000000000) (18023621/5000000000) pt26.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (952262789/5000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (63399383/312500000) := imul_nn (952262789/5000000000) (63399383/312500000) hp3 hc3 (by norm_num)
  have hi3 : (4715485039/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (2417448907/5000000000) := imul_nn (4715485039/10000000000) (2417448907/5000000000) hp3 hs3 (by norm_num)
  have hS3 : (16697815223/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (8464097561/5000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (9128694527/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (9354665947/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (7208409/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (3683129/8388608) := rpow_mid 4 (by norm_num) rp68 rp69 h1 h2
  have hx4 : (1549029/1048576) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1574171/1048576) := imul_nn (1549029/1048576) (1574171/1048576) hT hL4 (by norm_num)
  have hd4 := dtrig _ (1525/1024) (12571/1048576) (by norm_num) hx4
  have hc4 : (694935307/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (93397001/1000000000) := cos_encl2 _ (1525/1024) (isub (694935307/10000000000) (93397001/1000000000) (imul_nn (25450731/312500000) (32579277/400000000) pt29.1 hd4.1 (by norm_num)) (imul_px (-23897617/2000000000) (23897617/2000000000) pt29.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (4978147493/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (9976540299/10000000000) := sin_encl2 _ (1525/1024) (iadd (4978147493/5000000000) (9976540299/10000000000) (imul_nn (9966059517/10000000000) (1245846971/1250000000) pt29.2 hd4.1 (by norm_num)) (imul_px (-9764531/10000000000) (9764531/10000000000) pt29.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (298582191/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (205035927/5000000000) := imul_nn (298582191/10000000000) (205035927/5000000000) hp4 hc4 (by norm_num)
  have hi4 : (855553703/2000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (4380331623/10000000000) := imul_nn (855553703/2000000000) (4380331623/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (8498198707/5000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (541820843/312500000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (6703231521/5000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (1373499757/1000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (786493/2097152) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3226091/8388608) := rpow_mid 5 (by norm_num) rp70 rp71 h1 h2
  have hx5 : (1798367/1048576) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1827617/1048576) := imul_nn (1798367/1048576) (1827617/1048576) hT hL5 (by norm_num)
  have hd5 := dtrig _ (3541/2048) (14625/1048576) (by norm_num) hx5
  have hc5 : (-214152157/1250000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-287519601/2000000000) := cos_encl2 _ (3541/2048) (isub (-214152157/1250000000) (-287519601/2000000000) (imul_py (-393871063/2500000000) (-1575331009/10000000000) pt32.1 hd5.1 (by norm_num)) (imul_px (-34433251/2500000000) (34433251/2500000000) pt32.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (615761129/625000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (618567917/625000000) := sin_encl2 _ (3541/2048) (iadd (615761129/625000000) (618567917/625000000) (imul_nn (987415211/1000000000) (4937556313/5000000000) pt32.2 hd5.1 (by norm_num)) (imul_nx (-10987023/5000000000) (10987023/5000000000) pt32.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-1029483/15625000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-539141067/10000000000) := imul_px (-1029483/15625000) (-539141067/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (115464167/312500000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (3806221753/10000000000) := imul_nn (115464167/312500000) (3806221753/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (8168764147/5000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (16799125909/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (8550658193/5000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (17541219323/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have e1 := imul_py (-6824644901/10000000000) (-6381846989/10000000000) hM hS5 (by norm_num)
  have e2 := imul_nn (18223590273/10000000000) (18993851549/10000000000) hT hI5 (by norm_num)
  have e3 := icmul (-1029483/3125000) (-539141067/2000000000) (((5:ℕ)):ℝ) (by positivity) hr5 (by norm_num)
  have hPR : (2026149943/2500000000) ≤ PRe 5 σ t ∧ PRe 5 σ t ≤ (396651969/400000000) := iadd (2026149943/2500000000) (396651969/400000000) (iadd (2849736343/2500000000) (157650057/125000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (4352419647/2500000000) (4547575881/2500000000) hT hS5 (by norm_num)
  have f2 := imul_py (-142522407/200000000) (-6680201713/10000000000) hM hI5 (by norm_num)
  have f3 := icmul (115464167/62500000) (3806221753/2000000000) (((5:ℕ)):ℝ) (by positivity) hi5 (by norm_num)
  have hPI : (316173221/625000000) ≤ PIm 5 σ t ∧ PIm 5 σ t ≤ (3421078577/5000000000) := isub (316173221/625000000) (3421078577/5000000000) (isub (24089880301/10000000000) (12658211937/5000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (2026149943/2500000000)^2 ≤ PRe 5 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (316173221/625000000)^2 ≤ PIm 5 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 5 σ t (19/32) (39/64) (693/640) (3226091/8388608) (2026149943/2500000000) (316173221/625000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp5.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx7 (σ t : ℝ) (h1 : (39/64) ≤ σ) (h2 : σ ≤ (5/8)) (h3 : (341/320) ≤ t) (h4 : t ≤ (693/640)) : ZC σ t := by
  refine ⟨4, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (341/320) ≤ t ∧ t ≤ (693/640) := ⟨h3, h4⟩
  have hM : (-25/64) ≤ σ - 1 ∧ σ - 1 ≤ (-3/8) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2719669/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5498571/8388608) := rpow_mid 2 (by norm_num) rp72 rp73 h1 h2
  have hx2 : (387257/524288) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (393543/524288) := imul_nn (387257/524288) (393543/524288) hT hL2 (by norm_num)
  have hd2 := dtrig _ (1525/2048) (3143/524288) (by norm_num) hx2
  have hc2 : (7312635619/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (3697010553/5000000000) := cos_encl2 _ (1525/2048) (isub (7312635619/10000000000) (3697010553/5000000000) (imul_nn (919157787/1250000000) (7353394429/10000000000) pt23.1 hd2.1 (by norm_num)) (imul_px (-40626677/10000000000) (40626677/10000000000) pt23.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (6732785891/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (6821071879/10000000000) := sin_encl2 _ (1525/2048) (iadd (6732785891/10000000000) (6821071879/10000000000) (imul_nn (6776867997/10000000000) (6776989773/10000000000) pt23.2 hd2.1 (by norm_num)) (imul_px (-22041053/5000000000) (22041053/5000000000) pt23.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (4741656399/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (969327689/2000000000) := imul_nn (4741656399/10000000000) (969327689/2000000000) hp2 hc2 (by norm_num)
  have hi2 : (4365670459/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (223554063/500000000) := imul_nn (4365670459/10000000000) (223554063/500000000) hp2 hs2 (by norm_num)
  have hS2 : (14741656399/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (2969327689/2000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (4365670459/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (223554063/500000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (8443431/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4294813/8388608) := rpow_mid 3 (by norm_num) rp74 rp75 h1 h2
  have hx3 : (1227577/1048576) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (1247431/1048576) := imul_nn (1227577/1048576) (1247431/1048576) hT hL3 (by norm_num)
  have hd3 := dtrig _ (2417/2048) (9927/1048576) (by norm_num) hx3
  have hc3 : (3719912323/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (1947581423/5000000000) := cos_encl2 _ (2417/2048) (isub (3719912323/10000000000) (1947581423/5000000000) (imul_nn (951863067/2500000000) (3807622901/10000000000) pt26.1 hd3.1 (by norm_num)) (imul_px (-17507989/2000000000) (17507989/2000000000) pt26.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (9210267957/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (4641388409/5000000000) := sin_encl2 _ (2417/2048) (iadd (9210267957/10000000000) (4641388409/5000000000) (imul_nn (9246315199/10000000000) (1155841197/1250000000) pt26.2 hd3.1 (by norm_num)) (imul_px (-18023621/5000000000) (18023621/5000000000) pt26.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (1872111739/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (498562933/2500000000) := imul_nn (1872111739/10000000000) (498562933/2500000000) hp3 hc3 (by norm_num)
  have hi3 : (4635230421/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (1188152747/2500000000) := imul_nn (4635230421/10000000000) (1188152747/2500000000) hp3 hs3 (by norm_num)
  have hS3 : (8306884069/5000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (16840890177/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (112511261/125000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (1152961531/1250000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (1763487/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (3604207/8388608) := rpow_mid 4 (by norm_num) rp76 rp77 h1 h2
  have hx4 : (1549029/1048576) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1574171/1048576) := imul_nn (1549029/1048576) (1574171/1048576) hT hL4 (by norm_num)
  have hd4 := dtrig _ (1525/1024) (12571/1048576) (by norm_num) hx4
  have hc4 : (694935307/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (93397001/1000000000) := cos_encl2 _ (1525/1024) (isub (694935307/10000000000) (93397001/1000000000) (imul_nn (25450731/312500000) (32579277/400000000) pt29.1 hd4.1 (by norm_num)) (imul_px (-23897617/2000000000) (23897617/2000000000) pt29.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (4978147493/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (9976540299/10000000000) := sin_encl2 _ (1525/1024) (iadd (4978147493/5000000000) (9976540299/10000000000) (imul_nn (9966059517/10000000000) (1245846971/1250000000) pt29.2 hd4.1 (by norm_num)) (imul_px (-9764531/10000000000) (9764531/10000000000) pt29.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (73046051/2500000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (100321211/2500000000) := imul_nn (73046051/2500000000) (100321211/2500000000) hp4 hc4 (by norm_num)
  have hi4 : (4186104959/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (2143234991/5000000000) := imul_nn (4186104959/10000000000) (2143234991/5000000000) hp4 hs4 (by norm_num)
  have hS4 : (8452976171/5000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (17242175021/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (13187005839/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (1351016223/1000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have e1 := imul_py (-3367612309/5000000000) (-198116629/312500000) hM hS4 (by norm_num)
  have e2 := imul_nn (14052403097/10000000000) (731448627/500000000) hT hI4 (by norm_num)
  have e3 := icmul (73046051/625000000) (100321211/625000000) (((4:ℕ)):ℝ) (by positivity) hr4 (by norm_num)
  have hPR : (1697183059/2000000000) ≤ PRe 4 σ t ∧ PRe 4 σ t ≤ (2473594947/2500000000) := iadd (1697183059/2000000000) (2473594947/2500000000) (iadd (7317178479/10000000000) (2072310103/2500000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (2251925683/1250000000) (233375533/125000000) hT hS4 (by norm_num)
  have f2 := imul_py (-2638703561/5000000000) (-4945127189/10000000000) hM hI4 (by norm_num)
  have f3 := icmul (4186104959/2500000000) (2143234991/1250000000) (((4:ℕ)):ℝ) (by positivity) hi4 (by norm_num)
  have hPI : (232586109/400000000) ≤ PIm 4 σ t ∧ PIm 4 σ t ≤ (3601514963/5000000000) := isub (232586109/400000000) (3601514963/5000000000) (isub (22960532653/10000000000) (11973724881/5000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (1697183059/2000000000)^2 ≤ PRe 4 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (232586109/400000000)^2 ≤ PIm 4 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 4 σ t (39/64) (5/8) (693/640) (3604207/8388608) (1697183059/2000000000) (232586109/400000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp4.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx8 (σ t : ℝ) (h1 : (19/32) ≤ σ) (h2 : σ ≤ (39/64)) (h3 : (693/640) ≤ t) (h4 : t ≤ (11/10)) : ZC σ t := by
  refine ⟨5, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (693/640) ≤ t ∧ t ≤ (11/10) := ⟨h3, h4⟩
  have hM : (-13/32) ≤ σ - 1 ∧ σ - 1 ≤ (-25/64) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (10997137/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11116893/16777216) := rpow_mid 2 (by norm_num) rp64 rp65 h1 h2
  have hx2 : (196669/262144) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (199875/262144) := imul_nn (196669/262144) (199875/262144) hT hL2 (by norm_num)
  have hd2 := dtrig _ (1549/2048) (1603/262144) (by norm_num) hx2
  have hc2 : (7231372393/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (731543859/1000000000) := cos_encl2 _ (1549/2048) (isub (7231372393/10000000000) (731543859/1000000000) (imul_nn (7273337497/10000000000) (3636736743/5000000000) pt53.1 hd2.1 (by norm_num)) (imul_px (-2622819/625000000) (2622819/625000000) pt53.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (6818089751/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (863396507/1250000000) := sin_encl2 _ (1549/2048) (iadd (6818089751/10000000000) (863396507/1250000000) (imul_nn (6862566749/10000000000) (3431347529/5000000000) pt53.2 hd2.1 (by norm_num)) (imul_px (-22238499/5000000000) (22238499/5000000000) pt53.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (474002319/1000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (4847344641/10000000000) := imul_nn (474002319/1000000000) (4847344641/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (8938249/20000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (4576819699/10000000000) := imul_nn (8938249/20000000) (4576819699/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (1474002319/1000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (14847344641/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (8938249/20000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (4576819699/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (8589621/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (8738347/16777216) := rpow_mid 3 (by norm_num) rp66 rp67 h1 h2
  have hx3 : (77961/65536) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (79223/65536) := imul_nn (77961/65536) (79223/65536) hT hL3 (by norm_num)
  have hd3 := dtrig _ (307/256) (631/65536) (by norm_num) hx3
  have hc3 : (1770488749/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (3720570191/10000000000) := cos_encl2 _ (307/256) (isub (1770488749/5000000000) (3720570191/10000000000) (imul_nn (726137939/2000000000) (1815428997/5000000000) pt54.1 hd3.1 (by norm_num)) (imul_px (-89712197/10000000000) (89712197/10000000000) pt54.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (9282166231/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (1169064509/1250000000) := sin_encl2 _ (307/256) (iadd (9282166231/10000000000) (1169064509/1250000000) (imul_nn (9317125207/10000000000) (1164694637/1250000000) pt54.2 hd3.1 (by norm_num)) (imul_px (-273117/78125000) (273117/78125000) pt54.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (453228573/2500000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (968922179/5000000000) := imul_nn (453228573/2500000000) (968922179/5000000000) hp3 hc3 (by norm_num)
  have hi3 : (1188073903/2500000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (4871221231/10000000000) := imul_nn (1188073903/2500000000) (4871221231/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (8276468741/5000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (16785188999/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (576338757/625000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (944804093/1000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (7208409/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (3683129/8388608) := rpow_mid 4 (by norm_num) rp68 rp69 h1 h2
  have hx4 : (787007/524288) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (799681/524288) := imul_nn (787007/524288) (799681/524288) hT hL4 (by norm_num)
  have hd4 := dtrig _ (3099/2048) (6337/524288) (by norm_num) hx4
  have hc4 : (227549231/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (174119203/2500000000) := cos_encl2 _ (3099/2048) (isub (227549231/5000000000) (174119203/2500000000) (imul_nn (287883303/5000000000) (143952167/2500000000) pt55.1 hd4.1 (by norm_num)) (imul_px (-7541759/625000000) (7541759/625000000) pt55.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (249392987/250000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (9990368179/10000000000) := sin_encl2 _ (3099/2048) (iadd (249392987/250000000) (9990368179/10000000000) (imul_nn (2495669801/2500000000) (1996681691/2000000000) pt55.2 hd4.1 (by norm_num)) (imul_px (-1739931/2500000000) (1739931/2500000000) pt55.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (195535173/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (76449333/2500000000) := imul_nn (195535173/10000000000) (76449333/2500000000) hp4 hc4 (by norm_num)
  have hi4 : (4286114339/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (4386402937/10000000000) := imul_nn (4286114339/10000000000) (4386402937/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (3349694531/2000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (17090986331/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (13507534451/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (13834443867/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (786493/2097152) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3226091/8388608) := rpow_mid 5 (by norm_num) rp70 rp71 h1 h2
  have hx5 : (456737/262144) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (464095/262144) := imul_nn (456737/262144) (464095/262144) hT hL5 (by norm_num)
  have hd5 := dtrig _ (3597/2048) (3679/262144) (by norm_num) hx5
  have hc5 : (-1982817959/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-1706768901/10000000000) := cos_encl2 _ (3597/2048) (isub (-1982817959/10000000000) (-1706768901/10000000000) (imul_py (-1844884273/10000000000) (-1844702587/10000000000) pt56.1 hd5.1 (by norm_num)) (imul_px (-68966843/5000000000) (68966843/5000000000) pt56.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (4900743677/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (9854238469/10000000000) := sin_encl2 _ (3597/2048) (iadd (4900743677/5000000000) (9854238469/10000000000) (imul_nn (9827378961/10000000000) (4914173431/5000000000) pt56.2 hd5.1 (by norm_num)) (imul_nx (-25891607/10000000000) (25891607/10000000000) pt56.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-762552163/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-320043991/5000000000) := imul_px (-762552163/10000000000) (-320043991/5000000000) hp5 hc5 (by norm_num)
  have hi5 : (1837921427/5000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (378974319/1000000000) := imul_nn (1837921427/5000000000) (378974319/1000000000) hp5 hs5 (by norm_num)
  have hS5 : (3996480123/2500000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (16450898349/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (3436675461/2000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (17624187057/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have e1 := imul_py (-1336635491/2000000000) (-195140631/312500000) hM hS5 (by norm_num)
  have e2 := imul_nn (9303187869/5000000000) (19386605763/10000000000) hT hI5 (by norm_num)
  have e3 := icmul (-762552163/2000000000) (-320043991/1000000000) (((5:ℕ)):ℝ) (by positivity) hr5 (by norm_num)
  have hPR : (2027609367/2500000000) ≤ PRe 5 σ t ∧ PRe 5 σ t ≤ (9941665661/10000000000) := iadd (2027609367/2500000000) (9941665661/10000000000) (iadd (11923198283/10000000000) (13142105571/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (4327438633/2500000000) (2261998523/1250000000) hT hS5 (by norm_num)
  have f2 := imul_py (-894978249/1250000000) (-6712256759/10000000000) hM hI5 (by norm_num)
  have f3 := icmul (1837921427/1000000000) (378974319/200000000) (((5:ℕ)):ℝ) (by positivity) hi5 (by norm_num)
  have hPI : (5073295341/10000000000) ≤ PIm 5 σ t ∧ PIm 5 σ t ≤ (3438299953/5000000000) := isub (5073295341/10000000000) (3438299953/5000000000) (isub (24022011291/10000000000) (789244193/312500000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (2027609367/2500000000)^2 ≤ PRe 5 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (5073295341/10000000000)^2 ≤ PIm 5 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 5 σ t (19/32) (39/64) (11/10) (3226091/8388608) (2027609367/2500000000) (5073295341/10000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp5.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx9 (σ t : ℝ) (h1 : (39/64) ≤ σ) (h2 : σ ≤ (5/8)) (h3 : (693/640) ≤ t) (h4 : t ≤ (11/10)) : ZC σ t := by
  refine ⟨5, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (693/640) ≤ t ∧ t ≤ (11/10) := ⟨h3, h4⟩
  have hM : (-25/64) ≤ σ - 1 ∧ σ - 1 ≤ (-3/8) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2719669/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5498571/8388608) := rpow_mid 2 (by norm_num) rp72 rp73 h1 h2
  have hx2 : (196669/262144) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (199875/262144) := imul_nn (196669/262144) (199875/262144) hT hL2 (by norm_num)
  have hd2 := dtrig _ (1549/2048) (1603/262144) (by norm_num) hx2
  have hc2 : (7231372393/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (731543859/1000000000) := cos_encl2 _ (1549/2048) (isub (7231372393/10000000000) (731543859/1000000000) (imul_nn (7273337497/10000000000) (3636736743/5000000000) pt53.1 hd2.1 (by norm_num)) (imul_px (-2622819/625000000) (2622819/625000000) pt53.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (6818089751/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (863396507/1250000000) := sin_encl2 _ (1549/2048) (iadd (6818089751/10000000000) (863396507/1250000000) (imul_nn (6862566749/10000000000) (3431347529/5000000000) pt53.2 hd2.1 (by norm_num)) (imul_px (-22238499/5000000000) (22238499/5000000000) pt53.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (4688963729/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (4795129119/10000000000) := imul_nn (4688963729/10000000000) (4795129119/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (884196631/2000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (1131879567/2500000000) := imul_nn (884196631/2000000000) (1131879567/2500000000) hp2 hs2 (by norm_num)
  have hS2 : (14688963729/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (14795129119/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (884196631/2000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (1131879567/2500000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (8443431/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4294813/8388608) := rpow_mid 3 (by norm_num) rp74 rp75 h1 h2
  have hx3 : (77961/65536) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (79223/65536) := imul_nn (77961/65536) (79223/65536) hT hL3 (by norm_num)
  have hd3 := dtrig _ (307/256) (631/65536) (by norm_num) hx3
  have hc3 : (1770488749/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (3720570191/10000000000) := cos_encl2 _ (307/256) (isub (1770488749/5000000000) (3720570191/10000000000) (imul_nn (726137939/2000000000) (1815428997/5000000000) pt54.1 hd3.1 (by norm_num)) (imul_px (-89712197/10000000000) (89712197/10000000000) pt54.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (9282166231/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (1169064509/1250000000) := sin_encl2 _ (307/256) (iadd (9282166231/10000000000) (1169064509/1250000000) (imul_nn (9317125207/10000000000) (1164694637/1250000000) pt54.2 hd3.1 (by norm_num)) (imul_px (-273117/78125000) (273117/78125000) pt54.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (89102981/500000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (119053969/625000000) := imul_nn (89102981/500000000) (119053969/625000000) hp3 hc3 (by norm_num)
  have hi3 : (9342829/20000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (1197079051/2500000000) := imul_nn (9342829/20000000) (1197079051/2500000000) hp3 hs3 (by norm_num)
  have hS3 : (16471023349/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (16699992623/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (1818479531/2000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (1164479309/1250000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (1763487/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (3604207/8388608) := rpow_mid 4 (by norm_num) rp76 rp77 h1 h2
  have hx4 : (787007/524288) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (799681/524288) := imul_nn (787007/524288) (799681/524288) hT hL4 (by norm_num)
  have hd4 := dtrig _ (3099/2048) (6337/524288) (by norm_num) hx4
  have hc4 : (227549231/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (174119203/2500000000) := cos_encl2 _ (3099/2048) (isub (227549231/5000000000) (174119203/2500000000) (imul_nn (287883303/5000000000) (143952167/2500000000) pt55.1 hd4.1 (by norm_num)) (imul_px (-7541759/625000000) (7541759/625000000) pt55.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (249392987/250000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (9990368179/10000000000) := sin_encl2 _ (3099/2048) (iadd (249392987/250000000) (9990368179/10000000000) (imul_nn (2495669801/2500000000) (1996681691/2000000000) pt55.2 hd4.1 (by norm_num)) (imul_px (-1739931/2500000000) (1739931/2500000000) pt55.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (191345267/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (149622357/5000000000) := imul_nn (191345267/10000000000) (149622357/5000000000) hp4 hc4 (by norm_num)
  have hi4 : (83885439/200000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (2682757/6250000) := imul_nn (83885439/200000000) (2682757/6250000) hp4 hs4 (by norm_num)
  have hS4 : (2082796077/1250000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (16999237337/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (2657333921/2000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (1701030709/1250000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (6135691/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (6291949/16777216) := rpow_mid 5 (by norm_num) rp78 rp79 h1 h2
  have hx5 : (456737/262144) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (464095/262144) := imul_nn (456737/262144) (464095/262144) hT hL5 (by norm_num)
  have hd5 := dtrig _ (3597/2048) (3679/262144) (by norm_num) hx5
  have hc5 : (-1982817959/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-1706768901/10000000000) := cos_encl2 _ (3597/2048) (isub (-1982817959/10000000000) (-1706768901/10000000000) (imul_py (-1844884273/10000000000) (-1844702587/10000000000) pt56.1 hd5.1 (by norm_num)) (imul_px (-68966843/5000000000) (68966843/5000000000) pt56.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (4900743677/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (9854238469/10000000000) := sin_encl2 _ (3597/2048) (iadd (4900743677/5000000000) (9854238469/10000000000) (imul_nn (9827378961/10000000000) (4914173431/5000000000) pt56.2 hd5.1 (by norm_num)) (imul_nx (-25891607/10000000000) (25891607/10000000000) pt56.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-148723/2000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-624192153/10000000000) := imul_px (-148723/2000000) (-624192153/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (3584557637/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (1847814497/5000000000) := imul_nn (3584557637/10000000000) (1847814497/5000000000) hp5 hs5 (by norm_num)
  have hS5 : (994922101/625000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (255860081/156250000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (8435613621/5000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (8651937333/5000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have e1 := imul_py (-255860081/400000000) (-2984766303/5000000000) hM hS5 (by norm_num)
  have e2 := imul_nn (18268375747/10000000000) (19034262133/10000000000) hT hI5 (by norm_num)
  have e3 := icmul (-148723/400000) (-624192153/2000000000) (((5:ℕ)):ℝ) (by positivity) hr5 (by norm_num)
  have hPR : (4076899361/5000000000) ≤ PRe 5 σ t ∧ PRe 5 σ t ≤ (4971884381/5000000000) := iadd (4076899361/5000000000) (4971884381/5000000000) (iadd (5935936861/5000000000) (13064729527/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (17237025399/10000000000) (18012549703/10000000000) hT hS5 (by norm_num)
  have f2 := imul_py (-3379663021/5000000000) (-1265342043/2000000000) hM hI5 (by norm_num)
  have f3 := icmul (3584557637/2000000000) (1847814497/1000000000) (((5:ℕ)):ℝ) (by positivity) hi5 (by norm_num)
  have hPI : (1271397661/2500000000) ≤ PIm 5 σ t ∧ PIm 5 σ t ≤ (171227189/250000000) := isub (1271397661/2500000000) (171227189/250000000) (isub (11781867807/5000000000) (4954375149/2000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (4076899361/5000000000)^2 ≤ PRe 5 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (1271397661/2500000000)^2 ≤ PIm 5 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 5 σ t (39/64) (5/8) (11/10) (6291949/16777216) (4076899361/5000000000) (1271397661/2500000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp5.2 hdR hdI (by norm_num)

theorem cover (σ t : ℝ) (h1 : (9/16) ≤ σ) (h2 : σ ≤ (5/8)) (h3 : (341/320) ≤ t) (h4 : t ≤ (11/10)) : ZC σ t := by
  rcases le_total σ (19/32) with g1 | g1
  · 
    rcases le_total t (693/640) with g2 | g2
    · 
      rcases le_total σ (37/64) with g3 | g3
      · 
        rcases le_total t (275/256) with g4 | g4
        · 
          exact bx0 σ t h1 g3 h3 g4
        · 
          exact bx1 σ t h1 g3 g4 g2
      · 
        exact bx2 σ t g3 g1 h3 g2
    · 
      rcases le_total σ (37/64) with g5 | g5
      · 
        rcases le_total t (1397/1280) with g6 | g6
        · 
          exact bx3 σ t h1 g5 g2 g6
        · 
          exact bx4 σ t h1 g5 g6 h4
      · 
        exact bx5 σ t g5 g1 g2 h4
  · 
    rcases le_total t (693/640) with g7 | g7
    · 
      rcases le_total σ (39/64) with g8 | g8
      · 
        exact bx6 σ t g1 g8 h3 g7
      · 
        exact bx7 σ t g8 h2 h3 g7
    · 
      rcases le_total σ (39/64) with g9 | g9
      · 
        exact bx8 σ t g1 g9 g7 h4
      · 
        exact bx9 σ t g9 h2 g7 h4

theorem zeta_ne_zero_rect (s : ℂ) : (9/16) ≤ s.re → s.re ≤ (5/8) → (341/320) ≤ |s.im| → |s.im| ≤ (11/10) → riemannZeta s ≠ 0 := by
  intro h1 h2 h0 h3
  exact zeta_of_ZC s (by linarith) (by linarith) (cover s.re |s.im| h1 h2 h0 h3)

end RB_T110_c44
end EM

#print axioms EM.RB_T110_c44.zeta_ne_zero_rect
