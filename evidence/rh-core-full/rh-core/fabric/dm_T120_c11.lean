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

namespace RB_T120_c11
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

theorem pt0 : ((8646378809/10000000000) ≤ Real.cos (539/1024) ∧ Real.cos (539/1024) ≤ (864637881/1000000000)) ∧ ((5023955959/10000000000) ≤ Real.sin (539/1024) ∧ Real.sin (539/1024) ≤ (125598899/250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp1 : (11609075/16777216) ≤ (((2:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 2 (by norm_num) (17/32) 17 32 (11609075/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp2 : (((2:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (5931643/8388608) :=
  rpow_hi 2 (by norm_num) (1/2) 16 32 (5931643/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt3 : ((6715685073/10000000000) ≤ Real.cos (1709/2048) ∧ Real.cos (1709/2048) ≤ (3357842537/5000000000)) ∧ ((7409424673/10000000000) ≤ Real.sin (1709/2048) ∧ Real.sin (1709/2048) ≤ (3704712337/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp4 : (146241/262144) ≤ (((3:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 3 (by norm_num) (17/32) 17 32 (146241/262144) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp5 : (((3:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (9686333/16777216) :=
  rpow_hi 3 (by norm_num) (1/2) 16 32 (9686333/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt6 : ((4951973303/10000000000) ≤ Real.cos (539/512) ∧ Real.cos (539/512) ≤ (618996663/1250000000)) ∧ ((8687805269/10000000000) ≤ Real.sin (539/512) ∧ Real.sin (539/512) ≤ (868780527/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp7 : (2008239/4194304) ≤ (((4:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 4 (by norm_num) (17/32) 17 32 (2008239/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp8 : (((4:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (4194305/8388608) :=
  rpow_hi 4 (by norm_num) (1/2) 16 32 (4194305/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt9 : ((1708045011/5000000000) ≤ Real.cos (2503/2048) ∧ Real.cos (2503/2048) ≤ (3416090023/10000000000)) ∧ ((469921081/500000000) ≤ Real.sin (2503/2048) ∧ Real.sin (2503/2048) ≤ (9398421621/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp10 : (3567483/8388608) ≤ (((5:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 5 (by norm_num) (17/32) 17 32 (3567483/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp11 : (((5:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (3751501/8388608) :=
  rpow_hi 5 (by norm_num) (1/2) 16 32 (3751501/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt12 : ((2084173387/10000000000) ≤ Real.cos (2787/2048) ∧ Real.cos (2787/2048) ≤ (521043347/2500000000)) ∧ ((9780399853/10000000000) ≤ Real.sin (2787/2048) ∧ Real.sin (2787/2048) ≤ (4890199927/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp13 : (6476299/16777216) ≤ (((6:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 6 (by norm_num) (17/32) 17 32 (6476299/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp14 : (((6:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (856159/2097152) :=
  rpow_hi 6 (by norm_num) (1/2) 16 32 (856159/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt15 : ((8579395543/10000000000) ≤ Real.cos (1105/2048) ∧ Real.cos (1105/2048) ≤ (1072424443/1250000000)) ∧ ((5137506409/10000000000) ≤ Real.sin (1105/2048) ∧ Real.sin (1105/2048) ≤ (513750641/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt16 : ((6562332473/10000000000) ≤ Real.cos (1751/2048) ∧ Real.cos (1751/2048) ≤ (3281166237/5000000000)) ∧ ((117899703/156250000) ≤ Real.sin (1751/2048) ∧ Real.sin (1751/2048) ≤ (7545580993/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt17 : ((236275469/500000000) ≤ Real.cos (2209/2048) ∧ Real.cos (2209/2048) ≤ (4725509381/10000000000)) ∧ ((1101629199/1250000000) ≤ Real.sin (2209/2048) ∧ Real.sin (2209/2048) ≤ (8813033593/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt18 : ((3130045679/10000000000) ≤ Real.cos (2565/2048) ∧ Real.cos (2565/2048) ≤ (39125571/125000000)) ∧ ((9497516203/10000000000) ≤ Real.sin (2565/2048) ∧ Real.sin (2565/2048) ≤ (2374379051/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt19 : ((219793059/1250000000) ≤ Real.cos (2855/2048) ∧ Real.cos (2855/2048) ≤ (1758344473/10000000000)) ∧ ((1968839503/2000000000) ≤ Real.sin (2855/2048) ∧ Real.sin (2855/2048) ≤ (2461049379/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt20 : ((1722862897/2000000000) ≤ Real.cos (1091/2048) ∧ Real.cos (1091/2048) ≤ (4307157243/5000000000)) ∧ ((5078738617/10000000000) ≤ Real.sin (1091/2048) ∧ Real.sin (1091/2048) ≤ (2539369309/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp21 : (2840079/4194304) ≤ (((2:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 2 (by norm_num) (9/16) 18 32 (2840079/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp22 : (((2:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (1451135/2097152) :=
  rpow_hi 2 (by norm_num) (17/32) 17 32 (1451135/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt23 : ((663935781/1000000000) ≤ Real.cos (865/1024) ∧ Real.cos (865/1024) ≤ (6639357811/10000000000)) ∧ ((7477895951/10000000000) ≤ Real.sin (865/1024) ∧ Real.sin (865/1024) ≤ (467368497/625000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp24 : (9043553/16777216) ≤ (((3:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 3 (by norm_num) (9/16) 18 32 (9043553/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp25 : (((3:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (9359429/16777216) :=
  rpow_hi 3 (by norm_num) (17/32) 17 32 (9359429/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt26 : ((1209252447/2500000000) ≤ Real.cos (2183/2048) ∧ Real.cos (2183/2048) ≤ (4837009789/10000000000)) ∧ ((1094041649/1250000000) ≤ Real.sin (2183/2048) ∧ Real.sin (2183/2048) ≤ (8752333193/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp27 : (7692385/16777216) ≤ (((4:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 4 (by norm_num) (9/16) 18 32 (7692385/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp28 : (((4:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (8032961/16777216) :=
  rpow_hi 4 (by norm_num) (17/32) 17 32 (8032961/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt29 : ((65468857/200000000) ≤ Real.cos (1267/1024) ∧ Real.cos (1267/1024) ≤ (3273442851/10000000000)) ∧ ((590565711/625000000) ≤ Real.sin (1267/1024) ∧ Real.sin (1267/1024) ≤ (9449051377/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp30 : (1696247/4194304) ≤ (((5:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 5 (by norm_num) (9/16) 18 32 (1696247/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp31 : (((5:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (7134971/16777216) :=
  rpow_hi 5 (by norm_num) (17/32) 17 32 (7134971/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt32 : ((1921523721/10000000000) ≤ Real.cos (2821/2048) ∧ Real.cos (2821/2048) ≤ (960761861/5000000000)) ∧ ((1226706379/1250000000) ≤ Real.sin (2821/2048) ∧ Real.sin (2821/2048) ≤ (9813651033/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp33 : (765455/2097152) ≤ (((6:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 6 (by norm_num) (9/16) 18 32 (765455/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp34 : (((6:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (404769/1048576) :=
  rpow_hi 6 (by norm_num) (17/32) 17 32 (404769/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt35 : ((53209273/62500000) ≤ Real.cos (1131/2048) ∧ Real.cos (1131/2048) ≤ (8513483681/10000000000)) ∧ ((1311501897/2500000000) ≤ Real.sin (1131/2048) ∧ Real.sin (1131/2048) ≤ (5246007589/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt36 : ((3203110023/5000000000) ≤ Real.cos (1793/2048) ∧ Real.cos (1793/2048) ≤ (6406220047/10000000000)) ∧ ((3839281987/5000000000) ≤ Real.sin (1793/2048) ∧ Real.sin (1793/2048) ≤ (307142559/400000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt37 : ((1123970219/2500000000) ≤ Real.cos (1131/1024) ∧ Real.cos (1131/1024) ≤ (4495880877/10000000000)) ∧ ((4466179999/5000000000) ≤ Real.sin (1131/1024) ∧ Real.sin (1131/1024) ≤ (8932359999/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt38 : ((22196351/78125000) ≤ Real.cos (2627/2048) ∧ Real.cos (2627/2048) ≤ (2841132929/10000000000)) ∧ ((4793953579/5000000000) ≤ Real.sin (2627/2048) ∧ Real.sin (2627/2048) ≤ (9587907159/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt39 : ((712872247/5000000000) ≤ Real.cos (731/512) ∧ Real.cos (731/512) ≤ (285148899/2000000000)) ∧ ((4948920403/5000000000) ≤ Real.sin (731/512) ∧ Real.sin (731/512) ≤ (9897840807/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt40 : ((50034351/2500000000) ≤ Real.cos (397/256) ∧ Real.cos (397/256) ≤ (40027481/2000000000)) ∧ ((199959941/200000000) ≤ Real.sin (397/256) ∧ Real.sin (397/256) ≤ (9997997051/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp41 : (5967073/16777216) ≤ (((7:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 7 (by norm_num) (17/32) 17 32 (5967073/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp42 : (((7:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (3170597/8388608) :=
  rpow_hi 7 (by norm_num) (1/2) 16 32 (3170597/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt43 : ((8443584609/10000000000) ≤ Real.cos (579/1024) ∧ Real.cos (579/1024) ≤ (844358461/1000000000)) ∧ ((5357786757/10000000000) ≤ Real.sin (579/1024) ∧ Real.sin (579/1024) ≤ (2678893379/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp44 : (5867745/8388608) ≤ (((2:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 2 (by norm_num) (33/64) 33 64 (5867745/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp45 : (((2:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (5931643/8388608) :=
  rpow_hi 2 (by norm_num) (1/2) 32 64 (5931643/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt46 : ((780926681/1250000000) ≤ Real.cos (1835/2048) ∧ Real.cos (1835/2048) ≤ (6247413449/10000000000)) ∧ ((7808317693/10000000000) ≤ Real.sin (1835/2048) ∧ Real.sin (1835/2048) ≤ (3904158847/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp47 : (9521473/16777216) ≤ (((3:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 3 (by norm_num) (33/64) 33 64 (9521473/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp48 : (((3:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (9686333/16777216) :=
  rpow_hi 3 (by norm_num) (1/2) 32 64 (9686333/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt49 : ((1064706053/2500000000) ≤ Real.cos (579/512) ∧ Real.cos (579/512) ≤ (4258824213/10000000000)) ∧ ((9047785161/10000000000) ≤ Real.sin (579/512) ∧ Real.sin (579/512) ≤ (4523892581/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp50 : (8208855/16777216) ≤ (((4:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 4 (by norm_num) (33/64) 33 64 (8208855/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp51 : (((4:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (4194305/8388608) :=
  rpow_hi 4 (by norm_num) (1/2) 32 64 (4194305/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt52 : ((638584417/2500000000) ≤ Real.cos (21/16) ∧ Real.cos (21/16) ≤ (2554337669/10000000000)) ∧ ((4834132783/5000000000) ≤ Real.sin (21/16) ∧ Real.sin (21/16) ≤ (9668265567/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp53 : (1829167/4194304) ≤ (((5:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 5 (by norm_num) (33/64) 33 64 (1829167/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp54 : (((5:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (3751501/8388608) :=
  rpow_hi 5 (by norm_num) (1/2) 32 64 (3751501/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp55 : (11609075/16777216) ≤ (((2:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 2 (by norm_num) (17/32) 34 64 (11609075/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp56 : (((2:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (11735495/16777216) :=
  rpow_hi 2 (by norm_num) (33/64) 33 64 (11735495/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp57 : (146241/262144) ≤ (((3:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 3 (by norm_num) (17/32) 34 64 (146241/262144) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp58 : (((3:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (4760739/8388608) :=
  rpow_hi 3 (by norm_num) (33/64) 33 64 (4760739/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp59 : (2008239/4194304) ≤ (((4:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 4 (by norm_num) (17/32) 34 64 (2008239/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp60 : (((4:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (2052215/4194304) :=
  rpow_hi 4 (by norm_num) (33/64) 33 64 (2052215/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx0 (σ t : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (17/32)) (h3 : (3/4) ≤ t) (h4 : t ≤ (123/160)) : ZC σ t := by
  refine ⟨6, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (3/4) ≤ t ∧ t ≤ (123/160) := ⟨h3, h4⟩
  have hM : (-1/2) ≤ σ - 1 ∧ σ - 1 ≤ (-15/32) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11609075/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5931643/8388608) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2 : (545113/1048576) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (558759/1048576) := imul_nn (545113/1048576) (558759/1048576) hT hL2 (by norm_num)
  have hd2 := dtrig _ (539/1024) (6823/1048576) (by norm_num) hx2
  have hc2 : (4306752643/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (8679069289/10000000000) := cos_encl2 _ (539/1024) (isub (4306752643/5000000000) (8679069289/10000000000) (imul_nn (1729239153/2000000000) (864637881/1000000000) pt0.1 hd2.1 (by norm_num)) (imul_px (-32690479/10000000000) (32690479/10000000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (2483794153/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (1016043451/2000000000) := sin_encl2 _ (539/1024) (iadd (2483794153/5000000000) (1016043451/2000000000) (imul_nn (5023849601/10000000000) (125598899/250000000) pt0.2 hd2.1 (by norm_num)) (imul_px (-11252259/2000000000) (11252259/2000000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (2980078127/5000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (1534257549/2500000000) := imul_nn (2980078127/5000000000) (1534257549/2500000000) hp2 hc2 (by norm_num)
  have hi2 : (343734653/1000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (1796128459/5000000000) := imul_nn (343734653/1000000000) (1796128459/5000000000) hp2 hs2 (by norm_num)
  have hS2 : (7980078127/5000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (4034257549/2500000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (343734653/1000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (1796128459/5000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (146241/262144) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9686333/16777216) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3 : (863983/1048576) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (886033/1048576) := imul_nn (863983/1048576) (886033/1048576) hT hL3 (by norm_num)
  have hd3 := dtrig _ (1709/2048) (11025/1048576) (by norm_num) hx3
  have hc3 : (6637409251/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (6793589687/10000000000) := cos_encl2 _ (1709/2048) (isub (6637409251/10000000000) (6793589687/10000000000) (imul_nn (839414233/1250000000) (3357842537/5000000000) pt3.1 hd3.1 (by norm_num)) (imul_px (-77904613/10000000000) (77904613/10000000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (7338404663/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (7480035129/10000000000) := sin_encl2 _ (1709/2048) (iadd (7338404663/10000000000) (7480035129/10000000000) (imul_nn (3704507559/5000000000) (3704712337/5000000000) pt3.2 hd3.1 (by norm_num)) (imul_px (-14122091/2000000000) (14122091/2000000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (3702779259/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (3922281979/10000000000) := imul_nn (3702779259/10000000000) (3922281979/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (818768033/2000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (1079650389/2500000000) := imul_nn (818768033/2000000000) (1079650389/2500000000) hp3 hs3 (by norm_num)
  have hS3 : (19662935513/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (802372487/400000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (1506237339/2000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (3955429237/5000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (2008239/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (4194305/8388608) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4 : (545113/524288) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (558759/524288) := imul_nn (545113/524288) (558759/524288) hT hL4 (by norm_num)
  have hd4 := dtrig _ (539/512) (6823/524288) (by norm_num) hx4
  have hc4 : (4838492263/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (506503501/1000000000) := cos_encl2 _ (539/512) (isub (4838492263/10000000000) (506503501/1000000000) (imul_nn (4951553969/10000000000) (618996663/1250000000) pt6.1 hd4.1 (by norm_num)) (imul_px (-56530853/5000000000) (56530853/5000000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (4311312699/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (8752249457/10000000000) := sin_encl2 _ (539/512) (iadd (4311312699/5000000000) (8752249457/10000000000) (imul_nn (1737413917/2000000000) (868780527/1000000000) pt6.2 hd4.1 (by norm_num)) (imul_px (-64444187/10000000000) (64444187/10000000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (2316677299/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (2532518109/10000000000) := imul_nn (2316677299/10000000000) (2532518109/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (2064262939/5000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (1094031443/2500000000) := imul_nn (2064262939/5000000000) (1094031443/2500000000) hp4 hs4 (by norm_num)
  have hS4 : (5494903203/2500000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (5647957571/2500000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (11659712573/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (6143492123/5000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (3567483/8388608) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3751501/8388608) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5 : (1265713/1048576) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1297359/1048576) := imul_nn (1265713/1048576) (1297359/1048576) hT hL5 (by norm_num)
  have hd5 := dtrig _ (2503/2048) (15823/1048576) (by norm_num) hx5
  have hc5 : (3273879009/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (35579121/100000000) := cos_encl2 _ (2503/2048) (isub (3273879009/10000000000) (35579121/100000000) (imul_nn (1707850543/5000000000) (3416090023/10000000000) pt9.1 hd5.1 (by norm_num)) (imul_px (-141822077/10000000000) (141822077/10000000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (9345802813/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (9449970381/10000000000) := sin_encl2 _ (2503/2048) (iadd (9345802813/10000000000) (9449970381/10000000000) (imul_nn (9397351573/10000000000) (9398421621/10000000000) pt9.2 hd5.1 (by norm_num)) (imul_px (-1288719/250000000) (1288719/250000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (174038227/1250000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (19889341/125000000) := imul_nn (174038227/1250000000) (19889341/125000000) hp5 hc5 (by norm_num)
  have hi5 : (3974556047/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (4226156871/10000000000) := imul_nn (3974556047/10000000000) (4226156871/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (5842979657/2500000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (6045744391/2500000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (781713431/500000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (16513141117/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (6476299/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (856159/2097152) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6 : (176137/131072) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (180599/131072) := imul_nn (176137/131072) (180599/131072) hT hL6 (by norm_num)
  have hd6 := dtrig _ (2787/2048) (2231/131072) (by norm_num) hx6
  have hc6 : (958698767/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (2250647327/10000000000) := cos_encl2 _ (2787/2048) (isub (958698767/5000000000) (2250647327/10000000000) (imul_nn (2083871473/10000000000) (521043347/2500000000) pt12.1 hd6.1 (by norm_num)) (imul_px (-166473939/10000000000) (166473939/10000000000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (2435876993/2500000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (9815874943/10000000000) := sin_encl2 _ (2787/2048) (iadd (2435876993/2500000000) (9815874943/10000000000) (imul_nn (9778983061/10000000000) (4890199927/5000000000) pt12.2 hd6.1 (by norm_num)) (imul_px (-35475089/10000000000) (35475089/10000000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (148029801/2000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (459411613/5000000000) := imul_nn (148029801/2000000000) (459411613/5000000000) hp6 hc6 (by norm_num)
  have hi6 : (3761164601/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (4007315481/10000000000) := imul_nn (3761164601/10000000000) (4007315481/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (24112067633/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (2510180079/1000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (19395433221/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (10260228299/5000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have e1 := imul_py (-2510180079/2000000000) (-5651265851/5000000000) hM hS6 (by norm_num)
  have e2 := imul_nn (2909314983/2000000000) (1577510101/1000000000) hT hI6 (by norm_num)
  have e3 := icmul (444089403/1000000000) (1378234839/2500000000) (((6:ℕ)):ℝ) (by positivity) hr6 (by norm_num)
  have hPR : (128731371/200000000) ≤ PRe 6 σ t ∧ PRe 6 σ t ≤ (1248188583/1250000000) := iadd (128731371/200000000) (1248188583/1250000000) (iadd (49891863/250000000) (1118142327/2500000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (4521012681/2500000000) (9648504679/5000000000) hT hS6 (by norm_num)
  have f2 := imul_py (-10260228299/10000000000) (-4545804661/5000000000) hM hI6 (by norm_num)
  have f3 := icmul (11283493803/5000000000) (12021946443/5000000000) (((6:ℕ)):ℝ) (by positivity) hi6 (by norm_num)
  have hPI : (78294179/250000000) ≤ PIm 6 σ t ∧ PIm 6 σ t ≤ (6990250051/10000000000) := isub (78294179/250000000) (6990250051/10000000000) (isub (13587830023/5000000000) (29557237657/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (128731371/200000000)^2 ≤ PRe 6 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (78294179/250000000)^2 ≤ PIm 6 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 6 σ t (1/2) (17/32) (123/160) (856159/2097152) (128731371/200000000) (78294179/250000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp6.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx1 (σ t : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (17/32)) (h3 : (123/160) ≤ t) (h4 : t ≤ (63/80)) : ZC σ t := by
  refine ⟨6, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (123/160) ≤ t ∧ t ≤ (63/80) := ⟨h3, h4⟩
  have hM : (-1/2) ≤ σ - 1 ∧ σ - 1 ≤ (-15/32) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11609075/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5931643/8388608) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2 : (139685/262144) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (143195/262144) := imul_nn (139685/262144) (143195/262144) hT hL2 (by norm_num)
  have hd2 := dtrig _ (1105/2048) (1755/262144) (by norm_num) hx2
  have hc2 : (8544808731/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (861379009/1000000000) := cos_encl2 _ (1105/2048) (isub (8544808731/10000000000) (861379009/1000000000) (imul_nn (8579203277/10000000000) (1072424443/1250000000) pt15.1 hd2.1 (by norm_num)) (imul_px (-17197273/5000000000) (17197273/5000000000) pt15.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (634994249/1250000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (2597471847/5000000000) := sin_encl2 _ (1105/2048) (iadd (634994249/1250000000) (2597471847/5000000000) (imul_nn (1284347819/2500000000) (513750641/1000000000) pt15.2 hd2.1 (by norm_num)) (imul_px (-14359321/2500000000) (14359321/2500000000) pt15.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (184769417/312500000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (6090870821/10000000000) := imul_nn (184769417/312500000) (6090870821/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (703019701/2000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (183669039/500000000) := imul_nn (703019701/2000000000) (183669039/500000000) hp2 hs2 (by norm_num)
  have hS2 : (497269417/312500000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (16090870821/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (703019701/2000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (183669039/500000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (146241/262144) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9686333/16777216) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3 : (885583/1048576) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (907441/1048576) := imul_nn (885583/1048576) (907441/1048576) hT hL3 (by norm_num)
  have hd3 := dtrig _ (1751/2048) (10929/1048576) (by norm_num) hx3
  have hc3 : (6483330653/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (6640977851/10000000000) := cos_encl2 _ (1751/2048) (isub (6483330653/10000000000) (6640977851/10000000000) (imul_nn (656197603/1000000000) (3281166237/5000000000) pt16.1 hd3.1 (by norm_num)) (imul_px (-78645377/10000000000) (78645377/10000000000) pt16.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (1869193469/2500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (380698913/500000000) := sin_encl2 _ (1751/2048) (iadd (1869193469/2500000000) (380698913/500000000) (imul_nn (7545171143/10000000000) (7545580993/10000000000) pt16.2 hd3.1 (by norm_num)) (imul_px (-68397267/10000000000) (68397267/10000000000) pt16.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (180841209/500000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (3834171469/10000000000) := imul_nn (180841209/500000000) (3834171469/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (2085515763/5000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (4395933681/10000000000) := imul_nn (2085515763/5000000000) (4395933681/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (4882361381/2500000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (1992504229/1000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (7686130031/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (8069314461/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (2008239/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (4194305/8388608) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4 : (558639/524288) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (572369/524288) := imul_nn (558639/524288) (572369/524288) hT hL4 (by norm_num)
  have hd4 := dtrig _ (2209/2048) (6865/524288) (by norm_num) hx4
  have hc4 : (7375531/16000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (1210226697/2500000000) := cos_encl2 _ (2209/2048) (isub (7375531/16000000) (1210226697/2500000000) (imul_nn (2362552141/5000000000) (4725509381/10000000000) pt17.1 hd4.1 (by norm_num)) (imul_px (-115397407/10000000000) (115397407/10000000000) pt17.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (546900157/625000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (8874909169/10000000000) := sin_encl2 _ (2209/2048) (iadd (546900157/625000000) (8874909169/10000000000) (imul_nn (1101534761/1250000000) (8813033593/10000000000) pt17.2 hd4.1 (by norm_num)) (imul_px (-7734447/1250000000) (7734447/1250000000) pt17.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (441426903/2000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (605113493/2500000000) := imul_nn (441426903/2000000000) (605113493/2500000000) hp4 hc4 (by norm_num)
  have hi4 : (4189705751/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (4437455643/10000000000) := imul_nn (4189705751/10000000000) (4437455643/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (21736580039/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (11172748131/5000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (5937917891/5000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (1563346263/1250000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (3567483/8388608) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3751501/8388608) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5 : (324339/262144) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (332301/262144) := imul_nn (324339/262144) (332301/262144) hT hL5 (by norm_num)
  have hd5 := dtrig _ (2565/2048) (3981/262144) (by norm_num) hx5
  have hc5 : (2985452523/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (204642369/625000000) := cos_encl2 _ (2565/2048) (isub (2985452523/10000000000) (204642369/625000000) (imul_nn (3129684747/10000000000) (39125571/125000000) pt18.1 hd5.1 (by norm_num)) (imul_px (-4507257/312500000) (4507257/312500000) pt18.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (9448887181/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (149141407/156250000) := sin_encl2 _ (2565/2048) (iadd (9448887181/10000000000) (149141407/156250000) (imul_nn (379856841/400000000) (2374379051/2500000000) pt18.2 hd5.1 (by norm_num)) (imul_px (-11883461/2500000000) (11883461/2500000000) pt18.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (158705579/1250000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (1464302163/10000000000) := imul_nn (158705579/1250000000) (1464302163/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (401839547/1000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (4268677807/10000000000) := imul_nn (401839547/1000000000) (4268677807/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (23006224671/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (952391937/400000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (3973557813/2500000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (16775447911/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (6476299/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (856159/2097152) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6 : (11281/8192) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (11559/8192) := imul_nn (11281/8192) (11559/8192) hT hL6 (by norm_num)
  have hd6 := dtrig _ (2855/2048) (139/8192) (by norm_num) hx6
  have hc6 : (1591057239/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (1925378587/10000000000) := cos_encl2 _ (2855/2048) (isub (1591057239/10000000000) (1925378587/10000000000) (imul_nn (1758091353/10000000000) (1758344473/10000000000) pt19.1 hd6.1 (by norm_num)) (imul_px (-83517057/5000000000) (83517057/5000000000) pt19.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (392517809/400000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (9874032707/10000000000) := sin_encl2 _ (2855/2048) (iadd (392517809/400000000) (9874032707/10000000000) (imul_nn (38448361/39062500) (2461049379/2500000000) pt19.2 hd6.1 (by norm_num)) (imul_px (-29835191/10000000000) (29835191/10000000000) pt19.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (614175939/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (31441311/400000000) := imul_nn (614175939/10000000000) (31441311/400000000) hp6 hc6 (by norm_num)
  have hi6 : (946992149/2500000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (4031058297/10000000000) := imul_nn (946992149/2500000000) (4031058297/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (2362040061/1000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (30744789/12500000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (2460274981/1250000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (650203319/312500000) := SI_step 5 hI5 hi6 (by norm_num)
  have e1 := imul_py (-30744789/25000000) (-2214412557/2000000000) hM hS6 (by norm_num)
  have e2 := imul_nn (15130691133/10000000000) (16385123639/10000000000) hT hI6 (by norm_num)
  have e3 := icmul (1842527817/5000000000) (94323933/200000000) (((6:ℕ)):ℝ) (by positivity) hr6 (by norm_num)
  have hPR : (6517831167/10000000000) ≤ PRe 6 σ t ∧ PRe 6 σ t ≤ (313414297/312500000) := iadd (6517831167/10000000000) (313414297/312500000) (iadd (2832775533/10000000000) (2656530427/5000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (2269772871/1250000000) (1936921707/1000000000) hT hS6 (by norm_num)
  have f2 := imul_py (-650203319/625000000) (-4613015589/5000000000) hM hI6 (by norm_num)
  have f3 := icmul (2840976447/1250000000) (12093174891/5000000000) (((6:ℕ)):ℝ) (by positivity) hi6 (by norm_num)
  have hPI : (799466091/2500000000) ≤ PIm 6 σ t ∧ PIm 6 σ t ≤ (3522329299/5000000000) := isub (799466091/2500000000) (3522329299/5000000000) (isub (13692107073/5000000000) (14886235087/5000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (6517831167/10000000000)^2 ≤ PRe 6 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (799466091/2500000000)^2 ≤ PIm 6 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 6 σ t (1/2) (17/32) (63/80) (856159/2097152) (6517831167/10000000000) (799466091/2500000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp6.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx2 (σ t : ℝ) (h1 : (17/32) ≤ σ) (h2 : σ ≤ (9/16)) (h3 : (3/4) ≤ t) (h4 : t ≤ (63/80)) : ZC σ t := by
  refine ⟨6, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (3/4) ≤ t ∧ t ≤ (63/80) := ⟨h3, h4⟩
  have hM : (-15/32) ≤ σ - 1 ∧ σ - 1 ≤ (-7/16) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2840079/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (1451135/2097152) := rpow_mid 2 (by norm_num) rp21 rp22 h1 h2
  have hx2 : (544815/1048576) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (572369/1048576) := imul_nn (544815/1048576) (572369/1048576) hT hL2 (by norm_num)
  have hd2 := dtrig _ (1091/2048) (13777/1048576) (by norm_num) hx2
  have hc2 : (1068355321/1250000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (868104287/1000000000) := cos_encl2 _ (1091/2048) (isub (1068355321/1250000000) (868104287/1000000000) (imul_nn (1076696369/1250000000) (4307157243/5000000000) pt20.1 hd2.1 (by norm_num)) (imul_px (-1042631/156250000) (1042631/156250000) pt20.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (2482559373/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (1297980031/2500000000) := sin_encl2 _ (1091/2048) (iadd (2482559373/5000000000) (1297980031/2500000000) (imul_nn (1269575063/2500000000) (2539369309/5000000000) pt20.2 hd2.1 (by norm_num)) (imul_px (-56590753/5000000000) (56590753/5000000000) pt20.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (5787302993/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (6006891797/10000000000) := imul_nn (5787302993/10000000000) (6006891797/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (1681009469/5000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (718515111/2000000000) := imul_nn (1681009469/5000000000) (718515111/2000000000) hp2 hs2 (by norm_num)
  have hS2 : (15787302993/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (16006891797/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (1681009469/5000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (718515111/2000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9043553/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9359429/16777216) := rpow_mid 3 (by norm_num) rp24 rp25 h1 h2
  have hx3 : (863983/1048576) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (907537/1048576) := imul_nn (863983/1048576) (907537/1048576) hT hL3 (by norm_num)
  have hd3 := dtrig _ (865/1024) (21777/1048576) (by norm_num) hx3
  have hc3 : (1296524759/2000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (6794659993/10000000000) := cos_encl2 _ (865/1024) (isub (1296524759/2000000000) (6794659993/10000000000) (imul_nn (6637925977/10000000000) (6639357811/10000000000) pt23.1 hd3.1 (by norm_num)) (imul_px (-77651091/5000000000) (77651091/5000000000) pt23.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (7338395997/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (1523156647/2000000000) := sin_encl2 _ (865/1024) (iadd (7338395997/10000000000) (1523156647/2000000000) (imul_nn (93453541/125000000) (467368497/625000000) pt23.2 hd3.1 (by norm_num)) (imul_px (-137887283/10000000000) (137887283/10000000000) pt23.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (698875807/2000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (3790505993/10000000000) := imul_nn (698875807/2000000000) (3790505993/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (395567257/1000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (33192049/78125000) := imul_nn (395567257/1000000000) (33192049/78125000) hp3 hs3 (by norm_num)
  have hS3 : (4820420507/2500000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (1979739779/1000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (1829422877/2500000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (7841157827/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (7692385/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (8032961/16777216) := rpow_mid 4 (by norm_num) rp27 rp28 h1 h2
  have hx4 : (545113/524288) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (572583/524288) := imul_nn (545113/524288) (572583/524288) hT hL4 (by norm_num)
  have hd4 := dtrig _ (2183/2048) (13735/524288) (by norm_num) hx4
  have hc4 : (4606061287/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (633287307/1250000000) := cos_encl2 _ (2183/2048) (isub (4606061287/10000000000) (633287307/1250000000) (imul_nn (2417674977/5000000000) (4837009789/10000000000) pt26.1 hd4.1 (by norm_num)) (imul_px (-229288667/10000000000) (229288667/10000000000) pt26.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (8622612561/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (2219762609/2500000000) := sin_encl2 _ (2183/2048) (iadd (8622612561/10000000000) (2219762609/2500000000) (imul_nn (2187332451/2500000000) (8752333193/10000000000) pt26.2 hd4.1 (by norm_num)) (imul_px (-126717243/10000000000) (126717243/10000000000) pt26.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (1055943869/5000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (1212876377/5000000000) := imul_nn (1055943869/5000000000) (1212876377/5000000000) hp4 hc4 (by norm_num)
  have hi4 : (395348403/1000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (850261043/2000000000) := imul_nn (395348403/1000000000) (850261043/2000000000) hp4 hs4 (by norm_num)
  have hS4 : (10696784883/5000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (1388946909/625000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (5635587769/5000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (6046231521/5000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (1696247/4194304) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (7134971/16777216) := rpow_mid 5 (by norm_num) rp30 rp31 h1 h2
  have hx5 : (1265713/1048576) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1329103/1048576) := imul_nn (1265713/1048576) (1329103/1048576) hT hL5 (by norm_num)
  have hd5 := dtrig _ (1267/1024) (31695/1048576) (by norm_num) hx5
  have hc5 : (2986333741/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (3559056563/10000000000) := cos_encl2 _ (1267/1024) (isub (2986333741/10000000000) (3559056563/10000000000) (imul_nn (3271947453/10000000000) (3273442851/10000000000) pt29.1 hd5.1 (by norm_num)) (imul_px (-17850857/625000000) (17850857/625000000) pt29.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (4672894697/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (9547996777/10000000000) := sin_encl2 _ (1267/1024) (iadd (4672894697/5000000000) (9547996777/10000000000) (imul_nn (4722367397/5000000000) (9449051377/10000000000) pt29.2 hd5.1 (by norm_num)) (imul_px (-494727/50000000) (494727/50000000) pt29.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (1207723533/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (302717273/2000000000) := imul_nn (1207723533/10000000000) (302717273/2000000000) hp5 hc5 (by norm_num)
  have hi5 : (755918847/2000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (4060547359/10000000000) := imul_nn (755918847/2000000000) (4060547359/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (22601293299/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (23736736909/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (15050769773/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (16153010401/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (765455/2097152) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (404769/1048576) := rpow_mid 6 (by norm_num) rp33 rp34 h1 h2
  have hx6 : (176137/131072) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (184951/131072) := imul_nn (176137/131072) (184951/131072) hT hL6 (by norm_num)
  have hd6 := dtrig _ (2821/2048) (4407/131072) (by norm_num) hx6
  have hc6 : (198809467/1250000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (281435697/1250000000) := cos_encl2 _ (2821/2048) (isub (198809467/1250000000) (281435697/1250000000) (imul_nn (192043759/1000000000) (960761861/5000000000) pt32.1 hd6.1 (by norm_num)) (imul_px (-164980927/5000000000) (164980927/5000000000) pt32.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (152242141/156250000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (9878257929/10000000000) := sin_encl2 _ (2821/2048) (iadd (152242141/156250000) (9878257929/10000000000) (imul_nn (122601299/125000000) (9813651033/10000000000) pt32.2 hd6.1 (by norm_num)) (imul_px (-4037931/625000000) (4037931/625000000) pt32.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (580519487/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (217278377/2500000000) := imul_nn (580519487/10000000000) (217278377/2500000000) hp6 hc6 (by norm_num)
  have hi6 : (3556350953/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (953295847/2500000000) := imul_nn (3556350953/10000000000) (953295847/2500000000) hp6 hs6 (by norm_num)
  have hS6 : (11590906393/5000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (24605850417/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (9303560363/5000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (19966193789/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have e1 := imul_py (-11533992383/10000000000) (-10142043093/10000000000) hM hS6 (by norm_num)
  have e2 := imul_nn (54513049/39062500) (15723377609/10000000000) hT hI6 (by norm_num)
  have e3 := icmul (1741558461/5000000000) (651835131/1250000000) (((6:ℕ)):ℝ) (by positivity) hr6 (by norm_num)
  have hPR : (5904465083/10000000000) ≤ PRe 6 σ t ∧ PRe 6 σ t ≤ (2699003891/2500000000) := iadd (5904465083/10000000000) (2699003891/2500000000) (iadd (2421348161/10000000000) (1395333629/2500000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (17386359589/10000000000) (4844276801/2500000000) hT hS6 (by norm_num)
  have f2 := imul_py (-9359153339/10000000000) (-8140615317/10000000000) hM hI6 (by norm_num)
  have f3 := icmul (10669052859/5000000000) (2859887541/1250000000) (((6:ℕ)):ℝ) (by positivity) hi6 (by norm_num)
  have hPI : (1323937289/5000000000) ≤ PIm 6 σ t ∧ PIm 6 σ t ≤ (295926193/400000000) := isub (1323937289/5000000000) (295926193/400000000) (isub (12763487453/5000000000) (28736260543/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (5904465083/10000000000)^2 ≤ PRe 6 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (1323937289/5000000000)^2 ≤ PIm 6 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 6 σ t (17/32) (9/16) (63/80) (404769/1048576) (5904465083/10000000000) (1323937289/5000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp6.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx3 (σ t : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (17/32)) (h3 : (63/80) ≤ t) (h4 : t ≤ (129/160)) : ZC σ t := by
  refine ⟨7, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (63/80) ≤ t ∧ t ≤ (129/160) := ⟨h3, h4⟩
  have hM : (-1/2) ≤ σ - 1 ∧ σ - 1 ≤ (-15/32) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11609075/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5931643/8388608) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2 : (572147/1048576) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (585997/1048576) := imul_nn (572147/1048576) (585997/1048576) hT hL2 (by norm_num)
  have hd2 := dtrig _ (1131/2048) (6925/1048576) (by norm_num) hx2
  have hc2 : (2119663091/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (8548129337/10000000000) := cos_encl2 _ (1131/2048) (isub (2119663091/2500000000) (8548129337/10000000000) (imul_nn (425664901/500000000) (8513483681/10000000000) pt35.1 hd2.1 (by norm_num)) (imul_px (-4330707/1250000000) (4330707/1250000000) pt35.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (8108857/15625000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (5302232293/10000000000) := sin_encl2 _ (1131/2048) (iadd (8108857/15625000) (5302232293/10000000000) (imul_nn (81967081/156250000) (5246007589/10000000000) pt35.2 hd2.1 (by norm_num)) (imul_px (-878511/156250000) (878511/156250000) pt35.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (5866844129/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (3022220823/5000000000) := imul_nn (5866844129/10000000000) (3022220823/5000000000) hp2 hc2 (by norm_num)
  have hi2 : (3591015971/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (1874622647/5000000000) := imul_nn (3591015971/10000000000) (1874622647/5000000000) hp2 hs2 (by norm_num)
  have hS2 : (15866844129/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (8022220823/5000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (3591015971/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (1874622647/5000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (146241/262144) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9686333/16777216) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3 : (907183/1048576) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (928849/1048576) := imul_nn (907183/1048576) (928849/1048576) hT hL3 (by norm_num)
  have hd3 := dtrig _ (1793/2048) (10833/1048576) (by norm_num) hx3
  have hc3 : (6326549743/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (6485548473/10000000000) := cos_encl2 _ (1793/2048) (isub (6326549743/10000000000) (6485548473/10000000000) (imul_nn (6405878169/10000000000) (6406220047/10000000000) pt36.1 hd3.1 (by norm_num)) (imul_px (-39664213/5000000000) (39664213/5000000000) pt36.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (152239411/200000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (7744747621/10000000000) := sin_encl2 _ (1793/2048) (iadd (152239411/200000000) (7744747621/10000000000) (imul_nn (1919538549/2500000000) (307142559/400000000) pt36.2 hd3.1 (by norm_num)) (imul_px (-33091823/5000000000) (33091823/5000000000) pt36.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (141174463/400000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (14977737/40000000) := imul_nn (141174463/400000000) (14977737/40000000) hp3 hc3 (by norm_num)
  have hi3 : (2123226519/5000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (4471433429/10000000000) := imul_nn (2123226519/5000000000) (4471433429/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (2424525713/1250000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (2473609487/1250000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (7837469009/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (8220678723/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (2008239/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (4194305/8388608) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4 : (572147/524288) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (585997/524288) := imul_nn (572147/524288) (585997/524288) hT hL4 (by norm_num)
  have hd4 := dtrig _ (1131/1024) (6925/524288) (by norm_num) hx4
  have hc4 : (4377506607/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (2306931483/5000000000) := cos_encl2 _ (1131/1024) (isub (4377506607/10000000000) (2306931483/5000000000) (imul_nn (561936087/1250000000) (4495880877/10000000000) pt37.1 hd4.1 (by norm_num)) (imul_px (-117982089/10000000000) (117982089/10000000000) pt37.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (2218049369/2500000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (561983959/625000000) := sin_encl2 _ (1131/1024) (iadd (2218049369/2500000000) (561983959/625000000) (imul_nn (8931580821/10000000000) (8932359999/10000000000) pt37.2 hd4.1 (by norm_num)) (imul_px (-11876669/2000000000) (11876669/2000000000) pt37.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (52398917/250000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (1153466017/5000000000) := imul_nn (52398917/250000000) (1153466017/5000000000) hp4 hc4 (by norm_num)
  have hi4 : (4248021361/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (561984093/1250000000) := imul_nn (4248021361/10000000000) (561984093/1250000000) hp4 hs4 (by norm_num)
  have hS4 : (1343260149/625000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (2209580793/1000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (1208549037/1000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (12716551467/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (3567483/8388608) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3751501/8388608) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5 : (1328999/1048576) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1361049/1048576) := imul_nn (1328999/1048576) (1361049/1048576) hT hL5 (by norm_num)
  have hd5 := dtrig _ (2627/2048) (16025/1048576) (by norm_num) hx5
  have hc5 : (538854539/2000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (46682209/156250000) := cos_encl2 _ (2627/2048) (isub (538854539/2000000000) (46682209/156250000) (imul_nn (1420400571/5000000000) (2841132929/10000000000) pt38.1 hd5.1 (by norm_num)) (imul_px (-146528447/10000000000) (146528447/10000000000) pt38.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (9543367501/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (1926265429/2000000000) := sin_encl2 _ (2627/2048) (iadd (9543367501/10000000000) (1926265429/2000000000) (imul_nn (9586787487/10000000000) (9587907159/10000000000) pt38.2 hd5.1 (by norm_num)) (imul_px (-21709993/5000000000) (21709993/5000000000) pt38.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (229162503/2000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (267224661/2000000000) := imul_nn (229162503/2000000000) (267224661/2000000000) hp5 hc5 (by norm_num)
  have hi5 : (4058575787/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (4307262113/10000000000) := imul_nn (4058575787/10000000000) (4307262113/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (22637974899/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (4686386247/2000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (16144066157/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (851190679/500000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (6476299/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (856159/2097152) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6 : (369849/262144) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (378695/262144) := imul_nn (369849/262144) (378695/262144) hT hL6 (by norm_num)
  have hd6 := dtrig _ (731/512) (4423/262144) (by norm_num) hx6
  have hc6 : (251708233/2000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (398186221/2500000000) := cos_encl2 _ (731/512) (isub (251708233/2000000000) (398186221/2500000000) (imul_nn (712770777/5000000000) (285148899/2000000000) pt39.1 hd6.1 (by norm_num)) (imul_px (-167000389/10000000000) (167000389/10000000000) pt39.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (1234047027/1250000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (9921896547/10000000000) := sin_encl2 _ (731/512) (iadd (1234047027/1250000000) (9921896547/10000000000) (imul_nn (2474107989/2500000000) (9897840807/10000000000) pt39.2 hd6.1 (by norm_num)) (imul_px (-1202787/500000000) (1202787/500000000) pt39.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (97163783/2000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (65023559/1000000000) := imul_nn (97163783/2000000000) (65023559/1000000000) hp6 hc6 (by norm_num)
  have hi6 : (3810909999/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (2025299317/5000000000) := imul_nn (3810909999/10000000000) (2025299317/5000000000) hp6 hs6 (by norm_num)
  have hS6 : (11561896907/5000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (963286673/400000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (4988744039/2500000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (10537206107/5000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (5967073/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (3170597/8388608) := rpow_mid 7 (by norm_num) rp41 rp42 h1 h2
  have hx7 : (803421/524288) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (822691/524288) := imul_nn (803421/524288) (822691/524288) hT hL7 (by norm_num)
  have hd7 := dtrig _ (397/256) (9635/524288) (by norm_num) hx7
  have hc7 : (1022961/625000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (383873637/10000000000) := cos_encl2 _ (397/256) (isub (1022961/625000000) (383873637/10000000000) (imul_nn (25012951/1250000000) (40027481/2000000000) pt40.1 hd7.1 (by norm_num)) (imul_px (-22967029/1250000000) (22967029/1250000000) pt40.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (399705231/400000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (10001675037/10000000000) := sin_encl2 _ (397/256) (iadd (399705231/400000000) (10001675037/10000000000) (imul_nn (9996308761/10000000000) (9997997051/10000000000) pt40.2 hd7.1 (by norm_num)) (imul_px (-1838993/5000000000) (1838993/5000000000) pt40.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (5821307/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (36272663/2500000000) := imul_nn (5821307/10000000000) (36272663/2500000000) hp7 hc7 (by norm_num)
  have hi7 : (3554031687/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (3780279263/10000000000) := imul_nn (3554031687/10000000000) (3780279263/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (23129615121/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (24227257477/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (23509007843/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (24854691477/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have e1 := imul_py (-12113628739/10000000000) (-10842007087/10000000000) hM hS7 (by norm_num)
  have e2 := imul_nn (4628335919/2500000000) (5009773751/2500000000) hT hI7 (by norm_num)
  have e3 := icmul (40749149/10000000000) (253908641/2500000000) (((7:ℕ)):ℝ) (by positivity) hr7 (by norm_num)
  have hPR : (3220232043/5000000000) ≤ PRe 7 σ t ∧ PRe 7 σ t ≤ (10212722481/10000000000) := iadd (3220232043/5000000000) (10212722481/10000000000) (iadd (6399714937/10000000000) (9197087917/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (18214571907/10000000000) (19533226341/10000000000) hT hS7 (by norm_num)
  have f2 := imul_py (-12427345739/10000000000) (-5509923713/5000000000) hM hI7 (by norm_num)
  have f3 := icmul (24878221809/10000000000) (26461954841/10000000000) (((7:ℕ)):ℝ) (by positivity) hi7 (by norm_num)
  have hPI : (693116123/2500000000) ≤ PIm 7 σ t ∧ PIm 7 σ t ≤ (7082350271/10000000000) := isub (693116123/2500000000) (7082350271/10000000000) (isub (29234419333/10000000000) (399507151/125000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (3220232043/5000000000)^2 ≤ PRe 7 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (693116123/2500000000)^2 ≤ PIm 7 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 7 σ t (1/2) (17/32) (129/160) (3170597/8388608) (3220232043/5000000000) (693116123/2500000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp7.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx4 (σ t : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (33/64)) (h3 : (129/160) ≤ t) (h4 : t ≤ (33/40)) : ZC σ t := by
  refine ⟨5, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (129/160) ≤ t ∧ t ≤ (33/40) := ⟨h3, h4⟩
  have hM : (-1/2) ≤ σ - 1 ∧ σ - 1 ≤ (-31/64) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (5867745/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5931643/8388608) := rpow_mid 2 (by norm_num) rp44 rp45 h1 h2
  have hx2 : (146499/262144) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (149949/262144) := imul_nn (146499/262144) (149949/262144) hT hL2 (by norm_num)
  have hd2 := dtrig _ (579/1024) (1725/262144) (by norm_num) hx2
  have hc2 : (1051018209/1250000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (4239420369/5000000000) := cos_encl2 _ (579/1024) (isub (1051018209/1250000000) (4239420369/5000000000) (imul_nn (42217009/50000000) (844358461/1000000000) pt43.1 hd2.1 (by norm_num)) (imul_px (-550877/156250000) (550877/156250000) pt43.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (82845453/156250000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (1353337131/2500000000) := sin_encl2 _ (579/1024) (iadd (82845453/156250000) (1353337131/2500000000) (imul_nn (2678835379/5000000000) (2678893379/5000000000) pt43.2 hd2.1 (by norm_num)) (imul_px (-27780883/5000000000) (27780883/5000000000) pt43.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (29407057/50000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (1498861799/2500000000) := imul_nn (29407057/50000000) (1498861799/2500000000) hp2 hc2 (by norm_num)
  have hi2 : (741754139/2000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (3827816353/10000000000) := imul_nn (741754139/2000000000) (3827816353/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (79407057/50000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (3998861799/2500000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (741754139/2000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (3827816353/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9521473/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9686333/16777216) := rpow_mid 3 (by norm_num) rp47 rp48 h1 h2
  have hx3 : (928657/1048576) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (950383/1048576) := imul_nn (928657/1048576) (950383/1048576) hT hL3 (by norm_num)
  have hd3 := dtrig _ (1835/2048) (10863/1048576) (by norm_num) hx3
  have hc3 : (6166185867/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (6328305779/10000000000) := cos_encl2 _ (1835/2048) (isub (6166185867/10000000000) (6328305779/10000000000) (imul_nn (6247078197/10000000000) (6247413449/10000000000) pt46.1 hd3.1 (by norm_num)) (imul_px (-8089233/1000000000) (8089233/1000000000) pt46.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (154863539/200000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (123016241/156250000) := sin_encl2 _ (1835/2048) (iadd (154863539/200000000) (123016241/156250000) (imul_nn (195197467/250000000) (3904158847/5000000000) pt46.2 hd3.1 (by norm_num)) (imul_px (-6472173/1000000000) (6472173/1000000000) pt46.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (1749729283/5000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (57088283/156250000) := imul_nn (1749729283/5000000000) (57088283/156250000) hp3 hc3 (by norm_num)
  have hi3 : (2197219439/5000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (2272751379/5000000000) := imul_nn (2197219439/5000000000) (2272751379/5000000000) hp3 hs3 (by norm_num)
  have hS3 : (9690434983/5000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (4912274327/2500000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (8103209573/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (8373319111/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (8208855/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (4194305/8388608) := rpow_mid 4 (by norm_num) rp50 rp51 h1 h2
  have hx4 : (1171993/1048576) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1199591/1048576) := imul_nn (1171993/1048576) (1199591/1048576) hT hL4 (by norm_num)
  have hd4 := dtrig _ (579/512) (13799/1048576) (by norm_num) hx4
  have hc4 : (2069694417/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (4377890821/10000000000) := cos_encl2 _ (579/512) (isub (2069694417/5000000000) (4377890821/10000000000) (imul_nn (2129227721/5000000000) (4258824213/10000000000) pt49.1 hd4.1 (by norm_num)) (imul_px (-7441663/625000000) (7441663/625000000) pt49.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (8990956647/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (1137978779/1250000000) := sin_encl2 _ (579/512) (iadd (8990956647/10000000000) (1137978779/1250000000) (imul_nn (9047001717/10000000000) (4523892581/5000000000) pt49.2 hd4.1 (by norm_num)) (imul_px (-5604507/1000000000) (5604507/1000000000) pt49.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (1012672267/5000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (2188945933/10000000000) := imul_nn (1012672267/5000000000) (2188945933/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (4399148191/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (2275958101/5000000000) := imul_nn (4399148191/10000000000) (2275958101/5000000000) hp4 hs4 (by norm_num)
  have hS4 : (42812429/20000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (21838043241/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (3125589441/2500000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (12925235313/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (1829167/4194304) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3751501/8388608) := rpow_mid 5 (by norm_num) rp53 rp54 h1 h2
  have hx5 : (1360227/1048576) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1392285/1048576) := imul_nn (1360227/1048576) (1392285/1048576) hT hL5 (by norm_num)
  have hd5 := dtrig _ (21/16) (16029/1048576) (by norm_num) hx5
  have hc5 : (2406245809/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (540426217/2000000000) := cos_encl2 _ (21/16) (isub (2406245809/10000000000) (540426217/2000000000) (imul_nn (102161569/400000000) (2554337669/10000000000) pt52.1 hd5.1 (by norm_num)) (imul_px (-18474177/1250000000) (18474177/1250000000) pt52.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (9628089203/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (9707312311/10000000000) := sin_encl2 _ (21/16) (iadd (9628089203/10000000000) (9707312311/10000000000) (imul_nn (9667135947/10000000000) (9668265567/10000000000) pt52.2 hd5.1 (by norm_num)) (imul_px (-4880843/1250000000) (4880843/1250000000) pt52.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (262345399/2500000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (1208430227/10000000000) := imul_nn (262345399/2500000000) (1208430227/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (4198880921/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (2170621863/5000000000) := imul_nn (4198880921/10000000000) (2170621863/5000000000) hp5 hs5 (by norm_num)
  have hS5 : (350868689/156250000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (5761618367/2500000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (3340247737/2000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (17266479039/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have e1 := imul_py (-5761618367/5000000000) (-10876929359/10000000000) hM hS5 (by norm_num)
  have e2 := imul_nn (13465373689/10000000000) (1780605651/1250000000) hT hI5 (by norm_num)
  have e3 := icmul (262345399/500000000) (1208430227/2000000000) (((5:ℕ)):ℝ) (by positivity) hr5 (by norm_num)
  have hPR : (1437808987/2000000000) ≤ PRe 5 σ t ∧ PRe 5 σ t ≤ (1176258373/1250000000) := iadd (1437808987/2000000000) (1176258373/1250000000) (iadd (388427391/2000000000) (3367915849/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (565775761/312500000) (4753335153/2500000000) hT hS5 (by norm_num)
  have f2 := imul_py (-53957747/62500000) (-1011207811/1250000000) hM hI5 (by norm_num)
  have f3 := icmul (4198880921/2000000000) (2170621863/1000000000) (((5:ℕ)):ℝ) (by positivity) hi5 (by norm_num)
  have hPI : (448826821/1000000000) ≤ PIm 5 σ t ∧ PIm 5 σ t ≤ (6652175527/10000000000) := isub (448826821/1000000000) (6652175527/10000000000) (isub (654862171/250000000) (6911645033/2500000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (1437808987/2000000000)^2 ≤ PRe 5 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (448826821/1000000000)^2 ≤ PIm 5 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 5 σ t (1/2) (33/64) (33/40) (3751501/8388608) (1437808987/2000000000) (448826821/1000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp5.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx5 (σ t : ℝ) (h1 : (33/64) ≤ σ) (h2 : σ ≤ (17/32)) (h3 : (129/160) ≤ t) (h4 : t ≤ (33/40)) : ZC σ t := by
  refine ⟨4, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (129/160) ≤ t ∧ t ≤ (33/40) := ⟨h3, h4⟩
  have hM : (-31/64) ≤ σ - 1 ∧ σ - 1 ≤ (-15/32) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11609075/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11735495/16777216) := rpow_mid 2 (by norm_num) rp55 rp56 h1 h2
  have hx2 : (146499/262144) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (149949/262144) := imul_nn (146499/262144) (149949/262144) hT hL2 (by norm_num)
  have hd2 := dtrig _ (579/1024) (1725/262144) (by norm_num) hx2
  have hc2 : (1051018209/1250000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (4239420369/5000000000) := cos_encl2 _ (579/1024) (isub (1051018209/1250000000) (4239420369/5000000000) (imul_nn (42217009/50000000) (844358461/1000000000) pt43.1 hd2.1 (by norm_num)) (imul_px (-550877/156250000) (550877/156250000) pt43.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (82845453/156250000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (1353337131/2500000000) := sin_encl2 _ (579/1024) (iadd (82845453/156250000) (1353337131/2500000000) (imul_nn (2678835379/5000000000) (2678893379/5000000000) pt43.2 hd2.1 (by norm_num)) (imul_px (-27780883/5000000000) (27780883/5000000000) pt43.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (1163611337/2000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (5930864399/10000000000) := imul_nn (1163611337/2000000000) (5930864399/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (1834409861/5000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (1893291609/5000000000) := imul_nn (1834409861/5000000000) (1893291609/5000000000) hp2 hs2 (by norm_num)
  have hS2 : (3163611337/2000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (15930864399/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (1834409861/5000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (1893291609/5000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (146241/262144) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4760739/8388608) := rpow_mid 3 (by norm_num) rp57 rp58 h1 h2
  have hx3 : (928657/1048576) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (950383/1048576) := imul_nn (928657/1048576) (950383/1048576) hT hL3 (by norm_num)
  have hd3 := dtrig _ (1835/2048) (10863/1048576) (by norm_num) hx3
  have hc3 : (6166185867/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (6328305779/10000000000) := cos_encl2 _ (1835/2048) (isub (6166185867/10000000000) (6328305779/10000000000) (imul_nn (6247078197/10000000000) (6247413449/10000000000) pt46.1 hd3.1 (by norm_num)) (imul_px (-8089233/1000000000) (8089233/1000000000) pt46.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (154863539/200000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (123016241/156250000) := sin_encl2 _ (1835/2048) (iadd (154863539/200000000) (123016241/156250000) (imul_nn (195197467/250000000) (3904158847/5000000000) pt46.2 hd3.1 (by norm_num)) (imul_px (-6472173/1000000000) (6472173/1000000000) pt46.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (3439900159/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (897866849/2500000000) := imul_nn (3439900159/10000000000) (897866849/2500000000) hp3 hc3 (by norm_num)
  have hi3 : (863929703/2000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (2234070649/5000000000) := imul_nn (863929703/2000000000) (2234070649/5000000000) hp3 hs3 (by norm_num)
  have hS3 : (4814489211/2500000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (3904466359/2000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (7988468237/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (2063681129/2500000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (2008239/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (2052215/4194304) := rpow_mid 4 (by norm_num) rp59 rp60 h1 h2
  have hx4 : (1171993/1048576) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1199591/1048576) := imul_nn (1171993/1048576) (1199591/1048576) hT hL4 (by norm_num)
  have hd4 := dtrig _ (579/512) (13799/1048576) (by norm_num) hx4
  have hc4 : (2069694417/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (4377890821/10000000000) := cos_encl2 _ (579/512) (isub (2069694417/5000000000) (4377890821/10000000000) (imul_nn (2129227721/5000000000) (4258824213/10000000000) pt49.1 hd4.1 (by norm_num)) (imul_px (-7441663/625000000) (7441663/625000000) pt49.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (8990956647/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (1137978779/1250000000) := sin_encl2 _ (579/512) (iadd (8990956647/10000000000) (1137978779/1250000000) (imul_nn (9047001717/10000000000) (4523892581/5000000000) pt49.2 hd4.1 (by norm_num)) (imul_px (-5604507/1000000000) (5604507/1000000000) pt49.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (30967899/156250000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (267755187/1250000000) := imul_nn (30967899/156250000) (267755187/1250000000) hp4 hc4 (by norm_num)
  have hi4 : (4304883429/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (4454378357/10000000000) := imul_nn (4304883429/10000000000) (4454378357/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (1061995119/500000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (21664373291/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (6146675833/5000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (12709102873/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have e1 := imul_py (-10493680813/10000000000) (-124452553/125000000) hM hS4 (by norm_num)
  have e2 := imul_nn (495575739/500000000) (10485009871/10000000000) hT hI4 (by norm_num)
  have e3 := icmul (30967899/39062500) (267755187/312500000) (((4:ℕ)):ℝ) (by positivity) hr4 (by norm_num)
  have hPR : (7345616111/10000000000) ≤ PRe 4 σ t ∧ PRe 4 σ t ≤ (1819394323/2000000000) := iadd (7345616111/10000000000) (1819394323/2000000000) (iadd (-582166033/10000000000) (528805631/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (17124671293/10000000000) (8936553983/5000000000) hT hS4 (by norm_num)
  have f2 := imul_py (-1231194341/2000000000) (-5762508593/10000000000) hM hI4 (by norm_num)
  have f3 := icmul (4304883429/2500000000) (4454378357/2500000000) (((4:ℕ)):ℝ) (by positivity) hi4 (by norm_num)
  have hPI : (2534833229/5000000000) ≤ PIm 4 σ t ∧ PIm 4 σ t ≤ (1361909191/2000000000) := isub (2534833229/5000000000) (1361909191/2000000000) (isub (11443589943/5000000000) (24029079671/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (7345616111/10000000000)^2 ≤ PRe 4 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (2534833229/5000000000)^2 ≤ PIm 4 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 4 σ t (33/64) (17/32) (33/40) (2052215/4194304) (7345616111/10000000000) (2534833229/5000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp4.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx6 (σ t : ℝ) (h1 : (17/32) ≤ σ) (h2 : σ ≤ (9/16)) (h3 : (63/80) ≤ t) (h4 : t ≤ (129/160)) : ZC σ t := by
  refine ⟨4, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (63/80) ≤ t ∧ t ≤ (129/160) := ⟨h3, h4⟩
  have hM : (-15/32) ≤ σ - 1 ∧ σ - 1 ≤ (-7/16) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2840079/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (1451135/2097152) := rpow_mid 2 (by norm_num) rp21 rp22 h1 h2
  have hx2 : (572147/1048576) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (585997/1048576) := imul_nn (572147/1048576) (585997/1048576) hT hL2 (by norm_num)
  have hd2 := dtrig _ (1131/2048) (6925/1048576) (by norm_num) hx2
  have hc2 : (2119663091/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (8548129337/10000000000) := cos_encl2 _ (1131/2048) (isub (2119663091/2500000000) (8548129337/10000000000) (imul_nn (425664901/500000000) (8513483681/10000000000) pt35.1 hd2.1 (by norm_num)) (imul_px (-4330707/1250000000) (4330707/1250000000) pt35.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (8108857/15625000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (5302232293/10000000000) := sin_encl2 _ (1131/2048) (iadd (8108857/15625000) (5302232293/10000000000) (imul_nn (81967081/156250000) (5246007589/10000000000) pt35.2 hd2.1 (by norm_num)) (imul_px (-878511/156250000) (878511/156250000) pt35.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (1435282381/2500000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (2957460801/5000000000) := imul_nn (1435282381/2500000000) (2957460801/5000000000) hp2 hc2 (by norm_num)
  have hi2 : (3514067761/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (1834453311/5000000000) := imul_nn (3514067761/10000000000) (1834453311/5000000000) hp2 hs2 (by norm_num)
  have hS2 : (3935282381/2500000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (7957460801/5000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (3514067761/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (1834453311/5000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9043553/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9359429/16777216) := rpow_mid 3 (by norm_num) rp24 rp25 h1 h2
  have hx3 : (907183/1048576) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (928849/1048576) := imul_nn (907183/1048576) (928849/1048576) hT hL3 (by norm_num)
  have hd3 := dtrig _ (1793/2048) (10833/1048576) (by norm_num) hx3
  have hc3 : (6326549743/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (6485548473/10000000000) := cos_encl2 _ (1793/2048) (isub (6326549743/10000000000) (6485548473/10000000000) (imul_nn (6405878169/10000000000) (6406220047/10000000000) pt36.1 hd3.1 (by norm_num)) (imul_px (-39664213/5000000000) (39664213/5000000000) pt36.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (152239411/200000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (7744747621/10000000000) := sin_encl2 _ (1793/2048) (iadd (152239411/200000000) (7744747621/10000000000) (imul_nn (1919538549/2500000000) (307142559/400000000) pt36.2 hd3.1 (by norm_num)) (imul_px (-33091823/5000000000) (33091823/5000000000) pt36.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (3410249227/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (3618063359/10000000000) := imul_nn (3410249227/10000000000) (3618063359/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (820627917/2000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (2160263523/5000000000) := imul_nn (820627917/2000000000) (2160263523/5000000000) hp3 hs3 (by norm_num)
  have hS3 : (19151378751/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (19532984961/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (3808603673/5000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (1997358417/2500000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (7692385/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (8032961/16777216) := rpow_mid 4 (by norm_num) rp27 rp28 h1 h2
  have hx4 : (572147/524288) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (585997/524288) := imul_nn (572147/524288) (585997/524288) hT hL4 (by norm_num)
  have hd4 := dtrig _ (1131/1024) (6925/524288) (by norm_num) hx4
  have hc4 : (4377506607/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (2306931483/5000000000) := cos_encl2 _ (1131/1024) (isub (4377506607/10000000000) (2306931483/5000000000) (imul_nn (561936087/1250000000) (4495880877/10000000000) pt37.1 hd4.1 (by norm_num)) (imul_px (-117982089/10000000000) (117982089/10000000000) pt37.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (2218049369/2500000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (561983959/625000000) := sin_encl2 _ (1131/1024) (iadd (2218049369/2500000000) (561983959/625000000) (imul_nn (8931580821/10000000000) (8932359999/10000000000) pt37.2 hd4.1 (by norm_num)) (imul_px (-11876669/2000000000) (11876669/2000000000) pt37.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (501773747/2500000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (2209125833/10000000000) := imul_nn (501773747/2500000000) (2209125833/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (4067919181/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (4305262781/10000000000) := imul_nn (4067919181/10000000000) (4305262781/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (21158473739/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (10871055397/5000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (11685126527/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (12294696449/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have e1 := imul_py (-2038322887/2000000000) (-462841613/500000000) hM hS4 (by norm_num)
  have e2 := imul_nn (460101857/500000000) (9912599013/10000000000) hT hI4 (by norm_num)
  have e3 := icmul (501773747/625000000) (2209125833/2500000000) (((4:ℕ)):ℝ) (by positivity) hr4 (by norm_num)
  have hPR : (7038802657/10000000000) ≤ PRe 4 σ t ∧ PRe 4 σ t ≤ (1898454017/2000000000) := iadd (7038802657/10000000000) (1898454017/2000000000) (iadd (-197915459/2000000000) (655766753/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (16662298069/10000000000) (4382394207/2500000000) hT hS4 (by norm_num)
  have f2 := imul_py (-5763138961/10000000000) (-1022448571/2000000000) hM hI4 (by norm_num)
  have f3 := icmul (4067919181/2500000000) (4305262781/2500000000) (((4:ℕ)):ℝ) (by positivity) hi4 (by norm_num)
  have hPI : (22767449/50000000) ≤ PIm 4 σ t ∧ PIm 4 σ t ≤ (1404207813/2000000000) := isub (22767449/50000000) (1404207813/2000000000) (isub (5443635231/2500000000) (23292715789/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (7038802657/10000000000)^2 ≤ PRe 4 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (22767449/50000000)^2 ≤ PIm 4 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 4 σ t (17/32) (9/16) (129/160) (8032961/16777216) (7038802657/10000000000) (22767449/50000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp4.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx7 (σ t : ℝ) (h1 : (17/32) ≤ σ) (h2 : σ ≤ (9/16)) (h3 : (129/160) ≤ t) (h4 : t ≤ (33/40)) : ZC σ t := by
  refine ⟨5, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (129/160) ≤ t ∧ t ≤ (33/40) := ⟨h3, h4⟩
  have hM : (-15/32) ≤ σ - 1 ∧ σ - 1 ≤ (-7/16) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2840079/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (1451135/2097152) := rpow_mid 2 (by norm_num) rp21 rp22 h1 h2
  have hx2 : (146499/262144) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (149949/262144) := imul_nn (146499/262144) (149949/262144) hT hL2 (by norm_num)
  have hd2 := dtrig _ (579/1024) (1725/262144) (by norm_num) hx2
  have hc2 : (1051018209/1250000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (4239420369/5000000000) := cos_encl2 _ (579/1024) (isub (1051018209/1250000000) (4239420369/5000000000) (imul_nn (42217009/50000000) (844358461/1000000000) pt43.1 hd2.1 (by norm_num)) (imul_px (-550877/156250000) (550877/156250000) pt43.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (82845453/156250000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (1353337131/2500000000) := sin_encl2 _ (579/1024) (iadd (82845453/156250000) (1353337131/2500000000) (imul_nn (2678835379/5000000000) (2678893379/5000000000) pt43.2 hd2.1 (by norm_num)) (imul_px (-27780883/5000000000) (27780883/5000000000) pt43.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (711673437/1250000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (5866977003/10000000000) := imul_nn (711673437/1250000000) (5866977003/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (718040867/2000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (3745794063/10000000000) := imul_nn (718040867/2000000000) (3745794063/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (1961673437/1250000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (15866977003/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (718040867/2000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (3745794063/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9043553/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9359429/16777216) := rpow_mid 3 (by norm_num) rp24 rp25 h1 h2
  have hx3 : (928657/1048576) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (950383/1048576) := imul_nn (928657/1048576) (950383/1048576) hT hL3 (by norm_num)
  have hd3 := dtrig _ (1835/2048) (10863/1048576) (by norm_num) hx3
  have hc3 : (6166185867/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (6328305779/10000000000) := cos_encl2 _ (1835/2048) (isub (6166185867/10000000000) (6328305779/10000000000) (imul_nn (6247078197/10000000000) (6247413449/10000000000) pt46.1 hd3.1 (by norm_num)) (imul_px (-8089233/1000000000) (8089233/1000000000) pt46.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (154863539/200000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (123016241/156250000) := sin_encl2 _ (1835/2048) (iadd (154863539/200000000) (123016241/156250000) (imul_nn (195197467/250000000) (3904158847/5000000000) pt46.2 hd3.1 (by norm_num)) (imul_px (-6472173/1000000000) (6472173/1000000000) pt46.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (1661903521/5000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (1765171547/5000000000) := imul_nn (1661903521/5000000000) (1765171547/5000000000) hp3 hc3 (by norm_num)
  have hi3 : (4173864789/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (439209661/1000000000) := imul_nn (4173864789/10000000000) (439209661/1000000000) hp3 hs3 (by norm_num)
  have hS3 : (9508597269/5000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (19397320097/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (1941017281/2500000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (8137890673/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (7692385/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (8032961/16777216) := rpow_mid 4 (by norm_num) rp27 rp28 h1 h2
  have hx4 : (1171993/1048576) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1199591/1048576) := imul_nn (1171993/1048576) (1199591/1048576) hT hL4 (by norm_num)
  have hd4 := dtrig _ (579/512) (13799/1048576) (by norm_num) hx4
  have hc4 : (2069694417/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (4377890821/10000000000) := cos_encl2 _ (579/512) (isub (2069694417/5000000000) (4377890821/10000000000) (imul_nn (2129227721/5000000000) (4258824213/10000000000) pt49.1 hd4.1 (by norm_num)) (imul_px (-7441663/625000000) (7441663/625000000) pt49.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (8990956647/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (1137978779/1250000000) := sin_encl2 _ (579/512) (iadd (8990956647/10000000000) (1137978779/1250000000) (imul_nn (9047001717/10000000000) (4523892581/5000000000) pt49.2 hd4.1 (by norm_num)) (imul_px (-5604507/1000000000) (5604507/1000000000) pt49.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (1897917543/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (524035487/2500000000) := imul_nn (1897917543/10000000000) (524035487/2500000000) hp4 hc4 (by norm_num)
  have hi4 : (1030592621/2500000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (4358930183/10000000000) := imul_nn (1030592621/2500000000) (4358930183/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (20915112081/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (4298692409/2000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (1485804951/1250000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (1562102607/1250000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (1696247/4194304) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (7134971/16777216) := rpow_mid 5 (by norm_num) rp30 rp31 h1 h2
  have hx5 : (1360227/1048576) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1392285/1048576) := imul_nn (1360227/1048576) (1392285/1048576) hT hL5 (by norm_num)
  have hd5 := dtrig _ (21/16) (16029/1048576) (by norm_num) hx5
  have hc5 : (2406245809/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (540426217/2000000000) := cos_encl2 _ (21/16) (isub (2406245809/10000000000) (540426217/2000000000) (imul_nn (102161569/400000000) (2554337669/10000000000) pt52.1 hd5.1 (by norm_num)) (imul_px (-18474177/1250000000) (18474177/1250000000) pt52.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (9628089203/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (9707312311/10000000000) := sin_encl2 _ (21/16) (iadd (9628089203/10000000000) (9707312311/10000000000) (imul_nn (9667135947/10000000000) (9668265567/10000000000) pt52.2 hd5.1 (by norm_num)) (imul_px (-4880843/1250000000) (4880843/1250000000) pt52.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (243281557/2500000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (229831063/2000000000) := imul_nn (243281557/2500000000) (229831063/2000000000) hp5 hc5 (by norm_num)
  have hi5 : (3893761021/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (4128300657/10000000000) := imul_nn (3893761021/10000000000) (4128300657/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (21888238309/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (283032717/125000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (15780200629/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (16625121513/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have e1 := imul_py (-1326715861/1250000000) (-478805213/500000000) hM hS5 (by norm_num)
  have e2 := imul_nn (12722786757/10000000000) (13715725249/10000000000) hT hI5 (by norm_num)
  have e3 := icmul (243281557/500000000) (229831063/400000000) (((5:ℕ)):ℝ) (by positivity) hr5 (by norm_num)
  have hPR : (6974691009/10000000000) ≤ PRe 5 σ t ∧ PRe 5 σ t ≤ (2471349391/2500000000) := iadd (6974691009/10000000000) (2471349391/2500000000) (iadd (2109059869/10000000000) (4139620989/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (2205924017/1250000000) (9340079661/5000000000) hT hS5 (by norm_num)
  have f2 := imul_py (-779302571/1000000000) (-276153511/400000000) hM hI5 (by norm_num)
  have f3 := icmul (3893761021/2000000000) (4128300657/2000000000) (((5:ℕ)):ℝ) (by positivity) hi5 (by norm_num)
  have hPI : (1954863313/5000000000) ≤ PIm 5 σ t ∧ PIm 5 σ t ≤ (7004379927/10000000000) := isub (1954863313/5000000000) (7004379927/10000000000) (isub (24551229911/10000000000) (3309148129/1250000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (6974691009/10000000000)^2 ≤ PRe 5 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (1954863313/5000000000)^2 ≤ PIm 5 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 5 σ t (17/32) (9/16) (33/40) (7134971/16777216) (6974691009/10000000000) (1954863313/5000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp5.2 hdR hdI (by norm_num)

theorem cover (σ t : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (9/16)) (h3 : (3/4) ≤ t) (h4 : t ≤ (33/40)) : ZC σ t := by
  rcases le_total t (63/80) with g1 | g1
  · 
    rcases le_total σ (17/32) with g2 | g2
    · 
      rcases le_total t (123/160) with g3 | g3
      · 
        exact bx0 σ t h1 g2 h3 g3
      · 
        exact bx1 σ t h1 g2 g3 g1
    · 
      exact bx2 σ t g2 h2 h3 g1
  · 
    rcases le_total σ (17/32) with g4 | g4
    · 
      rcases le_total t (129/160) with g5 | g5
      · 
        exact bx3 σ t h1 g4 g1 g5
      · 
        rcases le_total σ (33/64) with g6 | g6
        · 
          exact bx4 σ t h1 g6 g5 h4
        · 
          exact bx5 σ t g6 g4 g5 h4
    · 
      rcases le_total t (129/160) with g7 | g7
      · 
        exact bx6 σ t g4 h2 g1 g7
      · 
        exact bx7 σ t g4 h2 g7 h4

theorem zeta_ne_zero_rect (s : ℂ) : (1/2) ≤ s.re → s.re ≤ (9/16) → (3/4) ≤ |s.im| → |s.im| ≤ (33/40) → riemannZeta s ≠ 0 := by
  intro h1 h2 h0 h3
  exact zeta_of_ZC s (by linarith) (by linarith) (cover s.re |s.im| h1 h2 h0 h3)

end RB_T120_c11
end EM

#print axioms EM.RB_T120_c11.zeta_ne_zero_rect
