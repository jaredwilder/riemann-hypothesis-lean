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

namespace RB_T120_c18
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

theorem pt0 : ((8098188053/10000000000) ≤ Real.cos (321/512) ∧ Real.cos (321/512) ≤ (4049094027/5000000000)) ∧ ((2933400341/5000000000) ≤ Real.sin (321/512) ∧ Real.sin (321/512) ≤ (5866800683/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp1 : (5867745/8388608) ≤ (((2:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 2 (by norm_num) (33/64) 33 64 (5867745/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp2 : (((2:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (5931643/8388608) :=
  rpow_hi 2 (by norm_num) (1/2) 32 64 (5931643/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt3 : ((681529371/1250000000) ≤ Real.cos (509/512) ∧ Real.cos (509/512) ≤ (5452234969/10000000000)) ∧ ((8382907243/10000000000) ≤ Real.sin (509/512) ∧ Real.sin (509/512) ≤ (2095726811/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp4 : (9521473/16777216) ≤ (((3:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 3 (by norm_num) (33/64) 33 64 (9521473/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp5 : (((3:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (9686333/16777216) :=
  rpow_hi 3 (by norm_num) (1/2) 32 64 (9686333/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt6 : ((622297977/2000000000) ≤ Real.cos (2569/2048) ∧ Real.cos (2569/2048) ≤ (1555744943/5000000000)) ∧ ((1900722291/2000000000) ≤ Real.sin (2569/2048) ∧ Real.sin (2569/2048) ≤ (148493929/156250000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp7 : (8208855/16777216) ≤ (((4:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 4 (by norm_num) (33/64) 33 64 (8208855/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp8 : (((4:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (4194305/8388608) :=
  rpow_hi 4 (by norm_num) (1/2) 32 64 (4194305/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt9 : ((1144900303/10000000000) ≤ Real.cos (1491/1024) ∧ Real.cos (1491/1024) ≤ (71556269/625000000)) ∧ ((9934243971/10000000000) ≤ Real.sin (1491/1024) ∧ Real.sin (1491/1024) ≤ (2483560993/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp10 : (1829167/4194304) ≤ (((5:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 5 (by norm_num) (33/64) 33 64 (1829167/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp11 : (((5:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (3751501/8388608) :=
  rpow_hi 5 (by norm_num) (1/2) 32 64 (3751501/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt12 : ((-251381093/5000000000) ≤ Real.cos (415/256) ∧ Real.cos (415/256) ≤ (-100552437/2000000000)) ∧ ((1248419189/1250000000) ≤ Real.sin (415/256) ∧ Real.sin (415/256) ≤ (9987353513/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp13 : (6660173/16777216) ≤ (((6:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 6 (by norm_num) (33/64) 33 64 (6660173/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp14 : (((6:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (856159/2097152) :=
  rpow_hi 6 (by norm_num) (1/2) 32 64 (856159/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt15 : ((8057894069/10000000000) ≤ Real.cos (649/1024) ∧ Real.cos (649/1024) ≤ (805789407/1000000000)) ∧ ((5922021881/10000000000) ≤ Real.sin (649/1024) ∧ Real.sin (649/1024) ≤ (2961010941/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt16 : ((5365992301/10000000000) ≤ Real.cos (2057/2048) ∧ Real.cos (2057/2048) ≤ (2682996151/5000000000)) ∧ ((8438372273/10000000000) ≤ Real.sin (2057/2048) ∧ Real.sin (2057/2048) ≤ (4219186137/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt17 : ((2990591071/10000000000) ≤ Real.cos (2595/2048) ∧ Real.cos (2595/2048) ≤ (93455971/312500000)) ∧ ((9542345887/10000000000) ≤ Real.sin (2595/2048) ∧ Real.sin (2595/2048) ≤ (298198309/312500000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt18 : ((994403031/10000000000) ≤ Real.cos (3013/2048) ∧ Real.cos (3013/2048) ≤ (124300379/1250000000)) ∧ ((9950435297/10000000000) ≤ Real.sin (3013/2048) ∧ Real.sin (3013/2048) ≤ (4975217649/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt19 : ((-668490961/10000000000) ≤ Real.cos (1677/1024) ∧ Real.cos (1677/1024) ≤ (-8356137/125000000)) ∧ ((9977630973/10000000000) ≤ Real.sin (1677/1024) ∧ Real.sin (1677/1024) ≤ (4988815487/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt20 : ((-8260617/40000000) ≤ Real.cos (3643/2048) ∧ Real.cos (3643/2048) ≤ (-2065154249/10000000000)) ∧ ((9784433449/10000000000) ≤ Real.sin (3643/2048) ∧ Real.sin (3643/2048) ≤ (195688669/200000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp21 : (768911/2097152) ≤ (((7:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 7 (by norm_num) (33/64) 33 64 (768911/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp22 : (((7:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (3170597/8388608) :=
  rpow_hi 7 (by norm_num) (1/2) 32 64 (3170597/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt23 : ((8078088247/10000000000) ≤ Real.cos (1291/2048) ∧ Real.cos (1291/2048) ≤ (1009761031/1250000000)) ∧ ((5894445713/10000000000) ≤ Real.sin (1291/2048) ∧ Real.sin (1291/2048) ≤ (2947222857/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp24 : (11609075/16777216) ≤ (((2:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 2 (by norm_num) (17/32) 34 64 (11609075/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp25 : (((2:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (11735495/16777216) :=
  rpow_hi 2 (by norm_num) (33/64) 33 64 (11735495/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt26 : ((5411237971/10000000000) ≤ Real.cos (1023/1024) ∧ Real.cos (1023/1024) ≤ (1352809493/2500000000)) ∧ ((4204714723/5000000000) ≤ Real.sin (1023/1024) ∧ Real.sin (1023/1024) ≤ (8409429447/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp27 : (146241/262144) ≤ (((3:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 3 (by norm_num) (17/32) 34 64 (146241/262144) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp28 : (((3:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (4760739/8388608) :=
  rpow_hi 3 (by norm_num) (33/64) 33 64 (4760739/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt29 : ((1525550973/5000000000) ≤ Real.cos (1291/1024) ∧ Real.cos (1291/1024) ≤ (3051101947/10000000000)) ∧ ((297599079/312500000) ≤ Real.sin (1291/1024) ∧ Real.sin (1291/1024) ≤ (9523170529/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp30 : (2008239/4194304) ≤ (((4:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 4 (by norm_num) (17/32) 34 64 (2008239/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp31 : (((4:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (2052215/4194304) :=
  rpow_hi 4 (by norm_num) (33/64) 33 64 (2052215/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt32 : ((1072109669/10000000000) ≤ Real.cos (2997/2048) ∧ Real.cos (2997/2048) ≤ (107210967/1000000000)) ∧ ((9942362941/10000000000) ≤ Real.sin (2997/2048) ∧ Real.sin (2997/2048) ≤ (4971181471/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp33 : (3567483/8388608) ≤ (((5:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 5 (by norm_num) (17/32) 34 64 (3567483/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp34 : (((5:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (7316673/16777216) :=
  rpow_hi 5 (by norm_num) (33/64) 33 64 (7316673/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt35 : ((-2342587/40000000) ≤ Real.cos (3337/2048) ∧ Real.cos (3337/2048) ≤ (-585646749/10000000000)) ∧ ((2495709041/2500000000) ≤ Real.sin (3337/2048) ∧ Real.sin (3337/2048) ≤ (1996567233/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp36 : (6476299/16777216) ≤ (((6:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 6 (by norm_num) (17/32) 34 64 (6476299/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp37 : (((6:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (3330089/8388608) :=
  rpow_hi 6 (by norm_num) (33/64) 33 64 (3330089/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt38 : ((-1974293127/10000000000) ≤ Real.cos (453/256) ∧ Real.cos (453/256) ≤ (-987146563/5000000000)) ∧ ((4901585627/5000000000) ≤ Real.sin (453/256) ∧ Real.sin (453/256) ≤ (1960634251/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp39 : (5967073/16777216) ≤ (((7:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 7 (by norm_num) (17/32) 34 64 (5967073/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp40 : (((7:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (6151293/16777216) :=
  rpow_hi 7 (by norm_num) (33/64) 33 64 (6151293/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt41 : ((320805641/400000000) ≤ Real.cos (1311/2048) ∧ Real.cos (1311/2048) ≤ (4010070513/5000000000)) ∧ ((5973050973/10000000000) ≤ Real.sin (1311/2048) ∧ Real.sin (1311/2048) ≤ (2986525487/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt42 : ((1319796361/2500000000) ≤ Real.cos (1039/1024) ∧ Real.cos (1039/1024) ≤ (1055837089/2000000000)) ∧ ((4246475039/5000000000) ≤ Real.sin (1039/1024) ∧ Real.sin (1039/1024) ≤ (8492950079/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt43 : ((1432266207/5000000000) ≤ Real.cos (1311/1024) ∧ Real.cos (1311/1024) ≤ (572906483/2000000000)) ∧ ((9580942231/10000000000) ≤ Real.sin (1311/1024) ∧ Real.sin (1311/1024) ≤ (1197617779/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt44 : ((33747117/400000000) ≤ Real.cos (761/512) ∧ Real.cos (761/512) ≤ (421838963/5000000000)) ∧ ((498217341/500000000) ≤ Real.sin (761/512) ∧ Real.sin (761/512) ≤ (9964346821/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt45 : ((-838901197/10000000000) ≤ Real.cos (3389/2048) ∧ Real.cos (3389/2048) ≤ (-209725299/2500000000)) ∧ ((9964750111/10000000000) ≤ Real.sin (3389/2048) ∧ Real.sin (3389/2048) ≤ (311398441/312500000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt46 : ((-448315433/2000000000) ≤ Real.cos (115/64) ∧ Real.cos (115/64) ≤ (-560394291/2500000000)) ∧ ((9745528811/10000000000) ≤ Real.sin (115/64) ∧ Real.sin (115/64) ≤ (2436382203/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt47 : ((7982064829/10000000000) ≤ Real.cos (331/512) ∧ Real.cos (331/512) ≤ (798206483/1000000000)) ∧ ((3011919697/5000000000) ≤ Real.sin (331/512) ∧ Real.sin (331/512) ≤ (1204767879/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt48 : ((207672941/400000000) ≤ Real.cos (2099/2048) ∧ Real.cos (2099/2048) ≤ (2595911763/5000000000)) ∧ ((8546634921/10000000000) ≤ Real.sin (2099/2048) ∧ Real.sin (2099/2048) ≤ (4273317461/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt49 : ((2742671789/10000000000) ≤ Real.cos (331/256) ∧ Real.cos (331/256) ≤ (274267179/1000000000)) ∧ ((4808267657/5000000000) ≤ Real.sin (331/256) ∧ Real.sin (331/256) ≤ (1923307063/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt50 : ((4329747/62500000) ≤ Real.cos (3075/2048) ∧ Real.cos (3075/2048) ≤ (692759521/10000000000)) ∧ ((9975975353/10000000000) ≤ Real.sin (3075/2048) ∧ Real.sin (3075/2048) ≤ (4987987677/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt51 : ((-1004208417/10000000000) ≤ Real.cos (3423/2048) ∧ Real.cos (3423/2048) ≤ (-31381513/312500000)) ∧ ((994945051/1000000000) ≤ Real.sin (3423/2048) ∧ Real.sin (3423/2048) ≤ (9949450511/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt52 : ((-120863423/500000000) ≤ Real.cos (3717/2048) ∧ Real.cos (3717/2048) ≤ (-2417268459/10000000000)) ∧ ((1212930421/1250000000) ≤ Real.sin (3717/2048) ∧ Real.sin (3717/2048) ≤ (9703443369/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt53 : ((-1804091171/5000000000) ≤ Real.cos (3973/2048) ∧ Real.cos (3973/2048) ≤ (-3608182341/10000000000)) ∧ ((9326361573/10000000000) ≤ Real.sin (3973/2048) ∧ Real.sin (3973/2048) ≤ (4663180787/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp54 : (2871005/8388608) ≤ (((8:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 8 (by norm_num) (33/64) 33 64 (2871005/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp55 : (((8:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (1482911/4194304) :=
  rpow_hi 8 (by norm_num) (1/2) 32 64 (1482911/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx0 (σ t : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (33/64)) (h3 : (9/10) ≤ t) (h4 : t ≤ (291/320)) : ZC σ t := by
  refine ⟨6, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (9/10) ≤ t ∧ t ≤ (291/320) := ⟨h3, h4⟩
  have hM : (-1/2) ≤ σ - 1 ∧ σ - 1 ≤ (-31/64) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (5867745/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5931643/8388608) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2 : (326933/524288) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (330475/524288) := imul_nn (326933/524288) (330475/524288) hT hL2 (by norm_num)
  have hd2 := dtrig _ (321/512) (1771/524288) (by norm_num) hx2
  have hc2 : (80783243/100000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (1623601121/2000000000) := cos_encl2 _ (321/512) (isub (80783243/100000000) (1623601121/2000000000) (imul_nn (8098141851/10000000000) (4049094027/5000000000) pt0.1 hd2.1 (by norm_num)) (imul_px (-19817551/10000000000) (19817551/10000000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (5702551/9765625) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (589415567/1000000000) := sin_encl2 _ (321/512) (iadd (5702551/9765625) (589415567/1000000000) (imul_nn (5866767211/10000000000) (5866800683/10000000000) pt0.2 hd2.1 (by norm_num)) (imul_px (-27354987/10000000000) (27354987/10000000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (5650704743/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (5740298167/10000000000) := imul_nn (5650704743/10000000000) (5740298167/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (2042304389/5000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (4167798427/10000000000) := imul_nn (2042304389/5000000000) (4167798427/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (15650704743/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (15740298167/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (2042304389/5000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (4167798427/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9521473/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9686333/16777216) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3 : (259195/262144) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (262021/262144) := imul_nn (259195/262144) (262021/262144) hT hL3 (by norm_num)
  have hd3 := dtrig _ (509/512) (1413/262144) (by norm_num) hx3
  have hc3 : (5406970491/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (5497420241/10000000000) := cos_encl2 _ (509/512) (isub (5406970491/10000000000) (5497420241/10000000000) (imul_nn (5452155763/10000000000) (5452234969/10000000000) pt3.1 hd3.1 (by norm_num)) (imul_px (-5648159/1250000000) (5648159/1250000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (1670679401/2000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (8412295703/10000000000) := sin_encl2 _ (509/512) (iadd (1670679401/2000000000) (8412295703/10000000000) (imul_nn (1047848183/1250000000) (2095726811/2500000000) pt3.2 hd3.1 (by norm_num)) (imul_px (-29388459/10000000000) (29388459/10000000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (1534292803/5000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (3173937983/10000000000) := imul_nn (1534292803/5000000000) (3173937983/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (2370376707/5000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (2428421303/5000000000) := imul_nn (2370376707/5000000000) (2428421303/5000000000) hp3 hs3 (by norm_num)
  have hS3 : (18719290349/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (378284723/200000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (551585137/625000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (9024641033/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (8208855/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (4194305/8388608) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4 : (1308271/1048576) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1322385/1048576) := imul_nn (1308271/1048576) (1322385/1048576) hT hL4 (by norm_num)
  have hd4 := dtrig _ (2569/2048) (7057/1048576) (by norm_num) hx4
  have hc4 : (761864839/2500000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (3175449949/10000000000) := cos_encl2 _ (2569/2048) (isub (761864839/2500000000) (3175449949/10000000000) (imul_nn (3111419419/10000000000) (1555744943/5000000000) pt6.1 hd4.1 (by norm_num)) (imul_px (-63960063/10000000000) (63960063/10000000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (9482455651/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (9524552031/10000000000) := sin_encl2 _ (2569/2048) (iadd (9482455651/10000000000) (9524552031/10000000000) (imul_nn (4751698113/5000000000) (148493929/156250000) pt6.2 hd4.1 (by norm_num)) (imul_px (-837623/400000000) (837623/400000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (1491078851/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (793862677/5000000000) := imul_nn (1491078851/10000000000) (793862677/5000000000) hp4 hc4 (by norm_num)
  have hi4 : (4639631717/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (4762277151/10000000000) := imul_nn (4639631717/10000000000) (4762277151/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (50525923/25000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (640686297/312500000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (13464993909/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (1723364773/1250000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (1829167/4194304) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3751501/8388608) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5 : (189857/131072) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (191839/131072) := imul_nn (189857/131072) (191839/131072) hT hL5 (by norm_num)
  have hd5 := dtrig _ (1491/1024) (991/131072) (by norm_num) hx5
  have hc5 : (534878721/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (1220010441/10000000000) := cos_encl2 _ (1491/1024) (isub (534878721/5000000000) (1220010441/10000000000) (imul_nn (1144867579/10000000000) (71556269/625000000) pt9.1 hd5.1 (by norm_num)) (imul_px (-75110137/10000000000) (75110137/10000000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (155082871/156250000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (1988580051/2000000000) := sin_encl2 _ (1491/1024) (iadd (155082871/156250000) (1988580051/2000000000) (imul_nn (9933960027/10000000000) (2483560993/2500000000) pt9.2 hd5.1 (by norm_num)) (imul_px (-8656283/10000000000) (8656283/10000000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (466529133/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (136401367/2500000000) := imul_nn (466529133/10000000000) (136401367/2500000000) hp5 hc5 (by norm_num)
  have hi5 : (4328498381/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (2223300949/5000000000) := imul_nn (4328498381/10000000000) (2223300949/5000000000) hp5 hs5 (by norm_num)
  have hS5 : (20676898333/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (5261891743/2500000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (1779349229/1000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (9116760041/5000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (6660173/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (856159/2097152) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6 : (422729/262144) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (427191/262144) := imul_nn (422729/262144) (427191/262144) hT hL6 (by norm_num)
  have hd6 := dtrig _ (415/256) (2231/262144) (by norm_num) hx6
  have hc6 : (-587760453/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-41774571/1000000000) := cos_encl2 _ (415/256) (isub (-587760453/10000000000) (-41774571/1000000000) (imul_py (-251381093/5000000000) (-502743977/10000000000) pt12.1 hd6.1 (by norm_num)) (imul_px (-84998267/10000000000) (84998267/10000000000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (1247839127/1250000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (2497908079/2500000000) := sin_encl2 _ (415/256) (iadd (1247839127/1250000000) (2497908079/2500000000) (imul_nn (9986991819/10000000000) (9987353513/10000000000) pt12.2 hd6.1 (by norm_num)) (imul_nx (-4278803/10000000000) (4278803/10000000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-239952279/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-165835541/10000000000) := imul_px (-239952279/10000000000) (-165835541/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (1981454959/5000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (509883519/1250000000) := imul_nn (1981454959/5000000000) (509883519/1250000000) hp6 hs6 (by norm_num)
  have hS6 : (10218473027/5000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (20881731431/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (679887569/312500000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (11156294117/5000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have e1 := imul_py (-2610216429/2500000000) (-618696609/625000000) hM hS6 (by norm_num)
  have e2 := imul_nn (19580761987/10000000000) (10145254963/5000000000) hT hI6 (by norm_num)
  have e3 := icmul (-719856837/5000000000) (-497506623/5000000000) (((6:ℕ)):ℝ) (by positivity) hr6 (by norm_num)
  have hPR : (7700182597/10000000000) ≤ PRe 6 σ t ∧ PRe 6 σ t ≤ (1174543867/1250000000) := iadd (7700182597/10000000000) (1174543867/1250000000) (iadd (9139896271/10000000000) (5195682091/5000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (2299156431/1250000000) (18989324521/10000000000) hT hS6 (by norm_num)
  have f2 := imul_py (-11156294117/10000000000) (-10538257319/10000000000) hM hI6 (by norm_num)
  have f3 := icmul (5944364877/2500000000) (1529650557/625000000) (((6:ℕ)):ℝ) (by positivity) hi6 (by norm_num)
  have hPI : (891419971/2000000000) ≤ PIm 6 σ t ∧ PIm 6 σ t ≤ (636815913/1000000000) := isub (891419971/2000000000) (636815913/1000000000) (isub (28931508767/10000000000) (15072809319/5000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (7700182597/10000000000)^2 ≤ PRe 6 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (891419971/2000000000)^2 ≤ PIm 6 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 6 σ t (1/2) (33/64) (291/320) (856159/2097152) (7700182597/10000000000) (891419971/2000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp6.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx1 (σ t : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (33/64)) (h3 : (291/320) ≤ t) (h4 : t ≤ (147/160)) : ZC σ t := by
  refine ⟨7, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (291/320) ≤ t ∧ t ≤ (147/160) := ⟨h3, h4⟩
  have hM : (-1/2) ≤ σ - 1 ∧ σ - 1 ≤ (-31/64) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (5867745/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5931643/8388608) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2 : (660949/1048576) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (668203/1048576) := imul_nn (660949/1048576) (668203/1048576) hT hL2 (by norm_num)
  have hd2 := dtrig _ (649/1024) (3627/1048576) (by norm_num) hx2
  have hc2 : (125583777/156250000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (4039189103/5000000000) := cos_encl2 _ (649/1024) (isub (125583777/156250000) (4039189103/5000000000) (imul_nn (1007230733/1250000000) (805789407/1000000000) pt15.1 hd2.1 (by norm_num)) (imul_px (-2560517/1250000000) (2560517/1250000000) pt15.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (368382149/625000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (5949893951/10000000000) := sin_encl2 _ (649/1024) (iadd (368382149/625000000) (5949893951/10000000000) (imul_nn (5921986453/10000000000) (2961010941/5000000000) pt15.2 hd2.1 (by norm_num)) (imul_px (-27872069/10000000000) (27872069/10000000000) pt15.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (2811025923/5000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (2856138679/5000000000) := imul_nn (2811025923/5000000000) (2856138679/5000000000) hp2 hc2 (by norm_num)
  have hi2 : (4122872377/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (4207211353/10000000000) := imul_nn (4122872377/10000000000) (4207211353/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (7811025923/5000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (7856138679/5000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (4122872377/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (4207211353/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9521473/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9686333/16777216) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3 : (261895/262144) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (264697/262144) := imul_nn (261895/262144) (264697/262144) hT hL3 (by norm_num)
  have hd3 := dtrig _ (2057/2048) (1401/262144) (by norm_num) hx3
  have hc3 : (5320817707/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (2705545131/5000000000) := cos_encl2 _ (2057/2048) (isub (5320817707/10000000000) (2705545131/5000000000) (imul_nn (5365915667/10000000000) (2682996151/5000000000) pt16.1 hd3.1 (by norm_num)) (imul_px (-1127449/250000000) (1127449/250000000) pt16.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (8409573801/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (1693410047/2000000000) := sin_encl2 _ (2057/2048) (iadd (8409573801/10000000000) (1693410047/2000000000) (imul_nn (4219125881/5000000000) (4219186137/5000000000) pt16.2 hd3.1 (by norm_num)) (imul_px (-28677961/10000000000) (28677961/10000000000) pt16.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (377461479/1250000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (3124095331/10000000000) := imul_nn (377461479/1250000000) (3124095331/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (954527019/2000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (4888455159/10000000000) := imul_nn (954527019/2000000000) (4888455159/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (9320871839/5000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (18836372689/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (555969217/625000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (568479157/625000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (8208855/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (4194305/8388608) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4 : (165219/131072) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (166941/131072) := imul_nn (165219/131072) (166941/131072) hT hL4 (by norm_num)
  have hd4 := dtrig _ (2595/2048) (861/131072) (by norm_num) hx4
  have hc4 : (2927843749/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (3053273871/10000000000) := cos_encl2 _ (2595/2048) (isub (2927843749/10000000000) (3053273871/10000000000) (imul_nn (747631637/2500000000) (93455971/312500000) pt17.1 hd4.1 (by norm_num)) (imul_px (-62682799/10000000000) (62682799/10000000000) pt17.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (595155943/625000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (1195248851/1250000000) := sin_encl2 _ (2595/2048) (iadd (595155943/625000000) (1195248851/1250000000) (imul_nn (1192767501/1250000000) (298198309/312500000) pt17.2 hd4.1 (by norm_num)) (imul_px (-491123/250000000) (491123/250000000) pt17.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (1432552623/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (15266373/100000000) := imul_nn (1432552623/10000000000) (15266373/100000000) hp4 hc4 (by norm_num)
  have hi4 : (291201403/625000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (74703071/156250000) := imul_nn (291201403/625000000) (74703071/156250000) hp4 hs4 (by norm_num)
  have hS4 : (20074296301/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (20363009989/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (42358531/31250000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (867291441/625000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (1829167/4194304) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3751501/8388608) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5 : (1534677/1048576) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1550635/1048576) := imul_nn (1534677/1048576) (1550635/1048576) hT hL5 (by norm_num)
  have hd5 := dtrig _ (3013/2048) (7979/1048576) (by norm_num) hx5
  have hc5 : (918657723/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (21402391/200000000) := cos_encl2 _ (3013/2048) (isub (918657723/10000000000) (21402391/200000000) (imul_nn (994374241/10000000000) (124300379/1250000000) pt18.1 hd5.1 (by norm_num)) (imul_px (-37858259/5000000000) (37858259/5000000000) pt18.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (9942580441/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (2489500519/2500000000) := sin_encl2 _ (3013/2048) (iadd (9942580441/10000000000) (2489500519/2500000000) (imul_nn (9950147219/10000000000) (4975217649/5000000000) pt18.2 hd5.1 (by norm_num)) (imul_px (-3783389/5000000000) (3783389/5000000000) pt18.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (100158357/2500000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (239286099/5000000000) := imul_nn (100158357/2500000000) (239286099/5000000000) hp5 hc5 (by norm_num)
  have hi5 : (1084008219/2500000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (111333891/250000000) := imul_nn (1084008219/2500000000) (111333891/250000000) hp5 hs5 (by norm_num)
  have hS5 : (20474929729/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (20841582187/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (4472690699/2500000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (2291252337/1250000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (6660173/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (856159/2097152) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6 : (26693/16384) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (26971/16384) := imul_nn (26693/16384) (26971/16384) hT hL6 (by norm_num)
  have hd6 := dtrig _ (1677/1024) (139/16384) (by norm_num) hx6
  have hc6 : (-188285013/2500000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-583817811/10000000000) := cos_encl2 _ (1677/1024) (isub (-188285013/2500000000) (-583817811/10000000000) (imul_py (-668490961/10000000000) (-334233451/5000000000) pt19.1 hd6.1 (by norm_num)) (imul_px (-84649091/10000000000) (84649091/10000000000) pt19.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (4985800247/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (1247912797/1250000000) := sin_encl2 _ (1677/1024) (iadd (4985800247/5000000000) (1247912797/1250000000) (imul_nn (1247158987/1250000000) (4988815487/5000000000) pt19.2 hd6.1 (by norm_num)) (imul_nx (-2835701/5000000000) (2835701/5000000000) pt19.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-3843353/125000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-115881193/5000000000) := imul_px (-3843353/125000000) (-115881193/5000000000) hp6 hc6 (by norm_num)
  have hi6 : (7916997/20000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (4075667467/10000000000) := imul_nn (7916997/20000000) (4075667467/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (20167461489/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (20609819801/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (1365578831/625000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (22405686163/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (768911/2097152) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (3170597/8388608) := rpow_mid 7 (by norm_num) rp21 rp22 h1 h2
  have hx7 : (57985/32768) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (58591/32768) := imul_nn (57985/32768) (58591/32768) hT hL7 (by norm_num)
  have hd7 := dtrig _ (3643/2048) (303/32768) (by norm_num) hx7
  have hc7 : (-1077814603/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-1974591003/10000000000) := cos_encl2 _ (3643/2048) (isub (-1077814603/5000000000) (-1974591003/10000000000) (imul_py (-8260617/40000000) (-2065065959/10000000000) pt20.1 hd7.1 (by norm_num)) (imul_px (-22618739/2500000000) (22618739/2500000000) pt20.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (4882459511/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (9803529573/10000000000) := sin_encl2 _ (3643/2048) (iadd (4882459511/5000000000) (9803529573/10000000000) (imul_nn (1956803029/2000000000) (195688669/200000000) pt20.2 hd7.1 (by norm_num)) (imul_nx (-19096123/10000000000) (19096123/10000000000) pt20.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-162950313/2000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-361987291/5000000000) := imul_px (-162950313/2000000000) (-361987291/5000000000) hp7 hc7 (by norm_num)
  have hi7 : (3580262017/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (3705387289/10000000000) := imul_nn (3580262017/10000000000) (3705387289/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (4838177481/2500000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (19885845219/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (25429523313/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (6527768363/2500000000) := SI_step 6 hI6 hi7 (by norm_num)
  have e1 := imul_py (-994292261/1000000000) (-9373968869/10000000000) hM hS7 (by norm_num)
  have e2 := imul_nn (11562486381/5000000000) (4797909747/2000000000) hT hI7 (by norm_num)
  have e3 := icmul (-1140652191/2000000000) (-2533911037/5000000000) (((7:ℕ)):ℝ) (by positivity) hr7 (by norm_num)
  have hPR : (7478789197/10000000000) ≤ PRe 7 σ t ∧ PRe 7 σ t ≤ (298367431/312500000) := iadd (7478789197/10000000000) (298367431/312500000) (iadd (1647756269/1250000000) (7307789933/5000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (17598870587/10000000000) (3654024059/2000000000) hT hS7 (by norm_num)
  have f2 := imul_py (-6527768363/5000000000) (-6158712677/5000000000) hM hI7 (by norm_num)
  have f3 := icmul (25061834119/10000000000) (25937711023/10000000000) (((7:ℕ)):ℝ) (by positivity) hi7 (by norm_num)
  have hPI : (1989292459/5000000000) ≤ PIm 7 σ t ∧ PIm 7 σ t ≤ (3131911451/5000000000) := isub (1989292459/5000000000) (3131911451/5000000000) (isub (29916295941/10000000000) (31325657021/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (7478789197/10000000000)^2 ≤ PRe 7 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (1989292459/5000000000)^2 ≤ PIm 7 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 7 σ t (1/2) (33/64) (147/160) (3170597/8388608) (7478789197/10000000000) (1989292459/5000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp7.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx2 (σ t : ℝ) (h1 : (33/64) ≤ σ) (h2 : σ ≤ (17/32)) (h3 : (9/10) ≤ t) (h4 : t ≤ (147/160)) : ZC σ t := by
  refine ⟨7, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (9/10) ≤ t ∧ t ≤ (147/160) := ⟨h3, h4⟩
  have hM : (-31/64) ≤ σ - 1 ∧ σ - 1 ≤ (-15/32) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11609075/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11735495/16777216) := rpow_mid 2 (by norm_num) rp24 rp25 h1 h2
  have hx2 : (654135/1048576) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (667849/1048576) := imul_nn (654135/1048576) (667849/1048576) hT hL2 (by norm_num)
  have hd2 := dtrig _ (1291/2048) (6857/1048576) (by norm_num) hx2
  have hc2 : (502460607/625000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (8116634061/10000000000) := cos_encl2 _ (1291/2048) (isub (502460607/625000000) (8116634061/10000000000) (imul_nn (323116621/400000000) (1009761031/1250000000) pt23.1 hd2.1 (by norm_num)) (imul_px (-38545813/10000000000) (38545813/10000000000) pt23.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (233659771/400000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (5947271119/10000000000) := sin_encl2 _ (1291/2048) (iadd (233659771/400000000) (5947271119/10000000000) (imul_nn (18419749/31250000) (2947222857/5000000000) pt23.2 hd2.1 (by norm_num)) (imul_px (-10565081/2000000000) (10565081/2000000000) pt23.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (5562880393/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (5677504447/10000000000) := imul_nn (5562880393/10000000000) (5677504447/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (4042049953/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (4160056739/10000000000) := imul_nn (4042049953/10000000000) (4160056739/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (15562880393/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (15677504447/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (4042049953/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (4160056739/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (146241/262144) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4760739/8388608) := rpow_mid 3 (by norm_num) rp27 rp28 h1 h2
  have hx3 : (1036723/1048576) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (1058381/1048576) := imul_nn (1036723/1048576) (1058381/1048576) hT hL3 (by norm_num)
  have hd3 := dtrig _ (1023/1024) (10829/1048576) (by norm_num) hx3
  have hc3 : (42592819/80000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (5498085003/10000000000) := cos_encl2 _ (1023/1024) (isub (42592819/80000000) (5498085003/10000000000) (imul_nn (2705474703/5000000000) (1352809493/2500000000) pt26.1 hd3.1 (by norm_num)) (imul_px (-86847031/10000000000) (86847031/10000000000) pt26.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (4176548653/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (8465313137/10000000000) := sin_encl2 _ (1023/1024) (iadd (4176548653/5000000000) (8465313137/10000000000) (imul_nn (2102245249/2500000000) (8409429447/10000000000) pt26.2 hd3.1 (by norm_num)) (imul_px (-5588369/1000000000) (5588369/1000000000) pt26.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (2970131131/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (78007423/250000000) := imul_nn (2970131131/10000000000) (78007423/250000000) hp3 hc3 (by norm_num)
  have hi3 : (4659901821/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (4804271031/10000000000) := imul_nn (4659901821/10000000000) (4804271031/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (4633252881/2500000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (18797801367/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (4350975887/5000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (896432777/1000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (2008239/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (2052215/4194304) := rpow_mid 4 (by norm_num) rp30 rp31 h1 h2
  have hx4 : (1308271/1048576) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1335697/1048576) := imul_nn (1308271/1048576) (1335697/1048576) hT hL4 (by norm_num)
  have hd4 := dtrig _ (1291/1024) (13713/1048576) (by norm_num) hx4
  have hc4 : (117051981/400000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (3175643457/10000000000) := cos_encl2 _ (1291/1024) (isub (117051981/400000000) (3175643457/10000000000) (imul_nn (610168207/2000000000) (3051101947/10000000000) pt29.1 hd4.1 (by norm_num)) (imul_px (-12454151/1000000000) (12454151/1000000000) pt29.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (9482454661/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (1912614407/2000000000) := sin_encl2 _ (1291/1024) (iadd (9482454661/10000000000) (1912614407/2000000000) (imul_nn (9522356167/10000000000) (9523170529/10000000000) pt29.2 hd4.1 (by norm_num)) (imul_px (-19950753/5000000000) (19950753/5000000000) pt29.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (1401116569/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (155379847/1000000000) := imul_nn (1401116569/10000000000) (155379847/1000000000) hp4 hc4 (by norm_num)
  have hi4 : (4540213409/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (4679079027/10000000000) := imul_nn (4540213409/10000000000) (4679079027/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (19934128093/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (20351599837/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (13242165183/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (13643406797/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (3567483/8388608) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (7316673/16777216) := rpow_mid 5 (by norm_num) rp33 rp34 h1 h2
  have hx5 : (379607/262144) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (387625/262144) := imul_nn (379607/262144) (387625/262144) hT hL5 (by norm_num)
  have hd5 := dtrig _ (2997/2048) (4009/262144) (by norm_num) hx5
  have hc5 : (919934533/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (1224159433/10000000000) := cos_encl2 _ (2997/2048) (isub (919934533/10000000000) (1224159433/10000000000) (imul_nn (133998037/1250000000) (107210967/1000000000) pt32.1 hd5.1 (by norm_num)) (imul_px (-152049763/10000000000) (152049763/10000000000) pt32.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (9924804379/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (4979379423/5000000000) := sin_encl2 _ (2997/2048) (iadd (9924804379/10000000000) (4979379423/5000000000) (imul_nn (9941200283/10000000000) (4971181471/5000000000) pt32.2 hd5.1 (by norm_num)) (imul_px (-128093/78125000) (128093/78125000) pt32.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (391227103/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (533865349/10000000000) := imul_nn (391227103/10000000000) (533865349/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (2110396081/5000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (4343091367/10000000000) := imul_nn (2110396081/5000000000) (4343091367/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (5081338799/2500000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (10442732593/5000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (3492591469/2000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (4496624541/2500000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (6476299/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (3330089/8388608) := rpow_mid 6 (by norm_num) rp36 rp37 h1 h2
  have hx6 : (422729/262144) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (431543/262144) := imul_nn (422729/262144) (431543/262144) hT hL6 (by norm_num)
  have hd6 := dtrig _ (3337/2048) (4407/262144) (by norm_num) hx6
  have hc6 : (-753471911/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-417738829/10000000000) := cos_encl2 _ (3337/2048) (isub (-753471911/10000000000) (-417738829/10000000000) (imul_py (-2342587/40000000) (-58556399/1000000000) pt35.1 hd6.1 (by norm_num)) (imul_px (-167825161/10000000000) (167825161/10000000000) pt35.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (9971579953/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (999268169/1000000000) := sin_encl2 _ (3337/2048) (iadd (9971579953/10000000000) (999268169/1000000000) (imul_nn (4990712739/5000000000) (1996567233/2000000000) pt35.2 hd6.1 (by norm_num)) (imul_nx (-393821/400000000) (393821/400000000) pt35.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-299111429/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-80627249/5000000000) := imul_px (-299111429/10000000000) (-80627249/5000000000) hp6 hc6 (by norm_num)
  have hi6 : (1924602189/5000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (1983435117/5000000000) := imul_nn (1924602189/5000000000) (1983435117/5000000000) hp6 hs6 (by norm_num)
  have hS6 : (20026243767/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (20238487/9765625) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (21312161723/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (10976684199/5000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (5967073/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (6151293/16777216) := rpow_mid 7 (by norm_num) rp39 rp40 h1 h2
  have hx7 : (918163/524288) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (937325/524288) := imul_nn (918163/524288) (937325/524288) hT hL7 (by norm_num)
  have hd7 := dtrig _ (453/256) (9581/524288) (by norm_num) hx7
  have hc7 : (-2153439291/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-224352163/1250000000) := cos_encl2 _ (453/256) (isub (-2153439291/10000000000) (-224352163/1250000000) (imul_py (-1974293127/10000000000) (-493490867/2500000000) pt38.1 hd7.1 (by norm_num)) (imul_px (-44786541/2500000000) (44786541/2500000000) pt38.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (9765455527/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (1967850019/2000000000) := sin_encl2 _ (453/256) (iadd (9765455527/10000000000) (1967850019/2000000000) (imul_nn (9801534367/10000000000) (1960634251/2000000000) pt38.2 hd7.1 (by norm_num)) (imul_nx (-901971/250000000) (901971/250000000) pt38.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-157909823/2000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-319177087/5000000000) := imul_px (-157909823/2000000000) (-319177087/5000000000) hp7 hc7 (by norm_num)
  have hi7 : (1736616671/5000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (3607518091/10000000000) := imul_nn (1736616671/5000000000) (3607518091/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (4809173663/2500000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (10042928257/5000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (4957079013/2000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (25560886489/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have e1 := imul_py (-9729086749/10000000000) (-4508600309/5000000000) hM hS7 (by norm_num)
  have e2 := imul_nn (11153427779/5000000000) (11742032231/5000000000) hT hI7 (by norm_num)
  have e3 := icmul (-1105368761/2000000000) (-2234239609/5000000000) (((7:ℕ)):ℝ) (by positivity) hr7 (by norm_num)
  have hPR : (1762731251/2500000000) ≤ PRe 7 σ t ∧ PRe 7 σ t ≤ (4999192313/5000000000) := iadd (1762731251/2500000000) (4999192313/5000000000) (iadd (12577768809/10000000000) (3616715961/2500000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (8656512593/5000000000) (18453880673/10000000000) hT hS7 (by norm_num)
  have f2 := imul_py (-6190527197/5000000000) (-726134621/625000000) hM hI7 (by norm_num)
  have f3 := icmul (12156316697/5000000000) (25252626637/10000000000) (((7:ℕ)):ℝ) (by positivity) hi7 (by norm_num)
  have hPI : (735710497/2000000000) ≤ PIm 7 σ t ∧ PIm 7 σ t ≤ (6522301673/10000000000) := isub (735710497/2000000000) (6522301673/10000000000) (isub (14465589561/5000000000) (30834935067/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (1762731251/2500000000)^2 ≤ PRe 7 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (735710497/2000000000)^2 ≤ PIm 7 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 7 σ t (33/64) (17/32) (147/160) (6151293/16777216) (1762731251/2500000000) (735710497/2000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp7.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx3 (σ t : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (33/64)) (h3 : (147/160) ≤ t) (h4 : t ≤ (297/320)) : ZC σ t := by
  refine ⟨7, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (147/160) ≤ t ∧ t ≤ (297/320) := ⟨h3, h4⟩
  have hM : (-1/2) ≤ σ - 1 ∧ σ - 1 ≤ (-31/64) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (5867745/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5931643/8388608) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2 : (667763/1048576) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (674701/1048576) := imul_nn (667763/1048576) (674701/1048576) hT hL2 (by norm_num)
  have hd2 := dtrig _ (1311/2048) (3469/1048576) (by norm_num) hx2
  have hc2 : (8000336513/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (502493853/625000000) := cos_encl2 _ (1311/2048) (isub (8000336513/10000000000) (502493853/625000000) (imul_nn (1604019427/2000000000) (4010070513/5000000000) pt41.1 hd2.1 (by norm_num)) (imul_px (-9880311/5000000000) (9880311/5000000000) pt41.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (5946485283/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (5999583977/10000000000) := sin_encl2 _ (1311/2048) (iadd (5946485283/10000000000) (5999583977/10000000000) (imul_nn (2986509143/5000000000) (2986525487/5000000000) pt41.2 hd2.1 (by norm_num)) (imul_px (-26533003/10000000000) (26533003/10000000000) pt41.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (5596153089/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (1421267579/2500000000) := imul_nn (5596153089/10000000000) (1421267579/2500000000) hp2 hc2 (by norm_num)
  have hi2 : (2079752641/5000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (848469503/2000000000) := imul_nn (2079752641/5000000000) (848469503/2000000000) hp2 hs2 (by norm_num)
  have hS2 : (15596153089/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (3921267579/2500000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (2079752641/5000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (848469503/2000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9521473/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9686333/16777216) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3 : (264595/262144) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (267373/262144) := imul_nn (264595/262144) (267373/262144) hT hL3 (by norm_num)
  have hd3 := dtrig _ (1039/1024) (1389/262144) (by norm_num) hx3
  have hc3 : (5234110467/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (2662093157/5000000000) := cos_encl2 _ (1039/1024) (isub (5234110467/10000000000) (2662093157/5000000000) (imul_nn (659888917/1250000000) (1055837089/2000000000) pt42.1 hd3.1 (by norm_num)) (imul_px (-45000869/10000000000) (45000869/10000000000) pt42.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (8464858487/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (532557653/625000000) := sin_encl2 _ (1039/1024) (iadd (8464858487/10000000000) (532557653/625000000) (imul_nn (1061603857/1250000000) (8492950079/10000000000) pt42.2 hd3.1 (by norm_num)) (imul_px (-27972369/10000000000) (27972369/10000000000) pt42.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (2970483391/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (3073921299/10000000000) := imul_nn (2970483391/10000000000) (3073921299/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (2402005241/5000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (983911661/2000000000) := imul_nn (2402005241/5000000000) (983911661/2000000000) hp3 hs3 (by norm_num)
  have hS3 : (58020739/31250000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (3751798323/2000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (2240878941/2500000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (458095291/500000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (8208855/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (4194305/8388608) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4 : (1335527/1048576) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1349401/1048576) := imul_nn (1335527/1048576) (1349401/1048576) hT hL4 (by norm_num)
  have hd4 := dtrig _ (1311/1024) (6937/1048576) (by norm_num) hx4
  have hc4 : (112043427/400000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (731979117/2500000000) := cos_encl2 _ (1311/1024) (isub (112043427/400000000) (731979117/2500000000) (imul_nn (89514679/312500000) (572906483/2000000000) pt43.1 hd4.1 (by norm_num)) (imul_px (-63384053/10000000000) (63384053/10000000000) pt43.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (298805683/312500000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (599993309/625000000) := sin_encl2 _ (1311/1024) (iadd (298805683/312500000) (599993309/625000000) (imul_nn (1197591571/1250000000) (1197617779/1250000000) pt43.2 hd4.1 (by norm_num)) (imul_px (-2368839/1250000000) (2368839/1250000000) pt43.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (1370531687/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (182994823/1250000000) := imul_nn (1370531687/10000000000) (182994823/1250000000) hp4 hc4 (by norm_num)
  have hi4 : (4678444909/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (4799947617/10000000000) := imul_nn (4678444909/10000000000) (4799947617/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (19937168167/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (20222950199/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (13641960673/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (13961853437/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (1829167/4194304) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3751501/8388608) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5 : (1550499/1048576) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1566557/1048576) := imul_nn (1550499/1048576) (1566557/1048576) hT hL5 (by norm_num)
  have hd5 := dtrig _ (761/512) (8029/1048576) (by norm_num) hx5
  have hc5 : (767355679/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (919975439/10000000000) := cos_encl2 _ (761/512) (isub (767355679/10000000000) (919975439/10000000000) (imul_nn (105456649/1250000000) (421838963/5000000000) pt44.1 hd5.1 (by norm_num)) (imul_px (-76297513/10000000000) (76297513/10000000000) pt44.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (2489398657/2500000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (4985403453/5000000000) := sin_encl2 _ (761/512) (iadd (2489398657/2500000000) (4985403453/5000000000) (imul_nn (9964054713/10000000000) (9964346821/10000000000) pt44.2 hd5.1 (by norm_num)) (imul_px (-1292017/2000000000) (1292017/2000000000) pt44.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (334649487/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (102856421/2500000000) := imul_nn (334649487/10000000000) (102856421/2500000000) hp5 hc5 (by norm_num)
  have hi5 : (2171290337/5000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (557385267/1250000000) := imul_nn (2171290337/5000000000) (557385267/1250000000) hp5 hs5 (by norm_num)
  have hS5 : (10135908827/5000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (20634375883/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (17984541347/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (18420935573/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (6660173/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (856159/2097152) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6 : (1726143/1048576) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (1744193/1048576) := imul_nn (1726143/1048576) (1744193/1048576) hT hL6 (by norm_num)
  have hd6 := dtrig _ (3389/2048) (9025/1048576) (by norm_num) hx6
  have hc6 : (-28895841/312500000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-94138051/1250000000) := cos_encl2 _ (3389/2048) (isub (-28895841/312500000) (-94138051/1250000000) (imul_py (-838901197/10000000000) (-838870123/10000000000) pt45.1 hd6.1 (by norm_num)) (imul_px (-17153143/2000000000) (17153143/2000000000) pt45.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (4978580337/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (498598523/500000000) := sin_encl2 _ (3389/2048) (iadd (4978580337/5000000000) (498598523/500000000) (imul_nn (4982190511/5000000000) (311398441/312500000) pt45.2 hd6.1 (by norm_num)) (imul_nx (-1805087/2500000000) (1805087/2500000000) pt45.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-377493811/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-298965313/10000000000) := imul_px (-377493811/10000000000) (-298965313/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (197638311/500000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (407104123/1000000000) := imul_nn (197638311/500000000) (407104123/1000000000) hp6 hs6 (by norm_num)
  have hS6 : (19894323843/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (2033541057/1000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (21937307567/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (22491976803/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (768911/2097152) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (3170597/8388608) := rpow_mid 7 (by norm_num) rp21 rp22 h1 h2
  have hx7 : (1874541/1048576) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (1893779/1048576) := imul_nn (1874541/1048576) (1893779/1048576) hT hL7 (by norm_num)
  have hd7 := dtrig _ (115/64) (9619/1048576) (by norm_num) hx7
  have hc7 : (-1165488367/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-2152083279/10000000000) := cos_encl2 _ (115/64) (isub (-1165488367/5000000000) (-2152083279/10000000000) (imul_py (-448315433/2000000000) (-70046339/312500000) pt46.1 hd7.1 (by norm_num)) (imul_px (-89399569/10000000000) (89399569/10000000000) pt46.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (9724555893/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (9766091681/10000000000) := sin_encl2 _ (115/64) (iadd (9724555893/10000000000) (9766091681/10000000000) (imul_nn (4872559381/5000000000) (2436382203/2500000000) pt46.2 hd7.1 (by norm_num)) (imul_nx (-20562869/10000000000) (20562869/10000000000) pt46.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-440513363/5000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-789051297/10000000000) := imul_px (-440513363/5000000000) (-789051297/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (445682883/1250000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (3691237091/10000000000) := imul_nn (445682883/1250000000) (3691237091/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (19013297117/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (19546359273/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (25502770631/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (13091606947/5000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have e1 := imul_py (-9773179637/10000000000) (-9209565791/10000000000) hM hS7 (by norm_num)
  have e2 := imul_nn (23430670517/10000000000) (6075323849/2500000000) hT hI7 (by norm_num)
  have e3 := icmul (-3083593541/5000000000) (-5523359079/10000000000) (((7:ℕ)):ℝ) (by positivity) hr7 (by norm_num)
  have hPR : (3745151899/5000000000) ≤ PRe 7 σ t ∧ PRe 7 σ t ≤ (4784185263/5000000000) := iadd (3745151899/5000000000) (4784185263/5000000000) (iadd (42679659/31250000) (3018345921/2000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (8734233363/5000000000) (18141464701/10000000000) hT hS7 (by norm_num)
  have f2 := imul_py (-13091606947/10000000000) (-3088226131/2500000000) hM hI7 (by norm_num)
  have f3 := icmul (3119780181/1250000000) (25838659637/10000000000) (((7:ℕ)):ℝ) (by positivity) hi7 (by norm_num)
  have hPI : (3982711613/10000000000) ≤ PIm 7 σ t ∧ PIm 7 σ t ≤ (31374151/50000000) := isub (3982711613/10000000000) (31374151/50000000) (isub (23857097/8000000) (976033489/312500000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (3745151899/5000000000)^2 ≤ PRe 7 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (3982711613/10000000000)^2 ≤ PIm 7 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 7 σ t (1/2) (33/64) (297/320) (3170597/8388608) (3745151899/5000000000) (3982711613/10000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp7.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx4 (σ t : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (33/64)) (h3 : (297/320) ≤ t) (h4 : t ≤ (15/16)) : ZC σ t := by
  refine ⟨8, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (297/320) ≤ t ∧ t ≤ (15/16) := ⟨h3, h4⟩
  have hM : (-1/2) ≤ σ - 1 ∧ σ - 1 ≤ (-31/64) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (5867745/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5931643/8388608) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2 : (42149/65536) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (42587/65536) := imul_nn (42149/65536) (42587/65536) hT hL2 (by norm_num)
  have hd2 := dtrig _ (331/512) (219/65536) (by norm_num) hx2
  have hc2 : (1990472637/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (8002194543/10000000000) := cos_encl2 _ (331/512) (isub (1990472637/2500000000) (8002194543/10000000000) (imul_nn (7982020261/10000000000) (798206483/1000000000) pt47.1 hd2.1 (by norm_num)) (imul_px (-20129713/10000000000) (20129713/10000000000) pt47.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (1199426459/2000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (302525643/500000000) := sin_encl2 _ (331/512) (iadd (1199426459/2000000000) (302525643/500000000) (imul_nn (18824393/31250000) (1204767879/2000000000) pt47.2 hd2.1 (by norm_num)) (imul_px (-5334693/2000000000) (5334693/2000000000) pt47.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (1392315133/2500000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (17682523/31250000) := imul_nn (1392315133/2500000000) (17682523/31250000) hp2 hc2 (by norm_num)
  have hi2 : (2097466173/5000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (2139179841/5000000000) := imul_nn (2097466173/5000000000) (2139179841/5000000000) hp2 hs2 (by norm_num)
  have hS2 : (3892315133/2500000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (48932523/31250000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (2097466173/5000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (2139179841/5000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9521473/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9686333/16777216) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3 : (267295/262144) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (270049/262144) := imul_nn (267295/262144) (270049/262144) hT hL3 (by norm_num)
  have hd3 := dtrig _ (2099/2048) (1377/262144) (by norm_num) hx3
  have hc3 : (5146857807/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (327294851/625000000) := cos_encl2 _ (2099/2048) (isub (5146857807/10000000000) (327294851/625000000) (imul_nn (5191751897/10000000000) (2595911763/5000000000) pt48.1 hd3.1 (by norm_num)) (imul_px (-4489409/1000000000) (4489409/1000000000) pt48.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (8519245201/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (8573906731/10000000000) := sin_encl2 _ (2099/2048) (iadd (8519245201/10000000000) (8573906731/10000000000) (imul_nn (854651701/1000000000) (4273317461/5000000000) pt48.2 hd3.1 (by norm_num)) (imul_px (-27271809/10000000000) (27271809/10000000000) pt48.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (2920965411/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (377927651/1250000000) := imul_nn (2920965411/10000000000) (377927651/1250000000) hp3 hc3 (by norm_num)
  have hi3 : (604359531/1250000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (1237537201/2500000000) := imul_nn (604359531/1250000000) (1237537201/2500000000) hp3 hs3 (by norm_num)
  have hS3 : (18490225943/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (2335228571/1250000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (4514904297/5000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (4614254243/5000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (8208855/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (4194305/8388608) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4 : (1348769/1048576) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1362783/1048576) := imul_nn (1348769/1048576) (1362783/1048576) hT hL4 (by norm_num)
  have hd4 := dtrig _ (331/256) (7007/1048576) (by norm_num) hx4
  have hc4 : (535669811/2000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (2806933287/10000000000) := cos_encl2 _ (331/256) (isub (535669811/2000000000) (2806933287/10000000000) (imul_nn (342826319/1250000000) (274267179/1000000000) pt49.1 hd4.1 (by norm_num)) (imul_px (-64261497/10000000000) (64261497/10000000000) pt49.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (1199749123/1250000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (4817431467/5000000000) := sin_encl2 _ (331/256) (iadd (1199749123/1250000000) (4817431467/5000000000) (imul_nn (9616320603/10000000000) (1923307063/2000000000) pt49.2 hd4.1 (by norm_num)) (imul_px (-18327619/10000000000) (18327619/10000000000) pt49.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (1310478391/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (1403466979/10000000000) := imul_nn (1310478391/10000000000) (1403466979/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (4696162503/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (602179077/1250000000) := imul_nn (4696162503/10000000000) (602179077/1250000000) hp4 hs4 (by norm_num)
  have hS4 : (9900352167/5000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (20085295547/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (13725971097/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (7022970551/5000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (1829167/4194304) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3751501/8388608) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5 : (97895/65536) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (98905/65536) := imul_nn (97895/65536) (98905/65536) hT hL5 (by norm_num)
  have hd5 := dtrig _ (3075/2048) (505/65536) (by norm_num) hx5
  have hc5 : (615867193/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (9620391/125000000) := cos_encl2 _ (3075/2048) (isub (615867193/10000000000) (9620391/125000000) (imul_nn (86592369/1250000000) (692759521/10000000000) pt50.1 hd5.1 (by norm_num)) (imul_px (-76871759/10000000000) (76871759/10000000000) pt50.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (2492585247/2500000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (1247664193/1250000000) := sin_encl2 _ (3075/2048) (iadd (2492585247/2500000000) (1247664193/1250000000) (imul_nn (4987839589/5000000000) (4987987677/5000000000) pt50.2 hd5.1 (by norm_num)) (imul_px (-533819/1000000000) (533819/1000000000) pt50.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (134292119/5000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (172094853/5000000000) := imul_nn (134292119/5000000000) (172094853/5000000000) hp5 hc5 (by norm_num)
  have hi5 : (67939679/156250000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (89275617/200000000) := imul_nn (67939679/156250000) (89275617/200000000) hp5 hs5 (by norm_num)
  have hS5 : (5017322143/2500000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (20429485253/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (18074110553/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (578428811/312500000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (6660173/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (856159/2097152) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6 : (1743757/1048576) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (1761395/1048576) := imul_nn (1743757/1048576) (1761395/1048576) hT hL6 (by norm_num)
  have hd6 := dtrig _ (3423/2048) (8819/1048576) (by norm_num) hx6
  have hc6 : (-1087887811/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-184098701/2000000000) := cos_encl2 _ (3423/2048) (isub (-1087887811/10000000000) (-184098701/2000000000) (imul_py (-1004208417/10000000000) (-1004172899/10000000000) pt51.1 hd6.1 (by norm_num)) (imul_px (-41839697/5000000000) (41839697/5000000000) pt51.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (994065277/1000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (248947409/250000000) := sin_encl2 _ (3423/2048) (iadd (994065277/1000000000) (248947409/250000000) (imul_nn (9949098619/10000000000) (9949450511/10000000000) pt51.2 hd6.1 (by norm_num)) (imul_nx (-8445849/10000000000) (8445849/10000000000) pt51.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-88825697/2000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-5709609/156250000) := imul_px (-88825697/2000000000) (-5709609/156250000) hp6 hc6 (by norm_num)
  have hi6 : (1973106479/5000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (4065295501/10000000000) := imul_nn (1973106479/5000000000) (4065295501/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (19625160087/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (20064070277/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (22020323511/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (22575017453/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (768911/2097152) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (3170597/8388608) := rpow_mid 7 (by norm_num) rp21 rp22 h1 h2
  have hx7 : (473325/262144) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (478227/262144) := imul_nn (473325/262144) (478227/262144) hT hL7 (by norm_num)
  have hd7 := dtrig _ (3717/2048) (2451/262144) (by norm_num) hx7
  have hc7 : (-1253996969/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-2326437323/10000000000) := cos_encl2 _ (3717/2048) (isub (-1253996969/5000000000) (-2326437323/10000000000) (imul_py (-120863423/500000000) (-2417162801/10000000000) pt52.1 hd7.1 (by norm_num)) (imul_px (-45362739/5000000000) (45362739/5000000000) pt52.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (9680418201/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (4863022201/5000000000) := sin_encl2 _ (3717/2048) (iadd (9680418201/10000000000) (4863022201/5000000000) (imul_nn (4851509617/5000000000) (9703443369/10000000000) pt52.2 hd7.1 (by norm_num)) (imul_nx (-22601033/10000000000) (22601033/10000000000) pt52.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-473966483/5000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-426488697/5000000000) := imul_px (-473966483/5000000000) (-426488697/5000000000) hp7 hc7 (by norm_num)
  have hi7 : (709856037/2000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (919025159/2500000000) := imul_nn (709856037/2000000000) (919025159/2500000000) hp7 hs7 (by norm_num)
  have hS7 : (18677227121/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (19211092883/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (1598100231/625000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (26251118089/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (2871005/8388608) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (1482911/4194304) := rpow_mid 8 (by norm_num) rp54 rp55 h1 h2
  have hx8 : (505933/262144) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (511155/262144) := imul_nn (505933/262144) (511155/262144) hT hL8 (by norm_num)
  have hd8 := dtrig _ (3973/2048) (2611/262144) (by norm_num) hx8
  have hc8 : (-925268633/2500000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-140604447/400000000) := cos_encl2 _ (3973/2048) (isub (-925268633/2500000000) (-140604447/400000000) (imul_py (-1804091171/5000000000) (-721600673/2000000000) pt53.1 hd8.1 (by norm_num)) (imul_px (-9289219/1000000000) (9289219/1000000000) pt53.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8 : (1857992167/2000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (93622997/100000000) := sin_encl2 _ (3973/2048) (iadd (1857992167/2000000000) (93622997/100000000) (imul_nn (9325898961/10000000000) (4663180787/5000000000) pt53.2 hd8.1 (by norm_num)) (imul_nx (-17969063/5000000000) (17969063/5000000000) pt53.1 hd8.2 (by norm_num)) (by norm_num))
  have hr8 : (-1308527979/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-601524219/5000000000) := imul_px (-1308527979/10000000000) (-601524219/5000000000) hp8 hc8 (by norm_num)
  have hi8 : (794873357/2500000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (1655037071/5000000000) := imul_nn (794873357/2500000000) (1655037071/5000000000) hp8 hs8 (by norm_num)
  have hS8 : (8684349571/5000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (3601608889/2000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (7187274281/2500000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (29561192231/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have e1 := imul_py (-9004022223/10000000000) (-4206481823/5000000000) hM hS8 (by norm_num)
  have e2 := imul_nn (3335344471/1250000000) (27713617717/10000000000) hT hI8 (by norm_num)
  have e3 := icmul (-1308527979/1250000000) (-601524219/625000000) (((8:ℕ)):ℝ) (by positivity) hr8 (by norm_num)
  have hPR : (7210509713/10000000000) ≤ PRe 8 σ t ∧ PRe 8 σ t ≤ (9676266567/10000000000) := iadd (7210509713/10000000000) (9676266567/10000000000) (iadd (3535746709/2000000000) (19300654071/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (16120323891/10000000000) (4220635417/2500000000) hT hS8 (by norm_num)
  have f2 := imul_py (-3695149029/2500000000) (-13925343919/10000000000) hM hI8 (by norm_num)
  have f3 := icmul (794873357/312500000) (1655037071/625000000) (((8:ℕ)):ℝ) (by positivity) hi8 (by norm_num)
  have hPI : (1782537337/5000000000) ≤ PIm 8 σ t ∧ PIm 8 σ t ≤ (155679759/250000000) := isub (1782537337/5000000000) (155679759/250000000) (isub (3004566781/1000000000) (3957892223/1250000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (7210509713/10000000000)^2 ≤ PRe 8 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (1782537337/5000000000)^2 ≤ PIm 8 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 8 σ t (1/2) (33/64) (15/16) (1482911/4194304) (7210509713/10000000000) (1782537337/5000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp8.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx5 (σ t : ℝ) (h1 : (33/64) ≤ σ) (h2 : σ ≤ (17/32)) (h3 : (147/160) ≤ t) (h4 : t ≤ (297/320)) : ZC σ t := by
  refine ⟨6, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (147/160) ≤ t ∧ t ≤ (297/320) := ⟨h3, h4⟩
  have hM : (-31/64) ≤ σ - 1 ∧ σ - 1 ≤ (-15/32) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11609075/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11735495/16777216) := rpow_mid 2 (by norm_num) rp24 rp25 h1 h2
  have hx2 : (667763/1048576) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (674701/1048576) := imul_nn (667763/1048576) (674701/1048576) hT hL2 (by norm_num)
  have hd2 := dtrig _ (1311/2048) (3469/1048576) (by norm_num) hx2
  have hc2 : (8000336513/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (502493853/625000000) := cos_encl2 _ (1311/2048) (isub (8000336513/10000000000) (502493853/625000000) (imul_nn (1604019427/2000000000) (4010070513/5000000000) pt41.1 hd2.1 (by norm_num)) (imul_px (-9880311/5000000000) (9880311/5000000000) pt41.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (5946485283/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (5999583977/10000000000) := sin_encl2 _ (1311/2048) (iadd (5946485283/10000000000) (5999583977/10000000000) (imul_nn (2986509143/5000000000) (2986525487/5000000000) pt41.2 hd2.1 (by norm_num)) (imul_px (-26533003/10000000000) (26533003/10000000000) pt41.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (345991949/625000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (5623830891/10000000000) := imul_nn (345991949/625000000) (5623830891/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (514337373/1250000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (4196649061/10000000000) := imul_nn (514337373/1250000000) (4196649061/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (970991949/625000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (15623830891/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (514337373/1250000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (4196649061/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (146241/262144) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4760739/8388608) := rpow_mid 3 (by norm_num) rp27 rp28 h1 h2
  have hx3 : (264595/262144) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (267373/262144) := imul_nn (264595/262144) (267373/262144) hT hL3 (by norm_num)
  have hd3 := dtrig _ (1039/1024) (1389/262144) (by norm_num) hx3
  have hc3 : (5234110467/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (2662093157/5000000000) := cos_encl2 _ (1039/1024) (isub (5234110467/10000000000) (2662093157/5000000000) (imul_nn (659888917/1250000000) (1055837089/2000000000) pt42.1 hd3.1 (by norm_num)) (imul_px (-45000869/10000000000) (45000869/10000000000) pt42.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (8464858487/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (532557653/625000000) := sin_encl2 _ (1039/1024) (iadd (8464858487/10000000000) (532557653/625000000) (imul_nn (1061603857/1250000000) (8492950079/10000000000) pt42.2 hd3.1 (by norm_num)) (imul_px (-27972369/10000000000) (27972369/10000000000) pt42.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (2919927783/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (1510802593/5000000000) := imul_nn (2919927783/10000000000) (1510802593/5000000000) hp3 hc3 (by norm_num)
  have hi3 : (295140593/625000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (4835830667/10000000000) := imul_nn (295140593/625000000) (4835830667/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (18455798967/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (18645436077/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (1104618559/1250000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (564529983/625000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (2008239/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (2052215/4194304) := rpow_mid 4 (by norm_num) rp30 rp31 h1 h2
  have hx4 : (1335527/1048576) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1349401/1048576) := imul_nn (1335527/1048576) (1349401/1048576) hT hL4 (by norm_num)
  have hd4 := dtrig _ (1311/1024) (6937/1048576) (by norm_num) hx4
  have hc4 : (112043427/400000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (731979117/2500000000) := cos_encl2 _ (1311/1024) (isub (112043427/400000000) (731979117/2500000000) (imul_nn (89514679/312500000) (572906483/2000000000) pt43.1 hd4.1 (by norm_num)) (imul_px (-63384053/10000000000) (63384053/10000000000) pt43.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (298805683/312500000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (599993309/625000000) := sin_encl2 _ (1311/1024) (iadd (298805683/312500000) (599993309/625000000) (imul_nn (1197591571/1250000000) (1197617779/1250000000) pt43.2 hd4.1 (by norm_num)) (imul_px (-2368839/1250000000) (2368839/1250000000) pt43.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (1341163991/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (1432589077/10000000000) := imul_nn (1341163991/10000000000) (1432589077/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (1144548847/2500000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (4697094989/10000000000) := imul_nn (1144548847/2500000000) (4697094989/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (9898481479/5000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (10039012577/5000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (670757193/500000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (13729574717/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (3567483/8388608) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (7316673/16777216) := rpow_mid 5 (by norm_num) rp33 rp34 h1 h2
  have hx5 : (1550499/1048576) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1566557/1048576) := imul_nn (1550499/1048576) (1566557/1048576) hT hL5 (by norm_num)
  have hd5 := dtrig _ (761/512) (8029/1048576) (by norm_num) hx5
  have hc5 : (767355679/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (919975439/10000000000) := cos_encl2 _ (761/512) (isub (767355679/10000000000) (919975439/10000000000) (imul_nn (105456649/1250000000) (421838963/5000000000) pt44.1 hd5.1 (by norm_num)) (imul_px (-76297513/10000000000) (76297513/10000000000) pt44.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (2489398657/2500000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (4985403453/5000000000) := sin_encl2 _ (761/512) (iadd (2489398657/2500000000) (4985403453/5000000000) (imul_nn (9964054713/10000000000) (9964346821/10000000000) pt44.2 hd5.1 (by norm_num)) (imul_px (-1292017/2000000000) (1292017/2000000000) pt44.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (40792351/1250000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (401208369/10000000000) := imul_nn (40792351/1250000000) (401208369/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (264671069/625000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (4348345619/10000000000) := imul_nn (264671069/625000000) (4348345619/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (10061650883/5000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (20479233523/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (4412470241/2500000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (1129870021/625000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (6476299/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (3330089/8388608) := rpow_mid 6 (by norm_num) rp36 rp37 h1 h2
  have hx6 : (1726143/1048576) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (1744193/1048576) := imul_nn (1726143/1048576) (1744193/1048576) hT hL6 (by norm_num)
  have hd6 := dtrig _ (3389/2048) (9025/1048576) (by norm_num) hx6
  have hc6 : (-28895841/312500000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-94138051/1250000000) := cos_encl2 _ (3389/2048) (isub (-28895841/312500000) (-94138051/1250000000) (imul_py (-838901197/10000000000) (-838870123/10000000000) pt45.1 hd6.1 (by norm_num)) (imul_px (-17153143/2000000000) (17153143/2000000000) pt45.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (4978580337/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (498598523/500000000) := sin_encl2 _ (3389/2048) (iadd (4978580337/5000000000) (498598523/500000000) (imul_nn (4982190511/5000000000) (311398441/312500000) pt45.2 hd6.1 (by norm_num)) (imul_nx (-1805087/2500000000) (1805087/2500000000) pt45.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-11471/312500) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-290711481/10000000000) := imul_px (-11471/312500) (-290711481/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (3843638283/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (3958648341/10000000000) := imul_nn (3843638283/10000000000) (3958648341/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (9878114883/5000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (10094261021/5000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (21493519247/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (22036568677/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have e1 := imul_py (-1955763073/2000000000) (-4630366351/5000000000) hM hS6 (by norm_num)
  have e2 := imul_nn (2468396351/1250000000) (159786643/78125000) hT hI6 (by norm_num)
  have e3 := icmul (-34413/156250) (-872134443/5000000000) (((6:ℕ)):ℝ) (by positivity) hr6 (by norm_num)
  have hPR : (7765923443/10000000000) ≤ PRe 6 σ t ∧ PRe 6 σ t ≤ (2361922179/2500000000) := iadd (7765923443/10000000000) (2361922179/2500000000) (iadd (9968355443/10000000000) (5595978801/5000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (18151036097/10000000000) (18737472021/10000000000) hT hS6 (by norm_num)
  have f2 := imul_py (-10673962953/10000000000) (-10075087147/10000000000) hM hI6 (by norm_num)
  have f3 := icmul (11530914849/5000000000) (11875945023/5000000000) (((6:ℕ)):ℝ) (by positivity) hi6 (by norm_num)
  have hPI : (2237116599/5000000000) ≤ PIm 6 σ t ∧ PIm 6 σ t ≤ (1587401319/2500000000) := isub (2237116599/5000000000) (1587401319/2500000000) (isub (7056530811/2500000000) (14705717487/5000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (7765923443/10000000000)^2 ≤ PRe 6 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (2237116599/5000000000)^2 ≤ PIm 6 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 6 σ t (33/64) (17/32) (297/320) (3330089/8388608) (7765923443/10000000000) (2237116599/5000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp6.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx6 (σ t : ℝ) (h1 : (33/64) ≤ σ) (h2 : σ ≤ (17/32)) (h3 : (297/320) ≤ t) (h4 : t ≤ (15/16)) : ZC σ t := by
  refine ⟨6, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (297/320) ≤ t ∧ t ≤ (15/16) := ⟨h3, h4⟩
  have hM : (-31/64) ≤ σ - 1 ∧ σ - 1 ≤ (-15/32) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11609075/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11735495/16777216) := rpow_mid 2 (by norm_num) rp24 rp25 h1 h2
  have hx2 : (42149/65536) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (42587/65536) := imul_nn (42149/65536) (42587/65536) hT hL2 (by norm_num)
  have hd2 := dtrig _ (331/512) (219/65536) (by norm_num) hx2
  have hc2 : (1990472637/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (8002194543/10000000000) := cos_encl2 _ (331/512) (isub (1990472637/2500000000) (8002194543/10000000000) (imul_nn (7982020261/10000000000) (798206483/1000000000) pt47.1 hd2.1 (by norm_num)) (imul_px (-20129713/10000000000) (20129713/10000000000) pt47.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (1199426459/2000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (302525643/500000000) := sin_encl2 _ (331/512) (iadd (1199426459/2000000000) (302525643/500000000) (imul_nn (18824393/31250000) (1204767879/2000000000) pt47.2 hd2.1 (by norm_num)) (imul_px (-5334693/2000000000) (5334693/2000000000) pt47.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (2754634157/5000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (5597455147/10000000000) := imul_nn (2754634157/5000000000) (5597455147/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (4149744427/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (2116136653/5000000000) := imul_nn (4149744427/10000000000) (2116136653/5000000000) hp2 hs2 (by norm_num)
  have hS2 : (7754634157/5000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (15597455147/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (4149744427/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (2116136653/5000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (146241/262144) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4760739/8388608) := rpow_mid 3 (by norm_num) rp27 rp28 h1 h2
  have hx3 : (267295/262144) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (270049/262144) := imul_nn (267295/262144) (270049/262144) hT hL3 (by norm_num)
  have hd3 := dtrig _ (2099/2048) (1377/262144) (by norm_num) hx3
  have hc3 : (5146857807/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (327294851/625000000) := cos_encl2 _ (2099/2048) (isub (5146857807/10000000000) (327294851/625000000) (imul_nn (5191751897/10000000000) (2595911763/5000000000) pt48.1 hd3.1 (by norm_num)) (imul_px (-4489409/1000000000) (4489409/1000000000) pt48.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (8519245201/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (8573906731/10000000000) := sin_encl2 _ (2099/2048) (iadd (8519245201/10000000000) (8573906731/10000000000) (imul_nn (854651701/1000000000) (4273317461/5000000000) pt48.2 hd3.1 (by norm_num)) (imul_px (-27271809/10000000000) (27271809/10000000000) pt48.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (574250513/2000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (2971964573/10000000000) := imul_nn (574250513/2000000000) (2971964573/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (237629497/500000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (608237567/1250000000) := imul_nn (237629497/500000000) (608237567/1250000000) hp3 hs3 (by norm_num)
  have hS3 : (18380520879/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (464235493/250000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (8902334367/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (4549086921/5000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (2008239/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (2052215/4194304) := rpow_mid 4 (by norm_num) rp30 rp31 h1 h2
  have hx4 : (1348769/1048576) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1362783/1048576) := imul_nn (1348769/1048576) (1362783/1048576) hT hL4 (by norm_num)
  have hd4 := dtrig _ (331/256) (7007/1048576) (by norm_num) hx4
  have hc4 : (535669811/2000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (2806933287/10000000000) := cos_encl2 _ (331/256) (isub (535669811/2000000000) (2806933287/10000000000) (imul_nn (342826319/1250000000) (274267179/1000000000) pt49.1 hd4.1 (by norm_num)) (imul_px (-64261497/10000000000) (64261497/10000000000) pt49.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (1199749123/1250000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (4817431467/5000000000) := sin_encl2 _ (331/256) (iadd (1199749123/1250000000) (4817431467/5000000000) (imul_nn (9616320603/10000000000) (1923307063/2000000000) pt49.2 hd4.1 (by norm_num)) (imul_px (-18327619/10000000000) (18327619/10000000000) pt49.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (256479503/2000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (686696839/5000000000) := imul_nn (256479503/2000000000) (686696839/5000000000) hp4 hc4 (by norm_num)
  have hi4 : (459553333/1000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (2357102661/5000000000) := imul_nn (459553333/1000000000) (2357102661/5000000000) hp4 hs4 (by norm_num)
  have hS4 : (9831459197/5000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (9971406699/5000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (13497867697/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (3453094791/2500000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (3567483/8388608) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (7316673/16777216) := rpow_mid 5 (by norm_num) rp33 rp34 h1 h2
  have hx5 : (97895/65536) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (98905/65536) := imul_nn (97895/65536) (98905/65536) hT hL5 (by norm_num)
  have hd5 := dtrig _ (3075/2048) (505/65536) (by norm_num) hx5
  have hc5 : (615867193/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (9620391/125000000) := cos_encl2 _ (3075/2048) (isub (615867193/10000000000) (9620391/125000000) (imul_nn (86592369/1250000000) (692759521/10000000000) pt50.1 hd5.1 (by norm_num)) (imul_px (-76871759/10000000000) (76871759/10000000000) pt50.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (2492585247/2500000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (1247664193/1250000000) := sin_encl2 _ (3075/2048) (iadd (2492585247/2500000000) (1247664193/1250000000) (imul_nn (4987839589/5000000000) (4987987677/5000000000) pt50.2 hd5.1 (by norm_num)) (imul_px (-533819/1000000000) (533819/1000000000) pt50.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (130957111/5000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (83910531/2500000000) := imul_nn (130957111/5000000000) (83910531/2500000000) hp5 hc5 (by norm_num)
  have hi5 : (53001973/125000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (1088231911/2500000000) := imul_nn (53001973/125000000) (1088231911/2500000000) hp5 hs5 (by norm_num)
  have hS5 : (2490604077/1250000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (10139227761/5000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (17738025537/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (2270663351/1250000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (6476299/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (3330089/8388608) := rpow_mid 6 (by norm_num) rp36 rp37 h1 h2
  have hx6 : (1743757/1048576) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (1761395/1048576) := imul_nn (1743757/1048576) (1761395/1048576) hT hL6 (by norm_num)
  have hd6 := dtrig _ (3423/2048) (8819/1048576) (by norm_num) hx6
  have hc6 : (-1087887811/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-184098701/2000000000) := cos_encl2 _ (3423/2048) (isub (-1087887811/10000000000) (-184098701/2000000000) (imul_py (-1004208417/10000000000) (-1004172899/10000000000) pt51.1 hd6.1 (by norm_num)) (imul_px (-41839697/5000000000) (41839697/5000000000) pt51.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (994065277/1000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (248947409/250000000) := sin_encl2 _ (3423/2048) (iadd (994065277/1000000000) (248947409/250000000) (imul_nn (9949098619/10000000000) (9949450511/10000000000) pt51.2 hd6.1 (by norm_num)) (imul_nx (-8445849/10000000000) (8445849/10000000000) pt51.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-53983379/1250000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-177663301/5000000000) := imul_px (-53983379/1250000000) (-177663301/5000000000) hp6 hc6 (by norm_num)
  have hi6 : (479658243/1250000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (3953061239/10000000000) := imul_nn (479658243/1250000000) (3953061239/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (1218310349/625000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (498078223/250000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (21575291481/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (22118368047/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have e1 := imul_py (-9650265571/10000000000) (-9137327617/10000000000) hM hS6 (by norm_num)
  have e2 := imul_nn (4004913481/2000000000) (4147194009/2000000000) hT hI6 (by norm_num)
  have e3 := icmul (-161950137/625000000) (-532989903/2500000000) (((6:ℕ)):ℝ) (by positivity) hr6 (by norm_num)
  have hPR : (3891549821/5000000000) ≤ PRe 6 σ t ∧ PRe 6 σ t ≤ (147916919/156250000) := iadd (3891549821/5000000000) (147916919/156250000) (iadd (5187150917/5000000000) (2899660607/2500000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (9045954341/5000000000) (18677933363/10000000000) hT hS6 (by norm_num)
  have f2 := imul_py (-10713584523/10000000000) (-10113417881/10000000000) hM hI6 (by norm_num)
  have f3 := icmul (1438974729/625000000) (11859183717/5000000000) (((6:ℕ)):ℝ) (by positivity) hi6 (by norm_num)
  have hPI : (4486959129/10000000000) ≤ PIm 6 σ t ∧ PIm 6 σ t ≤ (3183961111/5000000000) := isub (4486959129/10000000000) (3183961111/5000000000) (isub (28205326563/10000000000) (14695758943/5000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (3891549821/5000000000)^2 ≤ PRe 6 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (4486959129/10000000000)^2 ≤ PIm 6 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 6 σ t (33/64) (17/32) (15/16) (3330089/8388608) (3891549821/5000000000) (4486959129/10000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp6.2 hdR hdI (by norm_num)

theorem cover (σ t : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (17/32)) (h3 : (9/10) ≤ t) (h4 : t ≤ (15/16)) : ZC σ t := by
  rcases le_total t (147/160) with g1 | g1
  · 
    rcases le_total σ (33/64) with g2 | g2
    · 
      rcases le_total t (291/320) with g3 | g3
      · 
        exact bx0 σ t h1 g2 h3 g3
      · 
        exact bx1 σ t h1 g2 g3 g1
    · 
      exact bx2 σ t g2 h2 h3 g1
  · 
    rcases le_total σ (33/64) with g4 | g4
    · 
      rcases le_total t (297/320) with g5 | g5
      · 
        exact bx3 σ t h1 g4 g1 g5
      · 
        exact bx4 σ t h1 g4 g5 h4
    · 
      rcases le_total t (297/320) with g6 | g6
      · 
        exact bx5 σ t g4 h2 g1 g6
      · 
        exact bx6 σ t g4 h2 g6 h4

theorem zeta_ne_zero_rect (s : ℂ) : (1/2) ≤ s.re → s.re ≤ (17/32) → (9/10) ≤ |s.im| → |s.im| ≤ (15/16) → riemannZeta s ≠ 0 := by
  intro h1 h2 h0 h3
  exact zeta_of_ZC s (by linarith) (by linarith) (cover s.re |s.im| h1 h2 h0 h3)

end RB_T120_c18
end EM

#print axioms EM.RB_T120_c18.zeta_ne_zero_rect
