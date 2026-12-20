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

namespace RB_T120_c24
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

theorem pt0 : ((155615199/200000000) ≤ Real.cos (1391/2048) ∧ Real.cos (1391/2048) ≤ (7780759951/10000000000)) ∧ ((98151587/156250000) ≤ Real.sin (1391/2048) ∧ Real.sin (1391/2048) ≤ (6281701569/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp1 : (2949803/4194304) ≤ (((2:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 2 (by norm_num) (65/128) 65 128 (2949803/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp2 : (((2:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (5931643/8388608) :=
  rpow_hi 2 (by norm_num) (1/2) 64 128 (5931643/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt3 : ((4747011471/10000000000) ≤ Real.cos (551/512) ∧ Real.cos (551/512) ≤ (296688217/625000000)) ∧ ((176029409/200000000) ≤ Real.sin (551/512) ∧ Real.sin (551/512) ≤ (8801470451/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp4 : (9603547/16777216) ≤ (((3:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 3 (by norm_num) (65/128) 65 128 (9603547/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp5 : (((3:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (9686333/16777216) :=
  rpow_hi 3 (by norm_num) (1/2) 64 128 (9686333/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt6 : ((2112817917/10000000000) ≤ Real.cos (2781/2048) ∧ Real.cos (2781/2048) ≤ (1056408959/5000000000)) ∧ ((1221781489/1250000000) ≤ Real.sin (2781/2048) ∧ Real.sin (2781/2048) ≤ (9774251913/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp7 : (2074561/4194304) ≤ (((4:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 4 (by norm_num) (65/128) 65 128 (2074561/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp8 : (((4:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (4194305/8388608) :=
  rpow_hi 4 (by norm_num) (1/2) 64 128 (4194305/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt9 : ((-58637959/10000000000) ≤ Real.cos (3229/2048) ∧ Real.cos (3229/2048) ≤ (-29318979/5000000000)) ∧ ((4999914039/5000000000) ≤ Real.sin (3229/2048) ∧ Real.sin (3229/2048) ≤ (9999828079/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp10 : (7409247/16777216) ≤ (((5:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 5 (by norm_num) (65/128) 65 128 (7409247/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp11 : (((5:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (3751501/8388608) :=
  rpow_hi 5 (by norm_num) (1/2) 64 128 (3751501/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt12 : ((-9176427/50000000) ≤ Real.cos (3595/2048) ∧ Real.cos (3595/2048) ≤ (-1835285399/10000000000)) ∧ ((9830143819/10000000000) ≤ Real.sin (3595/2048) ∧ Real.sin (3595/2048) ≤ (491507191/500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp13 : (3377029/8388608) ≤ (((6:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 6 (by norm_num) (65/128) 65 128 (3377029/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp14 : (((6:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (856159/2097152) :=
  rpow_hi 6 (by norm_num) (1/2) 64 128 (856159/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt15 : ((-3291975897/10000000000) ≤ Real.cos (61/32) ∧ Real.cos (61/32) ≤ (-411496987/1250000000)) ∧ ((4721305293/5000000000) ≤ Real.sin (61/32) ∧ Real.sin (61/32) ≤ (9442610587/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp16 : (6245517/16777216) ≤ (((7:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 7 (by norm_num) (65/128) 65 128 (6245517/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp17 : (((7:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (3170597/8388608) :=
  rpow_hi 7 (by norm_num) (1/2) 64 128 (3170597/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt18 : ((-2247980227/5000000000) ≤ Real.cos (1043/512) ∧ Real.cos (1043/512) ≤ (-4495960453/10000000000)) ∧ ((1786463989/2000000000) ≤ Real.sin (1043/512) ∧ Real.sin (1043/512) ≤ (4466159973/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp19 : (2918027/8388608) ≤ (((8:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 8 (by norm_num) (65/128) 65 128 (2918027/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp20 : (((8:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (1482911/4194304) :=
  rpow_hi 8 (by norm_num) (1/2) 64 128 (1482911/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt21 : ((-5497255909/10000000000) ≤ Real.cos (4409/2048) ∧ Real.cos (4409/2048) ≤ (-1374313977/2500000000)) ∧ ((8353453027/10000000000) ≤ Real.sin (4409/2048) ∧ Real.sin (4409/2048) ≤ (2088363257/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp22 : (687153/2097152) ≤ (((9:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 9 (by norm_num) (65/128) 65 128 (687153/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp23 : (((9:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (699051/2097152) :=
  rpow_hi 9 (by norm_num) (1/2) 64 128 (699051/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp24 : (5867745/8388608) ≤ (((2:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 2 (by norm_num) (33/64) 66 128 (5867745/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp25 : (((2:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (11799217/16777216) :=
  rpow_hi 2 (by norm_num) (65/128) 65 128 (11799217/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp26 : (9521473/16777216) ≤ (((3:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 3 (by norm_num) (33/64) 66 128 (9521473/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp27 : (((3:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (300111/524288) :=
  rpow_hi 3 (by norm_num) (65/128) 65 128 (300111/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp28 : (8208855/16777216) ≤ (((4:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 4 (by norm_num) (33/64) 66 128 (8208855/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp29 : (((4:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (8298249/16777216) :=
  rpow_hi 4 (by norm_num) (65/128) 65 128 (8298249/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp30 : (1829167/4194304) ≤ (((5:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 5 (by norm_num) (33/64) 66 128 (1829167/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp31 : (((5:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (1852313/4194304) :=
  rpow_hi 5 (by norm_num) (65/128) 65 128 (1852313/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp32 : (6660173/16777216) ≤ (((6:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 6 (by norm_num) (33/64) 66 128 (6660173/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp33 : (((6:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (6754063/16777216) :=
  rpow_hi 6 (by norm_num) (65/128) 65 128 (6754063/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp34 : (768911/2097152) ≤ (((7:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 7 (by norm_num) (33/64) 66 128 (768911/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp35 : (((7:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (3122761/8388608) :=
  rpow_hi 7 (by norm_num) (65/128) 65 128 (3122761/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp36 : (2871005/8388608) ≤ (((8:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 8 (by norm_num) (33/64) 66 128 (2871005/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp37 : (((8:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (5836059/16777216) :=
  rpow_hi 8 (by norm_num) (65/128) 65 128 (5836059/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt38 : ((3870364691/5000000000) ≤ Real.cos (351/512) ∧ Real.cos (351/512) ≤ (7740729383/10000000000)) ∧ ((6330964273/10000000000) ≤ Real.sin (351/512) ∧ Real.sin (351/512) ≤ (3165482137/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt39 : ((931302809/2000000000) ≤ Real.cos (2225/2048) ∧ Real.cos (2225/2048) ≤ (2328257023/5000000000)) ∧ ((8849682307/10000000000) ≤ Real.sin (2225/2048) ∧ Real.sin (2225/2048) ≤ (2212420577/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt40 : ((991889137/5000000000) ≤ Real.cos (351/256) ∧ Real.cos (351/256) ≤ (79351131/400000000)) ∧ ((9801256233/10000000000) ≤ Real.sin (351/256) ∧ Real.sin (351/256) ≤ (4900628117/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt41 : ((-209990047/10000000000) ≤ Real.cos (815/512) ∧ Real.cos (815/512) ≤ (-104995023/5000000000)) ∧ ((1999558993/2000000000) ≤ Real.sin (815/512) ∧ Real.sin (815/512) ≤ (4998897483/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt42 : ((-1998220743/10000000000) ≤ Real.cos (3629/2048) ∧ Real.cos (3629/2048) ≤ (-999110371/5000000000)) ∧ ((1224790249/1250000000) ≤ Real.sin (3629/2048) ∧ Real.sin (3629/2048) ≤ (9798321993/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt43 : ((-1733301937/5000000000) ≤ Real.cos (1971/1024) ∧ Real.cos (1971/1024) ≤ (-3466603873/10000000000)) ∧ ((117248839/125000000) ≤ Real.sin (1971/1024) ∧ Real.sin (1971/1024) ≤ (9379907121/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt44 : ((-4669551227/10000000000) ≤ Real.cos (1053/512) ∧ Real.cos (1053/512) ≤ (-2334775613/5000000000)) ∧ ((8842810149/10000000000) ≤ Real.sin (1053/512) ∧ Real.sin (1053/512) ≤ (176856203/200000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt45 : ((-2833699499/5000000000) ≤ Real.cos (4451/2048) ∧ Real.cos (4451/2048) ≤ (-5667398997/10000000000)) ∧ ((823896769/1000000000) ≤ Real.sin (4451/2048) ∧ Real.sin (4451/2048) ≤ (8238967691/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt46 : ((-3246057943/5000000000) ≤ Real.cos (583/256) ∧ Real.cos (583/256) ≤ (-1298423177/2000000000)) ∧ ((7606078577/10000000000) ≤ Real.sin (583/256) ∧ Real.sin (583/256) ≤ (3803039289/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp47 : (5210833/16777216) ≤ (((10:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 10 (by norm_num) (65/128) 65 128 (5210833/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp48 : (((10:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (331589/1048576) :=
  rpow_hi 10 (by norm_num) (1/2) 64 128 (331589/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt49 : ((-28716131/40000000) ≤ Real.cos (4857/2048) ∧ Real.cos (4857/2048) ≤ (-7179032749/10000000000)) ∧ ((1740357161/2500000000) ≤ Real.sin (4857/2048) ∧ Real.sin (4857/2048) ≤ (1392285729/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp50 : (1241159/4194304) ≤ (((11:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 11 (by norm_num) (65/128) 65 128 (1241159/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp51 : (((11:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (5058523/16777216) :=
  rpow_hi 11 (by norm_num) (1/2) 64 128 (5058523/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp52 : (11609075/16777216) ≤ (((2:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 2 (by norm_num) (17/32) 34 64 (11609075/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp53 : (((2:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (11735495/16777216) :=
  rpow_hi 2 (by norm_num) (33/64) 33 64 (11735495/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp54 : (146241/262144) ≤ (((3:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 3 (by norm_num) (17/32) 34 64 (146241/262144) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp55 : (((3:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (4760739/8388608) :=
  rpow_hi 3 (by norm_num) (33/64) 33 64 (4760739/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp56 : (2008239/4194304) ≤ (((4:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 4 (by norm_num) (17/32) 34 64 (2008239/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp57 : (((4:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (2052215/4194304) :=
  rpow_hi 4 (by norm_num) (33/64) 33 64 (2052215/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp58 : (3567483/8388608) ≤ (((5:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 5 (by norm_num) (17/32) 34 64 (3567483/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp59 : (((5:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (7316673/16777216) :=
  rpow_hi 5 (by norm_num) (33/64) 33 64 (7316673/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp60 : (6476299/16777216) ≤ (((6:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 6 (by norm_num) (17/32) 34 64 (6476299/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp61 : (((6:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (3330089/8388608) :=
  rpow_hi 6 (by norm_num) (33/64) 33 64 (3330089/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp62 : (5967073/16777216) ≤ (((7:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 7 (by norm_num) (17/32) 34 64 (5967073/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp63 : (((7:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (6151293/16777216) :=
  rpow_hi 7 (by norm_num) (33/64) 33 64 (6151293/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp64 : (5558443/16777216) ≤ (((8:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 8 (by norm_num) (17/32) 34 64 (5558443/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp65 : (((8:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (5742015/16777216) :=
  rpow_hi 8 (by norm_num) (33/64) 33 64 (5742015/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp66 : (326331/1048576) ≤ (((9:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 9 (by norm_num) (17/32) 34 64 (326331/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp67 : (((9:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (2701835/8388608) :=
  rpow_hi 9 (by norm_num) (33/64) 33 64 (2701835/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt68 : ((-158180459/250000000) ≤ Real.cos (1155/512) ∧ Real.cos (1155/512) ≤ (-6327218359/10000000000)) ∧ ((3871895783/5000000000) ≤ Real.sin (1155/512) ∧ Real.sin (1155/512) ≤ (7743791567/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp69 : (2468537/8388608) ≤ (((10:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 10 (by norm_num) (17/32) 34 64 (2468537/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp70 : (((10:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (5117939/16777216) :=
  rpow_hi 10 (by norm_num) (33/64) 33 64 (5117939/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp71 : (11672111/16777216) ≤ (((2:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 2 (by norm_num) (67/128) 67 128 (11672111/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp72 : (((2:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (11735495/16777216) :=
  rpow_hi 2 (by norm_num) (33/64) 66 128 (11735495/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp73 : (9440101/16777216) ≤ (((3:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 3 (by norm_num) (67/128) 67 128 (9440101/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp74 : (((3:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (4760739/8388608) :=
  rpow_hi 3 (by norm_num) (33/64) 66 128 (4760739/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp75 : (8120429/16777216) ≤ (((4:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 4 (by norm_num) (67/128) 67 128 (8120429/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp76 : (((4:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (2052215/4194304) :=
  rpow_hi 4 (by norm_num) (33/64) 66 128 (2052215/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp77 : (3612623/8388608) ≤ (((5:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 5 (by norm_num) (67/128) 67 128 (3612623/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp78 : (((5:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (7316673/16777216) :=
  rpow_hi 5 (by norm_num) (33/64) 66 128 (7316673/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp79 : (820949/2097152) ≤ (((6:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 6 (by norm_num) (67/128) 67 128 (820949/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp80 : (((6:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (3330089/8388608) :=
  rpow_hi 6 (by norm_num) (33/64) 66 128 (3330089/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp81 : (378655/1048576) ≤ (((7:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 7 (by norm_num) (67/128) 67 128 (378655/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp82 : (((7:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (6151293/16777216) :=
  rpow_hi 7 (by norm_num) (33/64) 66 128 (6151293/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp83 : (11609075/16777216) ≤ (((2:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 2 (by norm_num) (17/32) 68 128 (11609075/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp84 : (((2:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (2918029/4194304) :=
  rpow_hi 2 (by norm_num) (67/128) 67 128 (2918029/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp85 : (146241/262144) ≤ (((3:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 3 (by norm_num) (17/32) 68 128 (146241/262144) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp86 : (((3:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (4720053/8388608) :=
  rpow_hi 3 (by norm_num) (67/128) 67 128 (4720053/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp87 : (2008239/4194304) ≤ (((4:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 4 (by norm_num) (17/32) 68 128 (2008239/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp88 : (((4:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (4060217/8388608) :=
  rpow_hi 4 (by norm_num) (67/128) 67 128 (4060217/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp89 : (3567483/8388608) ≤ (((5:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 5 (by norm_num) (17/32) 68 128 (3567483/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp90 : (((5:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (7225251/16777216) :=
  rpow_hi 5 (by norm_num) (67/128) 67 128 (7225251/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp91 : (6476299/16777216) ≤ (((6:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 6 (by norm_num) (17/32) 68 128 (6476299/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp92 : (((6:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (6567597/16777216) :=
  rpow_hi 6 (by norm_num) (67/128) 67 128 (6567597/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx0 (σ t : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (65/128)) (h3 : (39/40) ≤ t) (h4 : t ≤ (63/64)) : ZC σ t := by
  refine ⟨9, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (39/40) ≤ t ∧ t ≤ (63/64) := ⟨h3, h4⟩
  have hM : (-1/2) ≤ σ - 1 ∧ σ - 1 ≤ (-63/128) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2949803/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5931643/8388608) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2 : (708647/1048576) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (715737/1048576) := imul_nn (708647/1048576) (715737/1048576) hT hL2 (by norm_num)
  have hd2 := dtrig _ (1391/2048) (3545/1048576) (by norm_num) hx2
  have hc2 : (7759478461/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (3900998487/5000000000) := cos_encl2 _ (1391/2048) (isub (7759478461/10000000000) (3900998487/5000000000) (imul_nn (1945178871/2500000000) (7780759951/10000000000) pt0.1 hd2.1 (by norm_num)) (imul_px (-21237023/10000000000) (21237023/10000000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (3127680333/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (1577001643/2500000000) := sin_encl2 _ (1391/2048) (iadd (3127680333/5000000000) (1577001643/2500000000) (imul_nn (6281665669/10000000000) (6281701569/10000000000) pt0.2 hd2.1 (by norm_num)) (imul_px (-26305003/10000000000) (26305003/10000000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (1091429369/2000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (1379211567/2500000000) := imul_nn (1091429369/2000000000) (1379211567/2500000000) hp2 hc2 (by norm_num)
  have hi2 : (439931909/1000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (178417411/400000000) := imul_nn (439931909/1000000000) (178417411/400000000) hp2 hs2 (by norm_num)
  have hS2 : (3091429369/2000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (3879211567/2500000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (439931909/1000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (178417411/400000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9603547/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9686333/16777216) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3 : (1122917/1048576) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (1133979/1048576) := imul_nn (1122917/1048576) (1133979/1048576) hT hL3 (by norm_num)
  have hd3 := dtrig _ (551/512) (5531/1048576) (by norm_num) hx3
  have hc3 : (1175129919/2500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (1198359307/2500000000) := cos_encl2 _ (551/512) (isub (1175129919/2500000000) (1198359307/2500000000) (imul_nn (593368179/1250000000) (296688217/625000000) pt3.1 hd3.1 (by norm_num)) (imul_px (-11606439/2500000000) (11606439/2500000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (43881543/50000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (4413254929/5000000000) := sin_encl2 _ (551/512) (iadd (43881543/50000000) (4413254929/5000000000) (imul_nn (8801348007/10000000000) (8801470451/10000000000) pt3.2 hd3.1 (by norm_num)) (imul_px (-25039407/10000000000) (25039407/10000000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (1345326353/5000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (1383746541/5000000000) := imul_nn (1345326353/5000000000) (1383746541/5000000000) hp3 hc3 (by norm_num)
  have hi3 : (5023699529/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (509598933/1000000000) := imul_nn (5023699529/10000000000) (509598933/1000000000) hp3 hs3 (by norm_num)
  have hS3 : (18147799551/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (365686787/200000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (9423018619/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (1911284921/2000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (2074561/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (4194305/8388608) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4 : (708411/524288) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (715461/524288) := imul_nn (708411/524288) (715461/524288) hT hL4 (by norm_num)
  have hd4 := dtrig _ (2781/2048) (3525/524288) (by norm_num) hx4
  have hc4 : (1023526959/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (1089267081/5000000000) := cos_encl2 _ (2781/2048) (isub (1023526959/5000000000) (1089267081/5000000000) (imul_nn (1056385081/5000000000) (1056408959/5000000000) pt6.1 hd4.1 (by norm_num)) (imul_px (-16429061/2500000000) (16429061/2500000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (38124319/39062500) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (4894228621/5000000000) := sin_encl2 _ (2781/2048) (iadd (38124319/39062500) (4894228621/5000000000) (imul_nn (9774030993/10000000000) (9774251913/10000000000) pt6.2 hd4.1 (by norm_num)) (imul_px (-14205329/10000000000) (14205329/10000000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (253125323/2500000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (1089267341/10000000000) := imul_nn (253125323/2500000000) (1089267341/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (4827345297/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (1223557447/2500000000) := imul_nn (4827345297/10000000000) (1223557447/2500000000) hp4 hs4 (by norm_num)
  have hS4 : (19160300843/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (19373606691/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (3562590979/2500000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (14450654393/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (7409247/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3751501/8388608) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5 : (1645247/1048576) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1661249/1048576) := imul_nn (1645247/1048576) (1661249/1048576) hT hL5 (by norm_num)
  have hd5 := dtrig _ (3229/2048) (8001/1048576) (by norm_num) hx5
  have hc5 : (-13494013/1000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (17665921/10000000000) := cos_encl2 _ (3229/2048) (isub (-13494013/1000000000) (17665921/10000000000) (imul_py (-58637959/10000000000) (-46909/8000000) pt9.1 hd5.1 (by norm_num)) (imul_px (-76302171/10000000000) (76302171/10000000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (4999544771/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (2500068877/2500000000) := sin_encl2 _ (3229/2048) (iadd (4999544771/5000000000) (2500068877/2500000000) (imul_nn (9999536971/10000000000) (9999828079/10000000000) pt9.2 hd5.1 (by norm_num)) (imul_nx (-447429/10000000000) (447429/10000000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-12069417/2000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (1975111/2500000000) := imul_px (-12069417/2000000000) (1975111/2500000000) hp5 hc5 (by norm_num)
  have hi5 : (4415853273/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (4472260901/10000000000) := imul_nn (4415853273/10000000000) (4472260901/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (9549976879/5000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (3876301427/2000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (18666217189/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (9461457647/5000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (3377029/8388608) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (856159/2097152) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6 : (915913/524288) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (924727/524288) := imul_nn (915913/524288) (924727/524288) hT hL6 (by norm_num)
  have hd6 := dtrig _ (3595/2048) (4407/524288) (by norm_num) hx6
  have hc6 : (-1917914497/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-350518293/2000000000) := cos_encl2 _ (3595/2048) (isub (-1917914497/10000000000) (-350518293/2000000000) (imul_py (-9176427/50000000) (-917610281/5000000000) pt12.1 hd6.1 (by norm_num)) (imul_px (-82629097/10000000000) (82629097/10000000000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (9814369709/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (2461392663/2500000000) := sin_encl2 _ (3595/2048) (iadd (9814369709/10000000000) (2461392663/2500000000) (imul_nn (9829796541/10000000000) (491507191/500000000) pt12.2 hd6.1 (by norm_num)) (imul_nx (-964177/625000000) (964177/625000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-195746393/2500000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-705546403/10000000000) := imul_px (-195746393/2500000000) (-705546403/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (3951002493/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (1004859677/2500000000) := imul_nn (3951002493/10000000000) (1004859677/2500000000) hp6 hs6 (by norm_num)
  have hS6 : (9158484093/5000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (4668990183/2500000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (11308609841/5000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (11471177001/5000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (6245517/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (3170597/8388608) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7 : (1989143/1048576) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (2008553/1048576) := imul_nn (1989143/1048576) (2008553/1048576) hT hL7 (by norm_num)
  have hd7 := dtrig _ (61/32) (9705/1048576) (by norm_num) hx7
  have hc7 : (-3379371123/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-320443967/1000000000) := cos_encl2 _ (61/32) (isub (-3379371123/10000000000) (-320443967/1000000000) (imul_py (-3291975897/10000000000) (-205739681/625000000) pt15.1 hd7.1 (by norm_num)) (imul_px (-43697613/5000000000) (43697613/5000000000) pt15.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (9411737561/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (2368269793/2500000000) := sin_encl2 _ (61/32) (iadd (9411737561/10000000000) (2368269793/2500000000) (imul_nn (4721103073/5000000000) (9442610587/10000000000) pt15.2 hd7.1 (by norm_num)) (imul_nx (-6093717/2000000000) (6093717/2000000000) pt15.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-1277282709/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-23857811/200000000) := imul_px (-1277282709/10000000000) (-23857811/200000000) hp7 hc7 (by norm_num)
  have hi7 : (1751815287/5000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (358048873/1000000000) := imul_nn (1751815287/5000000000) (358048873/1000000000) hp7 hs7 (by norm_num)
  have hS7 : (17039685477/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (8741535091/5000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (1632553141/625000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (6630710683/2500000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (2918027/8388608) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (1482911/4194304) := rpow_mid 8 (by norm_num) rp19 rp20 h1 h2
  have hx8 : (2125745/1048576) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (2146383/1048576) := imul_nn (2125745/1048576) (2146383/1048576) hT hL8 (by norm_num)
  have hd8 := dtrig _ (1043/512) (10319/1048576) (by norm_num) hx8
  have hc8 : (-916772621/2000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-4407840097/10000000000) := cos_encl2 _ (1043/512) (isub (-916772621/2000000000) (-4407840097/10000000000) (imul_py (-2247980227/5000000000) (-1123935687/2500000000) pt18.1 hd8.1 (by norm_num)) (imul_px (-87902651/10000000000) (87902651/10000000000) pt18.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8 : (888764283/1000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (8976564537/10000000000) := sin_encl2 _ (1043/512) (iadd (888764283/1000000000) (8976564537/10000000000) (imul_nn (8931887421/10000000000) (4466159973/5000000000) pt18.2 hd8.1 (by norm_num)) (imul_nx (-44244591/10000000000) (44244591/10000000000) pt18.1 hd8.2 (by norm_num)) (by norm_num))
  have hr8 : (-1620640999/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-95830831/625000000) := imul_px (-1620640999/10000000000) (-95830831/625000000) hp8 hc8 (by norm_num)
  have hi8 : (1545809611/5000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (198356007/625000000) := imul_nn (1545809611/5000000000) (198356007/625000000) hp8 hs8 (by norm_num)
  have hS8 : (7709522239/5000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (7974888443/5000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (14606234739/5000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (7424134711/2500000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (687153/2097152) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (699051/2097152) := rpow_mid 9 (by norm_num) rp22 rp23 h1 h2
  have hx9 : (1123179/524288) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (1134229/524288) := imul_nn (1123179/524288) (1134229/524288) hT hL9 (by norm_num)
  have hd9 := dtrig _ (4409/2048) (5525/524288) (by norm_num) hx9
  have hc9 : (-5585285443/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-2704460567/5000000000) := cos_encl2 _ (4409/2048) (isub (-5585285443/10000000000) (-2704460567/5000000000) (imul_py (-5497255909/10000000000) (-1374237667/2500000000) pt21.1 hd9.1 (by norm_num)) (imul_px (-44014767/5000000000) (44014767/5000000000) pt21.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9 : (4147529277/5000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (2102845917/2500000000) := sin_encl2 _ (4409/2048) (iadd (4147529277/5000000000) (2102845917/2500000000) (imul_nn (4176494597/5000000000) (2088363257/2500000000) pt21.2 hd9.1 (by norm_num)) (imul_nx (-724133/125000000) (724133/125000000) pt21.1 hd9.2 (by norm_num)) (by norm_num))
  have hr9 : (-1861762703/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-1772287551/10000000000) := imul_px (-1861762703/10000000000) (-1772287551/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (135897979/500000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (2803795893/10000000000) := imul_nn (135897979/500000000) (2803795893/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (542291271/400000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (2835497867/2000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (15965214529/5000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (32500334737/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have e1 := imul_py (-1772186167/2500000000) (-6672724623/10000000000) hM hS9 (by norm_num)
  have e2 := imul_nn (31132168331/10000000000) (31992517007/10000000000) hT hI9 (by norm_num)
  have e3 := icmul (-16755864327/10000000000) (-15950587959/10000000000) (((9:ℕ)):ℝ) (by positivity) hr9 (by norm_num)
  have hPR : (910944917/1250000000) ≤ PRe 9 σ t ∧ PRe 9 σ t ≤ (374768177/400000000) := iadd (910944917/1250000000) (374768177/400000000) (iadd (24043423663/10000000000) (98905439/39062500) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (1321834973/1000000000) (2791193213/2000000000) hT hS9 (by norm_num)
  have f2 := imul_py (-16250167369/10000000000) (-15715758051/10000000000) hM hI9 (by norm_num)
  have f3 := icmul (1223081811/500000000) (25234163037/10000000000) (((9:ℕ)):ℝ) (by positivity) hi9 (by norm_num)
  have hPI : (462493093/1250000000) ≤ PIm 9 σ t ∧ PIm 9 σ t ≤ (2872248607/5000000000) := isub (462493093/1250000000) (2872248607/5000000000) (isub (28934107781/10000000000) (15103066717/5000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (910944917/1250000000)^2 ≤ PRe 9 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (462493093/1250000000)^2 ≤ PIm 9 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 9 σ t (1/2) (65/128) (63/64) (699051/2097152) (910944917/1250000000) (462493093/1250000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp9.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx1 (σ t : ℝ) (h1 : (65/128) ≤ σ) (h2 : σ ≤ (33/64)) (h3 : (39/40) ≤ t) (h4 : t ≤ (63/64)) : ZC σ t := by
  refine ⟨8, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (39/40) ≤ t ∧ t ≤ (63/64) := ⟨h3, h4⟩
  have hM : (-63/128) ≤ σ - 1 ∧ σ - 1 ≤ (-31/64) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (5867745/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11799217/16777216) := rpow_mid 2 (by norm_num) rp24 rp25 h1 h2
  have hx2 : (708647/1048576) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (715737/1048576) := imul_nn (708647/1048576) (715737/1048576) hT hL2 (by norm_num)
  have hd2 := dtrig _ (1391/2048) (3545/1048576) (by norm_num) hx2
  have hc2 : (7759478461/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (3900998487/5000000000) := cos_encl2 _ (1391/2048) (isub (7759478461/10000000000) (3900998487/5000000000) (imul_nn (1945178871/2500000000) (7780759951/10000000000) pt0.1 hd2.1 (by norm_num)) (imul_px (-21237023/10000000000) (21237023/10000000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (3127680333/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (1577001643/2500000000) := sin_encl2 _ (1391/2048) (iadd (3127680333/5000000000) (1577001643/2500000000) (imul_nn (6281665669/10000000000) (6281701569/10000000000) pt0.2 hd2.1 (by norm_num)) (imul_px (-26305003/10000000000) (26305003/10000000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (5427675359/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (1371762981/2500000000) := imul_nn (5427675359/10000000000) (1371762981/2500000000) hp2 hc2 (by norm_num)
  have hi2 : (875112087/2000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (1109086549/2500000000) := imul_nn (875112087/2000000000) (1109086549/2500000000) hp2 hs2 (by norm_num)
  have hS2 : (15427675359/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (3871762981/2500000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (875112087/2000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (1109086549/2500000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9521473/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (300111/524288) := rpow_mid 3 (by norm_num) rp26 rp27 h1 h2
  have hx3 : (1122917/1048576) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (1133979/1048576) := imul_nn (1122917/1048576) (1133979/1048576) hT hL3 (by norm_num)
  have hd3 := dtrig _ (551/512) (5531/1048576) (by norm_num) hx3
  have hc3 : (1175129919/2500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (1198359307/2500000000) := cos_encl2 _ (551/512) (isub (1175129919/2500000000) (1198359307/2500000000) (imul_nn (593368179/1250000000) (296688217/625000000) pt3.1 hd3.1 (by norm_num)) (imul_px (-11606439/2500000000) (11606439/2500000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (43881543/50000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (4413254929/5000000000) := sin_encl2 _ (551/512) (iadd (43881543/50000000) (4413254929/5000000000) (imul_nn (8801348007/10000000000) (8801470451/10000000000) pt3.2 hd3.1 (by norm_num)) (imul_px (-25039407/10000000000) (25039407/10000000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (2667657803/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (2743841629/10000000000) := imul_nn (2667657803/10000000000) (2743841629/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (4980765901/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (1263109541/2500000000) := imul_nn (4980765901/10000000000) (1263109541/2500000000) hp3 hs3 (by norm_num)
  have hS3 : (9047666581/5000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (18230893553/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (146192599/156250000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (237219609/250000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (8208855/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (8298249/16777216) := rpow_mid 4 (by norm_num) rp28 rp29 h1 h2
  have hx4 : (708411/524288) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (715461/524288) := imul_nn (708411/524288) (715461/524288) hT hL4 (by norm_num)
  have hd4 := dtrig _ (2781/2048) (3525/524288) (by norm_num) hx4
  have hc4 : (1023526959/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (1089267081/5000000000) := cos_encl2 _ (2781/2048) (isub (1023526959/5000000000) (1089267081/5000000000) (imul_nn (1056385081/5000000000) (1056408959/5000000000) pt6.1 hd4.1 (by norm_num)) (imul_px (-16429061/2500000000) (16429061/2500000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (38124319/39062500) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (4894228621/5000000000) := sin_encl2 _ (2781/2048) (iadd (38124319/39062500) (4894228621/5000000000) (imul_nn (9774030993/10000000000) (9774251913/10000000000) pt6.2 hd4.1 (by norm_num)) (imul_px (-14205329/10000000000) (14205329/10000000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (100159459/1000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (1077533897/10000000000) := imul_nn (100159459/1000000000) (1077533897/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (95506899/200000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (4841509791/10000000000) := imul_nn (95506899/200000000) (4841509791/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (2387115969/1250000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (386168549/200000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (7065835643/5000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (14330294151/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (1829167/4194304) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (1852313/4194304) := rpow_mid 5 (by norm_num) rp30 rp31 h1 h2
  have hx5 : (1645247/1048576) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1661249/1048576) := imul_nn (1645247/1048576) (1661249/1048576) hT hL5 (by norm_num)
  have hd5 := dtrig _ (3229/2048) (8001/1048576) (by norm_num) hx5
  have hc5 : (-13494013/1000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (17665921/10000000000) := cos_encl2 _ (3229/2048) (isub (-13494013/1000000000) (17665921/10000000000) (imul_py (-58637959/10000000000) (-46909/8000000) pt9.1 hd5.1 (by norm_num)) (imul_px (-76302171/10000000000) (76302171/10000000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (4999544771/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (2500068877/2500000000) := sin_encl2 _ (3229/2048) (iadd (4999544771/5000000000) (2500068877/2500000000) (imul_nn (9999536971/10000000000) (9999828079/10000000000) pt9.2 hd5.1 (by norm_num)) (imul_nx (-447429/10000000000) (447429/10000000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-7449131/1250000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (60951/78125000) := imul_px (-7449131/1250000000) (60951/78125000) hp5 hc5 (by norm_num)
  have hi5 : (4360676913/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (4416380007/10000000000) := imul_nn (4360676913/10000000000) (4416380007/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (1189833419/625000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (9658114589/5000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (18492348199/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (9373337079/5000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (6660173/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6754063/16777216) := rpow_mid 6 (by norm_num) rp32 rp33 h1 h2
  have hx6 : (915913/524288) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (924727/524288) := imul_nn (915913/524288) (924727/524288) hT hL6 (by norm_num)
  have hd6 := dtrig _ (3595/2048) (4407/524288) (by norm_num) hx6
  have hc6 : (-1917914497/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-350518293/2000000000) := cos_encl2 _ (3595/2048) (isub (-1917914497/10000000000) (-350518293/2000000000) (imul_py (-9176427/50000000) (-917610281/5000000000) pt12.1 hd6.1 (by norm_num)) (imul_px (-82629097/10000000000) (82629097/10000000000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (9814369709/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (2461392663/2500000000) := sin_encl2 _ (3595/2048) (iadd (9814369709/10000000000) (2461392663/2500000000) (imul_nn (9829796541/10000000000) (491507191/500000000) pt12.2 hd6.1 (by norm_num)) (imul_nx (-964177/625000000) (964177/625000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-386050801/5000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-173934733/2500000000) := imul_px (-386050801/5000000000) (-173934733/2500000000) hp6 hc6 (by norm_num)
  have hi6 : (243505091/625000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (990891523/2500000000) := imul_nn (243505091/625000000) (990891523/2500000000) hp6 hs6 (by norm_num)
  have hS6 : (9132616551/5000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (9310245123/5000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (4477685931/2000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (90840961/40000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (768911/2097152) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (3122761/8388608) := rpow_mid 7 (by norm_num) rp34 rp35 h1 h2
  have hx7 : (1989143/1048576) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (2008553/1048576) := imul_nn (1989143/1048576) (2008553/1048576) hT hL7 (by norm_num)
  have hd7 := dtrig _ (61/32) (9705/1048576) (by norm_num) hx7
  have hc7 : (-3379371123/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-320443967/1000000000) := cos_encl2 _ (61/32) (isub (-3379371123/10000000000) (-320443967/1000000000) (imul_py (-3291975897/10000000000) (-205739681/625000000) pt15.1 hd7.1 (by norm_num)) (imul_px (-43697613/5000000000) (43697613/5000000000) pt15.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (9411737561/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (2368269793/2500000000) := sin_encl2 _ (61/32) (iadd (9411737561/10000000000) (2368269793/2500000000) (imul_nn (4721103073/5000000000) (9442610587/10000000000) pt15.2 hd7.1 (by norm_num)) (imul_nx (-6093717/2000000000) (6093717/2000000000) pt15.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-62900593/500000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-1174892859/10000000000) := imul_px (-62900593/500000000) (-1174892859/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (3450769681/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (1763234269/5000000000) := imul_nn (3450769681/10000000000) (1763234269/5000000000) hp7 hs7 (by norm_num)
  have hS7 : (8503610621/5000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (17445597387/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (3229899917/1250000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (6559177197/2500000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (2871005/8388608) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (5836059/16777216) := rpow_mid 8 (by norm_num) rp36 rp37 h1 h2
  have hx8 : (2125745/1048576) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (2146383/1048576) := imul_nn (2125745/1048576) (2146383/1048576) hT hL8 (by norm_num)
  have hd8 := dtrig _ (1043/512) (10319/1048576) (by norm_num) hx8
  have hc8 : (-916772621/2000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-4407840097/10000000000) := cos_encl2 _ (1043/512) (isub (-916772621/2000000000) (-4407840097/10000000000) (imul_py (-2247980227/5000000000) (-1123935687/2500000000) pt18.1 hd8.1 (by norm_num)) (imul_px (-87902651/10000000000) (87902651/10000000000) pt18.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8 : (888764283/1000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (8976564537/10000000000) := sin_encl2 _ (1043/512) (iadd (888764283/1000000000) (8976564537/10000000000) (imul_nn (8931887421/10000000000) (4466159973/5000000000) pt18.2 hd8.1 (by norm_num)) (imul_nx (-44244591/10000000000) (44244591/10000000000) pt18.1 hd8.2 (by norm_num)) (by norm_num))
  have hr8 : (-159452531/1000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-94286583/625000000) := imul_px (-159452531/1000000000) (-94286583/625000000) hp8 hc8 (by norm_num)
  have hi8 : (3041799903/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (3122553841/10000000000) := imul_nn (3041799903/10000000000) (3122553841/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (3853173983/2500000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (15937012059/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (28880999239/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (29359262629/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have e1 := imul_py (-7843998123/10000000000) (-466595287/625000000) hM hS8 (by norm_num)
  have e2 := imul_nn (14079487129/5000000000) (28900524151/10000000000) hT hI8 (by norm_num)
  have e3 := icmul (-159452531/125000000) (-94286583/78125000) (((8:ℕ)):ℝ) (by positivity) hr8 (by norm_num)
  have hPR : (1511754731/2000000000) ≤ PRe 8 σ t ∧ PRe 8 σ t ≤ (1873263387/2000000000) := iadd (1511754731/2000000000) (1873263387/2000000000) (iadd (4062995227/2000000000) (21434999559/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (15027378533/10000000000) (7843998123/5000000000) hT hS8 (by norm_num)
  have f2 := imul_py (-3612565519/2500000000) (-6994617003/5000000000) hM hI8 (by norm_num)
  have f3 := icmul (3041799903/1250000000) (3122553841/1250000000) (((8:ℕ)):ℝ) (by positivity) hi8 (by norm_num)
  have hPI : (4036181811/10000000000) ≤ PIm 8 σ t ∧ PIm 8 σ t ≤ (2901929549/5000000000) := isub (4036181811/10000000000) (2901929549/5000000000) (isub (29016612539/10000000000) (15069129161/5000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (1511754731/2000000000)^2 ≤ PRe 8 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (4036181811/10000000000)^2 ≤ PIm 8 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 8 σ t (65/128) (33/64) (63/64) (5836059/16777216) (1511754731/2000000000) (4036181811/10000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp8.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx2 (σ t : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (65/128)) (h3 : (63/64) ≤ t) (h4 : t ≤ (159/160)) : ZC σ t := by
  refine ⟨11, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (63/64) ≤ t ∧ t ≤ (159/160) := ⟨h3, h4⟩
  have hM : (-1/2) ≤ σ - 1 ∧ σ - 1 ≤ (-63/128) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2949803/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5931643/8388608) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2 : (715421/1048576) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (722275/1048576) := imul_nn (715421/1048576) (722275/1048576) hT hL2 (by norm_num)
  have hd2 := dtrig _ (351/512) (3427/1048576) (by norm_num) hx2
  have hc2 : (3859998459/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (3880710253/5000000000) := cos_encl2 _ (351/512) (isub (3859998459/5000000000) (3880710253/5000000000) (imul_nn (7740688041/10000000000) (7740729383/10000000000) pt38.1 hd2.1 (by norm_num)) (imul_px (-20691123/10000000000) (20691123/10000000000) pt38.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (1261126377/2000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (127125257/200000000) := sin_encl2 _ (351/512) (iadd (1261126377/2000000000) (127125257/200000000) (imul_nn (6330930461/10000000000) (3165482137/5000000000) pt38.2 hd2.1 (by norm_num)) (imul_px (-1581161/625000000) (1581161/625000000) pt38.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (1357344989/2500000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (2744077183/5000000000) := imul_nn (1357344989/2500000000) (2744077183/5000000000) hp2 hc2 (by norm_num)
  have hi2 : (4434674227/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (561819703/1250000000) := imul_nn (4434674227/10000000000) (561819703/1250000000) hp2 hs2 (by norm_num)
  have hS2 : (3857344989/2500000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (7744077183/5000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (4434674227/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (561819703/1250000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9603547/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9686333/16777216) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3 : (1133621/1048576) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (1144779/1048576) := imul_nn (1133621/1048576) (1144779/1048576) hT hL3 (by norm_num)
  have hd3 := dtrig _ (2225/2048) (5579/1048576) (by norm_num) hx3
  have hc3 : (4609362967/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (940719843/2000000000) := cos_encl2 _ (2225/2048) (isub (4609362967/10000000000) (940719843/2000000000) (imul_nn (582056017/1250000000) (2328257023/5000000000) pt39.1 hd3.1 (by norm_num)) (imul_px (-47085169/10000000000) (47085169/10000000000) pt39.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (1764956367/2000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (110930719/125000000) := sin_encl2 _ (2225/2048) (iadd (1764956367/2000000000) (110930719/125000000) (imul_nn (8849557047/10000000000) (2212420577/2500000000) pt39.2 hd3.1 (by norm_num)) (imul_px (-6193803/2500000000) (6193803/2500000000) pt39.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (1319236573/5000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (1357812533/5000000000) := imul_nn (1319236573/5000000000) (1357812533/5000000000) hp3 hc3 (by norm_num)
  have hi3 : (1010289277/2000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (5123671933/10000000000) := imul_nn (1010289277/2000000000) (5123671933/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (9033926551/5000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (2275472429/1250000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (2371530153/2500000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (9618229557/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (2074561/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (4194305/8388608) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4 : (715421/524288) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (722275/524288) := imul_nn (715421/524288) (722275/524288) hT hL4 (by norm_num)
  have hd4 := dtrig _ (351/256) (3427/524288) (by norm_num) hx4
  have hc4 : (1919670141/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (511961007/2500000000) := cos_encl2 _ (351/256) (isub (1919670141/10000000000) (511961007/2500000000) (imul_nn (991867947/5000000000) (79351131/400000000) pt40.1 hd4.1 (by norm_num)) (imul_px (-64065753/10000000000) (64065753/10000000000) pt40.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (1957615983/2000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (9814223169/10000000000) := sin_encl2 _ (351/256) (iadd (1957615983/2000000000) (9814223169/10000000000) (imul_nn (196020937/200000000) (4900628117/5000000000) pt40.2 hd4.1 (by norm_num)) (imul_px (-2593387/2000000000) (2593387/2000000000) pt40.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (237373877/2500000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (1023922259/10000000000) := imul_nn (237373877/2500000000) (1023922259/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (2420660121/5000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (981422551/2000000000) := imul_nn (2420660121/5000000000) (981422551/2000000000) hp4 hs4 (by norm_num)
  have hS4 : (1901734861/1000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (19227701691/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (7163720427/5000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (1815667789/1250000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (7409247/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3751501/8388608) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5 : (1661169/1048576) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1677071/1048576) := imul_nn (1661169/1048576) (1677071/1048576) hT hL5 (by norm_num)
  have hd5 := dtrig _ (815/512) (7951/1048576) (by norm_num) hx5
  have hc5 : (-71449993/2500000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-33543521/2500000000) := cos_encl2 _ (815/512) (isub (-71449993/2500000000) (-33543521/2500000000) (imul_py (-209990047/10000000000) (-209984009/10000000000) pt41.1 hd5.1 (by norm_num)) (imul_px (-3032397/400000000) (3032397/400000000) pt41.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (9995915259/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (9999387251/10000000000) := sin_encl2 _ (815/512) (iadd (9995915259/10000000000) (9999387251/10000000000) (imul_nn (1249688443/1250000000) (4998897483/5000000000) pt41.2 hd5.1 (by norm_num)) (imul_nx (-318457/2000000000) (318457/2000000000) pt41.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-127813683/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-59254701/10000000000) := imul_px (-127813683/10000000000) (-59254701/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (1103612857/2500000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (223593183/500000000) := imul_nn (1103612857/2500000000) (223593183/500000000) hp5 hs5 (by norm_num)
  have hS5 : (18889534927/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (1916844699/1000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (9370946141/5000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (4749301493/2500000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (3377029/8388608) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (856159/2097152) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6 : (924521/524288) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (933527/524288) := imul_nn (924521/524288) (933527/524288) hT hL6 (by norm_num)
  have hd6 := dtrig _ (3629/2048) (4503/524288) (by norm_num) hx6
  have hc6 : (-1041188241/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-1913991301/10000000000) := cos_encl2 _ (3629/2048) (isub (-1041188241/5000000000) (-1913991301/10000000000) (imul_py (-1998220743/10000000000) (-12488419/62500000) pt42.1 hd6.1 (by norm_num)) (imul_px (-84155739/10000000000) (84155739/10000000000) pt42.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (2445199573/2500000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (4907742147/5000000000) := sin_encl2 _ (3629/2048) (iadd (2445199573/2500000000) (4907742147/5000000000) (imul_nn (9797960593/10000000000) (9798321993/10000000000) pt42.2 hd6.1 (by norm_num)) (imul_nx (-17162301/10000000000) (17162301/10000000000) pt42.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-850126919/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-96315207/1250000000) := imul_px (-850126919/10000000000) (-96315207/1250000000) hp6 hc6 (by norm_num)
  have hi6 : (3937487539/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (1001789/2500000) := imul_nn (3937487539/10000000000) (1001789/2500000) hp6 hs6 (by norm_num)
  have hS6 : (2254926001/1250000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (9198962667/5000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (22679379821/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (5751090493/2500000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (6245517/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (3170597/8388608) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7 : (251069/131072) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (253507/131072) := imul_nn (251069/131072) (253507/131072) hT hL7 (by norm_num)
  have hd7 := dtrig _ (1971/1024) (1219/131072) (by norm_num) hx7
  have hc7 : (-1776919593/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-42240233/125000000) := cos_encl2 _ (1971/1024) (isub (-1776919593/5000000000) (-42240233/125000000) (imul_py (-1733301937/5000000000) (-54163343/156250000) pt43.1 hd7.1 (by norm_num)) (imul_px (-5452207/625000000) (5452207/625000000) pt43.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (2336815311/2500000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (4706073671/5000000000) := sin_encl2 _ (1971/1024) (iadd (2336815311/2500000000) (4706073671/5000000000) (imul_nn (1875900293/2000000000) (9379907121/10000000000) pt43.2 hd7.1 (by norm_num)) (imul_nx (-32240221/10000000000) (32240221/10000000000) pt43.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-1343225463/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-157244261/1250000000) := imul_px (-1343225463/10000000000) (-157244261/1250000000) hp7 hc7 (by norm_num)
  have hi7 : (3479628503/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (711491731/2000000000) := imul_nn (3479628503/10000000000) (711491731/2000000000) hp7 hs7 (by norm_num)
  have hS7 : (3339236509/2000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (8569985623/5000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (6539752081/2500000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (26561820627/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (2918027/8388608) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (1482911/4194304) := rpow_mid 8 (by norm_num) rp19 rp20 h1 h2
  have hx8 : (2146263/1048576) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (2166825/1048576) := imul_nn (2146263/1048576) (2166825/1048576) hT hL8 (by norm_num)
  have hd8 := dtrig _ (1053/512) (10281/1048576) (by norm_num) hx8
  have hc8 : (-951250511/2000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-4582625449/10000000000) := cos_encl2 _ (1053/512) (isub (-951250511/2000000000) (-4582625449/10000000000) (imul_py (-4669551227/10000000000) (-4669326777/10000000000) pt44.1 hd8.1 (by norm_num)) (imul_px (-5418833/625000000) (5418833/625000000) pt44.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8 : (4398300719/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (8888593819/10000000000) := sin_encl2 _ (1053/512) (iadd (4398300719/5000000000) (8888593819/10000000000) (imul_nn (8842385107/10000000000) (176856203/200000000) pt44.2 hd8.1 (by norm_num)) (imul_nx (-45783669/10000000000) (45783669/10000000000) pt44.1 hd8.2 (by norm_num)) (by norm_num))
  have hr8 : (-840794949/5000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-1594093417/10000000000) := imul_px (-840794949/5000000000) (-1594093417/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (1529974967/5000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (1571296877/5000000000) := imul_nn (1529974967/5000000000) (1571296877/5000000000) hp8 hs8 (by norm_num)
  have hS8 : (15014592647/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (15545877829/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (14609479129/5000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (29704414381/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (687153/2097152) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (699051/2097152) := rpow_mid 9 (by norm_num) rp22 rp23 h1 h2
  have hx9 : (2267957/1048576) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (2289867/1048576) := imul_nn (2267957/1048576) (2289867/1048576) hT hL9 (by norm_num)
  have hd9 := dtrig _ (4451/2048) (10955/1048576) (by norm_num) hx9
  have hc9 : (-5753475631/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-697626633/1250000000) := cos_encl2 _ (4451/2048) (isub (-5753475631/10000000000) (-697626633/1250000000) (imul_py (-2833699499/5000000000) (-5667089697/10000000000) pt45.1 hd9.1 (by norm_num)) (imul_px (-86076633/10000000000) (86076633/10000000000) pt45.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9 : (8179307883/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (1659635571/2000000000) := sin_encl2 _ (4451/2048) (iadd (8179307883/10000000000) (1659635571/2000000000) (imul_nn (8238518047/10000000000) (8238967691/10000000000) pt45.2 hd9.1 (by norm_num)) (imul_nx (-14802541/2500000000) (14802541/2500000000) pt45.1 hd9.2 (by norm_num)) (by norm_num))
  have hr9 : (-15342609/80000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-228584401/1250000000) := imul_px (-15342609/80000000) (-228584401/1250000000) hp9 hc9 (by norm_num)
  have hi9 : (1340016353/5000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (691515151/2500000000) := imul_nn (1340016353/5000000000) (691515151/2500000000) hp9 hs9 (by norm_num)
  have hS9 : (6548383261/5000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (13717202621/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (7974747741/2500000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (6494094997/2000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (5210833/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (331589/1048576) := rpow_mid 10 (by norm_num) rp47 rp48 h1 h2
  have hx10 : (1188295/524288) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (1199673/524288) := imul_nn (1188295/524288) (1199673/524288) hT hL10 (by norm_num)
  have hd10 := dtrig _ (583/256) (5689/524288) (by norm_num) hx10
  have hc10 : (-6574648733/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (-160230021/250000000) := cos_encl2 _ (583/256) (isub (-6574648733/10000000000) (-160230021/250000000) (imul_py (-3246057943/5000000000) (-6491733687/10000000000) pt46.1 hd10.1 (by norm_num)) (imul_px (-82532847/10000000000) (82532847/10000000000) pt46.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10 : (470949091/625000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (95956549/125000000) := sin_encl2 _ (583/256) (iadd (470949091/625000000) (95956549/125000000) (imul_nn (3802815399/5000000000) (3803039289/5000000000) pt46.2 hd10.1 (by norm_num)) (imul_nx (-35222671/5000000000) (35222671/5000000000) pt46.1 hd10.2 (by norm_num)) (by norm_num))
  have hr10 : (-2079087447/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (-1990632727/10000000000) := imul_px (-2079087447/10000000000) (-1990632727/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (58508803/250000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (1213765569/5000000000) := imul_nn (58508803/250000000) (1213765569/5000000000) hp10 hs10 (by norm_num)
  have hS10 : (440707163/400000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (5863284947/5000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (8559835771/2500000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (34898006123/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1241159/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (5058523/16777216) := rpow_mid 11 (by norm_num) rp50 rp51 h1 h2
  have hx11 : (2474907/1048576) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (2498661/1048576) := imul_nn (2474907/1048576) (2498661/1048576) hT hL11 (by norm_num)
  have hd11 := dtrig _ (4857/2048) (11877/1048576) (by norm_num) hx11
  have hc11 : (-725788339/1000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-7099721587/10000000000) := cos_encl2 _ (4857/2048) (isub (-725788339/1000000000) (-7099721587/10000000000) (imul_py (-28716131/40000000) (-7178572227/10000000000) pt49.1 hd11.1 (by norm_num)) (imul_px (-985633/125000000) (985633/125000000) pt49.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11 : (1375933337/2000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (7042744041/10000000000) := sin_encl2 _ (4857/2048) (iadd (1375933337/2000000000) (7042744041/10000000000) (imul_nn (6960982081/10000000000) (1392285729/2000000000) pt49.2 hd11.1 (by norm_num)) (imul_nx (-20328849/2500000000) (20328849/2500000000) pt49.1 hd11.2 (by norm_num)) (by norm_num))
  have hr11 : (-437667013/2000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-1050458353/5000000000) := imul_px (-437667013/2000000000) (-1050458353/5000000000) hp11 hc11 (by norm_num)
  have hi11 : (2035799079/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (424693617/2000000000) := imul_nn (2035799079/10000000000) (424693617/2000000000) hp11 hs11 (by norm_num)
  have hS11 : (882934401/1000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (2406413297/2500000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (36275142163/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (1156921069/312500000) := SI_step 10 hI10 hi11 (by norm_num)
  have e1 := imul_py (-2406413297/5000000000) (-2172846377/5000000000) hM hS11 (by norm_num)
  have e2 := imul_nn (17854171533/5000000000) (7358017999/2000000000) hT hI11 (by norm_num)
  have e3 := icmul (-4814337143/2000000000) (-11555041883/5000000000) (((11:ℕ)):ℝ) (by positivity) hr11 (by norm_num)
  have hPR : (6823830757/10000000000) ≤ PRe 11 σ t ∧ PRe 11 σ t ≤ (373372539/400000000) := iadd (6823830757/10000000000) (373372539/400000000) (iadd (3861939559/1250000000) (32444397241/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (8691385509/10000000000) (1195686607/1250000000) hT hS11 (by norm_num)
  have f2 := imul_py (-1156921069/625000000) (-17854171533/10000000000) hM hI11 (by norm_num)
  have f3 := icmul (22393789869/10000000000) (4671629787/2000000000) (((11:ℕ)):ℝ) (by positivity) hi11 (by norm_num)
  have hPI : (3187408107/10000000000) ≤ PIm 11 σ t ∧ PIm 11 σ t ≤ (5682440091/10000000000) := isub (3187408107/10000000000) (5682440091/10000000000) (isub (13272778521/5000000000) (701905749/250000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (6823830757/10000000000)^2 ≤ PRe 11 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (3187408107/10000000000)^2 ≤ PIm 11 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 11 σ t (1/2) (65/128) (159/160) (5058523/16777216) (6823830757/10000000000) (3187408107/10000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp11.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx3 (σ t : ℝ) (h1 : (65/128) ≤ σ) (h2 : σ ≤ (33/64)) (h3 : (63/64) ≤ t) (h4 : t ≤ (159/160)) : ZC σ t := by
  refine ⟨8, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (63/64) ≤ t ∧ t ≤ (159/160) := ⟨h3, h4⟩
  have hM : (-63/128) ≤ σ - 1 ∧ σ - 1 ≤ (-31/64) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (5867745/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11799217/16777216) := rpow_mid 2 (by norm_num) rp24 rp25 h1 h2
  have hx2 : (715421/1048576) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (722275/1048576) := imul_nn (715421/1048576) (722275/1048576) hT hL2 (by norm_num)
  have hd2 := dtrig _ (351/512) (3427/1048576) (by norm_num) hx2
  have hc2 : (3859998459/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (3880710253/5000000000) := cos_encl2 _ (351/512) (isub (3859998459/5000000000) (3880710253/5000000000) (imul_nn (7740688041/10000000000) (7740729383/10000000000) pt38.1 hd2.1 (by norm_num)) (imul_px (-20691123/10000000000) (20691123/10000000000) pt38.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (1261126377/2000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (127125257/200000000) := sin_encl2 _ (351/512) (iadd (1261126377/2000000000) (127125257/200000000) (imul_nn (6330930461/10000000000) (3165482137/5000000000) pt38.2 hd2.1 (by norm_num)) (imul_px (-1581161/625000000) (1581161/625000000) pt38.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (2700029213/5000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (170578593/312500000) := imul_nn (2700029213/5000000000) (170578593/312500000) hp2 hc2 (by norm_num)
  have hi2 : (882144927/2000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (558785533/1250000000) := imul_nn (882144927/2000000000) (558785533/1250000000) hp2 hs2 (by norm_num)
  have hS2 : (7700029213/5000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (483078593/312500000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (882144927/2000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (558785533/1250000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9521473/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (300111/524288) := rpow_mid 3 (by norm_num) rp26 rp27 h1 h2
  have hx3 : (1133621/1048576) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (1144779/1048576) := imul_nn (1133621/1048576) (1144779/1048576) hT hL3 (by norm_num)
  have hd3 := dtrig _ (2225/2048) (5579/1048576) (by norm_num) hx3
  have hc3 : (4609362967/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (940719843/2000000000) := cos_encl2 _ (2225/2048) (isub (4609362967/10000000000) (940719843/2000000000) (imul_nn (582056017/1250000000) (2328257023/5000000000) pt39.1 hd3.1 (by norm_num)) (imul_px (-47085169/10000000000) (47085169/10000000000) pt39.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (1764956367/2000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (110930719/125000000) := sin_encl2 _ (2225/2048) (iadd (1764956367/2000000000) (110930719/125000000) (imul_nn (8849557047/10000000000) (2212420577/2500000000) pt39.2 hd3.1 (by norm_num)) (imul_px (-6193803/2500000000) (6193803/2500000000) pt39.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (2615924181/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (1346208443/5000000000) := imul_nn (2615924181/10000000000) (1346208443/5000000000) hp3 hc3 (by norm_num)
  have hi3 : (2504137813/5000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (1269971047/2500000000) := imul_nn (2504137813/5000000000) (1269971047/2500000000) hp3 hs3 (by norm_num)
  have hS3 : (18015982607/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (9075465931/5000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (9419000261/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (2387542113/2500000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (8208855/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (8298249/16777216) := rpow_mid 4 (by norm_num) rp28 rp29 h1 h2
  have hx4 : (715421/524288) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (722275/524288) := imul_nn (715421/524288) (722275/524288) hT hL4 (by norm_num)
  have hd4 := dtrig _ (351/256) (3427/524288) (by norm_num) hx4
  have hc4 : (1919670141/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (511961007/2500000000) := cos_encl2 _ (351/256) (isub (1919670141/10000000000) (511961007/2500000000) (imul_nn (991867947/5000000000) (79351131/400000000) pt40.1 hd4.1 (by norm_num)) (imul_px (-64065753/10000000000) (64065753/10000000000) pt40.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (1957615983/2000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (9814223169/10000000000) := sin_encl2 _ (351/256) (iadd (1957615983/2000000000) (9814223169/10000000000) (imul_nn (196020937/200000000) (4900628117/5000000000) pt40.2 hd4.1 (by norm_num)) (imul_px (-2593387/2000000000) (2593387/2000000000) pt40.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (469633753/5000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (1012892703/10000000000) := imul_nn (469633753/5000000000) (1012892703/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (1197292339/2500000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (151695437/312500000) := imul_nn (1197292339/2500000000) (151695437/312500000) hp4 hs4 (by norm_num)
  have hS4 : (18955250113/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (3832764913/2000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (14208169617/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (3601105609/2500000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (1829167/4194304) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (1852313/4194304) := rpow_mid 5 (by norm_num) rp30 rp31 h1 h2
  have hx5 : (1661169/1048576) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1677071/1048576) := imul_nn (1661169/1048576) (1677071/1048576) hT hL5 (by norm_num)
  have hd5 := dtrig _ (815/512) (7951/1048576) (by norm_num) hx5
  have hc5 : (-71449993/2500000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-33543521/2500000000) := cos_encl2 _ (815/512) (isub (-71449993/2500000000) (-33543521/2500000000) (imul_py (-209990047/10000000000) (-209984009/10000000000) pt41.1 hd5.1 (by norm_num)) (imul_px (-3032397/400000000) (3032397/400000000) pt41.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (9995915259/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (9999387251/10000000000) := sin_encl2 _ (815/512) (iadd (9995915259/10000000000) (9999387251/10000000000) (imul_nn (1249688443/1250000000) (4998897483/5000000000) pt41.2 hd5.1 (by norm_num)) (imul_nx (-318457/2000000000) (318457/2000000000) pt41.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-126216651/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-5851431/1000000000) := imul_px (-126216651/10000000000) (-5851431/1000000000) hp5 hc5 (by norm_num)
  have hi5 : (871858517/2000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (441598773/1000000000) := imul_nn (871858517/2000000000) (441598773/1000000000) hp5 hs5 (by norm_num)
  have hS5 : (9414516731/5000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (3821062051/2000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (9283731101/5000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (9410205083/5000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (6660173/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6754063/16777216) := rpow_mid 6 (by norm_num) rp32 rp33 h1 h2
  have hx6 : (924521/524288) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (933527/524288) := imul_nn (924521/524288) (933527/524288) hT hL6 (by norm_num)
  have hd6 := dtrig _ (3629/2048) (4503/524288) (by norm_num) hx6
  have hc6 : (-1041188241/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-1913991301/10000000000) := cos_encl2 _ (3629/2048) (isub (-1041188241/5000000000) (-1913991301/10000000000) (imul_py (-1998220743/10000000000) (-12488419/62500000) pt42.1 hd6.1 (by norm_num)) (imul_px (-84155739/10000000000) (84155739/10000000000) pt42.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (2445199573/2500000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (4907742147/5000000000) := sin_encl2 _ (3629/2048) (iadd (2445199573/2500000000) (4907742147/5000000000) (imul_nn (9797960593/10000000000) (9798321993/10000000000) pt42.2 hd6.1 (by norm_num)) (imul_nx (-17162301/10000000000) (17162301/10000000000) pt42.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-838309643/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-151962199/2000000000) := imul_px (-838309643/10000000000) (-151962199/2000000000) hp6 hc6 (by norm_num)
  have hi6 : (3882754367/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (3951454121/10000000000) := imul_nn (3882754367/10000000000) (3951454121/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (17990723819/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (917274963/500000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (22450216569/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (22771864287/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (768911/2097152) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (3122761/8388608) := rpow_mid 7 (by norm_num) rp34 rp35 h1 h2
  have hx7 : (251069/131072) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (253507/131072) := imul_nn (251069/131072) (253507/131072) hT hL7 (by norm_num)
  have hd7 := dtrig _ (1971/1024) (1219/131072) (by norm_num) hx7
  have hc7 : (-1776919593/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-42240233/125000000) := cos_encl2 _ (1971/1024) (isub (-1776919593/5000000000) (-42240233/125000000) (imul_py (-1733301937/5000000000) (-54163343/156250000) pt43.1 hd7.1 (by norm_num)) (imul_px (-5452207/625000000) (5452207/625000000) pt43.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (2336815311/2500000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (4706073671/5000000000) := sin_encl2 _ (1971/1024) (iadd (2336815311/2500000000) (4706073671/5000000000) (imul_nn (1875900293/2000000000) (9379907121/10000000000) pt43.2 hd7.1 (by norm_num)) (imul_nx (-32240221/10000000000) (32240221/10000000000) pt43.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-1322959711/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-619487377/5000000000) := imul_px (-1322959711/10000000000) (-619487377/5000000000) hp7 hc7 (by norm_num)
  have hi7 : (171356487/500000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (1751892963/5000000000) := imul_nn (171356487/500000000) (1751892963/5000000000) hp7 hs7 (by norm_num)
  have hS7 : (4166941027/2500000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (8553262253/5000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (25877346309/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (26275650213/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (2871005/8388608) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (5836059/16777216) := rpow_mid 8 (by norm_num) rp36 rp37 h1 h2
  have hx8 : (2146263/1048576) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (2166825/1048576) := imul_nn (2146263/1048576) (2166825/1048576) hT hL8 (by norm_num)
  have hd8 := dtrig _ (1053/512) (10281/1048576) (by norm_num) hx8
  have hc8 : (-951250511/2000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-4582625449/10000000000) := cos_encl2 _ (1053/512) (isub (-951250511/2000000000) (-4582625449/10000000000) (imul_py (-4669551227/10000000000) (-4669326777/10000000000) pt44.1 hd8.1 (by norm_num)) (imul_px (-5418833/625000000) (5418833/625000000) pt44.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8 : (4398300719/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (8888593819/10000000000) := sin_encl2 _ (1053/512) (iadd (4398300719/5000000000) (8888593819/10000000000) (imul_nn (8842385107/10000000000) (176856203/200000000) pt44.2 hd8.1 (by norm_num)) (imul_nx (-45783669/10000000000) (45783669/10000000000) pt44.1 hd8.2 (by norm_num)) (by norm_num))
  have hr8 : (-1654492053/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-1568405697/10000000000) := imul_px (-1654492053/10000000000) (-1568405697/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (188165059/625000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (3091952679/10000000000) := imul_nn (188165059/625000000) (3091952679/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (3002654411/2000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (15538118809/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (28887987253/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (7341900723/2500000000) := SI_step 7 hI7 hi8 (by norm_num)
  have e1 := imul_py (-1911916963/2500000000) (-7272053651/10000000000) hM hS8 (by norm_num)
  have e2 := imul_nn (7109153113/2500000000) (14592027687/5000000000) hT hI8 (by norm_num)
  have e3 := icmul (-1654492053/1250000000) (-1568405697/1250000000) (((8:ℕ)):ℝ) (by positivity) hr8 (by norm_num)
  have hPR : (472063011/625000000) ≤ PRe 8 σ t ∧ PRe 8 σ t ≤ (9364756147/10000000000) := iadd (472063011/625000000) (9364756147/10000000000) (iadd (103944723/50000000) (21912001723/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (14778689679/10000000000) (15441005567/10000000000) hT hS8 (by norm_num)
  have f2 := imul_py (-14454367049/10000000000) (-559704753/400000000) hM hI8 (by norm_num)
  have f3 := icmul (188165059/78125000) (3091952679/1250000000) (((8:ℕ)):ℝ) (by positivity) hi8 (by norm_num)
  have hPI : (126115221/312500000) ≤ PIm 8 σ t ∧ PIm 8 σ t ≤ (726280633/1250000000) := isub (126115221/312500000) (726280633/1250000000) (isub (3596413563/1250000000) (3736921577/1250000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (472063011/625000000)^2 ≤ PRe 8 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (126115221/312500000)^2 ≤ PIm 8 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 8 σ t (65/128) (33/64) (159/160) (5836059/16777216) (472063011/625000000) (126115221/312500000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp8.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx4 (σ t : ℝ) (h1 : (33/64) ≤ σ) (h2 : σ ≤ (17/32)) (h3 : (39/40) ≤ t) (h4 : t ≤ (63/64)) : ZC σ t := by
  refine ⟨10, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (39/40) ≤ t ∧ t ≤ (63/64) := ⟨h3, h4⟩
  have hM : (-31/64) ≤ σ - 1 ∧ σ - 1 ≤ (-15/32) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11609075/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11735495/16777216) := rpow_mid 2 (by norm_num) rp52 rp53 h1 h2
  have hx2 : (708647/1048576) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (715737/1048576) := imul_nn (708647/1048576) (715737/1048576) hT hL2 (by norm_num)
  have hd2 := dtrig _ (1391/2048) (3545/1048576) (by norm_num) hx2
  have hc2 : (7759478461/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (3900998487/5000000000) := cos_encl2 _ (1391/2048) (isub (7759478461/10000000000) (3900998487/5000000000) (imul_nn (1945178871/2500000000) (7780759951/10000000000) pt0.1 hd2.1 (by norm_num)) (imul_px (-21237023/10000000000) (21237023/10000000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (3127680333/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (1577001643/2500000000) := sin_encl2 _ (1391/2048) (iadd (3127680333/5000000000) (1577001643/2500000000) (imul_nn (6281665669/10000000000) (6281701569/10000000000) pt0.2 hd2.1 (by norm_num)) (imul_px (-26305003/10000000000) (26305003/10000000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (53692083/100000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (1364354737/2500000000) := imul_nn (53692083/100000000) (1364354737/2500000000) hp2 hc2 (by norm_num)
  have hi2 : (865685357/2000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (882477517/2000000000) := imul_nn (865685357/2000000000) (882477517/2000000000) hp2 hs2 (by norm_num)
  have hS2 : (153692083/100000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (3864354737/2500000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (865685357/2000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (882477517/2000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (146241/262144) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4760739/8388608) := rpow_mid 3 (by norm_num) rp54 rp55 h1 h2
  have hx3 : (1122917/1048576) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (1133979/1048576) := imul_nn (1122917/1048576) (1133979/1048576) hT hL3 (by norm_num)
  have hd3 := dtrig _ (551/512) (5531/1048576) (by norm_num) hx3
  have hc3 : (1175129919/2500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (1198359307/2500000000) := cos_encl2 _ (551/512) (isub (1175129919/2500000000) (1198359307/2500000000) (imul_nn (593368179/1250000000) (296688217/625000000) pt3.1 hd3.1 (by norm_num)) (imul_px (-11606439/2500000000) (11606439/2500000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (43881543/50000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (4413254929/5000000000) := sin_encl2 _ (551/512) (iadd (43881543/50000000) (4413254929/5000000000) (imul_nn (8801348007/10000000000) (8801470451/10000000000) pt3.2 hd3.1 (by norm_num)) (imul_px (-25039407/10000000000) (25039407/10000000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (32778201/125000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (108815687/400000000) := imul_nn (32778201/125000000) (108815687/400000000) hp3 hc3 (by norm_num)
  have hi3 : (97919933/200000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (626157369/1250000000) := imul_nn (97919933/200000000) (626157369/1250000000) hp3 hs3 (by norm_num)
  have hS3 : (899573219/500000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (18177811123/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (1844884687/2000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (9421646537/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (2008239/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (2052215/4194304) := rpow_mid 4 (by norm_num) rp56 rp57 h1 h2
  have hx4 : (708411/524288) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (715461/524288) := imul_nn (708411/524288) (715461/524288) hT hL4 (by norm_num)
  have hd4 := dtrig _ (2781/2048) (3525/524288) (by norm_num) hx4
  have hc4 : (1023526959/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (1089267081/5000000000) := cos_encl2 _ (2781/2048) (isub (1023526959/5000000000) (1089267081/5000000000) (imul_nn (1056385081/5000000000) (1056408959/5000000000) pt6.1 hd4.1 (by norm_num)) (imul_px (-16429061/2500000000) (16429061/2500000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (38124319/39062500) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (4894228621/5000000000) := sin_encl2 _ (2781/2048) (iadd (38124319/39062500) (4894228621/5000000000) (imul_nn (9774030993/10000000000) (9774251913/10000000000) pt6.2 hd4.1 (by norm_num)) (imul_px (-14205329/10000000000) (14205329/10000000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (980132463/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (266481667/2500000000) := imul_nn (980132463/10000000000) (266481667/2500000000) hp4 hc4 (by norm_num)
  have hi4 : (4673019059/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (957871379/2000000000) := imul_nn (4673019059/10000000000) (957871379/2000000000) hp4 hs4 (by norm_num)
  have hS4 : (18971596843/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (19243737791/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (6948721247/5000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (1776375429/1250000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (3567483/8388608) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (7316673/16777216) := rpow_mid 5 (by norm_num) rp58 rp59 h1 h2
  have hx5 : (1645247/1048576) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1661249/1048576) := imul_nn (1645247/1048576) (1661249/1048576) hT hL5 (by norm_num)
  have hd5 := dtrig _ (3229/2048) (8001/1048576) (by norm_num) hx5
  have hc5 : (-13494013/1000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (17665921/10000000000) := cos_encl2 _ (3229/2048) (isub (-13494013/1000000000) (17665921/10000000000) (imul_py (-58637959/10000000000) (-46909/8000000) pt9.1 hd5.1 (by norm_num)) (imul_px (-76302171/10000000000) (76302171/10000000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (4999544771/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (2500068877/2500000000) := sin_encl2 _ (3229/2048) (iadd (4999544771/5000000000) (2500068877/2500000000) (imul_nn (9999536971/10000000000) (9999828079/10000000000) pt9.2 hd5.1 (by norm_num)) (imul_nx (-447429/10000000000) (447429/10000000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-5884843/1000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (1540849/2000000000) := imul_px (-5884843/1000000000) (1540849/2000000000) hp5 hc5 (by norm_num)
  have hi5 : (2126191971/5000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (4361197103/10000000000) := imul_nn (2126191971/5000000000) (4361197103/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (18912748413/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (4812860509/2500000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (4537456609/2500000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (3714440107/2000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (6476299/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (3330089/8388608) := rpow_mid 6 (by norm_num) rp60 rp61 h1 h2
  have hx6 : (915913/524288) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (924727/524288) := imul_nn (915913/524288) (924727/524288) hT hL6 (by norm_num)
  have hd6 := dtrig _ (3595/2048) (4407/524288) (by norm_num) hx6
  have hc6 : (-1917914497/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-350518293/2000000000) := cos_encl2 _ (3595/2048) (isub (-1917914497/10000000000) (-350518293/2000000000) (imul_py (-9176427/50000000) (-917610281/5000000000) pt12.1 hd6.1 (by norm_num)) (imul_px (-82629097/10000000000) (82629097/10000000000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (9814369709/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (2461392663/2500000000) := sin_encl2 _ (3595/2048) (iadd (9814369709/10000000000) (2461392663/2500000000) (imul_nn (9829796541/10000000000) (491507191/500000000) pt12.2 hd6.1 (by norm_num)) (imul_nx (-964177/625000000) (964177/625000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-761368987/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-338265489/5000000000) := imul_px (-761368987/10000000000) (-338265489/5000000000) hp6 hc6 (by norm_num)
  have hi6 : (473564809/1250000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (488558807/1250000000) := imul_nn (473564809/1250000000) (488558807/1250000000) hp6 hs6 (by norm_num)
  have hS6 : (9075689713/5000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (9287455529/5000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (5484586227/2500000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (22480670991/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (5967073/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (6151293/16777216) := rpow_mid 7 (by norm_num) rp62 rp63 h1 h2
  have hx7 : (1989143/1048576) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (2008553/1048576) := imul_nn (1989143/1048576) (2008553/1048576) hT hL7 (by norm_num)
  have hd7 := dtrig _ (61/32) (9705/1048576) (by norm_num) hx7
  have hc7 : (-3379371123/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-320443967/1000000000) := cos_encl2 _ (61/32) (isub (-3379371123/10000000000) (-320443967/1000000000) (imul_py (-3291975897/10000000000) (-205739681/625000000) pt15.1 hd7.1 (by norm_num)) (imul_px (-43697613/5000000000) (43697613/5000000000) pt15.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (9411737561/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (2368269793/2500000000) := sin_encl2 _ (61/32) (iadd (9411737561/10000000000) (2368269793/2500000000) (imul_nn (4721103073/5000000000) (9442610587/10000000000) pt15.2 hd7.1 (by norm_num)) (imul_nx (-6093717/2000000000) (6093717/2000000000) pt15.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-1239031669/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-1139707889/10000000000) := imul_px (-1239031669/10000000000) (-1139707889/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (3347428147/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (3473263121/10000000000) := imul_nn (3347428147/10000000000) (3473263121/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (16912347757/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (17435203169/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (5057154611/2000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (811060441/312500000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5558443/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (5742015/16777216) := rpow_mid 8 (by norm_num) rp64 rp65 h1 h2
  have hx8 : (2125745/1048576) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (2146383/1048576) := imul_nn (2125745/1048576) (2146383/1048576) hT hL8 (by norm_num)
  have hd8 := dtrig _ (1043/512) (10319/1048576) (by norm_num) hx8
  have hc8 : (-916772621/2000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-4407840097/10000000000) := cos_encl2 _ (1043/512) (isub (-916772621/2000000000) (-4407840097/10000000000) (imul_py (-2247980227/5000000000) (-1123935687/2500000000) pt18.1 hd8.1 (by norm_num)) (imul_px (-87902651/10000000000) (87902651/10000000000) pt18.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8 : (888764283/1000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (8976564537/10000000000) := sin_encl2 _ (1043/512) (iadd (888764283/1000000000) (8976564537/10000000000) (imul_nn (8931887421/10000000000) (4466159973/5000000000) pt18.2 hd8.1 (by norm_num)) (imul_nx (-44244591/10000000000) (44244591/10000000000) pt18.1 hd8.2 (by norm_num)) (by norm_num))
  have hr8 : (-392207663/2500000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-292071437/2000000000) := imul_px (-392207663/2500000000) (-292071437/2000000000) hp8 hc8 (by norm_num)
  have hi8 : (36806953/125000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (122889443/400000000) := imul_nn (36806953/125000000) (122889443/400000000) hp8 hs8 (by norm_num)
  have hS8 : (3068703421/2000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (499213937/312500000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (5646065859/2000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (29026170187/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (326331/1048576) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (2701835/8388608) := rpow_mid 9 (by norm_num) rp66 rp67 h1 h2
  have hx9 : (1123179/524288) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (1134229/524288) := imul_nn (1123179/524288) (1134229/524288) hT hL9 (by norm_num)
  have hd9 := dtrig _ (4409/2048) (5525/524288) (by norm_num) hx9
  have hc9 : (-5585285443/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-2704460567/5000000000) := cos_encl2 _ (4409/2048) (isub (-5585285443/10000000000) (-2704460567/5000000000) (imul_py (-5497255909/10000000000) (-1374237667/2500000000) pt21.1 hd9.1 (by norm_num)) (imul_px (-44014767/5000000000) (44014767/5000000000) pt21.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9 : (4147529277/5000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (2102845917/2500000000) := sin_encl2 _ (4409/2048) (iadd (4147529277/5000000000) (2102845917/2500000000) (imul_nn (4176494597/5000000000) (2088363257/2500000000) pt21.2 hd9.1 (by norm_num)) (imul_nx (-724133/125000000) (724133/125000000) pt21.1 hd9.2 (by norm_num)) (by norm_num))
  have hr9 : (-449732533/2500000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-1683329241/10000000000) := imul_px (-449732533/2500000000) (-1683329241/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (51630683/200000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (108366827/400000000) := imul_nn (51630683/200000000) (108366827/400000000) hp9 hs9 (by norm_num)
  have hS9 : (13544586973/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (14291516743/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (6162372689/2000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (15867670431/5000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2468537/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (5117939/16777216) := rpow_mid 10 (by norm_num) rp69 rp70 h1 h2
  have hx10 : (1177037/524288) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (1188403/524288) := imul_nn (1177037/524288) (1188403/524288) hT hL10 (by norm_num)
  have hd10 := dtrig _ (1155/512) (5683/524288) (by norm_num) hx10
  have hc10 : (-6411156897/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (-6242908117/10000000000) := cos_encl2 _ (1155/512) (isub (-6411156897/10000000000) (-6242908117/10000000000) (imul_py (-158180459/250000000) (-3163423327/5000000000) pt68.1 hd10.1 (by norm_num)) (imul_px (-83938537/10000000000) (83938537/10000000000) pt68.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10 : (1918688249/2500000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (1953093803/2500000000) := sin_encl2 _ (1155/512) (iadd (1918688249/2500000000) (1953093803/2500000000) (imul_nn (7743336641/10000000000) (7743791567/10000000000) pt68.2 hd10.1 (by norm_num)) (imul_nx (-13716729/2000000000) (13716729/2000000000) pt68.1 hd10.2 (by norm_num)) (by norm_num))
  have hr10 : (-488935559/2500000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (-1837116441/10000000000) := imul_px (-488935559/2500000000) (-1837116441/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (2258469073/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (2383187997/10000000000) := imul_nn (2258469073/10000000000) (2383187997/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (11588844737/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (6227200151/5000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (16535166259/5000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (34118528859/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have e1 := imul_py (-6032600147/10000000000) (-543227097/1000000000) hM hS10 (by norm_num)
  have e2 := imul_nn (6448714841/2000000000) (16792713423/5000000000) hT hI10 (by norm_num)
  have e3 := icmul (-488935559/250000000) (-1837116441/1000000000) (((10:ℕ)):ℝ) (by positivity) hr10 (by norm_num)
  have hPR : (3326775849/5000000000) ≤ PRe 10 σ t ∧ PRe 10 σ t ≤ (4890995733/5000000000) := iadd (3326775849/5000000000) (4890995733/5000000000) (iadd (13105487029/5000000000) (7038288969/2500000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (5649561809/5000000000) (6129900149/5000000000) hT hS10 (by norm_num)
  have f2 := imul_py (-16526162417/10000000000) (-15501718367/10000000000) hM hI10 (by norm_num)
  have f3 := icmul (2258469073/1000000000) (2383187997/1000000000) (((10:ℕ)):ℝ) (by positivity) hi10 (by norm_num)
  have hPI : (593792403/2000000000) ≤ PIm 10 σ t ∧ PIm 10 σ t ≤ (1240254397/2000000000) := isub (593792403/2000000000) (1240254397/2000000000) (isub (5360168397/2000000000) (5757192543/2000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (3326775849/5000000000)^2 ≤ PRe 10 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (593792403/2000000000)^2 ≤ PIm 10 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 10 σ t (33/64) (17/32) (63/64) (5117939/16777216) (3326775849/5000000000) (593792403/2000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp10.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx5 (σ t : ℝ) (h1 : (33/64) ≤ σ) (h2 : σ ≤ (67/128)) (h3 : (63/64) ≤ t) (h4 : t ≤ (159/160)) : ZC σ t := by
  refine ⟨7, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (63/64) ≤ t ∧ t ≤ (159/160) := ⟨h3, h4⟩
  have hM : (-31/64) ≤ σ - 1 ∧ σ - 1 ≤ (-61/128) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11672111/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11735495/16777216) := rpow_mid 2 (by norm_num) rp71 rp72 h1 h2
  have hx2 : (715421/1048576) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (722275/1048576) := imul_nn (715421/1048576) (722275/1048576) hT hL2 (by norm_num)
  have hd2 := dtrig _ (351/512) (3427/1048576) (by norm_num) hx2
  have hc2 : (3859998459/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (3880710253/5000000000) := cos_encl2 _ (351/512) (isub (3859998459/5000000000) (3880710253/5000000000) (imul_nn (7740688041/10000000000) (7740729383/10000000000) pt38.1 hd2.1 (by norm_num)) (imul_px (-20691123/10000000000) (20691123/10000000000) pt38.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (1261126377/2000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (127125257/200000000) := sin_encl2 _ (351/512) (iadd (1261126377/2000000000) (127125257/200000000) (imul_nn (6330930461/10000000000) (3165482137/5000000000) pt38.2 hd2.1 (by norm_num)) (imul_px (-1581161/625000000) (1581161/625000000) pt38.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (2685447363/5000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (2714518057/5000000000) := imul_nn (2685447363/5000000000) (2714518057/5000000000) hp2 hc2 (by norm_num)
  have hi2 : (2193451979/5000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (444614237/1000000000) := imul_nn (2193451979/5000000000) (444614237/1000000000) hp2 hs2 (by norm_num)
  have hS2 : (7685447363/5000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (7714518057/5000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (2193451979/5000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (444614237/1000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9440101/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4760739/8388608) := rpow_mid 3 (by norm_num) rp73 rp74 h1 h2
  have hx3 : (1133621/1048576) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (1144779/1048576) := imul_nn (1133621/1048576) (1144779/1048576) hT hL3 (by norm_num)
  have hd3 := dtrig _ (2225/2048) (5579/1048576) (by norm_num) hx3
  have hc3 : (4609362967/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (940719843/2000000000) := cos_encl2 _ (2225/2048) (isub (4609362967/10000000000) (940719843/2000000000) (imul_nn (582056017/1250000000) (2328257023/5000000000) pt39.1 hd3.1 (by norm_num)) (imul_px (-47085169/10000000000) (47085169/10000000000) pt39.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (1764956367/2000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (110930719/125000000) := sin_encl2 _ (2225/2048) (iadd (1764956367/2000000000) (110930719/125000000) (imul_nn (8849557047/10000000000) (2212420577/2500000000) pt39.2 hd3.1 (by norm_num)) (imul_px (-6193803/2500000000) (6193803/2500000000) pt39.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (2593568083/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (1334703459/5000000000) := imul_nn (2593568083/10000000000) (1334703459/5000000000) hp3 hc3 (by norm_num)
  have hi3 : (2482737059/5000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (314779401/625000000) := imul_nn (2482737059/5000000000) (314779401/625000000) hp3 hs3 (by norm_num)
  have hS3 : (17964462809/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (2262305379/1250000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (2338094519/2500000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (4741306393/5000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (8120429/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (2052215/4194304) := rpow_mid 4 (by norm_num) rp75 rp76 h1 h2
  have hx4 : (715421/524288) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (722275/524288) := imul_nn (715421/524288) (722275/524288) hT hL4 (by norm_num)
  have hd4 := dtrig _ (351/256) (3427/524288) (by norm_num) hx4
  have hc4 : (1919670141/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (511961007/2500000000) := cos_encl2 _ (351/256) (isub (1919670141/10000000000) (511961007/2500000000) (imul_nn (991867947/5000000000) (79351131/400000000) pt40.1 hd4.1 (by norm_num)) (imul_px (-64065753/10000000000) (64065753/10000000000) pt40.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (1957615983/2000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (9814223169/10000000000) := sin_encl2 _ (351/256) (iadd (1957615983/2000000000) (9814223169/10000000000) (imul_nn (196020937/200000000) (4900628117/5000000000) pt40.2 hd4.1 (by norm_num)) (imul_px (-2593387/2000000000) (2593387/2000000000) pt40.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (232287423/2500000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (1001981791/10000000000) := imul_nn (232287423/2500000000) (1001981791/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (4737580299/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (4801963807/10000000000) := imul_nn (4737580299/10000000000) (4801963807/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (18893612501/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (19100424823/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (112719667/80000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (14284576593/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (3612623/8388608) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (7316673/16777216) := rpow_mid 5 (by norm_num) rp77 rp78 h1 h2
  have hx5 : (1661169/1048576) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1677071/1048576) := imul_nn (1661169/1048576) (1677071/1048576) hT hL5 (by norm_num)
  have hd5 := dtrig _ (815/512) (7951/1048576) (by norm_num) hx5
  have hc5 : (-71449993/2500000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-33543521/2500000000) := cos_encl2 _ (815/512) (isub (-71449993/2500000000) (-33543521/2500000000) (imul_py (-209990047/10000000000) (-209984009/10000000000) pt41.1 hd5.1 (by norm_num)) (imul_px (-3032397/400000000) (3032397/400000000) pt41.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (9995915259/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (9999387251/10000000000) := sin_encl2 _ (815/512) (iadd (9995915259/10000000000) (9999387251/10000000000) (imul_nn (1249688443/1250000000) (4998897483/5000000000) pt41.2 hd5.1 (by norm_num)) (imul_nx (-318457/2000000000) (318457/2000000000) pt41.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-7789973/625000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-14445793/2500000000) := imul_px (-7789973/625000000) (-14445793/2500000000) hp5 hc5 (by norm_num)
  have hi5 : (860964617/2000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (4360809727/10000000000) := imul_nn (860964617/2000000000) (4360809727/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (18768972933/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (19042641651/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (919739073/500000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (233067329/125000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (820949/2097152) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (3330089/8388608) := rpow_mid 6 (by norm_num) rp79 rp80 h1 h2
  have hx6 : (924521/524288) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (933527/524288) := imul_nn (924521/524288) (933527/524288) hT hL6 (by norm_num)
  have hd6 := dtrig _ (3629/2048) (4503/524288) (by norm_num) hx6
  have hc6 : (-1041188241/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-1913991301/10000000000) := cos_encl2 _ (3629/2048) (isub (-1041188241/5000000000) (-1913991301/10000000000) (imul_py (-1998220743/10000000000) (-12488419/62500000) pt42.1 hd6.1 (by norm_num)) (imul_px (-84155739/10000000000) (84155739/10000000000) pt42.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (2445199573/2500000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (4907742147/5000000000) := sin_encl2 _ (3629/2048) (iadd (2445199573/2500000000) (4907742147/5000000000) (imul_nn (9797960593/10000000000) (9798321993/10000000000) pt42.2 hd6.1 (by norm_num)) (imul_nx (-17162301/10000000000) (17162301/10000000000) pt42.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-413328351/5000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-374624549/5000000000) := imul_px (-413328351/5000000000) (-374624549/5000000000) hp6 hc6 (by norm_num)
  have hi6 : (3828781403/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (3896526847/10000000000) := imul_nn (3828781403/10000000000) (3896526847/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (17942316231/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (18293392553/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (22223562863/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (22541913167/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (378655/1048576) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (6151293/16777216) := rpow_mid 7 (by norm_num) rp81 rp82 h1 h2
  have hx7 : (251069/131072) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (253507/131072) := imul_nn (251069/131072) (253507/131072) hT hL7 (by norm_num)
  have hd7 := dtrig _ (1971/1024) (1219/131072) (by norm_num) hx7
  have hc7 : (-1776919593/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-42240233/125000000) := cos_encl2 _ (1971/1024) (isub (-1776919593/5000000000) (-42240233/125000000) (imul_py (-1733301937/5000000000) (-54163343/156250000) pt43.1 hd7.1 (by norm_num)) (imul_px (-5452207/625000000) (5452207/625000000) pt43.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (2336815311/2500000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (4706073671/5000000000) := sin_encl2 _ (1971/1024) (iadd (2336815311/2500000000) (4706073671/5000000000) (imul_nn (1875900293/2000000000) (9379907121/10000000000) pt43.2 hd7.1 (by norm_num)) (imul_nx (-32240221/10000000000) (32240221/10000000000) pt43.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-1302999623/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-1220281633/10000000000) := imul_px (-1302999623/10000000000) (-1220281633/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (1687711337/5000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (862730683/2500000000) := imul_nn (1687711337/5000000000) (862730683/2500000000) hp7 hs7 (by norm_num)
  have hS7 : (129994661/78125000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (426827773/250000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (25598985537/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (25992835899/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have e1 := imul_py (-4134894051/5000000000) (-7929674321/10000000000) hM hS7 (by norm_num)
  have e2 := imul_nn (25199001387/10000000000) (1033215227/400000000) hT hI7 (by norm_num)
  have e3 := icmul (-9120997361/10000000000) (-8541971431/10000000000) (((7:ℕ)):ℝ) (by positivity) hr7 (by norm_num)
  have hPR : (1952053981/2500000000) ≤ PRe 7 σ t ∧ PRe 7 σ t ≤ (9358734923/10000000000) := iadd (1952053981/2500000000) (9358734923/10000000000) (iadd (3385842657/2000000000) (8950353177/5000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (8189663643/5000000000) (16966403977/10000000000) hT hS7 (by norm_num)
  have f2 := imul_py (-12590279889/10000000000) (-95308723/78125000) hM hI7 (by norm_num)
  have f3 := icmul (11813979359/5000000000) (6039114781/2500000000) (((7:ℕ)):ℝ) (by positivity) hi7 (by norm_num)
  have hPI : (2211192353/5000000000) ≤ PIm 7 σ t ∧ PIm 7 σ t ≤ (1482181287/2500000000) := isub (2211192353/5000000000) (1482181287/2500000000) (isub (2857884383/1000000000) (14778341933/5000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (1952053981/2500000000)^2 ≤ PRe 7 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (2211192353/5000000000)^2 ≤ PIm 7 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 7 σ t (33/64) (67/128) (159/160) (6151293/16777216) (1952053981/2500000000) (2211192353/5000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp7.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx6 (σ t : ℝ) (h1 : (67/128) ≤ σ) (h2 : σ ≤ (17/32)) (h3 : (63/64) ≤ t) (h4 : t ≤ (159/160)) : ZC σ t := by
  refine ⟨6, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (63/64) ≤ t ∧ t ≤ (159/160) := ⟨h3, h4⟩
  have hM : (-61/128) ≤ σ - 1 ∧ σ - 1 ≤ (-15/32) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11609075/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (2918029/4194304) := rpow_mid 2 (by norm_num) rp83 rp84 h1 h2
  have hx2 : (715421/1048576) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (722275/1048576) := imul_nn (715421/1048576) (722275/1048576) hT hL2 (by norm_num)
  have hd2 := dtrig _ (351/512) (3427/1048576) (by norm_num) hx2
  have hc2 : (3859998459/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (3880710253/5000000000) := cos_encl2 _ (351/512) (isub (3859998459/5000000000) (3880710253/5000000000) (imul_nn (7740688041/10000000000) (7740729383/10000000000) pt38.1 hd2.1 (by norm_num)) (imul_px (-20691123/10000000000) (20691123/10000000000) pt38.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (1261126377/2000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (127125257/200000000) := sin_encl2 _ (351/512) (iadd (1261126377/2000000000) (127125257/200000000) (imul_nn (6330930461/10000000000) (3165482137/5000000000) pt38.2 hd2.1 (by norm_num)) (imul_px (-1581161/625000000) (1581161/625000000) pt38.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (2670944429/5000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (5399715929/10000000000) := imul_nn (2670944429/5000000000) (5399715929/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (1090803049/2500000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (176885217/400000000) := imul_nn (1090803049/2500000000) (176885217/400000000) hp2 hs2 (by norm_num)
  have hS2 : (7670944429/5000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (15399715929/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (1090803049/2500000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (176885217/400000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (146241/262144) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4720053/8388608) := rpow_mid 3 (by norm_num) rp85 rp86 h1 h2
  have hx3 : (1133621/1048576) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (1144779/1048576) := imul_nn (1133621/1048576) (1144779/1048576) hT hL3 (by norm_num)
  have hd3 := dtrig _ (2225/2048) (5579/1048576) (by norm_num) hx3
  have hc3 : (4609362967/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (940719843/2000000000) := cos_encl2 _ (2225/2048) (isub (4609362967/10000000000) (940719843/2000000000) (imul_nn (582056017/1250000000) (2328257023/5000000000) pt39.1 hd3.1 (by norm_num)) (imul_px (-47085169/10000000000) (47085169/10000000000) pt39.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (1764956367/2000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (110930719/125000000) := sin_encl2 _ (2225/2048) (iadd (1764956367/2000000000) (110930719/125000000) (imul_nn (8849557047/10000000000) (2212420577/2500000000) pt39.2 hd3.1 (by norm_num)) (imul_px (-6193803/2500000000) (6193803/2500000000) pt39.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (2571402929/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (16541211/62500000) := imul_nn (2571402929/10000000000) (16541211/62500000) hp3 hc3 (by norm_num)
  have hi3 : (2461519089/5000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (4993427973/10000000000) := imul_nn (2461519089/5000000000) (4993427973/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (17913291787/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (18046309689/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (4643125187/5000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (4707779199/5000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (2008239/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (4060217/8388608) := rpow_mid 4 (by norm_num) rp87 rp88 h1 h2
  have hx4 : (715421/524288) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (722275/524288) := imul_nn (715421/524288) (722275/524288) hT hL4 (by norm_num)
  have hd4 := dtrig _ (351/256) (3427/524288) (by norm_num) hx4
  have hc4 : (1919670141/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (511961007/2500000000) := cos_encl2 _ (351/256) (isub (1919670141/10000000000) (511961007/2500000000) (imul_nn (991867947/5000000000) (79351131/400000000) pt40.1 hd4.1 (by norm_num)) (imul_px (-64065753/10000000000) (64065753/10000000000) pt40.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (1957615983/2000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (9814223169/10000000000) := sin_encl2 _ (351/256) (iadd (1957615983/2000000000) (9814223169/10000000000) (imul_nn (196020937/200000000) (4900628117/5000000000) pt40.2 hd4.1 (by norm_num)) (imul_px (-2593387/2000000000) (2593387/2000000000) pt40.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (919140921/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (123898553/1250000000) := imul_nn (919140921/10000000000) (123898553/1250000000) hp4 hc4 (by norm_num)
  have hi4 : (1171636809/2500000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (4750236959/10000000000) := imul_nn (1171636809/2500000000) (4750236959/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (4708108177/2500000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (19037498113/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (1397279761/1000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (14165795357/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (3567483/8388608) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (7225251/16777216) := rpow_mid 5 (by norm_num) rp89 rp90 h1 h2
  have hx5 : (1661169/1048576) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1677071/1048576) := imul_nn (1661169/1048576) (1677071/1048576) hT hL5 (by norm_num)
  have hd5 := dtrig _ (815/512) (7951/1048576) (by norm_num) hx5
  have hc5 : (-71449993/2500000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-33543521/2500000000) := cos_encl2 _ (815/512) (isub (-71449993/2500000000) (-33543521/2500000000) (imul_py (-209990047/10000000000) (-209984009/10000000000) pt41.1 hd5.1 (by norm_num)) (imul_px (-3032397/400000000) (3032397/400000000) pt41.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (9995915259/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (9999387251/10000000000) := sin_encl2 _ (815/512) (iadd (9995915259/10000000000) (9999387251/10000000000) (imul_nn (1249688443/1250000000) (4998897483/5000000000) pt41.2 hd5.1 (by norm_num)) (imul_nx (-318457/2000000000) (318457/2000000000) pt41.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-123082193/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-57061167/10000000000) := imul_px (-123082193/10000000000) (-57061167/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (531379249/1250000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (1076580327/2500000000) := imul_nn (531379249/1250000000) (1076580327/2500000000) hp5 hs5 (by norm_num)
  have hS5 : (3741870103/2000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (9490218473/5000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (9111915801/5000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (3694423333/2000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (6476299/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6567597/16777216) := rpow_mid 6 (by norm_num) rp91 rp92 h1 h2
  have hx6 : (924521/524288) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (933527/524288) := imul_nn (924521/524288) (933527/524288) hT hL6 (by norm_num)
  have hd6 := dtrig _ (3629/2048) (4503/524288) (by norm_num) hx6
  have hc6 : (-1041188241/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-1913991301/10000000000) := cos_encl2 _ (3629/2048) (isub (-1041188241/5000000000) (-1913991301/10000000000) (imul_py (-1998220743/10000000000) (-12488419/62500000) pt42.1 hd6.1 (by norm_num)) (imul_px (-84155739/10000000000) (84155739/10000000000) pt42.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (2445199573/2500000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (4907742147/5000000000) := sin_encl2 _ (3629/2048) (iadd (2445199573/2500000000) (4907742147/5000000000) (imul_nn (9797960593/10000000000) (9798321993/10000000000) pt42.2 hd6.1 (by norm_num)) (imul_nx (-17162301/10000000000) (17162301/10000000000) pt42.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-203791403/2500000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-738834139/10000000000) := imul_px (-203791403/2500000000) (-738834139/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (3775559317/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (960590619/2500000000) := imul_nn (3775559317/10000000000) (960590619/2500000000) hp6 hs6 (by norm_num)
  have hS6 : (17894184903/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (18241602807/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (21999390919/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (22314479141/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have e1 := imul_py (-4346631919/5000000000) (-8387899173/10000000000) hM hS6 (by norm_num)
  have e2 := imul_nn (4331130087/2000000000) (22175013647/10000000000) hT hI6 (by norm_num)
  have e3 := icmul (-611374209/1250000000) (-2216502417/5000000000) (((6:ℕ)):ℝ) (by positivity) hr6 (by norm_num)
  have hPR : (322855717/400000000) ≤ PRe 6 σ t ∧ PRe 6 σ t ≤ (233852741/250000000) := iadd (322855717/400000000) (233852741/250000000) (iadd (12962386597/10000000000) (6893557237/5000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (17614588263/10000000000) (1812759279/1000000000) hT hS6 (by norm_num)
  have f2 := imul_py (-5317121983/5000000000) (-10312214493/10000000000) hM hI6 (by norm_num)
  have f3 := icmul (11326677951/5000000000) (2881771857/1250000000) (((6:ℕ)):ℝ) (by positivity) hi6 (by norm_num)
  have hPI : (48726279/100000000) ≤ PIm 6 σ t ∧ PIm 6 σ t ≤ (3054240427/5000000000) := isub (48726279/100000000) (3054240427/5000000000) (isub (6981700689/2500000000) (7190459189/2500000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (322855717/400000000)^2 ≤ PRe 6 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (48726279/100000000)^2 ≤ PIm 6 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 6 σ t (67/128) (17/32) (159/160) (6567597/16777216) (322855717/400000000) (48726279/100000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp6.2 hdR hdI (by norm_num)

theorem cover (σ t : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (17/32)) (h3 : (39/40) ≤ t) (h4 : t ≤ (159/160)) : ZC σ t := by
  rcases le_total σ (33/64) with g1 | g1
  · 
    rcases le_total t (63/64) with g2 | g2
    · 
      rcases le_total σ (65/128) with g3 | g3
      · 
        exact bx0 σ t h1 g3 h3 g2
      · 
        exact bx1 σ t g3 g1 h3 g2
    · 
      rcases le_total σ (65/128) with g4 | g4
      · 
        exact bx2 σ t h1 g4 g2 h4
      · 
        exact bx3 σ t g4 g1 g2 h4
  · 
    rcases le_total t (63/64) with g5 | g5
    · 
      exact bx4 σ t g1 h2 h3 g5
    · 
      rcases le_total σ (67/128) with g6 | g6
      · 
        exact bx5 σ t g1 g6 g5 h4
      · 
        exact bx6 σ t g6 h2 g5 h4

theorem zeta_ne_zero_rect (s : ℂ) : (1/2) ≤ s.re → s.re ≤ (17/32) → (39/40) ≤ |s.im| → |s.im| ≤ (159/160) → riemannZeta s ≠ 0 := by
  intro h1 h2 h0 h3
  exact zeta_of_ZC s (by linarith) (by linarith) (cover s.re |s.im| h1 h2 h0 h3)

end RB_T120_c24
end EM

#print axioms EM.RB_T120_c24.zeta_ne_zero_rect
