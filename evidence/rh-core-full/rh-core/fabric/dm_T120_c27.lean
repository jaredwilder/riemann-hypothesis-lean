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

namespace RB_T120_c27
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

theorem pt0 : ((155615199/200000000) ≤ Real.cos (1391/2048) ∧ Real.cos (1391/2048) ≤ (7780759951/10000000000)) ∧ ((98151587/156250000) ≤ Real.sin (1391/2048) ∧ Real.sin (1391/2048) ≤ (6281701569/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp1 : (5742011/8388608) ≤ (((2:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 2 (by norm_num) (35/64) 35 64 (5742011/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp2 : (((2:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (1451135/2097152) :=
  rpow_hi 2 (by norm_num) (17/32) 34 64 (1451135/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt3 : ((4747011471/10000000000) ≤ Real.cos (551/512) ∧ Real.cos (551/512) ≤ (296688217/625000000)) ∧ ((176029409/200000000) ≤ Real.sin (551/512) ∧ Real.sin (551/512) ≤ (8801470451/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp4 : (9200133/16777216) ≤ (((3:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 3 (by norm_num) (35/64) 35 64 (9200133/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp5 : (((3:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (9359429/16777216) :=
  rpow_hi 3 (by norm_num) (17/32) 34 64 (9359429/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt6 : ((2112817917/10000000000) ≤ Real.cos (2781/2048) ∧ Real.cos (2781/2048) ≤ (1056408959/5000000000)) ∧ ((1221781489/1250000000) ≤ Real.sin (2781/2048) ∧ Real.sin (2781/2048) ≤ (9774251913/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp7 : (3930413/8388608) ≤ (((4:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 4 (by norm_num) (35/64) 35 64 (3930413/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp8 : (((4:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (8032961/16777216) :=
  rpow_hi 4 (by norm_num) (17/32) 34 64 (8032961/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt9 : ((-58637959/10000000000) ≤ Real.cos (3229/2048) ∧ Real.cos (3229/2048) ≤ (-29318979/5000000000)) ∧ ((4999914039/5000000000) ≤ Real.sin (3229/2048) ∧ Real.sin (3229/2048) ≤ (9999828079/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp10 : (6957777/16777216) ≤ (((5:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 5 (by norm_num) (35/64) 35 64 (6957777/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp11 : (((5:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (7134971/16777216) :=
  rpow_hi 5 (by norm_num) (17/32) 34 64 (7134971/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt12 : ((-9176427/50000000) ≤ Real.cos (3595/2048) ∧ Real.cos (3595/2048) ≤ (-1835285399/10000000000)) ∧ ((9830143819/10000000000) ≤ Real.sin (3595/2048) ∧ Real.sin (3595/2048) ≤ (491507191/500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp13 : (6297501/16777216) ≤ (((6:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 6 (by norm_num) (35/64) 35 64 (6297501/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp14 : (((6:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (404769/1048576) :=
  rpow_hi 6 (by norm_num) (17/32) 34 64 (404769/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt15 : ((3870364691/5000000000) ≤ Real.cos (351/512) ∧ Real.cos (351/512) ≤ (7740729383/10000000000)) ∧ ((6330964273/10000000000) ≤ Real.sin (351/512) ∧ Real.sin (351/512) ≤ (3165482137/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt16 : ((931302809/2000000000) ≤ Real.cos (2225/2048) ∧ Real.cos (2225/2048) ≤ (2328257023/5000000000)) ∧ ((8849682307/10000000000) ≤ Real.sin (2225/2048) ∧ Real.sin (2225/2048) ≤ (2212420577/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt17 : ((991889137/5000000000) ≤ Real.cos (351/256) ∧ Real.cos (351/256) ≤ (79351131/400000000)) ∧ ((9801256233/10000000000) ≤ Real.sin (351/256) ∧ Real.sin (351/256) ≤ (4900628117/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt18 : ((-209990047/10000000000) ≤ Real.cos (815/512) ∧ Real.cos (815/512) ≤ (-104995023/5000000000)) ∧ ((1999558993/2000000000) ≤ Real.sin (815/512) ∧ Real.sin (815/512) ≤ (4998897483/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt19 : ((-1998220743/10000000000) ≤ Real.cos (3629/2048) ∧ Real.cos (3629/2048) ≤ (-999110371/5000000000)) ∧ ((1224790249/1250000000) ≤ Real.sin (3629/2048) ∧ Real.sin (3629/2048) ≤ (9798321993/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt20 : ((3881161581/5000000000) ≤ Real.cos (1397/2048) ∧ Real.cos (1397/2048) ≤ (7762323163/10000000000)) ∧ ((1576117443/2500000000) ≤ Real.sin (1397/2048) ∧ Real.sin (1397/2048) ≤ (6304469773/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp21 : (2840079/4194304) ≤ (((2:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 2 (by norm_num) (9/16) 36 64 (2840079/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp22 : (((2:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (11484027/16777216) :=
  rpow_hi 2 (by norm_num) (35/64) 35 64 (11484027/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt23 : ((4699669703/10000000000) ≤ Real.cos (2215/2048) ∧ Real.cos (2215/2048) ≤ (587458713/1250000000)) ∧ ((551677501/625000000) ≤ Real.sin (2215/2048) ∧ Real.sin (2215/2048) ≤ (8826840017/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp24 : (9043553/16777216) ≤ (((3:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 3 (by norm_num) (9/16) 36 64 (9043553/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp25 : (((3:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (4600069/8388608) :=
  rpow_hi 3 (by norm_num) (35/64) 35 64 (4600069/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt26 : ((15984007/78125000) ≤ Real.cos (2795/2048) ∧ Real.cos (2795/2048) ≤ (2045952897/10000000000)) ∧ ((2447116629/2500000000) ≤ Real.sin (2795/2048) ∧ Real.sin (2795/2048) ≤ (9788466517/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp27 : (7692385/16777216) ≤ (((4:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 4 (by norm_num) (9/16) 36 64 (7692385/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp28 : (((4:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (7860831/16777216) :=
  rpow_hi 4 (by norm_num) (35/64) 35 64 (7860831/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt29 : ((-17094879/1250000000) ≤ Real.cos (3245/2048) ∧ Real.cos (3245/2048) ≤ (-136759031/10000000000)) ∧ ((2499766201/2500000000) ≤ Real.sin (3245/2048) ∧ Real.sin (3245/2048) ≤ (1999812961/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp30 : (1696247/4194304) ≤ (((5:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 5 (by norm_num) (9/16) 36 64 (1696247/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp31 : (((5:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (3478891/8388608) :=
  rpow_hi 5 (by norm_num) (35/64) 35 64 (3478891/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt32 : ((-479204777/2500000000) ≤ Real.cos (903/512) ∧ Real.cos (903/512) ≤ (-1916819107/10000000000)) ∧ ((981457103/1000000000) ≤ Real.sin (903/512) ∧ Real.sin (903/512) ≤ (9814571031/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp33 : (765455/2097152) ≤ (((6:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 6 (by norm_num) (9/16) 36 64 (765455/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp34 : (((6:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (3148753/8388608) :=
  rpow_hi 6 (by norm_num) (35/64) 35 64 (3148753/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt35 : ((192509673/250000000) ≤ Real.cos (1417/2048) ∧ Real.cos (1417/2048) ≤ (7700386921/10000000000)) ∧ ((3189985943/5000000000) ≤ Real.sin (1417/2048) ∧ Real.sin (1417/2048) ≤ (6379971887/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt36 : ((182621081/400000000) ≤ Real.cos (1123/1024) ∧ Real.cos (1123/1024) ≤ (2282763513/5000000000)) ∧ ((4448481847/5000000000) ≤ Real.sin (1123/1024) ∧ Real.sin (1123/1024) ≤ (1779392739/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt37 : ((927196921/5000000000) ≤ Real.cos (2835/2048) ∧ Real.cos (2835/2048) ≤ (1854393843/10000000000)) ∧ ((9826557051/10000000000) ≤ Real.sin (2835/2048) ∧ Real.sin (2835/2048) ≤ (2456639263/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt38 : ((-180647011/5000000000) ≤ Real.cos (3291/2048) ∧ Real.cos (3291/2048) ≤ (-361294021/10000000000)) ∧ ((12491839/12500000) ≤ Real.sin (3291/2048) ∧ Real.sin (3291/2048) ≤ (9993471201/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt39 : ((-541343147/2500000000) ≤ Real.cos (229/128) ∧ Real.cos (229/128) ≤ (-2165372587/10000000000)) ∧ ((4881371773/5000000000) ≤ Real.sin (229/128) ∧ Real.sin (229/128) ≤ (9762743547/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt40 : ((-3635490143/10000000000) ≤ Real.cos (3979/2048) ∧ Real.cos (3979/2048) ≤ (-1817745071/5000000000)) ∧ ((9315750717/10000000000) ≤ Real.sin (3979/2048) ∧ Real.sin (3979/2048) ≤ (4657875359/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp41 : (723547/2097152) ≤ (((7:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 7 (by norm_num) (35/64) 35 64 (723547/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp42 : (((7:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (2983539/8388608) :=
  rpow_hi 7 (by norm_num) (17/32) 34 64 (2983539/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt43 : ((7656594251/10000000000) ≤ Real.cos (1431/2048) ∧ Real.cos (1431/2048) ≤ (1914148563/2500000000)) ∧ ((1608115443/2500000000) ≤ Real.sin (1431/2048) ∧ Real.sin (1431/2048) ≤ (6432461773/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt44 : ((893938519/2000000000) ≤ Real.cos (567/512) ∧ Real.cos (567/512) ≤ (1117423149/2500000000)) ∧ ((2236373293/2500000000) ≤ Real.sin (567/512) ∧ Real.sin (567/512) ≤ (8945493173/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt45 : ((345899309/2000000000) ≤ Real.cos (2861/2048) ∧ Real.cos (2861/2048) ≤ (864748273/5000000000)) ∧ ((492465333/500000000) ≤ Real.sin (2861/2048) ∧ Real.sin (2861/2048) ≤ (9849306661/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt46 : ((-25625761/500000000) ≤ Real.cos (1661/1024) ∧ Real.cos (1661/1024) ≤ (-512515219/10000000000)) ∧ ((9986857771/10000000000) ≤ Real.sin (1661/1024) ∧ Real.sin (1661/1024) ≤ (2496714443/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt47 : ((-1163571773/5000000000) ≤ Real.cos (1849/1024) ∧ Real.cos (1849/1024) ≤ (-465428709/2000000000)) ∧ ((303920353/312500000) ≤ Real.sin (1849/1024) ∧ Real.sin (1849/1024) ≤ (9725451297/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt48 : ((-1901594919/5000000000) ≤ Real.cos (251/128) ∧ Real.cos (251/128) ≤ (-3803189837/10000000000)) ∧ ((4624276891/5000000000) ≤ Real.sin (251/128) ∧ Real.sin (251/128) ≤ (9248553783/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt49 : ((-626415441/1250000000) ≤ Real.cos (1073/512) ∧ Real.cos (1073/512) ≤ (-5011323527/10000000000)) ∧ ((4326853259/5000000000) ≤ Real.sin (1073/512) ∧ Real.sin (1073/512) ≤ (8653706519/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp50 : (672593/2097152) ≤ (((8:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 8 (by norm_num) (35/64) 35 64 (672593/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp51 : (((8:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (347403/1048576) :=
  rpow_hi 8 (by norm_num) (17/32) 34 64 (347403/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt52 : ((3839267719/5000000000) ≤ Real.cos (89/128) ∧ Real.cos (89/128) ≤ (7678535439/10000000000)) ∧ ((25625017/40000000) ≤ Real.sin (89/128) ∧ Real.sin (89/128) ≤ (6406254251/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt53 : ((180706999/400000000) ≤ Real.cos (2257/2048) ∧ Real.cos (2257/2048) ≤ (141177343/312500000)) ∧ ((8921357117/10000000000) ≤ Real.sin (2257/2048) ∧ Real.sin (2257/2048) ≤ (4460678559/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt54 : ((358396259/2000000000) ≤ Real.cos (89/64) ∧ Real.cos (89/64) ≤ (111998831/625000000)) ∧ ((9838130057/10000000000) ≤ Real.sin (89/64) ∧ Real.sin (89/64) ≤ (4919065029/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt55 : ((-217239023/5000000000) ≤ Real.cos (1653/1024) ∧ Real.cos (1653/1024) ≤ (-86895609/2000000000)) ∧ ((4995278491/5000000000) ≤ Real.sin (1653/1024) ∧ Real.sin (1653/1024) ≤ (9990556983/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt56 : ((-70197983/312500000) ≤ Real.cos (3681/2048) ∧ Real.cos (3681/2048) ≤ (-449267091/2000000000)) ∧ ((9744433129/10000000000) ≤ Real.sin (3681/2048) ∧ Real.sin (3681/2048) ≤ (974443313/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt57 : ((-1860878937/5000000000) ≤ Real.cos (1999/1024) ∧ Real.cos (1999/1024) ≤ (-3721757873/10000000000)) ∧ ((2320405653/2500000000) ≤ Real.sin (1999/1024) ∧ Real.sin (1999/1024) ≤ (9281622613/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp58 : (2807515/8388608) ≤ (((7:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 7 (by norm_num) (9/16) 36 64 (2807515/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp59 : (((7:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (5788381/16777216) :=
  rpow_hi 7 (by norm_num) (35/64) 35 64 (5788381/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt60 : ((-2463288531/5000000000) ≤ Real.cos (267/128) ∧ Real.cos (267/128) ≤ (-4926577061/10000000000)) ∧ ((8702231809/10000000000) ≤ Real.sin (267/128) ∧ Real.sin (267/128) ≤ (870223181/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp61 : (5208727/16777216) ≤ (((8:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 8 (by norm_num) (9/16) 36 64 (5208727/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp62 : (((8:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (5380749/16777216) :=
  rpow_hi 8 (by norm_num) (35/64) 35 64 (5380749/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx0 (σ t : ℝ) (h1 : (17/32) ≤ σ) (h2 : σ ≤ (35/64)) (h3 : (39/40) ≤ t) (h4 : t ≤ (63/64)) : ZC σ t := by
  refine ⟨6, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (39/40) ≤ t ∧ t ≤ (63/64) := ⟨h3, h4⟩
  have hM : (-15/32) ≤ σ - 1 ∧ σ - 1 ≤ (-29/64) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (5742011/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (1451135/2097152) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2 : (708647/1048576) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (715737/1048576) := imul_nn (708647/1048576) (715737/1048576) hT hL2 (by norm_num)
  have hd2 := dtrig _ (1391/2048) (3545/1048576) (by norm_num) hx2
  have hc2 : (7759478461/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (3900998487/5000000000) := cos_encl2 _ (1391/2048) (isub (7759478461/10000000000) (3900998487/5000000000) (imul_nn (1945178871/2500000000) (7780759951/10000000000) pt0.1 hd2.1 (by norm_num)) (imul_px (-21237023/10000000000) (21237023/10000000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (3127680333/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (1577001643/2500000000) := sin_encl2 _ (1391/2048) (iadd (3127680333/5000000000) (1577001643/2500000000) (imul_nn (6281665669/10000000000) (6281701569/10000000000) pt0.2 hd2.1 (by norm_num)) (imul_px (-26305003/10000000000) (26305003/10000000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (165980349/312500000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (1079726303/2000000000) := imul_nn (165980349/312500000) (1079726303/2000000000) hp2 hc2 (by norm_num)
  have hi2 : (856360191/2000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (4364857253/10000000000) := imul_nn (856360191/2000000000) (4364857253/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (478480349/312500000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (3079726303/2000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (856360191/2000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (4364857253/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9200133/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9359429/16777216) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3 : (1122917/1048576) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (1133979/1048576) := imul_nn (1122917/1048576) (1133979/1048576) hT hL3 (by norm_num)
  have hd3 := dtrig _ (551/512) (5531/1048576) (by norm_num) hx3
  have hc3 : (1175129919/2500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (1198359307/2500000000) := cos_encl2 _ (551/512) (isub (1175129919/2500000000) (1198359307/2500000000) (imul_nn (593368179/1250000000) (296688217/625000000) pt3.1 hd3.1 (by norm_num)) (imul_px (-11606439/2500000000) (11606439/2500000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (43881543/50000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (4413254929/5000000000) := sin_encl2 _ (551/512) (iadd (43881543/50000000) (4413254929/5000000000) (imul_nn (8801348007/10000000000) (8801470451/10000000000) pt3.2 hd3.1 (by norm_num)) (imul_px (-25039407/10000000000) (25039407/10000000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (1288813537/5000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (2674092973/10000000000) := imul_nn (1288813537/5000000000) (2674092973/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (4812670133/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (2462002407/5000000000) := imul_nn (4812670133/10000000000) (2462002407/5000000000) hp3 hs3 (by norm_num)
  have hS3 : (8944499121/5000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (2259090561/1250000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (568404443/625000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (9288862067/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (3930413/8388608) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (8032961/16777216) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4 : (708411/524288) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (715461/524288) := imul_nn (708411/524288) (715461/524288) hT hL4 (by norm_num)
  have hd4 := dtrig _ (2781/2048) (3525/524288) (by norm_num) hx4
  have hc4 : (1023526959/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (1089267081/5000000000) := cos_encl2 _ (2781/2048) (isub (1023526959/5000000000) (1089267081/5000000000) (imul_nn (1056385081/5000000000) (1056408959/5000000000) pt6.1 hd4.1 (by norm_num)) (imul_px (-16429061/2500000000) (16429061/2500000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (38124319/39062500) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (4894228621/5000000000) := sin_encl2 _ (2781/2048) (iadd (38124319/39062500) (4894228621/5000000000) (imul_nn (9774030993/10000000000) (9774251913/10000000000) pt6.2 hd4.1 (by norm_num)) (imul_px (-14205329/10000000000) (14205329/10000000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (959130207/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (20861721/200000000) := imul_nn (959130207/10000000000) (20861721/200000000) hp4 hc4 (by norm_num)
  have hi4 : (285805357/625000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (4686730819/10000000000) := imul_nn (285805357/625000000) (4686730819/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (18848128449/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (9557905269/5000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (4271049/3125000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (6987796443/5000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (6957777/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (7134971/16777216) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5 : (1645247/1048576) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1661249/1048576) := imul_nn (1645247/1048576) (1661249/1048576) hT hL5 (by norm_num)
  have hd5 := dtrig _ (3229/2048) (8001/1048576) (by norm_num) hx5
  have hc5 : (-13494013/1000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (17665921/10000000000) := cos_encl2 _ (3229/2048) (isub (-13494013/1000000000) (17665921/10000000000) (imul_py (-58637959/10000000000) (-46909/8000000) pt9.1 hd5.1 (by norm_num)) (imul_px (-76302171/10000000000) (76302171/10000000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (4999544771/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (2500068877/2500000000) := sin_encl2 _ (3229/2048) (iadd (4999544771/5000000000) (2500068877/2500000000) (imul_nn (9999536971/10000000000) (9999828079/10000000000) pt9.2 hd5.1 (by norm_num)) (imul_nx (-447429/10000000000) (447429/10000000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-5738699/1000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (3756459/5000000000) := imul_px (-5738699/1000000000) (3756459/5000000000) hp5 hc5 (by norm_num)
  have hi5 : (4146780683/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (4252891287/10000000000) := imul_nn (4146780683/10000000000) (4252891287/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (18790741459/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (298801929/156250000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (17814137483/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (18228484173/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (6297501/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (404769/1048576) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6 : (915913/524288) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (924727/524288) := imul_nn (915913/524288) (924727/524288) hT hL6 (by norm_num)
  have hd6 := dtrig _ (3595/2048) (4407/524288) (by norm_num) hx6
  have hc6 : (-1917914497/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-350518293/2000000000) := cos_encl2 _ (3595/2048) (isub (-1917914497/10000000000) (-350518293/2000000000) (imul_py (-9176427/50000000) (-917610281/5000000000) pt12.1 hd6.1 (by norm_num)) (imul_px (-82629097/10000000000) (82629097/10000000000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (9814369709/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (2461392663/2500000000) := sin_encl2 _ (3595/2048) (iadd (9814369709/10000000000) (2461392663/2500000000) (imul_nn (9829796541/10000000000) (491507191/500000000) pt12.2 hd6.1 (by norm_num)) (imul_nx (-964177/625000000) (964177/625000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-370174567/5000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-26314131/400000000) := imul_px (-370174567/5000000000) (-26314131/400000000) hp6 hc6 (by norm_num)
  have hi6 : (3683924857/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (3800565517/10000000000) := imul_nn (3683924857/10000000000) (3800565517/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (722015693/400000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (18465470181/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (1074903117/500000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (2202904969/1000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have e1 := imul_py (-2163922287/2500000000) (-4089542011/5000000000) hM hS6 (by norm_num)
  have e2 := imul_nn (20960610781/10000000000) (21684845789/10000000000) hT hI6 (by norm_num)
  have e3 := icmul (-1110523701/2500000000) (-78942393/200000000) (((6:ℕ)):ℝ) (by positivity) hr6 (by norm_num)
  have hPR : (7862826829/10000000000) ≤ PRe 6 σ t ∧ PRe 6 σ t ≤ (9558642117/10000000000) := iadd (7862826829/10000000000) (9558642117/10000000000) (iadd (12304921633/10000000000) (13505761767/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (4399783129/2500000000) (1817694721/1000000000) hT hS6 (by norm_num)
  have f2 := imul_py (-10326117043/10000000000) (-9741309497/10000000000) hM hI6 (by norm_num)
  have f3 := icmul (11051774571/5000000000) (11401696551/5000000000) (((6:ℕ)):ℝ) (by positivity) hi6 (by norm_num)
  have hPI : (4537048911/10000000000) ≤ PIm 6 σ t ∧ PIm 6 σ t ≤ (6399515111/10000000000) := isub (4537048911/10000000000) (6399515111/10000000000) (isub (27340442013/10000000000) (28503064253/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (7862826829/10000000000)^2 ≤ PRe 6 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (4537048911/10000000000)^2 ≤ PIm 6 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 6 σ t (17/32) (35/64) (63/64) (404769/1048576) (7862826829/10000000000) (4537048911/10000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp6.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx1 (σ t : ℝ) (h1 : (17/32) ≤ σ) (h2 : σ ≤ (35/64)) (h3 : (63/64) ≤ t) (h4 : t ≤ (159/160)) : ZC σ t := by
  refine ⟨6, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (63/64) ≤ t ∧ t ≤ (159/160) := ⟨h3, h4⟩
  have hM : (-15/32) ≤ σ - 1 ∧ σ - 1 ≤ (-29/64) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (5742011/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (1451135/2097152) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2 : (715421/1048576) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (722275/1048576) := imul_nn (715421/1048576) (722275/1048576) hT hL2 (by norm_num)
  have hd2 := dtrig _ (351/512) (3427/1048576) (by norm_num) hx2
  have hc2 : (3859998459/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (3880710253/5000000000) := cos_encl2 _ (351/512) (isub (3859998459/5000000000) (3880710253/5000000000) (imul_nn (7740688041/10000000000) (7740729383/10000000000) pt15.1 hd2.1 (by norm_num)) (imul_px (-20691123/10000000000) (20691123/10000000000) pt15.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (1261126377/2000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (127125257/200000000) := sin_encl2 _ (351/512) (iadd (1261126377/2000000000) (127125257/200000000) (imul_nn (6330930461/10000000000) (3165482137/5000000000) pt15.2 hd2.1 (by norm_num)) (imul_px (-1581161/625000000) (1581161/625000000) pt15.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (5284346011/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (2685277211/5000000000) := imul_nn (5284346011/10000000000) (2685277211/5000000000) hp2 hc2 (by norm_num)
  have hi2 : (2158105829/5000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (439824843/1000000000) := imul_nn (2158105829/5000000000) (439824843/1000000000) hp2 hs2 (by norm_num)
  have hS2 : (15284346011/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (7685277211/5000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (2158105829/5000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (439824843/1000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9200133/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9359429/16777216) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3 : (1133621/1048576) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (1144779/1048576) := imul_nn (1133621/1048576) (1144779/1048576) hT hL3 (by norm_num)
  have hd3 := dtrig _ (2225/2048) (5579/1048576) (by norm_num) hx3
  have hc3 : (4609362967/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (940719843/2000000000) := cos_encl2 _ (2225/2048) (isub (4609362967/10000000000) (940719843/2000000000) (imul_nn (582056017/1250000000) (2328257023/5000000000) pt16.1 hd3.1 (by norm_num)) (imul_px (-47085169/10000000000) (47085169/10000000000) pt16.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (1764956367/2000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (110930719/125000000) := sin_encl2 _ (2225/2048) (iadd (1764956367/2000000000) (110930719/125000000) (imul_nn (8849557047/10000000000) (2212420577/2500000000) pt16.2 hd3.1 (by norm_num)) (imul_px (-6193803/2500000000) (6193803/2500000000) pt16.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (2527639409/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (52479509/200000000) := imul_nn (2527639409/10000000000) (52479509/200000000) hp3 hc3 (by norm_num)
  have hi3 : (4839251433/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (4950753157/10000000000) := imul_nn (4839251433/10000000000) (4950753157/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (890599271/500000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (1124658117/625000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (9155463091/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (9349001587/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (3930413/8388608) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (8032961/16777216) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4 : (715421/524288) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (722275/524288) := imul_nn (715421/524288) (722275/524288) hT hL4 (by norm_num)
  have hd4 := dtrig _ (351/256) (3427/524288) (by norm_num) hx4
  have hc4 : (1919670141/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (511961007/2500000000) := cos_encl2 _ (351/256) (isub (1919670141/10000000000) (511961007/2500000000) (imul_nn (991867947/5000000000) (79351131/400000000) pt17.1 hd4.1 (by norm_num)) (imul_px (-64065753/10000000000) (64065753/10000000000) pt17.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (1957615983/2000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (9814223169/10000000000) := sin_encl2 _ (351/256) (iadd (1957615983/2000000000) (9814223169/10000000000) (imul_nn (196020937/200000000) (4900628117/5000000000) pt17.2 hd4.1 (by norm_num)) (imul_px (-2593387/2000000000) (2593387/2000000000) pt17.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (89944559/1000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (49025569/500000000) := imul_nn (89944559/1000000000) (49025569/500000000) hp4 hc4 (by norm_num)
  have hi4 : (573265501/1250000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (4699067591/10000000000) := imul_nn (573265501/1250000000) (4699067591/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (1871143101/1000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (4743760313/2500000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (13741587099/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (7024034589/5000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (6957777/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (7134971/16777216) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5 : (1661169/1048576) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1677071/1048576) := imul_nn (1661169/1048576) (1677071/1048576) hT hL5 (by norm_num)
  have hd5 := dtrig _ (815/512) (7951/1048576) (by norm_num) hx5
  have hc5 : (-71449993/2500000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-33543521/2500000000) := cos_encl2 _ (815/512) (isub (-71449993/2500000000) (-33543521/2500000000) (imul_py (-209990047/10000000000) (-209984009/10000000000) pt18.1 hd5.1 (by norm_num)) (imul_px (-3032397/400000000) (3032397/400000000) pt18.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (9995915259/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (9999387251/10000000000) := sin_encl2 _ (815/512) (iadd (9995915259/10000000000) (9999387251/10000000000) (imul_nn (1249688443/1250000000) (4998897483/5000000000) pt18.2 hd5.1 (by norm_num)) (imul_nx (-318457/2000000000) (318457/2000000000) pt18.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-121544273/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-13911029/2500000000) := imul_px (-121544273/10000000000) (-13911029/2500000000) hp5 hc5 (by norm_num)
  have hi5 : (2072732129/5000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (1063128383/2500000000) := imul_nn (2072732129/5000000000) (1063128383/2500000000) hp5 hs5 (by norm_num)
  have hS5 : (18589886737/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (1182462321/625000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (17887051357/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (1830058271/1000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (6297501/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (404769/1048576) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6 : (924521/524288) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (933527/524288) := imul_nn (924521/524288) (933527/524288) hT hL6 (by norm_num)
  have hd6 := dtrig _ (3629/2048) (4503/524288) (by norm_num) hx6
  have hc6 : (-1041188241/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-1913991301/10000000000) := cos_encl2 _ (3629/2048) (isub (-1041188241/5000000000) (-1913991301/10000000000) (imul_py (-1998220743/10000000000) (-12488419/62500000) pt19.1 hd6.1 (by norm_num)) (imul_px (-84155739/10000000000) (84155739/10000000000) pt19.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (2445199573/2500000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (4907742147/5000000000) := sin_encl2 _ (3629/2048) (iadd (2445199573/2500000000) (4907742147/5000000000) (imul_nn (9797960593/10000000000) (9798321993/10000000000) pt19.2 hd6.1 (by norm_num)) (imul_nx (-17162301/10000000000) (17162301/10000000000) pt19.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-200958597/2500000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-44902273/625000000) := imul_px (-200958597/2500000000) (-44902273/625000000) hp6 hc6 (by norm_num)
  have hi6 : (3671323479/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (3788951647/10000000000) := imul_nn (3671323479/10000000000) (3788951647/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (17786052349/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (71097503/39062500) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (5389593709/2500000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (22089534357/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have e1 := imul_py (-213292509/250000000) (-805930497/1000000000) hM hS6 (by norm_num)
  have e2 := imul_nn (21221525229/10000000000) (1371967173/625000000) hT hI6 (by norm_num)
  have e3 := icmul (-602875791/1250000000) (-134706819/312500000) (((6:ℕ)):ℝ) (by positivity) hr6 (by norm_num)
  have hPR : (7866818541/10000000000) ≤ PRe 6 σ t ∧ PRe 6 σ t ≤ (958155159/1000000000) := iadd (7866818541/10000000000) (958155159/1000000000) (iadd (12689824869/10000000000) (6946084899/5000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (17508145281/10000000000) (4521801191/2500000000) hT hS6 (by norm_num)
  have f2 := imul_py (-1035446923/1000000000) (-9768638597/10000000000) hM hI6 (by norm_num)
  have f3 := icmul (11013970437/5000000000) (11366854941/5000000000) (((6:ℕ)):ℝ) (by positivity) hi6 (by norm_num)
  have hPI : (1135768499/2500000000) ≤ PIm 6 σ t ∧ PIm 6 σ t ≤ (5010729/7812500) := isub (1135768499/2500000000) (5010729/7812500) (isub (13638391939/5000000000) (14220836997/5000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (7866818541/10000000000)^2 ≤ PRe 6 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (1135768499/2500000000)^2 ≤ PIm 6 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 6 σ t (17/32) (35/64) (159/160) (404769/1048576) (7866818541/10000000000) (1135768499/2500000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp6.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx2 (σ t : ℝ) (h1 : (35/64) ≤ σ) (h2 : σ ≤ (9/16)) (h3 : (39/40) ≤ t) (h4 : t ≤ (159/160)) : ZC σ t := by
  refine ⟨6, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (39/40) ≤ t ∧ t ≤ (159/160) := ⟨h3, h4⟩
  have hM : (-29/64) ≤ σ - 1 ∧ σ - 1 ≤ (-7/16) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2840079/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11484027/16777216) := rpow_mid 2 (by norm_num) rp21 rp22 h1 h2
  have hx2 : (708253/1048576) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (722275/1048576) := imul_nn (708253/1048576) (722275/1048576) hT hL2 (by norm_num)
  have hd2 := dtrig _ (1397/2048) (7011/1048576) (by norm_num) hx2
  have hc2 : (48249979/62500000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (487779761/625000000) := cos_encl2 _ (1397/2048) (isub (48249979/62500000) (487779761/625000000) (imul_nn (7762149653/10000000000) (7762323163/10000000000) pt20.1 hd2.1 (by norm_num)) (imul_px (-42153013/10000000000) (42153013/10000000000) pt20.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (3126214161/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (6356370301/10000000000) := sin_encl2 _ (1397/2048) (iadd (3126214161/5000000000) (6356370301/10000000000) (imul_nn (126086577/200000000) (6304469773/10000000000) pt20.2 hd2.1 (by norm_num)) (imul_px (-3243783/625000000) (3243783/625000000) pt20.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (2613711397/5000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (2671087239/5000000000) := imul_nn (2613711397/5000000000) (2671087239/5000000000) hp2 hc2 (by norm_num)
  have hi2 : (2116845891/5000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (1087736013/2500000000) := imul_nn (2116845891/5000000000) (1087736013/2500000000) hp2 hs2 (by norm_num)
  have hS2 : (7613711397/5000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (7671087239/5000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (2116845891/5000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (1087736013/2500000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9043553/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4600069/8388608) := rpow_mid 3 (by norm_num) rp24 rp25 h1 h2
  have hx3 : (1123179/1048576) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (1144981/1048576) := imul_nn (1123179/1048576) (1144981/1048576) hT hL3 (by norm_num)
  have hd3 := dtrig _ (2215/2048) (10901/1048576) (by norm_num) hx3
  have hc3 : (2303825939/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (2395716783/5000000000) := cos_encl2 _ (2215/2048) (isub (2303825939/5000000000) (2395716783/5000000000) (imul_nn (234970787/500000000) (587458713/1250000000) pt23.1 hd3.1 (by norm_num)) (imul_px (-45881931/5000000000) (45881931/5000000000) pt23.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (8777505243/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (8875697801/10000000000) := sin_encl2 _ (2215/2048) (iadd (8777505243/10000000000) (8875697801/10000000000) (imul_nn (8826363027/10000000000) (8826840017/10000000000) pt23.2 hd3.1 (by norm_num)) (imul_px (-6107223/1250000000) (6107223/1250000000) pt23.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (496739673/2000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (656870753/2500000000) := imul_nn (496739673/2000000000) (656870753/2500000000) hp3 hc3 (by norm_num)
  have hi3 : (11828517/25000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (4867174901/10000000000) := imul_nn (11828517/25000000) (4867174901/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (17711121159/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (1796965749/1000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (4482549291/5000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (9218118953/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (7692385/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (7860831/16777216) := rpow_mid 4 (by norm_num) rp27 rp28 h1 h2
  have hx4 : (708647/524288) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (722393/524288) := imul_nn (708647/524288) (722393/524288) hT hL4 (by norm_num)
  have hd4 := dtrig _ (2795/2048) (6873/524288) (by norm_num) hx4
  have hc4 : (95872903/500000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (2174271933/10000000000) := cos_encl2 _ (2795/2048) (isub (95872903/500000000) (2174271933/10000000000) (imul_nn (255722137/1250000000) (2045952897/10000000000) pt26.1 hd4.1 (by norm_num)) (imul_px (-32079759/2500000000) (32079759/2500000000) pt26.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (4880402307/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (4907643669/5000000000) := sin_encl2 _ (2795/2048) (iadd (4880402307/5000000000) (4907643669/5000000000) (imul_nn (1957525087/2000000000) (9788466517/10000000000) pt26.2 hd4.1 (by norm_num)) (imul_px (-26820821/10000000000) (26820821/10000000000) pt26.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (219789529/2500000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (509368903/5000000000) := imul_nn (219789529/2500000000) (509368903/5000000000) hp4 hc4 (by norm_num)
  have hi4 : (223767361/500000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (4598874747/10000000000) := imul_nn (223767361/500000000) (4598874747/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (743611171/400000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (593387353/312500000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (6720222901/5000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (138169937/100000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (1696247/4194304) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3478891/8388608) := rpow_mid 5 (by norm_num) rp30 rp31 h1 h2
  have hx5 : (1645427/1048576) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1677453/1048576) := imul_nn (1645427/1048576) (1677453/1048576) hT hL5 (by norm_num)
  have hd5 := dtrig _ (3245/2048) (16013/1048576) (by norm_num) hx5
  have hc5 : (-289456619/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (15954503/10000000000) := cos_encl2 _ (3245/2048) (isub (-289456619/10000000000) (15954503/10000000000) (imul_py (-17094879/1250000000) (-34185771/2500000000) pt29.1 hd5.1 (by norm_num)) (imul_px (-152697587/10000000000) (152697587/10000000000) pt29.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (4997905197/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (5000576639/5000000000) := sin_encl2 _ (3245/2048) (iadd (4997905197/5000000000) (5000576639/5000000000) (imul_nn (9997898867/10000000000) (1999812961/2000000000) pt29.2 hd5.1 (by norm_num)) (imul_nx (-2088473/10000000000) (2088473/10000000000) pt29.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-15005291/1250000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (661659/1000000000) := imul_px (-15005291/1250000000) (661659/1000000000) hp5 hc5 (by norm_num)
  have hi5 : (252654603/625000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (4147639529/10000000000) := imul_nn (252654603/625000000) (4147639529/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (18470236947/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (9497505943/5000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (349658389/200000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (17964633229/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (765455/2097152) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (3148753/8388608) := rpow_mid 6 (by norm_num) rp33 rp34 h1 h2
  have hx6 : (915817/524288) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (933527/524288) := imul_nn (915817/524288) (933527/524288) hT hL6 (by norm_num)
  have hd6 := dtrig _ (903/512) (8855/524288) (by norm_num) hx6
  have hc6 : (-1041291507/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-1750781807/10000000000) := cos_encl2 _ (903/512) (isub (-1041291507/5000000000) (-1750781807/10000000000) (imul_py (-479204777/2500000000) (-1916545713/10000000000) pt32.1 hd6.1 (by norm_num)) (imul_px (-82881953/5000000000) (82881953/5000000000) pt32.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (4890398467/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (4923472643/5000000000) := sin_encl2 _ (903/512) (iadd (4890398467/5000000000) (4923472643/5000000000) (imul_nn (9813171189/10000000000) (9814571031/10000000000) pt32.2 hd6.1 (by norm_num)) (imul_nx (-6474851/2000000000) (6474851/2000000000) pt32.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-781719627/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-1248107/19531250) := imul_px (-781719627/10000000000) (-1248107/19531250) hp6 hc6 (by norm_num)
  have hi6 : (3569965323/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (3696155371/10000000000) := imul_nn (3569965323/10000000000) (3696155371/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (442212933/250000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (9177990551/5000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (21052884773/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (108303943/50000000) := SI_step 5 hI5 hi6 (by norm_num)
  have e1 := imul_py (-8317553937/10000000000) (-7738726327/10000000000) hM hS6 (by norm_num)
  have e2 := imul_nn (20526562653/10000000000) (672669021/312500000) hT hI6 (by norm_num)
  have e3 := icmul (-2345158881/5000000000) (-3744321/9765625) (((6:ℕ)):ℝ) (by positivity) hr6 (by norm_num)
  have hPR : (3759345477/5000000000) ≤ PRe 6 σ t ∧ PRe 6 σ t ≤ (9952497641/10000000000) := iadd (3759345477/5000000000) (9952497641/10000000000) (iadd (3052252179/2500000000) (2757336469/2000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (17246304387/10000000000) (18241256221/10000000000) hT hS6 (by norm_num)
  have f2 := imul_py (-1963008967/2000000000) (-287832409/312500000) hM hI6 (by norm_num)
  have f3 := icmul (10709895969/5000000000) (11088466113/5000000000) (((6:ℕ)):ℝ) (by positivity) hi6 (by norm_num)
  have hPI : (4280009249/10000000000) ≤ PIm 6 σ t ∧ PIm 6 σ t ≤ (3318254559/5000000000) := isub (4280009249/10000000000) (3318254559/5000000000) (isub (1058277659/400000000) (54797463/19531250) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (3759345477/5000000000)^2 ≤ PRe 6 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (4280009249/10000000000)^2 ≤ PIm 6 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 6 σ t (35/64) (9/16) (159/160) (3148753/8388608) (3759345477/5000000000) (4280009249/10000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp6.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx3 (σ t : ℝ) (h1 : (17/32) ≤ σ) (h2 : σ ≤ (35/64)) (h3 : (159/160) ≤ t) (h4 : t ≤ (321/320)) : ZC σ t := by
  refine ⟨7, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (159/160) ≤ t ∧ t ≤ (321/320) := ⟨h3, h4⟩
  have hM : (-15/32) ≤ σ - 1 ∧ σ - 1 ≤ (-29/64) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (5742011/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (1451135/2097152) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2 : (721919/1048576) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (729089/1048576) := imul_nn (721919/1048576) (729089/1048576) hT hL2 (by norm_num)
  have hd2 := dtrig _ (1417/2048) (3585/1048576) (by norm_num) hx2
  have hc2 : (1535705857/2000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (154443991/200000000) := cos_encl2 _ (1417/2048) (isub (1535705857/2000000000) (154443991/200000000) (imul_nn (3850170957/5000000000) (7700386921/10000000000) pt35.1 hd2.1 (by norm_num)) (imul_px (-21812629/10000000000) (21812629/10000000000) pt35.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (1588401893/2500000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (6406298913/10000000000) := sin_encl2 _ (1417/2048) (iadd (1588401893/2500000000) (6406298913/10000000000) (imul_nn (3189967299/5000000000) (6379971887/10000000000) pt35.2 hd2.1 (by norm_num)) (imul_px (-13163513/5000000000) (13163513/5000000000) pt35.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (1313990343/2500000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (2671707641/5000000000) := imul_nn (1313990343/2500000000) (2671707641/5000000000) hp2 hc2 (by norm_num)
  have hi2 : (2174525533/5000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (4432871139/10000000000) := imul_nn (2174525533/5000000000) (4432871139/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (3813990343/2500000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (7671707641/5000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (2174525533/5000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (4432871139/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9200133/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9359429/16777216) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3 : (1144325/1048576) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (1155579/1048576) := imul_nn (1144325/1048576) (1155579/1048576) hT hL3 (by norm_num)
  have hd3 := dtrig _ (1123/1024) (5627/1048576) (by norm_num) hx3
  have hc3 : (1129429321/2500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (4613271029/10000000000) := cos_encl2 _ (1123/1024) (isub (1129429321/2500000000) (4613271029/10000000000) (imul_nn (4565461287/10000000000) (2282763513/5000000000) pt36.1 hd3.1 (by norm_num)) (imul_px (-47744003/10000000000) (47744003/10000000000) pt36.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (1774467097/2000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (8921463799/10000000000) := sin_encl2 _ (1123/1024) (iadd (1774467097/2000000000) (8921463799/10000000000) (imul_nn (8896835589/10000000000) (1779392739/2000000000) pt36.2 hd3.1 (by norm_num)) (imul_px (-3062513/1250000000) (3062513/1250000000) pt36.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (495476721/2000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (2573584477/10000000000) := imul_nn (495476721/2000000000) (2573584477/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (4865328459/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (311061021/625000000) := imul_nn (4865328459/10000000000) (311061021/625000000) hp3 hs3 (by norm_num)
  have hS3 : (17733344977/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (17916999759/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (368575181/400000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (376393899/400000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (3930413/8388608) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (8032961/16777216) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4 : (1444549/1048576) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1458491/1048576) := imul_nn (1444549/1048576) (1458491/1048576) hT hL4 (by norm_num)
  have hd4 := dtrig _ (2835/2048) (6971/1048576) (by norm_num) hx4
  have hc4 : (357805057/2000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (95986071/500000000) := cos_encl2 _ (2835/2048) (isub (357805057/2000000000) (95986071/500000000) (imul_nn (927176431/5000000000) (1854393843/10000000000) pt37.1 hd4.1 (by norm_num)) (imul_px (-65327577/10000000000) (65327577/10000000000) pt37.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (9814011771/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (9838885181/10000000000) := sin_encl2 _ (2835/2048) (iadd (9814011771/10000000000) (9838885181/10000000000) (imul_nn (98263399/100000000) (2456639263/2500000000) pt37.2 hd4.1 (by norm_num)) (imul_px (-12328129/10000000000) (12328129/10000000000) pt37.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (419116511/5000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (919166047/10000000000) := imul_nn (419116511/5000000000) (919166047/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (919654833/2000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (2355437903/5000000000) := imul_nn (919654833/2000000000) (2355437903/5000000000) hp4 hs4 (by norm_num)
  have hS4 : (18571577999/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (9418082903/5000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (1381265369/1000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (14120723281/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (6957777/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (7134971/16777216) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5 : (838535/524288) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (846457/524288) := imul_nn (838535/524288) (846457/524288) hT hL5 (by norm_num)
  have hd5 := dtrig _ (3291/2048) (3961/524288) (by norm_num) hx5
  have hc5 : (-436794777/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-57156591/2000000000) := cos_encl2 _ (3291/2048) (isub (-436794777/10000000000) (-57156591/2000000000) (imul_py (-180647011/5000000000) (-36128371/1000000000) pt38.1 hd5.1 (by norm_num)) (imul_px (-15100151/2000000000) (15100151/2000000000) pt38.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (1998091283/2000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (9996200781/10000000000) := sin_encl2 _ (3291/2048) (iadd (1998091283/2000000000) (9996200781/10000000000) (imul_nn (1998637199/2000000000) (9993471201/10000000000) pt38.2 hd5.1 (by norm_num)) (imul_nx (-136479/500000000) (136479/500000000) pt38.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-185758953/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-59259357/5000000000) := imul_px (-185758953/10000000000) (-59259357/5000000000) hp5 hc5 (by norm_num)
  have hi5 : (4143200389/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (2125579199/5000000000) := imul_nn (4143200389/10000000000) (2125579199/5000000000) hp5 hs5 (by norm_num)
  have hS5 : (9192909523/5000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (4679411773/2500000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (17955854079/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (18371881679/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (6297501/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (404769/1048576) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6 : (1867053/1048576) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (1884883/1048576) := imul_nn (1867053/1048576) (1884883/1048576) hT hL6 (by norm_num)
  have hd6 := dtrig _ (229/128) (8915/1048576) (by norm_num) hx6
  have hc6 : (-1124187749/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-416458283/2000000000) := cos_encl2 _ (229/128) (isub (-1124187749/5000000000) (-416458283/2000000000) (imul_py (-541343147/2500000000) (-86611773/400000000) pt39.1 hd6.1 (by norm_num)) (imul_px (-8300291/1000000000) (8300291/1000000000) pt39.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (608998793/625000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (9781153559/10000000000) := sin_encl2 _ (229/128) (iadd (608998793/625000000) (9781153559/10000000000) (imul_nn (97623907/100000000) (9762743547/10000000000) pt39.2 hd6.1 (by norm_num)) (imul_nx (-4602503/2500000000) (4602503/2500000000) pt39.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-433956481/5000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-781609551/10000000000) := imul_px (-433956481/5000000000) (-781609551/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (914375903/2500000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (3775699373/10000000000) := imul_nn (914375903/2500000000) (3775699373/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (4379476521/2500000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (17936037541/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (21613357691/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (5536895263/2500000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (723547/2097152) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (2983539/8388608) := rpow_mid 7 (by norm_num) rp41 rp42 h1 h2
  have hx7 : (2027681/1048576) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (2046815/1048576) := imul_nn (2027681/1048576) (2046815/1048576) hT hL7 (by norm_num)
  have hd7 := dtrig _ (3979/2048) (9567/1048576) (by norm_num) hx7
  have hc7 : (-372048521/1000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-3550343759/10000000000) := cos_encl2 _ (3979/2048) (isub (-372048521/1000000000) (-3550343759/10000000000) (imul_py (-3635490143/10000000000) (-1817669413/5000000000) pt40.1 hd7.1 (by norm_num)) (imul_px (-84995067/10000000000) (84995067/10000000000) pt40.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (2320548371/2500000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (9348920211/10000000000) := sin_encl2 _ (3979/2048) (iadd (2320548371/2500000000) (9348920211/10000000000) (imul_nn (9315362977/10000000000) (4657875359/5000000000) pt40.2 hd7.1 (by norm_num)) (imul_nx (-33169493/10000000000) (33169493/10000000000) pt40.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-1323248473/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-15311483/125000000) := imul_px (-1323248473/10000000000) (-15311483/125000000) hp7 hc7 (by norm_num)
  have hi7 : (3202487587/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (665017797/2000000000) := imul_nn (3202487587/10000000000) (665017797/2000000000) hp7 hs7 (by norm_num)
  have hS7 : (16194657611/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (16711118901/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (12407922639/5000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (25472670037/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have e1 := imul_py (-1566667397/2000000000) (-7338204229/10000000000) hM hS7 (by norm_num)
  have e2 := imul_nn (4932149249/2000000000) (25552272131/10000000000) hT hI7 (by norm_num)
  have e3 := icmul (-9262739311/10000000000) (-107180381/125000000) (((7:ℕ)):ℝ) (by positivity) hr7 (by norm_num)
  have hPR : (7564669949/10000000000) ≤ PRe 7 σ t ∧ PRe 7 σ t ≤ (4819818711/5000000000) := iadd (7564669949/10000000000) (4819818711/5000000000) (iadd (841370463/500000000) (9107033951/5000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (16093441/10000000) (4190835287/2500000000) hT hS7 (by norm_num)
  have f2 := imul_py (-74626963/62500000) (-11244679891/10000000000) hM hI7 (by norm_num)
  have f3 := icmul (22417413109/10000000000) (4655124579/2000000000) (((7:ℕ)):ℝ) (by positivity) hi7 (by norm_num)
  have hPI : (1015624499/2500000000) ≤ PIm 7 σ t ∧ PIm 7 σ t ≤ (6286242119/10000000000) := isub (1015624499/2500000000) (6286242119/10000000000) (isub (27338120891/10000000000) (7175913807/2500000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (7564669949/10000000000)^2 ≤ PRe 7 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (1015624499/2500000000)^2 ≤ PIm 7 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 7 σ t (17/32) (35/64) (321/320) (2983539/8388608) (7564669949/10000000000) (1015624499/2500000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp7.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx4 (σ t : ℝ) (h1 : (17/32) ≤ σ) (h2 : σ ≤ (35/64)) (h3 : (321/320) ≤ t) (h4 : t ≤ (81/80)) : ZC σ t := by
  refine ⟨8, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (321/320) ≤ t ∧ t ≤ (81/80) := ⟨h3, h4⟩
  have hM : (-15/32) ≤ σ - 1 ∧ σ - 1 ≤ (-29/64) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (5742011/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (1451135/2097152) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2 : (89/128) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (719/1024) := imul_nn (89/128) (719/1024) hT hL2 (by norm_num)
  have hd2 := dtrig _ (1431/2048) (7/2048) (by norm_num) hx2
  have hc2 : (1908640893/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (3839290103/5000000000) := cos_encl2 _ (1431/2048) (isub (1908640893/2500000000) (3839290103/5000000000) (imul_nn (3828274763/5000000000) (1914148563/2500000000) pt43.1 hd2.1 (by norm_num)) (imul_px (-10992977/5000000000) (10992977/5000000000) pt43.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (3203127099/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (6458631773/10000000000) := sin_encl2 _ (1431/2048) (iadd (3203127099/5000000000) (6458631773/10000000000) (imul_nn (3216212099/5000000000) (6432461773/10000000000) pt43.2 hd2.1 (by norm_num)) (imul_px (-2617/1000000) (2617/1000000) pt43.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (1045173359/2000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (1062646531/2000000000) := imul_nn (1045173359/2000000000) (1062646531/2000000000) hp2 hc2 (by norm_num)
  have hi2 : (4385087737/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (4469083127/10000000000) := imul_nn (4385087737/10000000000) (4469083127/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (3045173359/2000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (3062646531/2000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (4385087737/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (4469083127/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9200133/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9359429/16777216) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3 : (577789/524288) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (583427/524288) := imul_nn (577789/524288) (583427/524288) hT hL3 (by norm_num)
  have hd3 := dtrig _ (567/512) (2819/524288) (by norm_num) hx3
  have hc3 : (1105382429/2500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (903558173/2000000000) := cos_encl2 _ (567/512) (isub (1105382429/2500000000) (903558173/2000000000) (imul_nn (893925597/2000000000) (1117423149/2500000000) pt44.1 hd3.1 (by norm_num)) (imul_px (-48098269/10000000000) (48098269/10000000000) pt44.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (178426623/200000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (8969525887/10000000000) := sin_encl2 _ (567/512) (iadd (178426623/200000000) (8969525887/10000000000) (imul_nn (1118170483/1250000000) (8945493173/10000000000) pt44.2 hd3.1 (by norm_num)) (imul_px (-12016357/5000000000) (12016357/5000000000) pt44.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (484927433/2000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (2520319393/10000000000) := imul_nn (484927433/2000000000) (2520319393/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (978439249/2000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (2501894257/5000000000) := imul_nn (978439249/2000000000) (2501894257/5000000000) hp3 hs3 (by norm_num)
  have hS3 : (441262599/250000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (1114597003/625000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (4638641991/5000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (9472871641/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (3930413/8388608) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (8032961/16777216) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4 : (728929/524288) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (735903/524288) := imul_nn (728929/524288) (735903/524288) hT hL4 (by norm_num)
  have hd4 := dtrig _ (2861/2048) (3487/524288) (by norm_num) hx4
  have hc4 : (25999239/156250000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (1795003543/10000000000) := cos_encl2 _ (2861/2048) (isub (25999239/156250000) (1795003543/10000000000) (imul_nn (1729458293/10000000000) (864748273/5000000000) pt45.1 hd4.1 (by norm_num)) (imul_px (-65506997/10000000000) (65506997/10000000000) pt45.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (4918793033/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (9860809413/10000000000) := sin_encl2 _ (2861/2048) (iadd (4918793033/5000000000) (9860809413/10000000000) (imul_nn (4924544409/5000000000) (9849306661/10000000000) pt45.2 hd4.1 (by norm_num)) (imul_px (-359461/312500000) (359461/312500000) pt45.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (779630637/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (107431363/1250000000) := imul_nn (779630637/10000000000) (107431363/1250000000) hp4 hc4 (by norm_num)
  have hi4 : (2304659853/5000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (295085823/625000000) := imul_nn (2304659853/5000000000) (295085823/625000000) hp4 hs4 (by norm_num)
  have hS4 : (18430134597/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (2336625369/1250000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (1735825461/1250000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (14194244809/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (6957777/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (7134971/16777216) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5 : (1692891/1048576) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1708837/1048576) := imul_nn (1692891/1048576) (1708837/1048576) hT hL5 (by norm_num)
  have hd5 := dtrig _ (1661/1024) (7973/1048576) (by norm_num) hx5
  have hc5 : (-117690349/2000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-218281939/5000000000) := cos_encl2 _ (1661/1024) (isub (-117690349/2000000000) (-218281939/5000000000) (imul_py (-25625761/500000000) (-512500403/10000000000) pt46.1 hd5.1 (by norm_num)) (imul_px (-3037461/400000000) (3037461/400000000) pt46.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (9982672089/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (2497688689/2500000000) := sin_encl2 _ (1661/1024) (iadd (9982672089/10000000000) (2497688689/2500000000) (imul_nn (9986569073/10000000000) (2496714443/2500000000) pt46.2 hd5.1 (by norm_num)) (imul_nx (-487123/1250000000) (487123/1250000000) pt46.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-62563809/2500000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-181049949/10000000000) := imul_px (-62563809/2500000000) (-181049949/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (2069986053/5000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (2124421163/5000000000) := imul_nn (2069986053/5000000000) (2124421163/5000000000) hp5 hs5 (by norm_num)
  have hS5 : (18179879361/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (18511953003/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (9013287897/5000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (3688617427/2000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (6297501/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (404769/1048576) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6 : (1884471/1048576) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (1902281/1048576) := imul_nn (1884471/1048576) (1902281/1048576) hT hL6 (by norm_num)
  have hd6 := dtrig _ (1849/1024) (8905/1048576) (by norm_num) hx6
  have hc6 : (-301217081/1250000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-2244466523/10000000000) := cos_encl2 _ (1849/1024) (isub (-301217081/1250000000) (-2244466523/10000000000) (imul_py (-1163571773/5000000000) (-18616477/80000000) pt47.1 hd6.1 (by norm_num)) (imul_px (-41296551/5000000000) (41296551/5000000000) pt47.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (9705337389/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (4872607247/5000000000) := sin_encl2 _ (1849/1024) (iadd (9705337389/10000000000) (4872607247/5000000000) (imul_nn (4862550293/5000000000) (9725451297/10000000000) pt47.2 hd6.1 (by norm_num)) (imul_nx (-19763197/10000000000) (19763197/10000000000) pt47.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-465100619/5000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-16849673/200000000) := imul_px (-465100619/5000000000) (-16849673/200000000) hp6 hc6 (by norm_num)
  have hi6 : (3642998451/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (1880913127/5000000000) := imul_nn (3642998451/10000000000) (1880913127/5000000000) hp6 hs6 (by norm_num)
  have hS6 : (17249678123/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (17669469353/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (4333914849/2000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (22204913389/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (723547/2097152) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (2983539/8388608) := rpow_mid 7 (by norm_num) rp41 rp42 h1 h2
  have hx7 : (2046443/1048576) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (2065941/1048576) := imul_nn (2046443/1048576) (2065941/1048576) hT hL7 (by norm_num)
  have hd7 := dtrig _ (251/128) (9749/1048576) (by norm_num) hx7
  have hc7 : (-3889177073/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-1858519113/5000000000) := cos_encl2 _ (251/128) (isub (-3889177073/10000000000) (-1858519113/5000000000) (imul_py (-1901594919/5000000000) (-3803025461/10000000000) pt48.1 hd7.1 (by norm_num)) (imul_px (-17197447/2000000000) (17197447/2000000000) pt48.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (9212794387/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (185678269/200000000) := sin_encl2 _ (251/128) (iadd (9212794387/10000000000) (185678269/200000000) (imul_nn (4624077027/5000000000) (9248553783/10000000000) pt48.2 hd7.1 (by norm_num)) (imul_nx (-35359667/10000000000) (35359667/10000000000) pt48.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-34581159/250000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-64121529/500000000) := imul_px (-34581159/250000000) (-64121529/500000000) hp7 hc7 (by norm_num)
  have hi7 : (39731799/125000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (3301968319/10000000000) := imul_nn (39731799/125000000) (3301968319/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (15866431763/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (16387038773/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (4969623633/2000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (6376720427/2500000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (672593/2097152) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (347403/1048576) := rpow_mid 8 (by norm_num) rp50 rp51 h1 h2
  have hx8 : (1093633/524288) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (1103871/524288) := imul_nn (1093633/524288) (1103871/524288) hT hL8 (by norm_num)
  have hd8 := dtrig _ (1073/512) (5119/524288) (by norm_num) hx8
  have hc8 : (-1273953969/2500000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-4926592313/10000000000) := cos_encl2 _ (1073/512) (isub (-1273953969/2500000000) (-4926592313/10000000000) (imul_py (-626415441/1250000000) (-5011084661/10000000000) pt49.1 hd8.1 (by norm_num)) (imul_px (-21123087/2500000000) (21123087/2500000000) pt49.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8 : (860436489/1000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (8702635667/10000000000) := sin_encl2 _ (1073/512) (iadd (860436489/1000000000) (8702635667/10000000000) (imul_nn (4326647019/5000000000) (8653706519/10000000000) pt49.2 hd8.1 (by norm_num)) (imul_nx (-12232287/2500000000) (12232287/2500000000) pt49.1 hd8.2 (by norm_num)) (by norm_num))
  have hr8 : (-844145643/5000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-395010889/2500000000) := imul_px (-844145643/5000000000) (-395010889/2500000000) hp8 hc8 (by norm_num)
  have hi8 : (1379784487/5000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (2883264293/10000000000) := imul_nn (1379784487/5000000000) (2883264293/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (14178140477/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (14806995217/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (27607687139/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (28390146001/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have e1 := imul_py (-13556209/19531250) (-6424469903/10000000000) hM hS8 (by norm_num)
  have e2 := imul_nn (27693961161/10000000000) (28745022827/10000000000) hT hI8 (by norm_num)
  have e3 := icmul (-844145643/625000000) (-395010889/312500000) (((8:ℕ)):ℝ) (by positivity) hr8 (by norm_num)
  have hPR : (1449370373/2000000000) ≤ PRe 8 σ t ∧ PRe 8 σ t ≤ (2420051119/2500000000) := iadd (1449370373/2000000000) (2420051119/2500000000) (iadd (20753182153/10000000000) (5580138231/2500000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (2844489433/2000000000) (7496041329/5000000000) hT hS8 (by norm_num)
  have f2 := imul_py (-6653940469/5000000000) (-6254866617/5000000000) hM hI8 (by norm_num)
  have f3 := icmul (1379784487/625000000) (2883264293/1250000000) (((8:ℕ)):ℝ) (by positivity) hi8 (by norm_num)
  have hPI : (733213211/2000000000) ≤ PIm 8 σ t ∧ PIm 8 σ t ≤ (1555852951/2500000000) := isub (733213211/2000000000) (1555852951/2500000000) (isub (26732180399/10000000000) (7074990899/2500000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (1449370373/2000000000)^2 ≤ PRe 8 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (733213211/2000000000)^2 ≤ PIm 8 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 8 σ t (17/32) (35/64) (81/80) (347403/1048576) (1449370373/2000000000) (733213211/2000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp8.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx5 (σ t : ℝ) (h1 : (35/64) ≤ σ) (h2 : σ ≤ (9/16)) (h3 : (159/160) ≤ t) (h4 : t ≤ (81/80)) : ZC σ t := by
  refine ⟨8, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (159/160) ≤ t ∧ t ≤ (81/80) := ⟨h3, h4⟩
  have hM : (-29/64) ≤ σ - 1 ∧ σ - 1 ≤ (-7/16) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2840079/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11484027/16777216) := rpow_mid 2 (by norm_num) rp21 rp22 h1 h2
  have hx2 : (722273/1048576) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (735903/1048576) := imul_nn (722273/1048576) (735903/1048576) hT hL2 (by norm_num)
  have hd2 := dtrig _ (89/128) (6815/1048576) (by norm_num) hx2
  have hc2 : (1909184289/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (7720171547/10000000000) := cos_encl2 _ (89/128) (isub (1909184289/2500000000) (7720171547/10000000000) (imul_nn (479898329/625000000) (7678535439/10000000000) pt52.1 hd2.1 (by norm_num)) (imul_px (-10409027/2500000000) (10409027/2500000000) pt52.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (3178106957/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (1614039821/2500000000) := sin_encl2 _ (89/128) (iadd (3178106957/5000000000) (1614039821/2500000000) (imul_nn (6406118947/10000000000) (6406254251/10000000000) pt52.2 hd2.1 (by norm_num)) (imul_px (-49905033/10000000000) (49905033/10000000000) pt52.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (10342091/20000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (2642233923/5000000000) := imul_nn (10342091/20000000) (2642233923/5000000000) hp2 hc2 (by norm_num)
  have hi2 : (430396787/1000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (2209624873/5000000000) := imul_nn (430396787/1000000000) (2209624873/5000000000) hp2 hs2 (by norm_num)
  have hS2 : (30342091/20000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (7642233923/5000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (430396787/1000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (2209624873/5000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9043553/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4600069/8388608) := rpow_mid 3 (by norm_num) rp24 rp25 h1 h2
  have hx3 : (572389/524288) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (583195/524288) := imul_nn (572389/524288) (583195/524288) hT hL3 (by norm_num)
  have hd3 := dtrig _ (2257/2048) (5403/524288) (by norm_num) hx3
  have hc3 : (4425496887/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (1152403293/2500000000) := cos_encl2 _ (2257/2048) (isub (4425496887/10000000000) (1152403293/2500000000) (imul_nn (4517435083/10000000000) (141177343/312500000) pt53.1 hd3.1 (by norm_num)) (imul_px (-22984549/2500000000) (22984549/2500000000) pt53.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (8874326917/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (8967913587/10000000000) := sin_encl2 _ (2257/2048) (iadd (8874326917/10000000000) (8967913587/10000000000) (imul_nn (4460441693/5000000000) (4460678559/5000000000) pt53.2 hd3.1 (by norm_num)) (imul_px (-46556469/10000000000) (46556469/10000000000) pt53.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (1192754973/5000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (2527777989/10000000000) := imul_nn (1192754973/5000000000) (2527777989/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (2391798669/5000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (3841987/7812500) := imul_nn (2391798669/5000000000) (3841987/7812500) hp3 hs3 (by norm_num)
  have hS3 : (8778277723/5000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (3562449167/2000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (1135945651/1250000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (4668496553/5000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (7692385/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (7860831/16777216) := rpow_mid 4 (by norm_num) rp27 rp28 h1 h2
  have hx4 : (722273/524288) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (735903/524288) := imul_nn (722273/524288) (735903/524288) hT hL4 (by norm_num)
  have hd4 := dtrig _ (89/64) (6815/524288) (by norm_num) hx4
  have hc4 : (66557927/400000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (959931513/5000000000) := cos_encl2 _ (89/64) (isub (66557927/400000000) (959931513/5000000000) (imul_nn (358365981/2000000000) (111998831/625000000) pt54.1 hd4.1 (by norm_num)) (imul_px (-12788173/1000000000) (12788173/1000000000) pt54.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (4907002851/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (1232677909/1250000000) := sin_encl2 _ (89/64) (iadd (4907002851/5000000000) (1232677909/1250000000) (imul_nn (2459324729/2500000000) (4919065029/5000000000) pt54.2 hd4.1 (by norm_num)) (imul_px (-11646607/5000000000) (11646607/5000000000) pt54.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (381461679/5000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (449768269/5000000000) := imul_nn (381461679/5000000000) (449768269/5000000000) hp4 hc4 (by norm_num)
  have hi4 : (4499740019/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (1155122843/2500000000) := imul_nn (4499740019/10000000000) (1155122843/2500000000) hp4 hs4 (by norm_num)
  have hS4 : (4579869701/2500000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (18711782373/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (13587305227/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (6978742239/5000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (1696247/4194304) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3478891/8388608) := rpow_mid 5 (by norm_num) rp30 rp31 h1 h2
  have hx5 : (838315/524288) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (854357/524288) := imul_nn (838315/524288) (854357/524288) hT hL5 (by norm_num)
  have hd5 := dtrig _ (1653/1024) (8021/524288) (by norm_num) hx5
  have hc5 : (-587322013/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-2199869/78125000) := cos_encl2 _ (1653/1024) (isub (-587322013/10000000000) (-2199869/78125000) (imul_py (-217239023/5000000000) (-434427199/10000000000) pt55.1 hd5.1 (by norm_num)) (imul_px (-152843967/10000000000) (152843967/10000000000) pt55.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (4991370401/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (1999440799/2000000000) := sin_encl2 _ (1653/1024) (iadd (4991370401/5000000000) (1999440799/2000000000) (imul_nn (4994693907/5000000000) (9990556983/10000000000) pt55.2 hd5.1 (by norm_num)) (imul_nx (-1661753/2500000000) (1661753/2500000000) pt55.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-24357191/1000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-113876989/10000000000) := imul_px (-24357191/1000000000) (-113876989/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (807437617/2000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (4146001697/10000000000) := imul_nn (807437617/2000000000) (4146001697/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (9037953447/5000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (2324738173/1250000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (68845677/39062500) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (724139447/400000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (765455/2097152) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (3148753/8388608) := rpow_mid 6 (by norm_num) rp33 rp34 h1 h2
  have hx6 : (1867053/1048576) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (1902291/1048576) := imul_nn (1867053/1048576) (1902291/1048576) hT hL6 (by norm_num)
  have hd6 := dtrig _ (3681/2048) (17619/1048576) (by norm_num) hx6
  have hc6 : (-1205034549/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-65071397/312500000) := cos_encl2 _ (3681/2048) (isub (-1205034549/5000000000) (-65071397/312500000) (imul_py (-70197983/312500000) (-1123009173/5000000000) pt56.1 hd6.1 (by norm_num)) (imul_px (-81866821/5000000000) (81866821/5000000000) pt56.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (242632821/250000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (2445544457/2500000000) := sin_encl2 _ (3681/2048) (iadd (242632821/250000000) (2445544457/2500000000) (imul_nn (4871528769/5000000000) (974443313/1000000000) pt56.2 hd6.1 (by norm_num)) (imul_nx (-18872349/5000000000) (18872349/5000000000) pt56.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-904645003/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-30401139/400000000) := imul_px (-904645003/10000000000) (-30401139/400000000) hp6 hc6 (by norm_num)
  have hi6 : (141696553/400000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (3671844219/10000000000) := imul_nn (141696553/400000000) (3671844219/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (17171261891/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (17837876909/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (21166907137/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (10887665197/5000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (2807515/8388608) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (5788381/16777216) := rpow_mid 7 (by norm_num) rp58 rp59 h1 h2
  have hx7 : (2027681/1048576) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (2066271/1048576) := imul_nn (2027681/1048576) (2066271/1048576) hT hL7 (by norm_num)
  have hd7 := dtrig _ (1999/1024) (19295/1048576) (by norm_num) hx7
  have hc7 : (-3892550367/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-1775167641/5000000000) := cos_encl2 _ (1999/1024) (isub (-3892550367/10000000000) (-1775167641/5000000000) (imul_py (-1860878937/5000000000) (-148845111/400000000) pt57.1 hd7.1 (by norm_num)) (imul_px (-170792493/10000000000) (170792493/10000000000) pt57.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (9211566613/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (9350107223/10000000000) := sin_encl2 _ (1999/1024) (iadd (9211566613/10000000000) (9350107223/10000000000) (imul_nn (9280051223/10000000000) (9281622613/10000000000) pt57.2 hd7.1 (by norm_num)) (imul_nx (-6848461/1000000000) (6848461/1000000000) pt57.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-83936619/625000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-594116423/5000000000) := imul_px (-83936619/625000000) (-594116423/5000000000) hp7 hc7 (by norm_num)
  have hi7 : (1541472163/5000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (806480393/2500000000) := imul_nn (1541472163/5000000000) (806480393/2500000000) hp7 hs7 (by norm_num)
  have hS7 : (15828275987/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (16649644063/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (24249851463/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (12500625983/5000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5208727/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (5380749/16777216) := rpow_mid 8 (by norm_num) rp61 rp62 h1 h2
  have hx8 : (2166819/1048576) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (2207709/1048576) := imul_nn (2166819/1048576) (2207709/1048576) hT hL8 (by norm_num)
  have hd8 := dtrig _ (267/128) (20445/1048576) (by norm_num) hx8
  have hc8 : (-5096252059/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-4755965603/10000000000) := cos_encl2 _ (267/128) (isub (-5096252059/10000000000) (-4755965603/10000000000) (imul_py (-2463288531/5000000000) (-24628203/50000000) pt60.1 hd8.1 (by norm_num)) (imul_px (-169674997/10000000000) (169674997/10000000000) pt60.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8 : (2151129973/2500000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (1099786197/1250000000) := sin_encl2 _ (267/128) (iadd (2151129973/2500000000) (1099786197/1250000000) (imul_nn (4350288829/5000000000) (870223181/1000000000) pt60.2 hd8.1 (by norm_num)) (imul_nx (-48028883/5000000000) (48028883/5000000000) pt60.1 hd8.2 (by norm_num)) (by norm_num))
  have hr8 : (-1634457897/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-1476557639/10000000000) := imul_px (-1634457897/10000000000) (-1476557639/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (2671396439/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (1410883303/5000000000) := imul_nn (2671396439/10000000000) (1410883303/5000000000) hp8 hs8 (by norm_num)
  have hS8 : (1419381809/1000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (1896635803/1250000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (13460623951/5000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (6955754643/2500000000) := SI_step 7 hI7 hi8 (by norm_num)
  have e1 := imul_py (-3437652393/5000000000) (-3104897707/5000000000) hM hS8 (by norm_num)
  have e2 := imul_nn (13376495051/5000000000) (5634161261/2000000000) hT hI8 (by norm_num)
  have e3 := icmul (-1634457897/1250000000) (-1476557639/1250000000) (((8:ℕ)):ℝ) (by positivity) hr8 (by norm_num)
  have hPR : (340101107/500000000) ≤ PRe 8 σ t ∧ PRe 8 σ t ≤ (10148549779/10000000000) := iadd (340101107/500000000) (10148549779/10000000000) (iadd (4969421329/2500000000) (21961010891/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (7052553363/5000000000) (3072550001/2000000000) hT hS8 (by norm_num)
  have f2 := imul_py (-12607305291/10000000000) (-11778045957/10000000000) hM hI8 (by norm_num)
  have f3 := icmul (2671396439/1250000000) (1410883303/625000000) (((8:ℕ)):ℝ) (by positivity) hi8 (by norm_num)
  have hPI : (661803967/2000000000) ≤ PIm 8 σ t ∧ PIm 8 σ t ≤ (824860473/1250000000) := isub (661803967/2000000000) (824860473/1250000000) (isub (25883152683/10000000000) (218516057/78125000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (340101107/500000000)^2 ≤ PRe 8 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (661803967/2000000000)^2 ≤ PIm 8 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 8 σ t (35/64) (9/16) (81/80) (5380749/16777216) (340101107/500000000) (661803967/2000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp8.2 hdR hdI (by norm_num)

theorem cover (σ t : ℝ) (h1 : (17/32) ≤ σ) (h2 : σ ≤ (9/16)) (h3 : (39/40) ≤ t) (h4 : t ≤ (81/80)) : ZC σ t := by
  rcases le_total t (159/160) with g1 | g1
  · 
    rcases le_total σ (35/64) with g2 | g2
    · 
      rcases le_total t (63/64) with g3 | g3
      · 
        exact bx0 σ t h1 g2 h3 g3
      · 
        exact bx1 σ t h1 g2 g3 g1
    · 
      exact bx2 σ t g2 h2 h3 g1
  · 
    rcases le_total σ (35/64) with g4 | g4
    · 
      rcases le_total t (321/320) with g5 | g5
      · 
        exact bx3 σ t h1 g4 g1 g5
      · 
        exact bx4 σ t h1 g4 g5 h4
    · 
      exact bx5 σ t g4 h2 g1 h4

theorem zeta_ne_zero_rect (s : ℂ) : (17/32) ≤ s.re → s.re ≤ (9/16) → (39/40) ≤ |s.im| → |s.im| ≤ (81/80) → riemannZeta s ≠ 0 := by
  intro h1 h2 h0 h3
  exact zeta_of_ZC s (by linarith) (by linarith) (cover s.re |s.im| h1 h2 h0 h3)

end RB_T120_c27
end EM

#print axioms EM.RB_T120_c27.zeta_ne_zero_rect
