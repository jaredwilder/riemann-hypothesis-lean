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

namespace RB_T120_c29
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

theorem pt0 : ((7615609217/10000000000) ≤ Real.cos (361/512) ∧ Real.cos (361/512) ≤ (3807804609/5000000000)) ∧ ((1620233321/2500000000) ≤ Real.sin (361/512) ∧ Real.sin (361/512) ≤ (1296186657/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp1 : (11672111/16777216) ≤ (((2:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 2 (by norm_num) (67/128) 67 128 (11672111/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp2 : (((2:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (11735495/16777216) :=
  rpow_hi 2 (by norm_num) (33/64) 66 128 (11735495/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt3 : ((4377732979/10000000000) ≤ Real.cos (2289/2048) ∧ Real.cos (2289/2048) ≤ (218886649/500000000)) ∧ ((4495426953/5000000000) ≤ Real.sin (2289/2048) ∧ Real.sin (2289/2048) ≤ (8990853907/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp4 : (9440101/16777216) ≤ (((3:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 3 (by norm_num) (67/128) 67 128 (9440101/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp5 : (((3:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (4760739/8388608) :=
  rpow_hi 3 (by norm_num) (33/64) 66 128 (4760739/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt6 : ((99968797/625000000) ≤ Real.cos (361/256) ∧ Real.cos (361/256) ≤ (1599500753/10000000000)) ∧ ((2467812763/2500000000) ≤ Real.sin (361/256) ∧ Real.sin (361/256) ≤ (9871251053/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp7 : (8120429/16777216) ≤ (((4:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 4 (by norm_num) (67/128) 67 128 (8120429/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp8 : (((4:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (2052215/4194304) :=
  rpow_hi 4 (by norm_num) (33/64) 66 128 (2052215/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt9 : ((-41476187/625000000) ≤ Real.cos (3353/2048) ∧ Real.cos (3353/2048) ≤ (-663618991/10000000000)) ∧ ((1995591239/2000000000) ≤ Real.sin (3353/2048) ∧ Real.sin (3353/2048) ≤ (2494489049/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp10 : (3612623/8388608) ≤ (((5:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 5 (by norm_num) (67/128) 67 128 (3612623/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp11 : (((5:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (7316673/16777216) :=
  rpow_hi 5 (by norm_num) (33/64) 66 128 (7316673/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt12 : ((-2493002071/10000000000) ≤ Real.cos (3733/2048) ∧ Real.cos (3733/2048) ≤ (-249300207/1000000000)) ∧ ((4842131263/5000000000) ≤ Real.sin (3733/2048) ∧ Real.sin (3733/2048) ≤ (9684262527/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp13 : (820949/2097152) ≤ (((6:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 6 (by norm_num) (67/128) 67 128 (820949/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp14 : (((6:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (3330089/8388608) :=
  rpow_hi 6 (by norm_num) (33/64) 66 128 (3330089/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt15 : ((-3974129361/10000000000) ≤ Real.cos (2027/1024) ∧ Real.cos (2027/1024) ≤ (-49676617/125000000)) ∧ ((8961327/9765625) ≤ Real.sin (2027/1024) ∧ Real.sin (2027/1024) ≤ (9176398849/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp16 : (378655/1048576) ≤ (((7:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 7 (by norm_num) (67/128) 67 128 (378655/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp17 : (((7:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (6151293/16777216) :=
  rpow_hi 7 (by norm_num) (33/64) 66 128 (6151293/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt18 : ((-1294843671/2500000000) ≤ Real.cos (1083/512) ∧ Real.cos (1083/512) ≤ (-5179374683/10000000000)) ∧ ((8554184817/10000000000) ≤ Real.sin (1083/512) ∧ Real.sin (1083/512) ≤ (4277092409/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp19 : (5649481/16777216) ≤ (((8:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 8 (by norm_num) (67/128) 67 128 (5649481/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp20 : (((8:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (5742015/16777216) :=
  rpow_hi 8 (by norm_num) (33/64) 66 128 (5742015/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt21 : ((-6163246351/10000000000) ≤ Real.cos (4577/2048) ∧ Real.cos (4577/2048) ≤ (-123264927/200000000)) ∧ ((7874921867/10000000000) ≤ Real.sin (4577/2048) ∧ Real.sin (4577/2048) ≤ (1968730467/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp22 : (2655849/8388608) ≤ (((9:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 9 (by norm_num) (67/128) 67 128 (2655849/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp23 : (((9:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (2701835/8388608) :=
  rpow_hi 9 (by norm_num) (33/64) 66 128 (2701835/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp24 : (11609075/16777216) ≤ (((2:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 2 (by norm_num) (17/32) 68 128 (11609075/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp25 : (((2:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (2918029/4194304) :=
  rpow_hi 2 (by norm_num) (67/128) 67 128 (2918029/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp26 : (146241/262144) ≤ (((3:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 3 (by norm_num) (17/32) 68 128 (146241/262144) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp27 : (((3:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (4720053/8388608) :=
  rpow_hi 3 (by norm_num) (67/128) 67 128 (4720053/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp28 : (2008239/4194304) ≤ (((4:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 4 (by norm_num) (17/32) 68 128 (2008239/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp29 : (((4:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (4060217/8388608) :=
  rpow_hi 4 (by norm_num) (67/128) 67 128 (4060217/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp30 : (3567483/8388608) ≤ (((5:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 5 (by norm_num) (17/32) 68 128 (3567483/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp31 : (((5:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (7225251/16777216) :=
  rpow_hi 5 (by norm_num) (67/128) 67 128 (7225251/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp32 : (6476299/16777216) ≤ (((6:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 6 (by norm_num) (17/32) 68 128 (6476299/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp33 : (((6:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (6567597/16777216) :=
  rpow_hi 6 (by norm_num) (67/128) 67 128 (6567597/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp34 : (5967073/16777216) ≤ (((7:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 7 (by norm_num) (17/32) 68 128 (5967073/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp35 : (((7:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (6058485/16777216) :=
  rpow_hi 7 (by norm_num) (67/128) 67 128 (6058485/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt36 : ((7574317331/10000000000) ≤ Real.cos (1457/2048) ∧ Real.cos (1457/2048) ≤ (1893579333/2500000000)) ∧ ((3264571831/5000000000) ≤ Real.sin (1457/2048) ∧ Real.sin (1457/2048) ≤ (6529143663/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt37 : ((107132827/250000000) ≤ Real.cos (1155/1024) ∧ Real.cos (1155/1024) ≤ (4285313081/10000000000)) ∧ ((4517634663/5000000000) ≤ Real.sin (1155/1024) ∧ Real.sin (1155/1024) ≤ (9035269327/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt38 : ((1469226957/10000000000) ≤ Real.cos (2915/2048) ∧ Real.cos (2915/2048) ≤ (734613479/5000000000)) ∧ ((395659191/400000000) ≤ Real.sin (2915/2048) ∧ Real.sin (2915/2048) ≤ (309108743/312500000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt39 : ((-407285359/5000000000) ≤ Real.cos (423/256) ∧ Real.cos (423/256) ≤ (-814570717/10000000000)) ∧ ((996676851/1000000000) ≤ Real.sin (423/256) ∧ Real.sin (423/256) ≤ (9966768511/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt40 : ((-2653425033/10000000000) ≤ Real.cos (3767/2048) ∧ Real.cos (3767/2048) ≤ (-331678129/1250000000)) ∧ ((9641542179/10000000000) ≤ Real.sin (3767/2048) ∧ Real.sin (3767/2048) ≤ (482077109/500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt41 : ((-2069628171/5000000000) ≤ Real.cos (4091/2048) ∧ Real.cos (4091/2048) ≤ (-4139256341/10000000000)) ∧ ((9103106993/10000000000) ≤ Real.sin (4091/2048) ∧ Real.sin (4091/2048) ≤ (4551553497/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt42 : ((-334090633/625000000) ≤ Real.cos (1093/512) ∧ Real.cos (1093/512) ≤ (-5345450127/10000000000)) ∧ ((8451400057/10000000000) ≤ Real.sin (1093/512) ∧ Real.sin (1093/512) ≤ (4225700029/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt43 : ((-3161718229/5000000000) ≤ Real.cos (4619/2048) ∧ Real.cos (4619/2048) ≤ (-6323436457/10000000000)) ∧ ((1549376021/2000000000) ≤ Real.sin (4619/2048) ∧ Real.sin (4619/2048) ≤ (3873440053/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt44 : ((-7124428057/10000000000) ≤ Real.cos (4841/2048) ∧ Real.cos (4841/2048) ≤ (-890553507/1250000000)) ∧ ((3508650911/5000000000) ≤ Real.sin (4841/2048) ∧ Real.sin (4841/2048) ≤ (7017301823/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp45 : (5026691/16777216) ≤ (((10:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 10 (by norm_num) (67/128) 67 128 (5026691/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp46 : (((10:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (5117939/16777216) :=
  rpow_hi 10 (by norm_num) (33/64) 66 128 (5117939/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp47 : (5558443/16777216) ≤ (((8:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 8 (by norm_num) (17/32) 68 128 (5558443/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp48 : (((8:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (2824743/8388608) :=
  rpow_hi 8 (by norm_num) (67/128) 67 128 (2824743/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx0 (σ t : ℝ) (h1 : (33/64) ≤ σ) (h2 : σ ≤ (67/128)) (h3 : (81/80) ≤ t) (h4 : t ≤ (327/320)) : ZC σ t := by
  refine ⟨9, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (81/80) ≤ t ∧ t ≤ (327/320) := ⟨h3, h4⟩
  have hM : (-31/64) ≤ σ - 1 ∧ σ - 1 ≤ (-61/128) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11672111/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11735495/16777216) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2 : (367951/524288) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (371377/524288) := imul_nn (367951/524288) (371377/524288) hT hL2 (by norm_num)
  have hd2 := dtrig _ (361/512) (1713/524288) (by norm_num) hx2
  have hc2 : (7594393491/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (1527356859/2000000000) := cos_encl2 _ (361/512) (isub (7594393491/10000000000) (1527356859/2000000000) (imul_nn (951946071/1250000000) (3807804609/5000000000) pt0.1 hd2.1 (by norm_num)) (imul_px (-21175077/10000000000) (21175077/10000000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (64560163/100000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (1626453919/2500000000) := sin_encl2 _ (361/512) (iadd (64560163/100000000) (1626453919/2500000000) (imul_nn (6480898691/10000000000) (1296186657/2000000000) pt0.2 hd2.1 (by norm_num)) (imul_px (-24882391/10000000000) (24882391/10000000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (5283510911/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (5341854329/10000000000) := imul_nn (5283510911/10000000000) (5341854329/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (898305641/2000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (2275376539/5000000000) := imul_nn (898305641/2000000000) (2275376539/5000000000) hp2 hs2 (by norm_num)
  have hS2 : (15283510911/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (15341854329/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (898305641/2000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (2275376539/5000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9440101/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4760739/8388608) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3 : (583189/524288) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (588779/524288) := imul_nn (583189/524288) (588779/524288) hT hL3 (by norm_num)
  have hd3 := dtrig _ (2289/2048) (2795/524288) (by norm_num) hx3
  have hc3 : (2164870087/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (4425663577/10000000000) := cos_encl2 _ (2289/2048) (isub (2164870087/5000000000) (4425663577/10000000000) (imul_nn (4377670771/10000000000) (218886649/500000000) pt3.1 hd3.1 (by norm_num)) (imul_px (-47930597/10000000000) (47930597/10000000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (4483694139/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (360567671/400000000) := sin_encl2 _ (2289/2048) (iadd (4483694139/5000000000) (360567671/400000000) (imul_nn (4495363073/5000000000) (8990853907/10000000000) pt3.2 hd3.1 (by norm_num)) (imul_px (-5834467/2500000000) (5834467/2500000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (487246329/2000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (1255835843/5000000000) := imul_nn (487246329/2000000000) (1255835843/5000000000) hp3 hc3 (by norm_num)
  have hi3 : (5045715037/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (5115773003/10000000000) := imul_nn (5045715037/10000000000) (5115773003/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (4429935639/2500000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (3570705203/2000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (4768621621/5000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (9666526081/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (8120429/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (2052215/4194304) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4 : (1471805/1048576) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1485507/1048576) := imul_nn (1471805/1048576) (1485507/1048576) hT hL4 (by norm_num)
  have hd4 := dtrig _ (361/256) (6851/1048576) (by norm_num) hx4
  have hc4 : (1534971581/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (207999473/1250000000) := cos_encl2 _ (361/256) (isub (1534971581/10000000000) (207999473/1250000000) (imul_nn (399866653/2500000000) (1599500753/10000000000) pt6.1 hd4.1 (by norm_num)) (imul_px (-64495031/10000000000) (64495031/10000000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (9860589823/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (2470425397/2500000000) := sin_encl2 _ (361/256) (iadd (9860589823/10000000000) (2470425397/2500000000) (imul_nn (4935520179/5000000000) (9871251053/10000000000) pt6.2 hd4.1 (by norm_num)) (imul_px (-2090107/2000000000) (2090107/2000000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (185737427/2500000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (203542537/2500000000) := imul_nn (185737427/2500000000) (203542537/2500000000) hp4 hc4 (by norm_num)
  have hi4 : (4772676203/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (966996013/2000000000) := imul_nn (4772676203/10000000000) (966996013/2000000000) hp4 hs4 (by norm_num)
  have hS4 : (2307836533/1250000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (18667696163/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (2861983889/2000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (7250753073/5000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (3612623/8388608) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (7316673/16777216) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5 : (1708713/1048576) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1724759/1048576) := imul_nn (1708713/1048576) (1724759/1048576) hT hL5 (by norm_num)
  have hd5 := dtrig _ (3353/2048) (8023/1048576) (by norm_num) hx5
  have hc5 : (-739963619/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-293627469/5000000000) := cos_encl2 _ (3353/2048) (isub (-739963619/10000000000) (-293627469/5000000000) (imul_py (-41476187/625000000) (-132719913/2000000000) pt9.1 hd5.1 (by norm_num)) (imul_px (-76344627/10000000000) (76344627/10000000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (4986293279/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (2495758441/2500000000) := sin_encl2 _ (3353/2048) (iadd (4986293279/5000000000) (2495758441/2500000000) (imul_nn (4988832063/5000000000) (2494489049/2500000000) pt9.2 hd5.1 (by norm_num)) (imul_nx (-79337/156250000) (79337/156250000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-322703829/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-252906167/10000000000) := imul_px (-322703829/10000000000) (-252906167/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (1073694097/2500000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (870735569/2000000000) := imul_nn (1073694097/2500000000) (870735569/2000000000) hp5 hs5 (by norm_num)
  have hS5 : (3627997687/2000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (4603697499/2500000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (18604695833/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (18855183991/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (820949/2097152) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (3330089/8388608) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6 : (237785/131072) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (240039/131072) := imul_nn (237785/131072) (240039/131072) hT hL6 (by norm_num)
  have hd6 := dtrig _ (3733/2048) (1127/131072) (by norm_num) hx6
  have hc6 : (-1288135267/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-2409641451/10000000000) := cos_encl2 _ (3733/2048) (isub (-1288135267/5000000000) (-2409641451/10000000000) (imul_py (-2493002071/10000000000) (-1246454957/5000000000) pt12.1 hd6.1 (by norm_num)) (imul_px (-83268463/10000000000) (83268463/10000000000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (2415617223/2500000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (75825767/78125000) := sin_encl2 _ (3733/2048) (iadd (2415617223/2500000000) (75825767/78125000) (imul_nn (9683904541/10000000000) (9684262527/10000000000) pt12.2 hd6.1 (by norm_num)) (imul_nx (-21435649/10000000000) (21435649/10000000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-1022721549/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-235818951/2500000000) := imul_px (-1022721549/10000000000) (-235818951/2500000000) hp6 hc6 (by norm_num)
  have hi6 : (756492059/2000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (120404507/312500000) := imul_nn (756492059/2000000000) (120404507/312500000) hp6 hs6 (by norm_num)
  have hS6 : (8558633443/5000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (1091969637/625000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (699598629/312500000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (4541625643/2000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (378655/1048576) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (6151293/16777216) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7 : (516485/262144) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (521339/262144) := imul_nn (516485/262144) (521339/262144) hT hL7 (by norm_num)
  have hd7 := dtrig _ (2027/1024) (2427/262144) (by norm_num) hx7
  have hc7 : (-2029543471/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-243062591/625000000) := cos_encl2 _ (2027/1024) (isub (-2029543471/5000000000) (-243062591/625000000) (imul_py (-3974129361/10000000000) (-3973959037/10000000000) pt15.1 hd7.1 (by norm_num)) (imul_px (-84957581/10000000000) (84957581/10000000000) pt15.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (9139212003/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (9213192413/10000000000) := sin_encl2 _ (2027/1024) (iadd (9139212003/10000000000) (9213192413/10000000000) (imul_nn (9176005567/10000000000) (9176398849/10000000000) pt15.2 hd7.1 (by norm_num)) (imul_nx (-9198391/2500000000) (9198391/2500000000) pt15.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-1488246507/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-280874223/2000000000) := imul_px (-1488246507/10000000000) (-280874223/2000000000) hp7 hc7 (by norm_num)
  have hi7 : (1650146637/5000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (422247097/1250000000) := imul_nn (1650146637/5000000000) (422247097/1250000000) hp7 hs7 (by norm_num)
  have hS7 : (15629020379/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (16067143077/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (12843724701/5000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (26086104991/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5649481/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (5742015/16777216) := rpow_mid 8 (by norm_num) rp19 rp20 h1 h2
  have hx8 : (551927/262144) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (557065/262144) := imul_nn (551927/262144) (557065/262144) hT hL8 (by norm_num)
  have hd8 := dtrig _ (1083/512) (2569/262144) (by norm_num) hx8
  have hc8 : (-526320533/1000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-203811813/400000000) := cos_encl2 _ (1083/512) (isub (-526320533/1000000000) (-203811813/400000000) (imul_py (-1294843671/2500000000) (-5179125971/10000000000) pt18.1 hd8.1 (by norm_num)) (imul_px (-41915323/5000000000) (41915323/5000000000) pt18.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8 : (8503016397/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (8604942469/10000000000) := sin_encl2 _ (1083/512) (iadd (8503016397/10000000000) (8604942469/10000000000) (imul_nn (267305439/312500000) (4277092409/5000000000) pt18.2 hd8.1 (by norm_num)) (imul_nx (-50757651/10000000000) (50757651/10000000000) pt18.1 hd8.2 (by norm_num)) (by norm_num))
  have hr8 : (-112583503/625000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-1715765841/10000000000) := imul_px (-112583503/625000000) (-1715765841/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (1431632923/5000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (1472524069/5000000000) := imul_nn (1431632923/5000000000) (1472524069/5000000000) hp8 hs8 (by norm_num)
  have hS8 : (13827684331/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (3587844309/2500000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (1784419703/625000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (29031153129/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (2655849/8388608) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (2701835/8388608) := rpow_mid 9 (by norm_num) rp22 rp23 h1 h2
  have hx9 : (2332491/1048576) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (2354357/1048576) := imul_nn (2332491/1048576) (2354357/1048576) hT hL9 (by norm_num)
  have hd9 := dtrig _ (4577/2048) (10933/1048576) (by norm_num) hx9
  have hc9 : (-780669299/1250000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-3040401649/5000000000) := cos_encl2 _ (4577/2048) (isub (-780669299/1250000000) (-3040401649/5000000000) (imul_py (-6163246351/10000000000) (-6162911339/10000000000) pt21.1 hd9.1 (by norm_num)) (imul_px (-82108041/10000000000) (82108041/10000000000) pt21.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9 : (1952558149/2500000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (496198943/625000000) := sin_encl2 _ (4577/2048) (iadd (1952558149/2500000000) (496198943/625000000) (imul_nn (984311727/1250000000) (1968730467/2500000000) pt21.2 hd9.1 (by norm_num)) (imul_nx (-3213061/500000000) (3213061/500000000) pt21.1 hd9.2 (by norm_num)) (by norm_num))
  have hr9 : (-502881917/2500000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-192519371/1000000000) := imul_px (-502881917/2500000000) (-192519371/1000000000) hp9 hc9 (by norm_num)
  have hi9 : (309091783/1250000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (2557082503/10000000000) := imul_nn (309091783/1250000000) (2557082503/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (11816156663/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (6213091763/5000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (3877931189/1250000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (1974264727/625000000) := SI_step 8 hI8 hi9 (by norm_num)
  have e1 := imul_py (-3009466323/5000000000) (-5631137159/10000000000) hM hS9 (by norm_num)
  have e2 := imul_nn (3141124263/1000000000) (32279228287/10000000000) hT hI9 (by norm_num)
  have e3 := icmul (-4525937253/2500000000) (-1732674339/1000000000) (((9:ℕ)):ℝ) (by positivity) hr9 (by norm_num)
  have hPR : (1822140243/2500000000) ≤ PRe 9 σ t ∧ PRe 9 σ t ≤ (4660673869/5000000000) := iadd (1822140243/2500000000) (4660673869/5000000000) (iadd (793509687/312500000) (3331011391/1250000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (11963858621/10000000000) (12698006291/10000000000) hT hS9 (by norm_num)
  have f2 := imul_py (-3060110327/2000000000) (-7392306329/5000000000) hM hI9 (by norm_num)
  have f3 := icmul (2781826047/1250000000) (23013742527/10000000000) (((9:ℕ)):ℝ) (by positivity) hi9 (by norm_num)
  have hPI : (233420547/625000000) ≤ PIm 9 σ t ∧ PIm 9 σ t ≤ (114878991/200000000) := isub (233420547/625000000) (114878991/200000000) (isub (26748471279/10000000000) (13999278963/5000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (1822140243/2500000000)^2 ≤ PRe 9 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (233420547/625000000)^2 ≤ PIm 9 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 9 σ t (33/64) (67/128) (327/320) (2701835/8388608) (1822140243/2500000000) (233420547/625000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp9.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx1 (σ t : ℝ) (h1 : (67/128) ≤ σ) (h2 : σ ≤ (17/32)) (h3 : (81/80) ≤ t) (h4 : t ≤ (327/320)) : ZC σ t := by
  refine ⟨7, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (81/80) ≤ t ∧ t ≤ (327/320) := ⟨h3, h4⟩
  have hM : (-61/128) ≤ σ - 1 ∧ σ - 1 ≤ (-15/32) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11609075/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (2918029/4194304) := rpow_mid 2 (by norm_num) rp24 rp25 h1 h2
  have hx2 : (367951/524288) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (371377/524288) := imul_nn (367951/524288) (371377/524288) hT hL2 (by norm_num)
  have hd2 := dtrig _ (361/512) (1713/524288) (by norm_num) hx2
  have hc2 : (7594393491/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (1527356859/2000000000) := cos_encl2 _ (361/512) (isub (7594393491/10000000000) (1527356859/2000000000) (imul_nn (951946071/1250000000) (3807804609/5000000000) pt0.1 hd2.1 (by norm_num)) (imul_px (-21175077/10000000000) (21175077/10000000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (64560163/100000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (1626453919/2500000000) := sin_encl2 _ (361/512) (iadd (64560163/100000000) (1626453919/2500000000) (imul_nn (6480898691/10000000000) (1296186657/2000000000) pt0.2 hd2.1 (by norm_num)) (imul_px (-24882391/10000000000) (24882391/10000000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (1313744241/2500000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (265650249/500000000) := imul_nn (1313744241/2500000000) (265650249/500000000) hp2 hc2 (by norm_num)
  have hi2 : (4467271413/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (452617617/1000000000) := imul_nn (4467271413/10000000000) (452617617/1000000000) hp2 hs2 (by norm_num)
  have hS2 : (3813744241/2500000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (765650249/500000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (4467271413/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (452617617/1000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (146241/262144) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4720053/8388608) := rpow_mid 3 (by norm_num) rp26 rp27 h1 h2
  have hx3 : (583189/524288) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (588779/524288) := imul_nn (583189/524288) (588779/524288) hT hL3 (by norm_num)
  have hd3 := dtrig _ (2289/2048) (2795/524288) (by norm_num) hx3
  have hc3 : (2164870087/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (4425663577/10000000000) := cos_encl2 _ (2289/2048) (isub (2164870087/5000000000) (4425663577/10000000000) (imul_nn (4377670771/10000000000) (218886649/500000000) pt3.1 hd3.1 (by norm_num)) (imul_px (-47930597/10000000000) (47930597/10000000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (4483694139/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (360567671/400000000) := sin_encl2 _ (2289/2048) (iadd (4483694139/5000000000) (360567671/400000000) (imul_nn (4495363073/5000000000) (8990853907/10000000000) pt3.2 hd3.1 (by norm_num)) (imul_px (-5834467/2500000000) (5834467/2500000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (30192639/125000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (2490206557/10000000000) := imul_nn (30192639/125000000) (2490206557/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (2501296671/5000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (5072052829/10000000000) := imul_nn (2501296671/5000000000) (5072052829/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (4417597021/2500000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (17803211537/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (1893972951/2000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (9598228999/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (2008239/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (4060217/8388608) := rpow_mid 4 (by norm_num) rp28 rp29 h1 h2
  have hx4 : (1471805/1048576) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1485507/1048576) := imul_nn (1471805/1048576) (1485507/1048576) hT hL4 (by norm_num)
  have hd4 := dtrig _ (361/256) (6851/1048576) (by norm_num) hx4
  have hc4 : (1534971581/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (207999473/1250000000) := cos_encl2 _ (361/256) (isub (1534971581/10000000000) (207999473/1250000000) (imul_nn (399866653/2500000000) (1599500753/10000000000) pt6.1 hd4.1 (by norm_num)) (imul_px (-64495031/10000000000) (64495031/10000000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (9860589823/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (2470425397/2500000000) := sin_encl2 _ (361/256) (iadd (9860589823/10000000000) (2470425397/2500000000) (imul_nn (4935520179/5000000000) (9871251053/10000000000) pt6.2 hd4.1 (by norm_num)) (imul_px (-2090107/2000000000) (2090107/2000000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (367473339/5000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (201349973/2500000000) := imul_nn (367473339/5000000000) (201349973/2500000000) hp4 hc4 (by norm_num)
  have hi4 : (73769767/156250000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (956579513/2000000000) := imul_nn (73769767/156250000) (956579513/2000000000) hp4 hs4 (by norm_num)
  have hS4 : (9202667381/5000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (18608611429/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (14191129843/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (3595281641/2500000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (3567483/8388608) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (7225251/16777216) := rpow_mid 5 (by norm_num) rp30 rp31 h1 h2
  have hx5 : (1708713/1048576) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1724759/1048576) := imul_nn (1708713/1048576) (1724759/1048576) hT hL5 (by norm_num)
  have hd5 := dtrig _ (3353/2048) (8023/1048576) (by norm_num) hx5
  have hc5 : (-739963619/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-293627469/5000000000) := cos_encl2 _ (3353/2048) (isub (-739963619/10000000000) (-293627469/5000000000) (imul_py (-41476187/625000000) (-132719913/2000000000) pt9.1 hd5.1 (by norm_num)) (imul_px (-76344627/10000000000) (76344627/10000000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (4986293279/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (2495758441/2500000000) := sin_encl2 _ (3353/2048) (iadd (4986293279/5000000000) (2495758441/2500000000) (imul_nn (4988832063/5000000000) (2494489049/2500000000) pt9.2 hd5.1 (by norm_num)) (imul_nx (-79337/156250000) (79337/156250000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-318671637/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-49949217/2000000000) := imul_px (-318671637/10000000000) (-49949217/2000000000) hp5 hc5 (by norm_num)
  have hi5 : (4241112829/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (4299278539/10000000000) := imul_nn (4241112829/10000000000) (4299278539/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (28938661/16000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (286857271/156250000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (1152015167/625000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (18680405103/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (6476299/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6567597/16777216) := rpow_mid 6 (by norm_num) rp32 rp33 h1 h2
  have hx6 : (237785/131072) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (240039/131072) := imul_nn (237785/131072) (240039/131072) hT hL6 (by norm_num)
  have hd6 := dtrig _ (3733/2048) (1127/131072) (by norm_num) hx6
  have hc6 : (-1288135267/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-2409641451/10000000000) := cos_encl2 _ (3733/2048) (isub (-1288135267/5000000000) (-2409641451/10000000000) (imul_py (-2493002071/10000000000) (-1246454957/5000000000) pt12.1 hd6.1 (by norm_num)) (imul_px (-83268463/10000000000) (83268463/10000000000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (2415617223/2500000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (75825767/78125000) := sin_encl2 _ (3733/2048) (iadd (2415617223/2500000000) (75825767/78125000) (imul_nn (9683904541/10000000000) (9684262527/10000000000) pt12.2 hd6.1 (by norm_num)) (imul_nx (-21435649/10000000000) (21435649/10000000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-40340201/400000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-232540943/2500000000) := imul_px (-40340201/400000000) (-232540943/2500000000) hp6 hc6 (by norm_num)
  have hi6 : (1864941049/5000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (3799385681/10000000000) := imul_nn (1864941049/5000000000) (3799385681/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (170781581/100000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (4357175393/2500000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (2216212477/1000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (351246731/156250000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (5967073/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (6058485/16777216) := rpow_mid 7 (by norm_num) rp34 rp35 h1 h2
  have hx7 : (516485/262144) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (521339/262144) := imul_nn (516485/262144) (521339/262144) hT hL7 (by norm_num)
  have hd7 := dtrig _ (2027/1024) (2427/262144) (by norm_num) hx7
  have hc7 : (-2029543471/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-243062591/625000000) := cos_encl2 _ (2027/1024) (isub (-2029543471/5000000000) (-243062591/625000000) (imul_py (-3974129361/10000000000) (-3973959037/10000000000) pt15.1 hd7.1 (by norm_num)) (imul_px (-84957581/10000000000) (84957581/10000000000) pt15.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (9139212003/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (9213192413/10000000000) := sin_encl2 _ (2027/1024) (iadd (9139212003/10000000000) (9213192413/10000000000) (imul_nn (9176005567/10000000000) (9176398849/10000000000) pt15.2 hd7.1 (by norm_num)) (imul_nx (-9198391/2500000000) (9198391/2500000000) pt15.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-1465792499/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-1383182739/10000000000) := imul_px (-1465792499/10000000000) (-1383182739/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (203156267/625000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (3327011349/10000000000) := imul_nn (203156267/625000000) (3327011349/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (15612365601/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (16045518833/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (12706312521/5000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (25806802133/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have e1 := imul_py (-7646692569/10000000000) (-58546371/80000000) hM hS7 (by norm_num)
  have e2 := imul_nn (5146056571/2000000000) (2637132593/1000000000) hT hI7 (by norm_num)
  have e3 := icmul (-10260547493/10000000000) (-9682279173/10000000000) (((7:ℕ)):ℝ) (by positivity) hr7 (by norm_num)
  have hPR : (7823042793/10000000000) ≤ PRe 7 σ t ∧ PRe 7 σ t ≤ (4685375191/5000000000) := iadd (7823042793/10000000000) (4685375191/5000000000) (iadd (9041795143/5000000000) (3810605911/2000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (15807520171/10000000000) (8198257279/5000000000) hT hS7 (by norm_num)
  have f2 := imul_py (-6149277071/5000000000) (-2978041997/2500000000) hM hI7 (by norm_num)
  have f3 := icmul (1422093869/625000000) (23289079443/10000000000) (((7:ℕ)):ℝ) (by positivity) hi7 (by norm_num)
  have hPI : (1107652179/2500000000) ≤ PIm 7 σ t ∧ PIm 7 σ t ≤ (1485391699/2500000000) := isub (1107652179/2500000000) (1485391699/2500000000) (isub (27719688159/10000000000) (286950687/100000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (7823042793/10000000000)^2 ≤ PRe 7 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (1107652179/2500000000)^2 ≤ PIm 7 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 7 σ t (67/128) (17/32) (327/320) (6058485/16777216) (7823042793/10000000000) (1107652179/2500000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp7.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx2 (σ t : ℝ) (h1 : (33/64) ≤ σ) (h2 : σ ≤ (67/128)) (h3 : (327/320) ≤ t) (h4 : t ≤ (33/32)) : ZC σ t := by
  refine ⟨10, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (327/320) ≤ t ∧ t ≤ (33/32) := ⟨h3, h4⟩
  have hM : (-31/64) ≤ σ - 1 ∧ σ - 1 ≤ (-61/128) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11672111/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11735495/16777216) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2 : (742437/1048576) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (749531/1048576) := imul_nn (742437/1048576) (749531/1048576) hT hL2 (by norm_num)
  have hd2 := dtrig _ (1457/2048) (3547/1048576) (by norm_num) hx2
  have hc2 : (3776093987/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (3798201677/5000000000) := cos_encl2 _ (1457/2048) (isub (3776093987/5000000000) (3798201677/5000000000) (imul_nn (1893568499/2500000000) (1893579333/2500000000) pt36.1 hd2.1 (by norm_num)) (imul_px (-11043011/5000000000) (11043011/5000000000) pt36.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (6503484793/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (819345647/1250000000) := sin_encl2 _ (1457/2048) (iadd (6503484793/10000000000) (819345647/1250000000) (imul_nn (3264553153/5000000000) (6529143663/10000000000) pt36.2 hd2.1 (by norm_num)) (imul_px (-25621513/10000000000) (25621513/10000000000) pt36.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (210165921/400000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (664201033/1250000000) := imul_nn (210165921/400000000) (664201033/1250000000) hp2 hc2 (by norm_num)
  have hi2 : (2262276303/5000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (1146248191/2500000000) := imul_nn (2262276303/5000000000) (1146248191/2500000000) hp2 hs2 (by norm_num)
  have hS2 : (610165921/400000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (1914201033/1250000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (2262276303/5000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (1146248191/2500000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9440101/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4760739/8388608) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3 : (588589/524288) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (594131/524288) := imul_nn (588589/524288) (594131/524288) hT hL3 (by norm_num)
  have hd3 := dtrig _ (1155/1024) (2771/524288) (by norm_num) hx3
  have hc3 : (4237499451/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (4333066857/10000000000) := cos_encl2 _ (1155/1024) (isub (4237499451/10000000000) (4333066857/10000000000) (imul_nn (4285253227/10000000000) (4285313081/10000000000) pt37.1 hd3.1 (by norm_num)) (imul_px (-2984611/625000000) (2984611/625000000) pt37.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (9012494123/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (4528959167/5000000000) := sin_encl2 _ (1155/1024) (iadd (9012494123/10000000000) (4528959167/5000000000) (imul_nn (903514313/1000000000) (9035269327/10000000000) pt37.2 hd3.1 (by norm_num)) (imul_px (-22649007/10000000000) (22649007/10000000000) pt37.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (2384330201/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (614780199/2500000000) := imul_nn (2384330201/10000000000) (614780199/2500000000) hp3 hc3 (by norm_num)
  have hi3 : (5071094917/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (5140588889/10000000000) := imul_nn (5071094917/10000000000) (5140588889/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (8819239113/5000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (888636453/500000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (9595647523/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (9725581653/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (8120429/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (2052215/4194304) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4 : (1485433/1048576) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1499527/1048576) := imul_nn (1485433/1048576) (1499527/1048576) hT hL4 (by norm_num)
  have hd4 := dtrig _ (2915/2048) (7047/1048576) (by norm_num) hx4
  have hc4 : (701358831/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (1535703073/10000000000) := cos_encl2 _ (2915/2048) (isub (701358831/5000000000) (1535703073/10000000000) (imul_nn (1469193777/10000000000) (734613479/5000000000) pt38.1 hd4.1 (by norm_num)) (imul_px (-13295223/2000000000) (13295223/2000000000) pt38.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (4940691197/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (9901353779/10000000000) := sin_encl2 _ (2915/2048) (iadd (4940691197/5000000000) (9901353779/10000000000) (imul_nn (9891256397/10000000000) (309108743/312500000) pt38.2 hd4.1 (by norm_num)) (imul_px (-9874003/10000000000) (9874003/10000000000) pt38.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (67893679/1000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (751398297/10000000000) := imul_nn (67893679/1000000000) (751398297/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (38261921/80000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (4844595611/10000000000) := imul_nn (38261921/80000000) (4844595611/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (2289676877/1250000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (18524127357/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (224662307/156250000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (910636079/625000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (3612623/8388608) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (7316673/16777216) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5 : (862267/524288) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (870341/524288) := imul_nn (862267/524288) (870341/524288) hT hL5 (by norm_num)
  have hd5 := dtrig _ (423/256) (4037/524288) (by norm_num) hx5
  have hc5 : (-891314501/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-368901393/5000000000) := cos_encl2 _ (423/256) (isub (-891314501/10000000000) (-368901393/5000000000) (imul_py (-407285359/5000000000) (-814546569/10000000000) pt39.1 hd5.1 (by norm_num)) (imul_px (-76743783/10000000000) (76743783/10000000000) pt39.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (9960200879/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (9973040679/10000000000) := sin_encl2 _ (423/256) (iadd (9960200879/10000000000) (9973040679/10000000000) (imul_nn (9966473047/10000000000) (9966768511/10000000000) pt39.2 hd5.1 (by norm_num)) (imul_nx (-784021/1250000000) (784021/1250000000) pt39.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-388709113/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-63548167/2000000000) := imul_px (-388709113/10000000000) (-63548167/2000000000) hp5 hc5 (by norm_num)
  have hi5 : (4289442393/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (543664973/1250000000) := imul_nn (4289442393/10000000000) (543664973/1250000000) hp5 hs5 (by norm_num)
  have hS5 : (17928705903/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (9103193261/5000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (18667830041/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (2364937131/1250000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (820949/2097152) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (3330089/8388608) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6 : (959947/524288) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (968757/524288) := imul_nn (959947/524288) (968757/524288) hT hL6 (by norm_num)
  have hd6 := dtrig _ (3767/2048) (4405/524288) (by norm_num) hx6
  have hc6 : (-109377281/400000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-514464877/2000000000) := cos_encl2 _ (3767/2048) (isub (-109377281/400000000) (-514464877/2000000000) (imul_py (-2653425033/10000000000) (-2653331377/10000000000) pt40.1 hd6.1 (by norm_num)) (imul_px (-5062937/625000000) (5062937/625000000) pt40.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (4809454069/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (1932767183/2000000000) := sin_encl2 _ (3767/2048) (iadd (4809454069/5000000000) (1932767183/2000000000) (imul_nn (9641201873/10000000000) (482077109/500000000) pt40.2 hd6.1 (by norm_num)) (imul_nx (-4458747/2000000000) (4458747/2000000000) pt40.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-108550811/1000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-1006959501/10000000000) := imul_px (-108550811/1000000000) (-1006959501/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (3765408047/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (1918162923/5000000000) := imul_nn (3765408047/10000000000) (1918162923/5000000000) hp6 hs6 (by norm_num)
  have hS6 : (16843197793/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (17199427021/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (2804154761/1250000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (11377911447/5000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (378655/1048576) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (6151293/16777216) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7 : (2084985/1048576) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (2104199/1048576) := imul_nn (2084985/1048576) (2104199/1048576) hT hL7 (by norm_num)
  have hd7 := dtrig _ (4091/2048) (9607/1048576) (by norm_num) hx7
  have hc7 : (-2111329273/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-4055680409/10000000000) := cos_encl2 _ (4091/2048) (isub (-2111329273/5000000000) (-4055680409/10000000000) (imul_py (-2069628171/5000000000) (-4139082613/10000000000) pt41.1 hd7.1 (by norm_num)) (imul_px (-20850551/2500000000) (20850551/2500000000) pt41.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (1133100159/1250000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (9141030651/10000000000) := sin_encl2 _ (4091/2048) (iadd (1133100159/1250000000) (9141030651/10000000000) (imul_nn (9102724929/10000000000) (4551553497/5000000000) pt41.2 hd7.1 (by norm_num)) (imul_nx (-37923657/10000000000) (37923657/10000000000) pt41.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-1548219321/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-1464561143/10000000000) := imul_px (-1548219321/10000000000) (-1464561143/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (3273422551/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (3351518981/10000000000) := imul_nn (3273422551/10000000000) (3351518981/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (1911872309/1250000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (7867432939/5000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (25706660639/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (41771747/16000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5649481/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (5742015/16777216) := rpow_mid 8 (by norm_num) rp19 rp20 h1 h2
  have hx8 : (2228149/1048576) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (2248779/1048576) := imul_nn (2228149/1048576) (2248779/1048576) hT hL8 (by norm_num)
  have hd8 := dtrig _ (1093/512) (10315/1048576) (by norm_num) hx8
  have hc8 : (-5428587823/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-5262053793/10000000000) := cos_encl2 _ (1093/512) (isub (-5428587823/10000000000) (-5262053793/10000000000) (imul_py (-334090633/625000000) (-83518617/156250000) pt42.1 hd8.1 (by norm_num)) (imul_px (-16627539/2000000000) (16627539/2000000000) pt42.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8 : (8398407139/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (1062998007/1250000000) := sin_encl2 _ (1093/512) (iadd (8398407139/10000000000) (1062998007/1250000000) (imul_nn (8450991137/10000000000) (4225700029/5000000000) pt42.2 hd8.1 (by norm_num)) (imul_nx (-26291999/5000000000) (26291999/5000000000) pt42.1 hd8.2 (by norm_num)) (by norm_num))
  have hr8 : (-464484583/2500000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-354383861/2000000000) := imul_px (-464484583/2500000000) (-354383861/2000000000) hp8 hc8 (by norm_num)
  have hi8 : (353505027/1250000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (727623761/2500000000) := imul_nn (353505027/1250000000) (727623761/2500000000) hp8 hs8 (by norm_num)
  have hS8 : (671852007/500000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (13962946573/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (5706940171/2000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (29017836919/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (2655849/8388608) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (2701835/8388608) := rpow_mid 9 (by norm_num) rp22 rp23 h1 h2
  have hx9 : (588475/262144) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (593989/262144) := imul_nn (588475/262144) (593989/262144) hT hL9 (by norm_num)
  have hd9 := dtrig _ (4619/2048) (2757/262144) (by norm_num) hx9
  have hc9 : (-6404911329/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-1560402967/2500000000) := cos_encl2 _ (4619/2048) (isub (-6404911329/10000000000) (-1560402967/2500000000) (imul_py (-3161718229/5000000000) (-6323086739/10000000000) pt43.1 hd9.1 (by norm_num)) (imul_px (-81474871/10000000000) (81474871/10000000000) pt43.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9 : (7679947321/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (7813384449/10000000000) := sin_encl2 _ (4619/2048) (iadd (7679947321/10000000000) (7813384449/10000000000) (imul_nn (484153229/625000000) (3873440053/5000000000) pt43.2 hd9.1 (by norm_num)) (imul_nx (-66504343/10000000000) (66504343/10000000000) pt43.1 hd9.2 (by norm_num)) (by norm_num))
  have hr9 : (-2062918377/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-494026501/2500000000) := imul_px (-2062918377/10000000000) (-494026501/2500000000) hp9 hc9 (by norm_num)
  have hi9 : (1215742851/5000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (629141199/2500000000) := imul_nn (1215742851/5000000000) (629141199/2500000000) hp9 hs9 (by norm_num)
  have hS9 : (11374121763/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (11986840569/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (30966186557/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (6306880343/2000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (5026691/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (5117939/16777216) := rpow_mid 10 (by norm_num) rp45 rp46 h1 h2
  have hx10 : (2467251/1048576) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (2489933/1048576) := imul_nn (2467251/1048576) (2489933/1048576) hT hL10 (by norm_num)
  have hd10 := dtrig _ (4841/2048) (11341/1048576) (by norm_num) hx10
  have hc10 : (-720032453/1000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (-7048114883/10000000000) := cos_encl2 _ (4841/2048) (isub (-720032453/1000000000) (-7048114883/10000000000) (imul_py (-7124428057/10000000000) (-1781002839/2500000000) pt44.1 hd10.1 (by norm_num)) (imul_px (-75896473/10000000000) (75896473/10000000000) pt44.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10 : (3469918139/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (7094356933/10000000000) := sin_encl2 _ (4841/2048) (iadd (3469918139/5000000000) (7094356933/10000000000) (imul_nn (1754222847/2500000000) (7017301823/10000000000) pt44.2 hd10.1 (by norm_num)) (imul_nx (-7705511/1000000000) (7705511/1000000000) pt44.1 hd10.2 (by norm_num)) (by norm_num))
  have hr10 : (-2196480139/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (-2111714819/10000000000) := imul_px (-2196480139/10000000000) (-2111714819/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (1039636509/5000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (541038603/2500000000) := imul_nn (1039636509/5000000000) (541038603/2500000000) hp10 hs10 (by norm_num)
  have hS10 : (1147205203/1250000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (39500503/40000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (1321818383/400000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (33698556127/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have e1 := imul_py (-1195816009/2500000000) (-1093429959/2500000000) hM hS10 (by norm_num)
  have e2 := imul_nn (33768329003/10000000000) (17375818003/5000000000) hT hI10 (by norm_num)
  have e3 := icmul (-2196480139/1000000000) (-2111714819/1000000000) (((10:ℕ)):ℝ) (by positivity) hr10 (by norm_num)
  have hPR : (7020263577/10000000000) ≤ PRe 10 σ t ∧ PRe 10 σ t ≤ (463038399/500000000) := iadd (7020263577/10000000000) (463038399/500000000) (iadd (28985064967/10000000000) (3037791617/1000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (4689201267/5000000000) (1018372343/1000000000) hT hS10 (by norm_num)
  have f2 := imul_py (-26116381/16000000) (-3937056707/2500000000) hM hI10 (by norm_num)
  have f3 := icmul (1039636509/500000000) (541038603/250000000) (((10:ℕ)):ℝ) (by positivity) hi10 (by norm_num)
  have hPI : (1742542621/5000000000) ≤ PIm 10 σ t ∧ PIm 10 σ t ≤ (45709851/80000000) := isub (1742542621/5000000000) (45709851/80000000) (isub (12563314681/5000000000) (5301292311/2000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (7020263577/10000000000)^2 ≤ PRe 10 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (1742542621/5000000000)^2 ≤ PIm 10 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 10 σ t (33/64) (67/128) (33/32) (5117939/16777216) (7020263577/10000000000) (1742542621/5000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp10.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx3 (σ t : ℝ) (h1 : (67/128) ≤ σ) (h2 : σ ≤ (17/32)) (h3 : (327/320) ≤ t) (h4 : t ≤ (33/32)) : ZC σ t := by
  refine ⟨8, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (327/320) ≤ t ∧ t ≤ (33/32) := ⟨h3, h4⟩
  have hM : (-61/128) ≤ σ - 1 ∧ σ - 1 ≤ (-15/32) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11609075/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (2918029/4194304) := rpow_mid 2 (by norm_num) rp24 rp25 h1 h2
  have hx2 : (742437/1048576) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (749531/1048576) := imul_nn (742437/1048576) (749531/1048576) hT hL2 (by norm_num)
  have hd2 := dtrig _ (1457/2048) (3547/1048576) (by norm_num) hx2
  have hc2 : (3776093987/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (3798201677/5000000000) := cos_encl2 _ (1457/2048) (isub (3776093987/5000000000) (3798201677/5000000000) (imul_nn (1893568499/2500000000) (1893579333/2500000000) pt36.1 hd2.1 (by norm_num)) (imul_px (-11043011/5000000000) (11043011/5000000000) pt36.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (6503484793/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (819345647/1250000000) := sin_encl2 _ (1457/2048) (iadd (6503484793/10000000000) (819345647/1250000000) (imul_nn (3264553153/5000000000) (6529143663/10000000000) pt36.2 hd2.1 (by norm_num)) (imul_px (-25621513/10000000000) (25621513/10000000000) pt36.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (1045154531/2000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (2642455731/5000000000) := imul_nn (1045154531/2000000000) (2642455731/5000000000) hp2 hc2 (by norm_num)
  have hi2 : (562514683/1250000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (228011547/500000000) := imul_nn (562514683/1250000000) (228011547/500000000) hp2 hs2 (by norm_num)
  have hS2 : (3045154531/2000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (7642455731/5000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (562514683/1250000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (228011547/500000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (146241/262144) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4720053/8388608) := rpow_mid 3 (by norm_num) rp26 rp27 h1 h2
  have hx3 : (588589/524288) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (594131/524288) := imul_nn (588589/524288) (594131/524288) hT hL3 (by norm_num)
  have hd3 := dtrig _ (1155/1024) (2771/524288) (by norm_num) hx3
  have hc3 : (4237499451/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (4333066857/10000000000) := cos_encl2 _ (1155/1024) (isub (4237499451/10000000000) (4333066857/10000000000) (imul_nn (4285253227/10000000000) (4285313081/10000000000) pt37.1 hd3.1 (by norm_num)) (imul_px (-2984611/625000000) (2984611/625000000) pt37.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (9012494123/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (4528959167/5000000000) := sin_encl2 _ (1155/1024) (iadd (9012494123/10000000000) (4528959167/5000000000) (imul_nn (903514313/1000000000) (9035269327/10000000000) pt37.2 hd3.1 (by norm_num)) (imul_px (-22649007/10000000000) (22649007/10000000000) pt37.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (590988309/2500000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (97524191/400000000) := imul_nn (590988309/2500000000) (97524191/400000000) hp3 hc3 (by norm_num)
  have hi3 : (5027756321/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (2548328317/5000000000) := imul_nn (5027756321/10000000000) (2548328317/5000000000) hp3 hs3 (by norm_num)
  have hS3 : (17589725891/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (17723016237/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (1905574757/2000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (4828443787/5000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (2008239/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (4060217/8388608) := rpow_mid 4 (by norm_num) rp28 rp29 h1 h2
  have hx4 : (1485433/1048576) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1499527/1048576) := imul_nn (1485433/1048576) (1499527/1048576) hT hL4 (by norm_num)
  have hd4 := dtrig _ (2915/2048) (7047/1048576) (by norm_num) hx4
  have hc4 : (701358831/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (1535703073/10000000000) := cos_encl2 _ (2915/2048) (isub (701358831/5000000000) (1535703073/10000000000) (imul_nn (1469193777/10000000000) (734613479/5000000000) pt38.1 hd4.1 (by norm_num)) (imul_px (-13295223/2000000000) (13295223/2000000000) pt38.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (4940691197/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (9901353779/10000000000) := sin_encl2 _ (2915/2048) (iadd (4940691197/5000000000) (9901353779/10000000000) (imul_nn (9891256397/10000000000) (309108743/312500000) pt38.2 hd4.1 (by norm_num)) (imul_px (-9874003/10000000000) (9874003/10000000000) pt38.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (134324661/2000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (37165211/500000000) := imul_nn (134324661/2000000000) (37165211/500000000) hp4 hc4 (by norm_num)
  have hi4 : (2365610301/5000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (1198102383/2500000000) := imul_nn (2365610301/5000000000) (1198102383/2500000000) hp4 hs4 (by norm_num)
  have hS4 : (4565337299/2500000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (18466320457/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (14259094387/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (7224648553/5000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (3567483/8388608) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (7225251/16777216) := rpow_mid 5 (by norm_num) rp30 rp31 h1 h2
  have hx5 : (862267/524288) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (870341/524288) := imul_nn (862267/524288) (870341/524288) hT hL5 (by norm_num)
  have hd5 := dtrig _ (423/256) (4037/524288) (by norm_num) hx5
  have hc5 : (-891314501/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-368901393/5000000000) := cos_encl2 _ (423/256) (isub (-891314501/10000000000) (-368901393/5000000000) (imul_py (-407285359/5000000000) (-814546569/10000000000) pt39.1 hd5.1 (by norm_num)) (imul_px (-76743783/10000000000) (76743783/10000000000) pt39.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (9960200879/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (9973040679/10000000000) := sin_encl2 _ (423/256) (iadd (9960200879/10000000000) (9973040679/10000000000) (imul_nn (9966473047/10000000000) (9966768511/10000000000) pt39.2 hd5.1 (by norm_num)) (imul_nx (-784021/1250000000) (784021/1250000000) pt39.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-47981523/1250000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-313770639/10000000000) := imul_px (-47981523/1250000000) (-313770639/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (4235845483/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (1073743733/2500000000) := imul_nn (4235845483/10000000000) (1073743733/2500000000) hp5 hs5 (by norm_num)
  have hS5 : (4469374253/2500000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (9076274909/5000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (1849493987/1000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (9372136019/5000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (6476299/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6567597/16777216) := rpow_mid 6 (by norm_num) rp32 rp33 h1 h2
  have hx6 : (959947/524288) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (968757/524288) := imul_nn (959947/524288) (968757/524288) hT hL6 (by norm_num)
  have hd6 := dtrig _ (3767/2048) (4405/524288) (by norm_num) hx6
  have hc6 : (-109377281/400000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-514464877/2000000000) := cos_encl2 _ (3767/2048) (isub (-109377281/400000000) (-514464877/2000000000) (imul_py (-2653425033/10000000000) (-2653331377/10000000000) pt40.1 hd6.1 (by norm_num)) (imul_px (-5062937/625000000) (5062937/625000000) pt40.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (4809454069/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (1932767183/2000000000) := sin_encl2 _ (3767/2048) (iadd (4809454069/5000000000) (1932767183/2000000000) (imul_nn (9641201873/10000000000) (482077109/500000000) pt40.2 hd6.1 (by norm_num)) (imul_nx (-4458747/2000000000) (4458747/2000000000) pt40.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-1070418809/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-992962231/10000000000) := imul_px (-1070418809/10000000000) (-992962231/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (742613377/2000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (378299831/1000000000) := imul_nn (742613377/2000000000) (378299831/1000000000) hp6 hs6 (by norm_num)
  have hS6 : (16807078203/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (17159587587/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (4441601351/2000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (5631817587/2500000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (5967073/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (6058485/16777216) := rpow_mid 7 (by norm_num) rp34 rp35 h1 h2
  have hx7 : (2084985/1048576) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (2104199/1048576) := imul_nn (2084985/1048576) (2104199/1048576) hT hL7 (by norm_num)
  have hd7 := dtrig _ (4091/2048) (9607/1048576) (by norm_num) hx7
  have hc7 : (-2111329273/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-4055680409/10000000000) := cos_encl2 _ (4091/2048) (isub (-2111329273/5000000000) (-4055680409/10000000000) (imul_py (-2069628171/5000000000) (-4139082613/10000000000) pt41.1 hd7.1 (by norm_num)) (imul_px (-20850551/2500000000) (20850551/2500000000) pt41.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (1133100159/1250000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (9141030651/10000000000) := sin_encl2 _ (4091/2048) (iadd (1133100159/1250000000) (9141030651/10000000000) (imul_nn (9102724929/10000000000) (4551553497/5000000000) pt41.2 hd7.1 (by norm_num)) (imul_nx (-37923657/10000000000) (37923657/10000000000) pt41.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-152486047/1000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-1442464653/10000000000) := imul_px (-152486047/1000000000) (-1442464653/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (40300437/125000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (1650476369/5000000000) := imul_nn (40300437/125000000) (1650476369/5000000000) hp7 hs7 (by norm_num)
  have hS7 : (15282217733/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (7858561467/5000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (5086408343/2000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (12914111543/5000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5558443/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (2824743/8388608) := rpow_mid 8 (by norm_num) rp47 rp48 h1 h2
  have hx8 : (2228149/1048576) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (2248779/1048576) := imul_nn (2228149/1048576) (2248779/1048576) hT hL8 (by norm_num)
  have hd8 := dtrig _ (1093/512) (10315/1048576) (by norm_num) hx8
  have hc8 : (-5428587823/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-5262053793/10000000000) := cos_encl2 _ (1093/512) (isub (-5428587823/10000000000) (-5262053793/10000000000) (imul_py (-334090633/625000000) (-83518617/156250000) pt42.1 hd8.1 (by norm_num)) (imul_px (-16627539/2000000000) (16627539/2000000000) pt42.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8 : (8398407139/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (1062998007/1250000000) := sin_encl2 _ (1093/512) (iadd (8398407139/10000000000) (1062998007/1250000000) (imul_nn (8450991137/10000000000) (4225700029/5000000000) pt42.2 hd8.1 (by norm_num)) (imul_nx (-26291999/5000000000) (26291999/5000000000) pt42.1 hd8.2 (by norm_num)) (by norm_num))
  have hr8 : (-456999703/2500000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-6810023/39062500) := imul_px (-456999703/2500000000) (-6810023/39062500) hp8 hc8 (by norm_num)
  have hi8 : (2782468043/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (2863594227/10000000000) := imul_nn (2782468043/10000000000) (2863594227/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (13454218921/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (6986878523/5000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (14107254879/5000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (28691817313/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have e1 := imul_py (-6659368593/10000000000) (-6306665119/10000000000) hM hS8 (by norm_num)
  have e2 := imul_nn (14415851079/5000000000) (5917687321/2000000000) hT hI8 (by norm_num)
  have e3 := icmul (-456999703/312500000) (-13620046/9765625) (((8:ℕ)):ℝ) (by positivity) hr8 (by norm_num)
  have hPR : (7548343069/10000000000) ≤ PRe 8 σ t ∧ PRe 8 σ t ≤ (4667422191/5000000000) := iadd (7548343069/10000000000) (4667422191/5000000000) (iadd (4434466713/2000000000) (11640885743/5000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (13748529959/10000000000) (7205218477/5000000000) hT hS8 (by norm_num)
  have f2 := imul_py (-13673444189/10000000000) (-13225551449/10000000000) hM hI8 (by norm_num)
  have f3 := icmul (2782468043/1250000000) (2863594227/1250000000) (((8:ℕ)):ℝ) (by positivity) hi8 (by norm_num)
  have hPI : (508165949/1250000000) ≤ PIm 8 σ t ∧ PIm 8 σ t ≤ (5824136799/10000000000) := isub (508165949/1250000000) (5824136799/10000000000) (isub (210735011/78125000) (28083881143/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (7548343069/10000000000)^2 ≤ PRe 8 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (508165949/1250000000)^2 ≤ PIm 8 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 8 σ t (67/128) (17/32) (33/32) (2824743/8388608) (7548343069/10000000000) (508165949/1250000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp8.2 hdR hdI (by norm_num)

theorem cover (σ t : ℝ) (h1 : (33/64) ≤ σ) (h2 : σ ≤ (17/32)) (h3 : (81/80) ≤ t) (h4 : t ≤ (33/32)) : ZC σ t := by
  rcases le_total t (327/320) with g1 | g1
  · 
    rcases le_total σ (67/128) with g2 | g2
    · 
      exact bx0 σ t h1 g2 h3 g1
    · 
      exact bx1 σ t g2 h2 h3 g1
  · 
    rcases le_total σ (67/128) with g3 | g3
    · 
      exact bx2 σ t h1 g3 g1 h4
    · 
      exact bx3 σ t g3 h2 g1 h4

theorem zeta_ne_zero_rect (s : ℂ) : (33/64) ≤ s.re → s.re ≤ (17/32) → (81/80) ≤ |s.im| → |s.im| ≤ (33/32) → riemannZeta s ≠ 0 := by
  intro h1 h2 h0 h3
  exact zeta_of_ZC s (by linarith) (by linarith) (cover s.re |s.im| h1 h2 h0 h3)

end RB_T120_c29
end EM

#print axioms EM.RB_T120_c29.zeta_ne_zero_rect
