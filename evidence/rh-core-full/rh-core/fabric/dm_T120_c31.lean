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

namespace RB_T120_c31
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

theorem pt0 : ((7529507887/10000000000) ≤ Real.cos (1471/2048) ∧ Real.cos (1471/2048) ≤ (470594243/625000000)) ∧ ((3290384133/5000000000) ≤ Real.sin (1471/2048) ∧ Real.sin (1471/2048) ≤ (6580768267/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp1 : (11672111/16777216) ≤ (((2:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 2 (by norm_num) (67/128) 67 128 (11672111/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp2 : (((2:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (11735495/16777216) :=
  rpow_hi 2 (by norm_num) (33/64) 66 128 (11735495/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt3 : ((4192442617/10000000000) ≤ Real.cos (2331/2048) ∧ Real.cos (2331/2048) ≤ (2096221309/5000000000)) ∧ ((9078734763/10000000000) ≤ Real.sin (2331/2048) ∧ Real.sin (2331/2048) ≤ (2269683691/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp4 : (9440101/16777216) ≤ (((3:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 3 (by norm_num) (67/128) 67 128 (9440101/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp5 : (((3:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (4760739/8388608) :=
  rpow_hi 3 (by norm_num) (33/64) 66 128 (4760739/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt6 : ((1343536507/10000000000) ≤ Real.cos (2941/2048) ∧ Real.cos (2941/2048) ≤ (335884127/2500000000)) ∧ ((990933447/1000000000) ≤ Real.sin (2941/2048) ∧ Real.sin (2941/2048) ≤ (9909334471/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp7 : (8120429/16777216) ≤ (((4:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 4 (by norm_num) (67/128) 67 128 (8120429/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp8 : (((4:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (2052215/4194304) :=
  rpow_hi 4 (by norm_num) (33/64) 66 128 (2052215/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt9 : ((-965335813/10000000000) ≤ Real.cos (3415/2048) ∧ Real.cos (3415/2048) ≤ (-241333953/2500000000)) ∧ ((9953297281/10000000000) ≤ Real.sin (3415/2048) ∧ Real.sin (3415/2048) ≤ (4976648641/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp10 : (3612623/8388608) ≤ (((5:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 5 (by norm_num) (67/128) 67 128 (3612623/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp11 : (((5:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (7316673/16777216) :=
  rpow_hi 5 (by norm_num) (33/64) 66 128 (7316673/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt12 : ((-351639587/1250000000) ≤ Real.cos (3801/2048) ∧ Real.cos (3801/2048) ≤ (-562623339/2000000000)) ∧ ((959616457/1000000000) ≤ Real.sin (3801/2048) ∧ Real.sin (3801/2048) ≤ (9596164571/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp13 : (820949/2097152) ≤ (((6:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 6 (by norm_num) (67/128) 67 128 (820949/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp14 : (((6:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (3330089/8388608) :=
  rpow_hi 6 (by norm_num) (33/64) 66 128 (3330089/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt15 : ((-2151516163/5000000000) ≤ Real.cos (129/64) ∧ Real.cos (129/64) ≤ (-172121293/400000000)) ∧ ((9026844011/10000000000) ≤ Real.sin (129/64) ∧ Real.sin (129/64) ≤ (2256711003/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp16 : (378655/1048576) ≤ (((7:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 7 (by norm_num) (67/128) 67 128 (378655/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp17 : (((7:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (6151293/16777216) :=
  rpow_hi 7 (by norm_num) (33/64) 66 128 (6151293/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt18 : ((-550948651/1000000000) ≤ Real.cos (1103/512) ∧ Real.cos (1103/512) ≤ (-5509486509/10000000000)) ∧ ((4172695723/5000000000) ≤ Real.sin (1103/512) ∧ Real.sin (1103/512) ≤ (8345391447/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp19 : (5649481/16777216) ≤ (((8:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 8 (by norm_num) (67/128) 67 128 (5649481/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp20 : (((8:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (5742015/16777216) :=
  rpow_hi 8 (by norm_num) (33/64) 66 128 (5742015/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt21 : ((-6484684981/10000000000) ≤ Real.cos (2331/1024) ∧ Real.cos (2331/1024) ≤ (-324234249/500000000)) ∧ ((3806207453/5000000000) ≤ Real.sin (2331/1024) ∧ Real.sin (2331/1024) ≤ (7612414907/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp22 : (2655849/8388608) ≤ (((9:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 9 (by norm_num) (67/128) 67 128 (2655849/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp23 : (((9:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (2701835/8388608) :=
  rpow_hi 9 (by norm_num) (33/64) 66 128 (2701835/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt24 : ((-58188277/80000000) ≤ Real.cos (4885/2048) ∧ Real.cos (4885/2048) ≤ (-227297957/312500000)) ∧ ((3431315129/5000000000) ≤ Real.sin (4885/2048) ∧ Real.sin (4885/2048) ≤ (6862630259/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp25 : (5026691/16777216) ≤ (((10:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 10 (by norm_num) (67/128) 67 128 (5026691/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp26 : (((10:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (5117939/16777216) :=
  rpow_hi 10 (by norm_num) (33/64) 66 128 (5117939/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt27 : ((-247311463/312500000) ≤ Real.cos (5087/2048) ∧ Real.cos (5087/2048) ≤ (-1582793363/2000000000)) ∧ ((1222605893/2000000000) ≤ Real.sin (5087/2048) ∧ Real.sin (5087/2048) ≤ (3056514733/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp28 : (4782067/16777216) ≤ (((11:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 11 (by norm_num) (67/128) 67 128 (4782067/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp29 : (((11:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (2436251/8388608) :=
  rpow_hi 11 (by norm_num) (33/64) 66 128 (2436251/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt30 : ((-8433151963/10000000000) ≤ Real.cos (659/256) ∧ Real.cos (659/256) ≤ (-4216575981/5000000000)) ∧ ((5374192773/10000000000) ≤ Real.sin (659/256) ∧ Real.sin (659/256) ≤ (2687096387/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp31 : (4569153/16777216) ≤ (((12:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 12 (by norm_num) (67/128) 67 128 (4569153/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp32 : (((12:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (4658727/16777216) :=
  rpow_hi 12 (by norm_num) (33/64) 66 128 (4658727/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp33 : (11609075/16777216) ≤ (((2:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 2 (by norm_num) (17/32) 68 128 (11609075/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp34 : (((2:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (2918029/4194304) :=
  rpow_hi 2 (by norm_num) (67/128) 67 128 (2918029/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp35 : (146241/262144) ≤ (((3:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 3 (by norm_num) (17/32) 68 128 (146241/262144) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp36 : (((3:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (4720053/8388608) :=
  rpow_hi 3 (by norm_num) (67/128) 67 128 (4720053/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp37 : (2008239/4194304) ≤ (((4:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 4 (by norm_num) (17/32) 68 128 (2008239/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp38 : (((4:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (4060217/8388608) :=
  rpow_hi 4 (by norm_num) (67/128) 67 128 (4060217/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp39 : (3567483/8388608) ≤ (((5:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 5 (by norm_num) (17/32) 68 128 (3567483/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp40 : (((5:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (7225251/16777216) :=
  rpow_hi 5 (by norm_num) (67/128) 67 128 (7225251/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp41 : (6476299/16777216) ≤ (((6:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 6 (by norm_num) (17/32) 68 128 (6476299/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp42 : (((6:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (6567597/16777216) :=
  rpow_hi 6 (by norm_num) (67/128) 67 128 (6567597/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp43 : (5967073/16777216) ≤ (((7:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 7 (by norm_num) (17/32) 68 128 (5967073/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp44 : (((7:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (6058485/16777216) :=
  rpow_hi 7 (by norm_num) (67/128) 67 128 (6058485/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp45 : (5558443/16777216) ≤ (((8:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 8 (by norm_num) (17/32) 68 128 (5558443/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp46 : (((8:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (2824743/8388608) :=
  rpow_hi 8 (by norm_num) (67/128) 67 128 (2824743/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp47 : (326331/1048576) ≤ (((9:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 9 (by norm_num) (17/32) 68 128 (326331/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp48 : (((9:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (5311703/16777216) :=
  rpow_hi 9 (by norm_num) (67/128) 67 128 (5311703/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt49 : ((7487584021/10000000000) ≤ Real.cos (371/512) ∧ Real.cos (371/512) ≤ (3743792011/5000000000)) ∧ ((3314215047/5000000000) ≤ Real.sin (371/512) ∧ Real.sin (371/512) ≤ (1325686019/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt50 : ((4099131353/10000000000) ≤ Real.cos (147/128) ∧ Real.cos (147/128) ≤ (2049565677/5000000000)) ∧ ((4560622823/5000000000) ≤ Real.sin (147/128) ∧ Real.sin (147/128) ≤ (9121245647/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt51 : ((242556579/2000000000) ≤ Real.cos (371/256) ∧ Real.cos (371/256) ≤ (75798931/625000000)) ∧ ((9926185453/10000000000) ≤ Real.sin (371/256) ∧ Real.sin (371/256) ≤ (4963092727/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt52 : ((-222205457/2000000000) ≤ Real.cos (3445/2048) ∧ Real.cos (3445/2048) ≤ (-277756821/2500000000)) ∧ ((9938089271/10000000000) ≤ Real.sin (3445/2048) ∧ Real.sin (3445/2048) ≤ (1242261159/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt53 : ((-2976694873/10000000000) ≤ Real.cos (959/512) ∧ Real.cos (959/512) ≤ (-372086859/1250000000)) ∧ ((4773344939/5000000000) ≤ Real.sin (959/512) ∧ Real.sin (959/512) ≤ (9546689879/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt54 : ((-4469772291/10000000000) ≤ Real.cos (2083/1024) ∧ Real.cos (2083/1024) ≤ (-446977229/1000000000)) ∧ ((1118181669/1250000000) ≤ Real.sin (2083/1024) ∧ Real.sin (2083/1024) ≤ (8945453353/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt55 : ((-708927657/1250000000) ≤ Real.cos (1113/512) ∧ Real.cos (1113/512) ≤ (-1134284251/2000000000)) ∧ ((8236199423/10000000000) ≤ Real.sin (1113/512) ∧ Real.sin (1113/512) ≤ (16086327/19531250)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt56 : ((-663942443/1000000000) ≤ Real.cos (147/64) ∧ Real.cos (147/64) ≤ (-6639424429/10000000000)) ∧ ((3738918401/5000000000) ≤ Real.sin (147/64) ∧ Real.sin (147/64) ≤ (7477836803/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt57 : ((-463705251/625000000) ≤ Real.cos (4929/2048) ∧ Real.cos (4929/2048) ≤ (-1483856803/2000000000)) ∧ ((3352395587/5000000000) ≤ Real.sin (4929/2048) ∧ Real.sin (4929/2048) ≤ (268191647/400000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt58 : ((-1609852691/2000000000) ≤ Real.cos (5133/2048) ∧ Real.cos (5133/2048) ≤ (-4024631727/5000000000)) ∧ ((5933747369/10000000000) ≤ Real.sin (5133/2048) ∧ Real.sin (5133/2048) ≤ (593374737/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt59 : ((-8556781947/10000000000) ≤ Real.cos (665/256) ∧ Real.cos (665/256) ≤ (-4278390973/5000000000)) ∧ ((5175082871/10000000000) ≤ Real.sin (665/256) ∧ Real.sin (665/256) ≤ (646885359/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt60 : ((-111982117/125000000) ≤ Real.cos (5491/2048) ∧ Real.cos (5491/2048) ≤ (-8958569359/10000000000)) ∧ ((2221713023/5000000000) ≤ Real.sin (5491/2048) ∧ Real.sin (5491/2048) ≤ (4443426047/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp61 : (4381673/16777216) ≤ (((13:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 13 (by norm_num) (67/128) 67 128 (4381673/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp62 : (((13:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (2235183/8388608) :=
  rpow_hi 13 (by norm_num) (33/64) 66 128 (2235183/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt63 : ((-463810539/500000000) ≤ Real.cos (2825/1024) ∧ Real.cos (2825/1024) ≤ (-9276210779/10000000000)) ∧ ((3735226041/10000000000) ≤ Real.sin (2825/1024) ∧ Real.sin (2825/1024) ≤ (1867613021/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp64 : (2107479/8388608) ≤ (((14:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 14 (by norm_num) (67/128) 67 128 (2107479/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp65 : (((14:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (268923/1048576) :=
  rpow_hi 14 (by norm_num) (33/64) 66 128 (268923/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp66 : (2468537/8388608) ≤ (((10:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 10 (by norm_num) (17/32) 68 128 (2468537/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp67 : (((10:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (628337/2097152) :=
  rpow_hi 10 (by norm_num) (67/128) 67 128 (628337/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx0 (σ t : ℝ) (h1 : (33/64) ≤ σ) (h2 : σ ≤ (67/128)) (h3 : (33/32) ≤ t) (h4 : t ≤ (333/320)) : ZC σ t := by
  refine ⟨12, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (33/32) ≤ t ∧ t ≤ (333/320) := ⟨h3, h4⟩
  have hM : (-31/64) ≤ σ - 1 ∧ σ - 1 ≤ (-61/128) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11672111/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11735495/16777216) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2 : (374765/524288) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (378387/524288) := imul_nn (374765/524288) (378387/524288) hT hL2 (by norm_num)
  have hd2 := dtrig _ (1471/2048) (1811/524288) (by norm_num) hx2
  have hc2 : (3753365811/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (7552239233/10000000000) := cos_encl2 _ (1471/2048) (isub (3753365811/5000000000) (7552239233/10000000000) (imul_nn (7529462967/10000000000) (470594243/625000000) pt0.1 hd2.1 (by norm_num)) (imul_px (-4546269/2000000000) (4546269/2000000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (1638680129/2500000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (6606776757/10000000000) := sin_encl2 _ (1471/2048) (iadd (1638680129/2500000000) (6606776757/10000000000) (imul_nn (3290364503/5000000000) (6580768267/10000000000) pt0.2 hd2.1 (by norm_num)) (imul_px (-2600849/1000000000) (2600849/1000000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (2611261747/5000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (5282715903/10000000000) := imul_nn (2611261747/5000000000) (5282715903/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (912039583/2000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (924274869/2000000000) := imul_nn (912039583/2000000000) (924274869/2000000000) hp2 hs2 (by norm_num)
  have hS2 : (7611261747/5000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (15282715903/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (912039583/2000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (924274869/2000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9440101/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4760739/8388608) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3 : (1187977/1048576) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (1198967/1048576) := imul_nn (1187977/1048576) (1198967/1048576) hT hL3 (by norm_num)
  have hd3 := dtrig _ (2331/2048) (5495/1048576) (by norm_num) hx3
  have hc3 : (4144808481/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (4240019187/10000000000) := cos_encl2 _ (2331/2048) (isub (4144808481/10000000000) (4240019187/10000000000) (imul_nn (83847701/200000000) (2096221309/5000000000) pt3.1 hd3.1 (by norm_num)) (imul_px (-47576569/10000000000) (47576569/10000000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (1811327971/2000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (910070501/1000000000) := sin_encl2 _ (2331/2048) (iadd (1811327971/2000000000) (910070501/1000000000) (imul_nn (9078610101/10000000000) (2269683691/2500000000) pt3.2 hd3.1 (by norm_num)) (imul_px (-10985123/5000000000) (10985123/5000000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (1166087707/5000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (2406313981/10000000000) := imul_nn (1166087707/5000000000) (2406313981/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (2547967283/5000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (645608921/1250000000) := imul_nn (2547967283/5000000000) (645608921/1250000000) hp3 hs3 (by norm_num)
  have hS3 : (4388674727/2500000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (4422257471/2500000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (9656132481/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (9786245713/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (8120429/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (2052215/4194304) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4 : (1498895/1048576) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1512689/1048576) := imul_nn (1498895/1048576) (1512689/1048576) hT hL4 (by norm_num)
  have hd4 := dtrig _ (2941/2048) (6897/1048576) (by norm_num) hx4
  have hc4 : (639164439/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (704357537/5000000000) := cos_encl2 _ (2941/2048) (isub (639164439/5000000000) (704357537/5000000000) (imul_nn (335876861/2500000000) (335884127/2500000000) pt6.1 hd4.1 (by norm_num)) (imul_px (-32589283/5000000000) (32589283/5000000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (9900283013/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (2479542893/2500000000) := sin_encl2 _ (2941/2048) (iadd (9900283013/10000000000) (2479542893/2500000000) (imul_nn (4954560057/5000000000) (9909334471/10000000000) pt6.2 hd4.1 (by norm_num)) (imul_px (-8837101/10000000000) (8837101/10000000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (618730717/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (86158103/1250000000) := imul_nn (618730717/10000000000) (86158103/1250000000) hp4 hc4 (by norm_num)
  have hi4 : (4791888313/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (1213206081/2500000000) := imul_nn (4791888313/10000000000) (1213206081/2500000000) hp4 hs4 (by norm_num)
  have hS4 : (145387437/80000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (4594573677/2500000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (7224010397/5000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (14639070037/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (3612623/8388608) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (7316673/16777216) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5 : (435089/262144) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (439151/262144) := imul_nn (435089/262144) (439151/262144) hT hL5 (by norm_num)
  have hd5 := dtrig _ (3415/2048) (2031/262144) (by norm_num) hx5
  have hc5 : (-1042450479/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-888192173/10000000000) := cos_encl2 _ (3415/2048) (isub (-1042450479/10000000000) (-888192173/10000000000) (imul_py (-965335813/10000000000) (-965306839/10000000000) pt9.1 hd5.1 (by norm_num)) (imul_px (-38557333/5000000000) (38557333/5000000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (9945519467/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (9960776367/10000000000) := sin_encl2 _ (3415/2048) (iadd (9945519467/10000000000) (9960776367/10000000000) (imul_nn (1244124819/1250000000) (4976648641/5000000000) pt9.2 hd5.1 (by norm_num)) (imul_nx (-1495817/2000000000) (1495817/2000000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-113655169/2500000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-382507261/10000000000) := imul_px (-113655169/2500000000) (-382507261/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (4283119723/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (4343971223/10000000000) := imul_nn (4283119723/10000000000) (4343971223/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (17718808949/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (17995787447/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (18731140517/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (949152063/500000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (820949/2097152) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (3330089/8388608) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6 : (1937101/1048576) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (1955123/1048576) := imul_nn (1937101/1048576) (1955123/1048576) hT hL6 (by norm_num)
  have hd6 := dtrig _ (3801/2048) (9011/1048576) (by norm_num) hx6
  have hc6 : (-579116381/2000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-682636903/2500000000) := cos_encl2 _ (3801/2048) (isub (-579116381/2000000000) (-682636903/2500000000) (imul_py (-351639587/1250000000) (-2813012821/10000000000) pt12.1 hd6.1 (by norm_num)) (imul_px (-82465209/10000000000) (82465209/10000000000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (9571635549/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (9620339257/10000000000) := sin_encl2 _ (3801/2048) (iadd (9571635549/10000000000) (9620339257/10000000000) (imul_nn (1919162047/2000000000) (9596164571/10000000000) pt12.2 hd6.1 (by norm_num)) (imul_nx (-12087343/5000000000) (12087343/5000000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-1149480993/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-213779481/2000000000) := imul_px (-1149480993/10000000000) (-213779481/2000000000) hp6 hc6 (by norm_num)
  have hi6 : (3746902767/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (76381173/200000000) := imul_nn (3746902767/10000000000) (76381173/200000000) hp6 hs6 (by norm_num)
  have hS6 : (4142331989/2500000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (8463445021/5000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (5619510821/2500000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (2280209991/1000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (378655/1048576) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (6151293/16777216) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7 : (32871/16384) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (33177/16384) := imul_nn (32871/16384) (33177/16384) hT hL7 (by norm_num)
  have hd7 := dtrig _ (129/64) (153/16384) (by norm_num) hx7
  have hc7 : (-137104013/312500000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-4218548611/10000000000) := cos_encl2 _ (129/64) (isub (-137104013/312500000) (-4218548611/10000000000) (imul_py (-2151516163/5000000000) (-4302844701/10000000000) pt15.1 hd7.1 (by norm_num)) (imul_px (-8429609/1000000000) (8429609/1000000000) pt15.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (8986267069/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (9067027359/10000000000) := sin_encl2 _ (129/64) (iadd (8986267069/10000000000) (9067027359/10000000000) (imul_nn (564153151/625000000) (2256711003/2500000000) pt15.2 hd7.1 (by norm_num)) (imul_nx (-40183347/10000000000) (40183347/10000000000) pt15.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-160859481/1000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-1523375057/10000000000) := imul_px (-160859481/1000000000) (-1523375057/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (3245062787/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (3324385997/10000000000) := imul_nn (3245062787/10000000000) (3324385997/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (7480366573/5000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (3080702997/2000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (25723106071/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (26126485907/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5649481/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (5742015/16777216) := rpow_mid 8 (by norm_num) rp19 rp20 h1 h2
  have hx8 : (2248591/1048576) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (2269297/1048576) := imul_nn (2248591/1048576) (2269297/1048576) hT hL8 (by norm_num)
  have hd8 := dtrig _ (1103/512) (10353/1048576) (by norm_num) hx8
  have hc8 : (-5591883817/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-5426820659/10000000000) := cos_encl2 _ (1103/512) (isub (-5591883817/10000000000) (-5426820659/10000000000) (imul_py (-550948651/1000000000) (-2754608983/5000000000) pt18.1 hd8.1 (by norm_num)) (imul_px (-82397307/10000000000) (82397307/10000000000) pt18.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8 : (2072646841/2500000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (4199894379/5000000000) := sin_encl2 _ (1103/512) (iadd (2072646841/2500000000) (4199894379/5000000000) (imul_nn (333799387/400000000) (8345391447/10000000000) pt18.2 hd8.1 (by norm_num)) (imul_nx (-54397311/10000000000) (54397311/10000000000) pt18.1 hd8.2 (by norm_num)) (by norm_num))
  have hr8 : (-1913826511/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-913701063/5000000000) := imul_px (-1913826511/10000000000) (-913701063/5000000000) hp8 hc8 (by norm_num)
  have hi8 : (279173349/1000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (2874834123/10000000000) := imul_nn (279173349/1000000000) (2874834123/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (2609381327/2000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (13576112859/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (28514839561/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (2900132003/1000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (2655849/8388608) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (2701835/8388608) := rpow_mid 9 (by norm_num) rp22 rp23 h1 h2
  have hx9 : (2375955/1048576) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (2397933/1048576) := imul_nn (2375955/1048576) (2397933/1048576) hT hL9 (by norm_num)
  have hd9 := dtrig _ (2331/1024) (10989/1048576) (by norm_num) hx9
  have hc9 : (-3282231267/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-1601137831/2500000000) := cos_encl2 _ (2331/1024) (isub (-3282231267/5000000000) (-1601137831/2500000000) (imul_py (-6484684981/10000000000) (-6484328877/10000000000) pt21.1 hd9.1 (by norm_num)) (imul_px (-79777553/10000000000) (79777553/10000000000) pt21.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9 : (943004731/1250000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (7680373933/10000000000) := sin_encl2 _ (2331/1024) (iadd (943004731/1250000000) (7680373933/10000000000) (imul_nn (3805998437/5000000000) (7612414907/10000000000) pt21.2 hd9.1 (by norm_num)) (imul_nx (-33979513/5000000000) (33979513/5000000000) pt21.1 hd9.2 (by norm_num)) (by norm_num))
  have hr9 : (-2114307241/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-2027692941/10000000000) := imul_px (-2114307241/10000000000) (-2027692941/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (597114127/2500000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (2473724259/10000000000) := imul_nn (597114127/2500000000) (2473724259/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (5466299697/5000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (5774209959/5000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (30903296069/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (31475044289/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (5026691/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (5117939/16777216) := rpow_mid 10 (by norm_num) rp25 rp26 h1 h2
  have hx10 : (1244859/524288) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (1256261/524288) := imul_nn (1244859/524288) (1256261/524288) hT hL10 (by norm_num)
  have hd10 := dtrig _ (4885/2048) (5701/524288) (by norm_num) hx10
  have hc10 : (-7348157457/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (-3599240891/5000000000) := cos_encl2 _ (4885/2048) (isub (-7348157457/10000000000) (-3599240891/5000000000) (imul_py (-58188277/80000000) (-3636552307/5000000000) pt24.1 hd10.1 (by norm_num)) (imul_px (-4663927/625000000) (4663927/625000000) pt24.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10 : (6783133619/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (6941721181/10000000000) := sin_encl2 _ (4885/2048) (iadd (6783133619/10000000000) (6941721181/10000000000) (imul_nn (6862224541/10000000000) (6862630259/10000000000) pt24.2 hd10.1 (by norm_num)) (imul_nx (-39545461/5000000000) (39545461/5000000000) pt24.1 hd10.2 (by norm_num)) (by norm_num))
  have hr10 : (-140098563/625000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (-1078383433/5000000000) := imul_px (-140098563/625000000) (-1078383433/5000000000) hp10 hc10 (by norm_num)
  have hi10 : (2032322687/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (529398107/2500000000) := imul_nn (2032322687/10000000000) (529398107/2500000000) hp10 hs10 (by norm_num)
  have hS10 : (4345511193/5000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (2347913263/2500000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (8233904689/2500000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (33592636717/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (4782067/16777216) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (2436251/8388608) := rpow_mid 11 (by norm_num) rp28 rp29 h1 h2
  have hx11 : (1296283/524288) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (1308261/524288) := imul_nn (1296283/524288) (1308261/524288) hT hL11 (by norm_num)
  have hd11 := dtrig _ (5087/2048) (5989/524288) (by norm_num) hx11
  have hc11 : (-798379663/1000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-980452583/1250000000) := cos_encl2 _ (5087/2048) (isub (-798379663/1000000000) (-980452583/1250000000) (imul_py (-247311463/312500000) (-3956725239/5000000000) pt27.1 hd11.1 (by norm_num)) (imul_px (-34914907/5000000000) (34914907/5000000000) pt27.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11 : (3011114253/5000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (1550857897/2500000000) := sin_encl2 _ (5087/2048) (iadd (3011114253/5000000000) (1550857897/2500000000) (imul_nn (1528157657/2500000000) (3056514733/5000000000) pt27.2 hd11.1 (by norm_num)) (imul_nx (-45201061/5000000000) (45201061/5000000000) pt27.1 hd11.2 (by norm_num)) (by norm_num))
  have hr11 : (-579671041/2500000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-139730869/625000000) := imul_px (-579671041/2500000000) (-139730869/625000000) hp11 hc11 (by norm_num)
  have hi11 : (343307259/2000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (1801623871/10000000000) := imul_nn (343307259/2000000000) (1801623871/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (3186169111/5000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (1788989787/2500000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (34652155051/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (8848565147/2500000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (4569153/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (4658727/16777216) := rpow_mid 12 (by norm_num) rp31 rp32 h1 h2
  have hx12 : (1343519/524288) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (1355745/524288) := imul_nn (1343519/524288) (1355745/524288) hT hL12 (by norm_num)
  have hd12 := dtrig _ (659/256) (6113/524288) (by norm_num) hx12
  have hc12 : (-8495813021/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-4184958837/5000000000) := cos_encl2 _ (659/256) (isub (-8495813021/10000000000) (-4184958837/5000000000) (imul_py (-8433151963/10000000000) (-2108144683/2500000000) pt30.1 hd12.1 (by norm_num)) (imul_px (-31330529/5000000000) (31330529/5000000000) pt30.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12 : (659437513/1250000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (273626007/500000000) := sin_encl2 _ (659/256) (iadd (659437513/1250000000) (273626007/500000000) (imul_nn (537382747/1000000000) (2687096387/5000000000) pt30.2 hd12.1 (by norm_num)) (imul_nx (-49163683/5000000000) (49163683/5000000000) pt30.1 hd12.2 (by norm_num)) (by norm_num))
  have hr12 : (-117956619/500000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-91179453/400000000) := imul_px (-117956619/500000000) (-91179453/400000000) hp12 hc12 (by norm_num)
  have hi12 : (1436744161/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (379904767/2500000000) := imul_nn (1436744161/10000000000) (379904767/2500000000) hp12 hs12 (by norm_num)
  have hS12 : (2006602921/5000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (4876472823/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (9022224803/2500000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (4614234957/1250000000) := SI_step 11 hI11 hi12 (by norm_num)
  have e1 := imul_py (-590510381/2500000000) (-1912543409/10000000000) hM hS12 (by norm_num)
  have e2 := imul_nn (581510583/156250000) (19206753009/5000000000) hT hI12 (by norm_num)
  have e3 := icmul (-353869857/125000000) (-273538359/100000000) (((12:ℕ)):ℝ) (by positivity) hr12 (by norm_num)
  have hPR : (1636261807/2500000000) ≤ PRe 12 σ t ∧ PRe 12 σ t ≤ (9147126709/10000000000) := iadd (1636261807/2500000000) (9147126709/10000000000) (iadd (8713658947/2500000000) (36500962609/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (1034654631/2500000000) (1268644883/2500000000) hT hS12 (by norm_num)
  have f2 := imul_py (-17880160459/10000000000) (-1719861603/1000000000) hM hI12 (by norm_num)
  have f3 := icmul (4310232483/2500000000) (1139714301/625000000) (((12:ℕ)):ℝ) (by positivity) hi12 (by norm_num)
  have hPI : (1550902869/5000000000) ≤ PIm 12 σ t ∧ PIm 12 σ t ≤ (5713810059/10000000000) := isub (1550902869/5000000000) (5713810059/10000000000) (isub (10668617277/5000000000) (22954739991/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (1636261807/2500000000)^2 ≤ PRe 12 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (1550902869/5000000000)^2 ≤ PIm 12 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 12 σ t (33/64) (67/128) (333/320) (4658727/16777216) (1636261807/2500000000) (1550902869/5000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp12.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx1 (σ t : ℝ) (h1 : (67/128) ≤ σ) (h2 : σ ≤ (17/32)) (h3 : (33/32) ≤ t) (h4 : t ≤ (333/320)) : ZC σ t := by
  refine ⟨9, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (33/32) ≤ t ∧ t ≤ (333/320) := ⟨h3, h4⟩
  have hM : (-61/128) ≤ σ - 1 ∧ σ - 1 ≤ (-15/32) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11609075/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (2918029/4194304) := rpow_mid 2 (by norm_num) rp33 rp34 h1 h2
  have hx2 : (374765/524288) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (378387/524288) := imul_nn (374765/524288) (378387/524288) hT hL2 (by norm_num)
  have hd2 := dtrig _ (1471/2048) (1811/524288) (by norm_num) hx2
  have hc2 : (3753365811/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (7552239233/10000000000) := cos_encl2 _ (1471/2048) (isub (3753365811/5000000000) (7552239233/10000000000) (imul_nn (7529462967/10000000000) (470594243/625000000) pt0.1 hd2.1 (by norm_num)) (imul_px (-4546269/2000000000) (4546269/2000000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (1638680129/2500000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (6606776757/10000000000) := sin_encl2 _ (1471/2048) (iadd (1638680129/2500000000) (6606776757/10000000000) (imul_nn (3290364503/5000000000) (6580768267/10000000000) pt0.2 hd2.1 (by norm_num)) (imul_px (-2600849/1000000000) (2600849/1000000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (2597159457/5000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (5254185939/10000000000) := imul_nn (2597159457/5000000000) (5254185939/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (1133892567/2500000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (2298208019/5000000000) := imul_nn (1133892567/2500000000) (2298208019/5000000000) hp2 hs2 (by norm_num)
  have hS2 : (7597159457/5000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (15254185939/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (1133892567/2500000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (2298208019/5000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (146241/262144) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4720053/8388608) := rpow_mid 3 (by norm_num) rp35 rp36 h1 h2
  have hx3 : (1187977/1048576) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (1198967/1048576) := imul_nn (1187977/1048576) (1198967/1048576) hT hL3 (by norm_num)
  have hd3 := dtrig _ (2331/2048) (5495/1048576) (by norm_num) hx3
  have hc3 : (4144808481/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (4240019187/10000000000) := cos_encl2 _ (2331/2048) (isub (4144808481/10000000000) (4240019187/10000000000) (imul_nn (83847701/200000000) (2096221309/5000000000) pt3.1 hd3.1 (by norm_num)) (imul_px (-47576569/10000000000) (47576569/10000000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (1811327971/2000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (910070501/1000000000) := sin_encl2 _ (2331/2048) (iadd (1811327971/2000000000) (910070501/1000000000) (imul_nn (9078610101/10000000000) (2269683691/2500000000) pt3.2 hd3.1 (by norm_num)) (imul_px (-10985123/5000000000) (10985123/5000000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (92489767/400000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (477149851/2000000000) := imul_nn (92489767/400000000) (477149851/2000000000) hp3 hc3 (by norm_num)
  have hi3 : (2526191843/5000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (5120731591/10000000000) := imul_nn (2526191843/5000000000) (5120731591/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (17506563089/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (8819967597/5000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (4793976977/5000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (9717147629/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (2008239/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (4060217/8388608) := rpow_mid 4 (by norm_num) rp37 rp38 h1 h2
  have hx4 : (1498895/1048576) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1512689/1048576) := imul_nn (1498895/1048576) (1512689/1048576) hT hL4 (by norm_num)
  have hd4 := dtrig _ (2941/2048) (6897/1048576) (by norm_num) hx4
  have hc4 : (639164439/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (704357537/5000000000) := cos_encl2 _ (2941/2048) (isub (639164439/5000000000) (704357537/5000000000) (imul_nn (335876861/2500000000) (335884127/2500000000) pt6.1 hd4.1 (by norm_num)) (imul_px (-32589283/5000000000) (32589283/5000000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (9900283013/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (2479542893/2500000000) := sin_encl2 _ (2941/2048) (iadd (9900283013/10000000000) (2479542893/2500000000) (imul_nn (4954560057/5000000000) (9909334471/10000000000) pt6.2 hd4.1 (by norm_num)) (imul_px (-8837101/10000000000) (8837101/10000000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (61206577/1000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (13636801/200000000) := imul_nn (61206577/1000000000) (13636801/200000000) hp4 hc4 (by norm_num)
  have hi4 : (2370135123/5000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (2400274803/5000000000) := imul_nn (2370135123/5000000000) (2400274803/5000000000) hp4 hs4 (by norm_num)
  have hS4 : (18118628859/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (4580443811/2500000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (71641121/50000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (2903539447/2000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (3567483/8388608) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (7225251/16777216) := rpow_mid 5 (by norm_num) rp39 rp40 h1 h2
  have hx5 : (435089/262144) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (439151/262144) := imul_nn (435089/262144) (439151/262144) hT hL5 (by norm_num)
  have hd5 := dtrig _ (3415/2048) (2031/262144) (by norm_num) hx5
  have hc5 : (-1042450479/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-888192173/10000000000) := cos_encl2 _ (3415/2048) (isub (-1042450479/10000000000) (-888192173/10000000000) (imul_py (-965335813/10000000000) (-965306839/10000000000) pt9.1 hd5.1 (by norm_num)) (imul_px (-38557333/5000000000) (38557333/5000000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (9945519467/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (9960776367/10000000000) := sin_encl2 _ (3415/2048) (iadd (9945519467/10000000000) (9960776367/10000000000) (imul_nn (1244124819/1250000000) (4976648641/5000000000) pt9.2 hd5.1 (by norm_num)) (imul_nx (-1495817/2000000000) (1495817/2000000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-22447009/500000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-377727803/10000000000) := imul_px (-22447009/500000000) (-377727803/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (845920363/2000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (4289693201/10000000000) := imul_nn (845920363/2000000000) (4289693201/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (17669688679/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (17944047441/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (3711565203/2000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (4701847609/2500000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (6476299/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6567597/16777216) := rpow_mid 6 (by norm_num) rp41 rp42 h1 h2
  have hx6 : (1937101/1048576) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (1955123/1048576) := imul_nn (1937101/1048576) (1955123/1048576) hT hL6 (by norm_num)
  have hd6 := dtrig _ (3801/2048) (9011/1048576) (by norm_num) hx6
  have hc6 : (-579116381/2000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-682636903/2500000000) := cos_encl2 _ (3801/2048) (isub (-579116381/2000000000) (-682636903/2500000000) (imul_py (-351639587/1250000000) (-2813012821/10000000000) pt12.1 hd6.1 (by norm_num)) (imul_px (-82465209/10000000000) (82465209/10000000000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (9571635549/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (9620339257/10000000000) := sin_encl2 _ (3801/2048) (iadd (9571635549/10000000000) (9620339257/10000000000) (imul_nn (1919162047/2000000000) (9596164571/10000000000) pt12.2 hd6.1 (by norm_num)) (imul_nx (-12087343/5000000000) (12087343/5000000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-566751213/5000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-527019583/5000000000) := imul_px (-566751213/5000000000) (-527019583/5000000000) hp6 hc6 (by norm_num)
  have hi6 : (1847409419/5000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (3765971139/10000000000) := imul_nn (1847409419/5000000000) (3765971139/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (16536186253/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (675600331/400000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (22252644853/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (902934463/400000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (5967073/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (6058485/16777216) := rpow_mid 7 (by norm_num) rp43 rp44 h1 h2
  have hx7 : (32871/16384) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (33177/16384) := imul_nn (32871/16384) (33177/16384) hT hL7 (by norm_num)
  have hd7 := dtrig _ (129/64) (153/16384) (by norm_num) hx7
  have hc7 : (-137104013/312500000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-4218548611/10000000000) := cos_encl2 _ (129/64) (isub (-137104013/312500000) (-4218548611/10000000000) (imul_py (-2151516163/5000000000) (-4302844701/10000000000) pt15.1 hd7.1 (by norm_num)) (imul_px (-8429609/1000000000) (8429609/1000000000) pt15.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (8986267069/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (9067027359/10000000000) := sin_encl2 _ (129/64) (iadd (8986267069/10000000000) (9067027359/10000000000) (imul_nn (564153151/625000000) (2256711003/2500000000) pt15.2 hd7.1 (by norm_num)) (imul_nx (-40183347/10000000000) (40183347/10000000000) pt15.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-19804063/125000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-93774451/625000000) := imul_px (-19804063/125000000) (-93774451/625000000) hp7 hc7 (by norm_num)
  have hi7 : (99878221/312500000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (26193833/80000000) := imul_nn (99878221/312500000) (26193833/80000000) hp7 hs7 (by norm_num)
  have hS7 : (14951861213/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (15389617059/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (1017949917/400000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (258475907/100000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5558443/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (2824743/8388608) := rpow_mid 8 (by norm_num) rp45 rp46 h1 h2
  have hx8 : (2248591/1048576) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (2269297/1048576) := imul_nn (2248591/1048576) (2269297/1048576) hT hL8 (by norm_num)
  have hd8 := dtrig _ (1103/512) (10353/1048576) (by norm_num) hx8
  have hc8 : (-5591883817/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-5426820659/10000000000) := cos_encl2 _ (1103/512) (isub (-5591883817/10000000000) (-5426820659/10000000000) (imul_py (-550948651/1000000000) (-2754608983/5000000000) pt18.1 hd8.1 (by norm_num)) (imul_px (-82397307/10000000000) (82397307/10000000000) pt18.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8 : (2072646841/2500000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (4199894379/5000000000) := sin_encl2 _ (1103/512) (iadd (2072646841/2500000000) (4199894379/5000000000) (imul_nn (333799387/400000000) (8345391447/10000000000) pt18.2 hd8.1 (by norm_num)) (imul_nx (-54397311/10000000000) (54397311/10000000000) pt18.1 hd8.2 (by norm_num)) (by norm_num))
  have hr8 : (-1882986387/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-1797954637/10000000000) := imul_px (-1882986387/10000000000) (-1797954637/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (2746746379/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (70712699/250000000) := imul_nn (2746746379/10000000000) (70712699/250000000) hp8 hs8 (by norm_num)
  have hS8 : (6534437413/5000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (6795831211/5000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (881109197/312500000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (1433804933/500000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (326331/1048576) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (5311703/16777216) := rpow_mid 9 (by norm_num) rp47 rp48 h1 h2
  have hx9 : (2375955/1048576) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (2397933/1048576) := imul_nn (2375955/1048576) (2397933/1048576) hT hL9 (by norm_num)
  have hd9 := dtrig _ (2331/1024) (10989/1048576) (by norm_num) hx9
  have hc9 : (-3282231267/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-1601137831/2500000000) := cos_encl2 _ (2331/1024) (isub (-3282231267/5000000000) (-1601137831/2500000000) (imul_py (-6484684981/10000000000) (-6484328877/10000000000) pt21.1 hd9.1 (by norm_num)) (imul_px (-79777553/10000000000) (79777553/10000000000) pt21.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9 : (943004731/1250000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (7680373933/10000000000) := sin_encl2 _ (2331/1024) (iadd (943004731/1250000000) (7680373933/10000000000) (imul_nn (3805998437/5000000000) (7612414907/10000000000) pt21.2 hd9.1 (by norm_num)) (imul_nx (-33979513/5000000000) (33979513/5000000000) pt21.1 hd9.2 (by norm_num)) (by norm_num))
  have hr9 : (-2078323087/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-199318279/1000000000) := imul_px (-2078323087/10000000000) (-199318279/1000000000) hp9 hc9 (by norm_num)
  have hi9 : (586951593/2500000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (1215811529/5000000000) := imul_nn (586951593/2500000000) (1215811529/5000000000) hp9 hs9 (by norm_num)
  have hS9 : (10990551739/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (724904977/625000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (7635825169/2500000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (15553860859/5000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have e1 := imul_py (-110548009/200000000) (-5151821127/10000000000) hM hS9 (by norm_num)
  have e2 := imul_nn (15748889411/5000000000) (32371472913/10000000000) hT hI9 (by norm_num)
  have e3 := icmul (-18704907783/10000000000) (-1793864511/1000000000) (((9:ℕ)):ℝ) (by positivity) hr9 (by norm_num)
  have hPR : (7265470589/10000000000) ≤ PRe 9 σ t ∧ PRe 9 σ t ≤ (2320251669/2500000000) := iadd (7265470589/10000000000) (2320251669/2500000000) (iadd (6492594593/2500000000) (13609825893/5000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (141675081/125000000) (3017416967/2500000000) hT hS9 (by norm_num)
  have f2 := imul_py (-14477318/9765625) (-14317172191/10000000000) hM hI9 (by norm_num)
  have f3 := icmul (5282564337/2500000000) (10942303761/5000000000) (((9:ℕ)):ℝ) (by positivity) hi9 (by norm_num)
  have hPI : (3766571149/10000000000) ≤ PIm 9 σ t ∧ PIm 9 σ t ≤ (720523019/1250000000) := isub (3766571149/10000000000) (720523019/1250000000) (isub (25651178671/10000000000) (53788883/20000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (7265470589/10000000000)^2 ≤ PRe 9 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (3766571149/10000000000)^2 ≤ PIm 9 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 9 σ t (67/128) (17/32) (333/320) (5311703/16777216) (7265470589/10000000000) (3766571149/10000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp9.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx2 (σ t : ℝ) (h1 : (33/64) ≤ σ) (h2 : σ ≤ (67/128)) (h3 : (333/320) ≤ t) (h4 : t ≤ (21/20)) : ZC σ t := by
  refine ⟨14, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (333/320) ≤ t ∧ t ≤ (21/20) := ⟨h3, h4⟩
  have hM : (-31/64) ≤ σ - 1 ∧ σ - 1 ≤ (-61/128) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11672111/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11735495/16777216) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2 : (94543/131072) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (95409/131072) := imul_nn (94543/131072) (95409/131072) hT hL2 (by norm_num)
  have hd2 := dtrig _ (371/512) (433/131072) (by norm_num) hx2
  have hc2 : (7465645959/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (3754740613/5000000000) := cos_encl2 _ (371/512) (isub (7465645959/10000000000) (3754740613/5000000000) (imul_nn (7487543163/10000000000) (3743792011/5000000000) pt49.1 hd2.1 (by norm_num)) (imul_px (-5474301/2500000000) (5474301/2500000000) pt49.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (6603658481/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (3326582769/5000000000) := sin_encl2 _ (371/512) (iadd (6603658481/10000000000) (3326582769/5000000000) (imul_nn (1657098481/2500000000) (1325686019/2000000000) pt49.2 hd2.1 (by norm_num)) (imul_px (-24735443/10000000000) (24735443/10000000000) pt49.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (649242463/1250000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (82075111/156250000) := imul_nn (649242463/1250000000) (82075111/156250000) hp2 hc2 (by norm_num)
  have hi2 : (2297122323/5000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (2326911417/5000000000) := imul_nn (2297122323/5000000000) (2326911417/5000000000) hp2 hs2 (by norm_num)
  have hS2 : (1899242463/1250000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (238325111/156250000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (2297122323/5000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (2326911417/5000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9440101/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4760739/8388608) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3 : (1198777/1048576) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (1209671/1048576) := imul_nn (1198777/1048576) (1209671/1048576) hT hL3 (by norm_num)
  have hd3 := dtrig _ (147/128) (5447/1048576) (by norm_num) hx3
  have hc3 : (4051694239/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (4146513161/10000000000) := cos_encl2 _ (147/128) (isub (4051694239/10000000000) (4146513161/10000000000) (imul_nn (2049538023/5000000000) (2049565677/5000000000) pt50.1 hd3.1 (by norm_num)) (imul_px (-47381807/10000000000) (47381807/10000000000) pt50.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (1137478621/1250000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (4571269629/5000000000) := sin_encl2 _ (147/128) (iadd (1137478621/1250000000) (4571269629/5000000000) (imul_nn (9121122579/10000000000) (9121245647/10000000000) pt50.2 hd3.1 (by norm_num)) (imul_px (-21293611/10000000000) (21293611/10000000000) pt50.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (35621601/156250000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (2353247037/10000000000) := imul_nn (35621601/156250000) (2353247037/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (320014747/625000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (129715333/250000000) := imul_nn (320014747/625000000) (129715333/250000000) hp3 hs3 (by norm_num)
  have hS3 : (2184215271/1250000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (17606054141/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (4857240299/5000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (4921218077/5000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (8120429/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (2052215/4194304) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4 : (94543/65536) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (95409/65536) := imul_nn (94543/65536) (95409/65536) hT hL4 (by norm_num)
  have hd4 := dtrig _ (371/256) (433/65536) (by norm_num) hx4
  have hc4 : (286793391/2500000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (319591439/2500000000) := cos_encl2 _ (371/256) (isub (286793391/2500000000) (319591439/2500000000) (imul_nn (151594553/1250000000) (75798931/625000000) pt51.1 hd4.1 (by norm_num)) (imul_px (-3279143/500000000) (3279143/500000000) pt51.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (9917955873/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (9934198379/10000000000) := sin_encl2 _ (371/256) (iadd (9917955873/10000000000) (9934198379/10000000000) (imul_nn (4962984399/5000000000) (4963092727/5000000000) pt51.2 hd4.1 (by norm_num)) (imul_px (-320517/400000000) (320517/400000000) pt51.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (27762477/500000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (625486703/10000000000) := imul_nn (27762477/500000000) (625486703/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (600055281/1250000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (243033301/500000000) := imul_nn (600055281/1250000000) (243033301/500000000) hp4 hs4 (by norm_num)
  have hS4 : (4507242927/2500000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (4557885211/2500000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (7257461423/5000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (7351551087/5000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (3612623/8388608) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (7316673/16777216) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5 : (1755681/1048576) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1771999/1048576) := imul_nn (1755681/1048576) (1771999/1048576) hT hL5 (by norm_num)
  have hd5 := dtrig _ (3445/2048) (8159/1048576) (by norm_num) hx5
  have hc5 : (-297088961/2500000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-1033665091/10000000000) := cos_encl2 _ (3445/2048) (isub (-297088961/2500000000) (-1033665091/10000000000) (imul_py (-222205457/2000000000) (-22219873/200000000) pt52.1 hd5.1 (by norm_num)) (imul_px (-77328559/10000000000) (77328559/10000000000) pt52.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (9929143487/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (77708861/78125000) := sin_encl2 _ (3445/2048) (iadd (9929143487/10000000000) (77708861/78125000) (imul_nn (9937788423/10000000000) (1242261159/1250000000) pt52.2 hd5.1 (by norm_num)) (imul_nx (-1080617/1250000000) (1080617/1250000000) pt52.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-518251129/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-445156369/10000000000) := imul_px (-518251129/10000000000) (-445156369/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (534508409/1250000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (433784733/1000000000) := imul_nn (534508409/1250000000) (433784733/1000000000) hp5 hs5 (by norm_num)
  have hS5 : (17510720579/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (711455379/400000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (9395495059/5000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (74378709/39062500) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (820949/2097152) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (3330089/8388608) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6 : (977561/524288) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (986471/524288) := imul_nn (977561/524288) (986471/524288) hT hL6 (by norm_num)
  have hd6 := dtrig _ (959/512) (4455/524288) (by norm_num) hx6
  have hc6 : (-3057815371/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-289546691/1000000000) := cos_encl2 _ (959/512) (isub (-3057815371/10000000000) (-289546691/1000000000) (imul_py (-2976694873/10000000000) (-186036713/625000000) pt53.1 hd6.1 (by norm_num)) (imul_px (-40560249/5000000000) (40560249/5000000000) pt53.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (9521051541/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (1914396713/2000000000) := sin_encl2 _ (959/512) (iadd (9521051541/10000000000) (1914396713/2000000000) (imul_nn (9546345227/10000000000) (9546689879/10000000000) pt53.2 hd6.1 (by norm_num)) (imul_nx (-12646843/5000000000) (12646843/5000000000) pt53.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-303471009/2500000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-566728273/5000000000) := imul_px (-303471009/2500000000) (-566728273/5000000000) hp6 hc6 (by norm_num)
  have hi6 : (1863550601/5000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (1899931263/5000000000) := imul_nn (1863550601/5000000000) (1899931263/5000000000) hp6 hs6 (by norm_num)
  have hS6 : (16296836543/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (16652927929/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (562952283/250000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (2284081203/1000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (378655/1048576) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (6151293/16777216) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7 : (2123327/1048576) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (2142657/1048576) := imul_nn (2123327/1048576) (2142657/1048576) hT hL7 (by norm_num)
  have hd7 := dtrig _ (2083/1024) (9665/1048576) (by norm_num) hx7
  have hc7 : (-4552224881/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-1096782457/2500000000) := cos_encl2 _ (2083/1024) (isub (-4552224881/10000000000) (-1096782457/2500000000) (imul_py (-4469772291/10000000000) (-2234791209/5000000000) pt54.1 hd7.1 (by norm_num)) (imul_px (-8245259/1000000000) (8245259/1000000000) pt54.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (4451937147/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (8986652417/10000000000) := sin_encl2 _ (2083/1024) (iadd (4451937147/5000000000) (8986652417/10000000000) (imul_nn (4472536679/5000000000) (8945453353/10000000000) pt54.2 hd7.1 (by norm_num)) (imul_nx (-5149883/1250000000) (5149883/1250000000) pt54.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-1669053379/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-792126009/5000000000) := imul_px (-1669053379/10000000000) (-792126009/5000000000) hp7 hc7 (by norm_num)
  have hi7 : (3215309639/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (5271867/16000000) := imul_nn (3215309639/10000000000) (5271867/16000000) hp7 hs7 (by norm_num)
  have hS7 : (3656945791/2500000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (15068675911/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (25733400959/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (5227145781/2000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5649481/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (5742015/16777216) := rpow_mid 8 (by norm_num) rp19 rp20 h1 h2
  have hx8 : (2269033/1048576) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (2289815/1048576) := imul_nn (2269033/1048576) (2289815/1048576) hT hL8 (by norm_num)
  have hd8 := dtrig _ (1113/512) (10391/1048576) (by norm_num) hx8
  have hc8 : (-179782467/312500000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-2794762549/5000000000) := cos_encl2 _ (1113/512) (isub (-179782467/312500000) (-2794762549/5000000000) (imul_py (-708927657/1250000000) (-2835571393/5000000000) pt55.1 hd8.1 (by norm_num)) (imul_px (-10202211/1250000000) (10202211/1250000000) pt55.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8 : (1022449167/1250000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (829240111/1000000000) := sin_encl2 _ (1113/512) (iadd (1022449167/1250000000) (829240111/1000000000) (imul_nn (4117897511/5000000000) (16086327/19531250) pt55.2 hd8.1 (by norm_num)) (imul_nx (-28100843/5000000000) (28100843/5000000000) pt55.1 hd8.2 (by norm_num)) (by norm_num))
  have hr8 : (-1968981977/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-235273807/1250000000) := imul_px (-1968981977/10000000000) (-235273807/1250000000) hp8 hc8 (by norm_num)
  have hi8 : (1377178941/5000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (2838080619/10000000000) := imul_nn (1377178941/5000000000) (2838080619/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (12658801187/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (2637297091/2000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (28487758841/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (7243452381/2500000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (2655849/8388608) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (2701835/8388608) := rpow_mid 9 (by norm_num) rp22 rp23 h1 h2
  have hx9 : (2397555/1048576) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (2419341/1048576) := imul_nn (2397555/1048576) (2419341/1048576) hT hL9 (by norm_num)
  have hd9 := dtrig _ (147/64) (10893/1048576) (by norm_num) hx9
  have hc9 : (-3358553499/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-6561383603/10000000000) := cos_encl2 _ (147/64) (isub (-3358553499/5000000000) (-6561383603/10000000000) (imul_py (-663942443/1000000000) (-6639066171/10000000000) pt56.1 hd9.1 (by norm_num)) (imul_px (-9710321/1250000000) (9710321/1250000000) pt56.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9 : (7408460477/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (754680963/1000000000) := sin_encl2 _ (147/64) (iadd (7408460477/10000000000) (754680963/1000000000) (imul_nn (934679163/1250000000) (7477836803/10000000000) pt56.2 hd9.1 (by norm_num)) (imul_nx (-68972827/10000000000) (68972827/10000000000) pt56.1 hd9.2 (by norm_num)) (by norm_num))
  have hr9 : (-432694311/2000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-1038673167/5000000000) := imul_px (-432694311/2000000000) (-1038673167/5000000000) hp9 hc9 (by norm_num)
  have hi9 : (1172766229/5000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (2430705357/10000000000) := imul_nn (1172766229/5000000000) (2430705357/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (327979051/312500000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (11109139121/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (30833291299/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (31404514881/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (5026691/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (5117939/16777216) := rpow_mid 10 (by norm_num) rp25 rp26 h1 h2
  have hx10 : (1256069/524288) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (1267579/524288) := imul_nn (1256069/524288) (1267579/524288) hT hL10 (by norm_num)
  have hd10 := dtrig _ (4929/2048) (5755/524288) (by norm_num) hx10
  have hc10 : (-749288111/1000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (-3672619973/5000000000) := cos_encl2 _ (4929/2048) (isub (-749288111/1000000000) (-3672619973/5000000000) (imul_py (-463705251/625000000) (-92735463/125000000) pt57.1 hd10.1 (by norm_num)) (imul_px (-36798547/5000000000) (36798547/5000000000) pt57.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10 : (6622947311/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (1696557777/2500000000) := sin_encl2 _ (4929/2048) (iadd (6622947311/10000000000) (1696557777/2500000000) (imul_nn (1676096811/2500000000) (268191647/400000000) pt57.2 hd10.1 (by norm_num)) (imul_nx (-81439933/10000000000) (81439933/10000000000) pt57.1 hd10.2 (by norm_num)) (by norm_num))
  have hr10 : (-2285725383/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (-1100368843/5000000000) := imul_px (-2285725383/10000000000) (-1100368843/5000000000) hp10 hc10 (by norm_num)
  have hi10 : (992164303/5000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (82806389/400000000) := imul_nn (992164303/5000000000) (82806389/400000000) hp10 hs10 (by norm_num)
  have hS10 : (8209604249/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (1781680287/2000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (6563523981/2000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (16737337303/5000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (4782067/16777216) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (2436251/8388608) := rpow_mid 11 (by norm_num) rp28 rp29 h1 h2
  have hx11 : (2616097/1048576) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (2640095/1048576) := imul_nn (2616097/1048576) (2640095/1048576) hT hL11 (by norm_num)
  have hd11 := dtrig _ (5133/2048) (11999/1048576) (by norm_num) hx11
  have hc11 : (-4058582073/5000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-1596167151/2000000000) := cos_encl2 _ (5133/2048) (isub (-4058582073/5000000000) (-1596167151/2000000000) (imul_py (-1609852691/2000000000) (-4024368223/5000000000) pt58.1 hd11.1 (by norm_num)) (imul_px (-67900691/10000000000) (67900691/10000000000) pt58.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11 : (1460312509/2500000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (1506464051/2500000000) := sin_encl2 _ (5133/2048) (iadd (1460312509/2500000000) (1506464051/2500000000) (imul_nn (593335887/1000000000) (593374737/1000000000) pt58.2 hd11.1 (by norm_num)) (imul_nx (-46054417/5000000000) (46054417/5000000000) pt58.1 hd11.2 (by norm_num)) (by norm_num))
  have hr11 : (-1178708629/5000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-568701197/2500000000) := imul_px (-1178708629/5000000000) (-568701197/2500000000) hp11 hc11 (by norm_num)
  have hi11 : (832475693/5000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (875025881/5000000000) := imul_nn (832475693/5000000000) (875025881/5000000000) hp11 hs11 (by norm_num)
  have hS11 : (5852186991/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (6633596647/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (34482571291/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (1100772699/312500000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (4569153/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (4658727/16777216) := rpow_mid 12 (by norm_num) rp31 rp32 h1 h2
  have hx12 : (1355733/524288) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (1368107/524288) := imul_nn (1355733/524288) (1368107/524288) hT hL12 (by norm_num)
  have hd12 := dtrig _ (665/256) (6187/524288) (by norm_num) hx12
  have hc12 : (-8617851889/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-8495116203/10000000000) := cos_encl2 _ (665/256) (isub (-8617851889/10000000000) (-8495116203/10000000000) (imul_py (-8556781947/10000000000) (-1711237229/2000000000) pt59.1 hd12.1 (by norm_num)) (imul_px (-30534971/5000000000) (30534971/5000000000) pt59.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12 : (158554561/312500000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (2638029727/5000000000) := sin_encl2 _ (665/256) (iadd (158554561/312500000) (2638029727/5000000000) (imul_nn (2587361267/5000000000) (646885359/1250000000) pt59.2 hd12.1 (by norm_num)) (imul_nx (-50488291/5000000000) (50488291/5000000000) pt59.1 hd12.2 (by norm_num)) (by norm_num))
  have hr12 : (-2393020349/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-462716647/2000000000) := imul_px (-2393020349/10000000000) (-462716647/2000000000) hp12 hc12 (by norm_num)
  have hi12 : (690898941/5000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (1465065517/10000000000) := imul_nn (690898941/5000000000) (1465065517/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (1729583321/5000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (1080003353/2500000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (35864369173/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (7337958377/2000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (4381673/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (2235183/8388608) := rpow_mid 13 (by norm_num) rp61 rp62 h1 h2
  have hx13 : (1399381/524288) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (1412011/524288) := imul_nn (1399381/524288) (1412011/524288) hT hL13 (by norm_num)
  have hd13 := dtrig _ (5491/2048) (6315/524288) (by norm_num) hx13
  have hc13 : (-2253022503/2500000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-8904398853/10000000000) := cos_encl2 _ (5491/2048) (isub (-2253022503/2500000000) (-8904398853/10000000000) (imul_py (-111982117/125000000) (-1791583901/2000000000) pt60.1 hd13.1 (by norm_num)) (imul_px (-13380163/2500000000) (13380163/2500000000) pt60.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13 : (1083799647/2500000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (4551331179/10000000000) := sin_encl2 _ (5491/2048) (iadd (1083799647/2500000000) (4551331179/10000000000) (imul_nn (111077593/250000000) (4443426047/10000000000) pt60.2 hd13.1 (by norm_num)) (imul_nx (-26976283/2500000000) (26976283/2500000000) pt60.1 hd13.2 (by norm_num)) (by norm_num))
  have hr13 : (-2401312637/10000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-2325544597/10000000000) := imul_px (-2401312637/10000000000) (-2325544597/10000000000) hp13 hc13 (by norm_num)
  have hi13 : (141526927/1250000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (1212723027/10000000000) := imul_nn (141526927/1250000000) (1212723027/10000000000) hp13 hs13 (by norm_num)
  have hS13 : (211570801/2000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (398893763/2000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (36996584589/10000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (1184453591/312500000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (2107479/8388608) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (268923/1048576) := rpow_mid 14 (by norm_num) rp64 rp65 h1 h2
  have hx14 : (2879671/1048576) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (2905929/1048576) := imul_nn (2879671/1048576) (2905929/1048576) hT hL14 (by norm_num)
  have hd14 := dtrig _ (2825/1024) (13129/1048576) (by norm_num) hx14
  have hc14 : (-4661489381/5000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (-57679473/62500000) := cos_encl2 _ (2825/1024) (isub (-4661489381/5000000000) (-57679473/62500000) (imul_py (-463810539/500000000) (-4637741831/5000000000) pt63.1 hd14.1 (by norm_num)) (imul_px (-23383991/5000000000) (23383991/5000000000) pt63.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14 : (723757553/2000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (3851371531/10000000000) := sin_encl2 _ (2825/1024) (iadd (723757553/2000000000) (3851371531/10000000000) (imul_nn (1867466627/5000000000) (1867613021/5000000000) pt63.2 hd14.1 (by norm_num)) (imul_nx (-116145489/10000000000) (116145489/10000000000) pt63.1 hd14.2 (by norm_num)) (by norm_num))
  have hr14 : (-2391017359/10000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (-463708031/2000000000) := imul_px (-2391017359/10000000000) (-463708031/2000000000) hp14 hc14 (by norm_num)
  have hi14 : (909151937/10000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (987741839/10000000000) := imul_nn (909151937/10000000000) (987741839/10000000000) hp14 hs14 (by norm_num)
  have hS14 : (-666581677/5000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-16203567/500000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (18952868263/5000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (38890256751/10000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have e1 := imul_nx (154440247/10000000000) (645751/10000000) hM hS14 (by norm_num)
  have e2 := imul_nn (2465353567/625000000) (40834769589/10000000000) hT hI14 (by norm_num)
  have e3 := icmul (-16737121513/5000000000) (-3245956217/1000000000) (((14:ℕ)):ℝ) (by positivity) hr14 (by norm_num)
  have hPR : (6125854293/10000000000) ≤ PRe 14 σ t ∧ PRe 14 σ t ≤ (9020958419/10000000000) := iadd (6125854293/10000000000) (9020958419/10000000000) (iadd (39600097319/10000000000) (41480520589/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-699910761/5000000000) (-168618369/5000000000) hT hS14 (by norm_num)
  have f2 := imul_py (-9418734057/5000000000) (-18064452563/10000000000) hM hI14 (by norm_num)
  have f3 := icmul (6364063559/5000000000) (6914192873/5000000000) (((14:ℕ)):ℝ) (by positivity) hi14 (by norm_num)
  have hPI : (567249059/2000000000) ≤ PIm 14 σ t ∧ PIm 14 σ t ≤ (2886052129/5000000000) := isub (567249059/2000000000) (2886052129/5000000000) (isub (16664631041/10000000000) (1156264461/625000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (6125854293/10000000000)^2 ≤ PRe 14 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (567249059/2000000000)^2 ≤ PIm 14 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 14 σ t (33/64) (67/128) (21/20) (268923/1048576) (6125854293/10000000000) (567249059/2000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp14.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx3 (σ t : ℝ) (h1 : (67/128) ≤ σ) (h2 : σ ≤ (17/32)) (h3 : (333/320) ≤ t) (h4 : t ≤ (21/20)) : ZC σ t := by
  refine ⟨10, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (333/320) ≤ t ∧ t ≤ (21/20) := ⟨h3, h4⟩
  have hM : (-61/128) ≤ σ - 1 ∧ σ - 1 ≤ (-15/32) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11609075/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (2918029/4194304) := rpow_mid 2 (by norm_num) rp33 rp34 h1 h2
  have hx2 : (94543/131072) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (95409/131072) := imul_nn (94543/131072) (95409/131072) hT hL2 (by norm_num)
  have hd2 := dtrig _ (371/512) (433/131072) (by norm_num) hx2
  have hc2 : (7465645959/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (3754740613/5000000000) := cos_encl2 _ (371/512) (isub (7465645959/10000000000) (3754740613/5000000000) (imul_nn (7487543163/10000000000) (3743792011/5000000000) pt49.1 hd2.1 (by norm_num)) (imul_px (-5474301/2500000000) (5474301/2500000000) pt49.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (6603658481/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (3326582769/5000000000) := sin_encl2 _ (371/512) (iadd (6603658481/10000000000) (3326582769/5000000000) (imul_nn (1657098481/2500000000) (1325686019/2000000000) pt49.2 hd2.1 (by norm_num)) (imul_px (-24735443/10000000000) (24735443/10000000000) pt49.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (5165889493/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (2612219333/5000000000) := imul_nn (5165889493/10000000000) (2612219333/5000000000) hp2 hc2 (by norm_num)
  have hi2 : (4569433127/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (925737857/2000000000) := imul_nn (4569433127/10000000000) (925737857/2000000000) hp2 hs2 (by norm_num)
  have hS2 : (15165889493/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (7612219333/5000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (4569433127/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (925737857/2000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (146241/262144) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4720053/8388608) := rpow_mid 3 (by norm_num) rp35 rp36 h1 h2
  have hx3 : (1198777/1048576) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (1209671/1048576) := imul_nn (1198777/1048576) (1209671/1048576) hT hL3 (by norm_num)
  have hd3 := dtrig _ (147/128) (5447/1048576) (by norm_num) hx3
  have hc3 : (4051694239/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (4146513161/10000000000) := cos_encl2 _ (147/128) (isub (4051694239/10000000000) (4146513161/10000000000) (imul_nn (2049538023/5000000000) (2049565677/5000000000) pt50.1 hd3.1 (by norm_num)) (imul_px (-47381807/10000000000) (47381807/10000000000) pt50.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (1137478621/1250000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (4571269629/5000000000) := sin_encl2 _ (147/128) (iadd (1137478621/1250000000) (4571269629/5000000000) (imul_nn (9121122579/10000000000) (9121245647/10000000000) pt50.2 hd3.1 (by norm_num)) (imul_px (-21293611/10000000000) (21293611/10000000000) pt50.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (452059797/2000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (233313583/1000000000) := imul_nn (452059797/2000000000) (233313583/1000000000) hp3 hc3 (by norm_num)
  have hi3 : (2538238693/5000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (5144270641/10000000000) := imul_nn (2538238693/5000000000) (5144270641/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (8713094239/5000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (548674203/312500000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (9645910513/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (4886479963/5000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (2008239/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (4060217/8388608) := rpow_mid 4 (by norm_num) rp37 rp38 h1 h2
  have hx4 : (94543/65536) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (95409/65536) := imul_nn (94543/65536) (95409/65536) hT hL4 (by norm_num)
  have hd4 := dtrig _ (371/256) (433/65536) (by norm_num) hx4
  have hc4 : (286793391/2500000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (319591439/2500000000) := cos_encl2 _ (371/256) (isub (286793391/2500000000) (319591439/2500000000) (imul_nn (151594553/1250000000) (75798931/625000000) pt51.1 hd4.1 (by norm_num)) (imul_px (-3279143/500000000) (3279143/500000000) pt51.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (9917955873/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (9934198379/10000000000) := sin_encl2 _ (371/256) (iadd (9917955873/10000000000) (9934198379/10000000000) (imul_nn (4962984399/5000000000) (4963092727/5000000000) pt51.2 hd4.1 (by norm_num)) (imul_px (-320517/400000000) (320517/400000000) pt51.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (54926841/1000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (154687237/2500000000) := imul_nn (54926841/1000000000) (154687237/2500000000) hp4 hc4 (by norm_num)
  have hi4 : (2374366019/5000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (480830683/1000000000) := imul_nn (2374366019/5000000000) (480830683/1000000000) hp4 hs4 (by norm_num)
  have hS4 : (2246932111/1250000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (4544080861/2500000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (14394642551/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (3645316689/2500000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (3567483/8388608) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (7225251/16777216) := rpow_mid 5 (by norm_num) rp39 rp40 h1 h2
  have hx5 : (1755681/1048576) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1771999/1048576) := imul_nn (1755681/1048576) (1771999/1048576) hT hL5 (by norm_num)
  have hd5 := dtrig _ (3445/2048) (8159/1048576) (by norm_num) hx5
  have hc5 : (-297088961/2500000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-1033665091/10000000000) := cos_encl2 _ (3445/2048) (isub (-297088961/2500000000) (-1033665091/10000000000) (imul_py (-222205457/2000000000) (-22219873/200000000) pt52.1 hd5.1 (by norm_num)) (imul_px (-77328559/10000000000) (77328559/10000000000) pt52.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (9929143487/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (77708861/78125000) := sin_encl2 _ (3445/2048) (iadd (9929143487/10000000000) (77708861/78125000) (imul_nn (9937788423/10000000000) (1242261159/1250000000) pt52.2 hd5.1 (by norm_num)) (imul_nx (-1080617/1250000000) (1080617/1250000000) pt52.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-511775569/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-219797053/5000000000) := imul_px (-511775569/10000000000) (-219797053/5000000000) hp5 hc5 (by norm_num)
  have hi5 : (844527497/2000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (2141822913/5000000000) := imul_nn (844527497/2000000000) (2141822913/5000000000) hp5 hs5 (by norm_num)
  have hS5 : (17463681319/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (8868364669/5000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (4654320009/2500000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (9432456291/5000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (6476299/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6567597/16777216) := rpow_mid 6 (by norm_num) rp41 rp42 h1 h2
  have hx6 : (977561/524288) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (986471/524288) := imul_nn (977561/524288) (986471/524288) hT hL6 (by norm_num)
  have hd6 := dtrig _ (959/512) (4455/524288) (by norm_num) hx6
  have hc6 : (-3057815371/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-289546691/1000000000) := cos_encl2 _ (959/512) (isub (-3057815371/10000000000) (-289546691/1000000000) (imul_py (-2976694873/10000000000) (-186036713/625000000) pt53.1 hd6.1 (by norm_num)) (imul_px (-40560249/5000000000) (40560249/5000000000) pt53.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (9521051541/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (1914396713/2000000000) := sin_encl2 _ (959/512) (iadd (9521051541/10000000000) (1914396713/2000000000) (imul_nn (9546345227/10000000000) (9546689879/10000000000) pt53.2 hd6.1 (by norm_num)) (imul_nx (-12646843/5000000000) (12646843/5000000000) pt53.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-1197010223/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-1117700901/10000000000) := imul_px (-1197010223/10000000000) (-1117700901/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (1837646263/5000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (1873520927/5000000000) := imul_nn (1837646263/5000000000) (1873520927/5000000000) hp6 hs6 (by norm_num)
  have hS6 : (2033333887/1250000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (16619028437/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (11146286281/5000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (5652988609/2500000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (5967073/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (6058485/16777216) := rpow_mid 7 (by norm_num) rp43 rp44 h1 h2
  have hx7 : (2123327/1048576) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (2142657/1048576) := imul_nn (2123327/1048576) (2142657/1048576) hT hL7 (by norm_num)
  have hd7 := dtrig _ (2083/1024) (9665/1048576) (by norm_num) hx7
  have hc7 : (-4552224881/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-1096782457/2500000000) := cos_encl2 _ (2083/1024) (isub (-4552224881/10000000000) (-1096782457/2500000000) (imul_py (-4469772291/10000000000) (-2234791209/5000000000) pt54.1 hd7.1 (by norm_num)) (imul_px (-8245259/1000000000) (8245259/1000000000) pt54.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (4451937147/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (8986652417/10000000000) := sin_encl2 _ (2083/1024) (iadd (4451937147/5000000000) (8986652417/10000000000) (imul_nn (4472536679/5000000000) (8945453353/10000000000) pt54.2 hd7.1 (by norm_num)) (imul_nx (-5149883/1250000000) (5149883/1250000000) pt54.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-1643871437/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-1560349699/10000000000) := imul_px (-1643871437/10000000000) (-1560349699/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (3166798823/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (162260231/500000000) := imul_nn (3166798823/10000000000) (162260231/500000000) hp7 hs7 (by norm_num)
  have hS7 : (14622799659/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (7529339369/5000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (5091874277/2000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (1616072441/625000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5558443/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (2824743/8388608) := rpow_mid 8 (by norm_num) rp45 rp46 h1 h2
  have hx8 : (2269033/1048576) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (2289815/1048576) := imul_nn (2269033/1048576) (2289815/1048576) hT hL8 (by norm_num)
  have hd8 := dtrig _ (1113/512) (10391/1048576) (by norm_num) hx8
  have hc8 : (-179782467/312500000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-2794762549/5000000000) := cos_encl2 _ (1113/512) (isub (-179782467/312500000) (-2794762549/5000000000) (imul_py (-708927657/1250000000) (-2835571393/5000000000) pt55.1 hd8.1 (by norm_num)) (imul_px (-10202211/1250000000) (10202211/1250000000) pt55.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8 : (1022449167/1250000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (829240111/1000000000) := sin_encl2 _ (1113/512) (iadd (1022449167/1250000000) (829240111/1000000000) (imul_nn (4117897511/5000000000) (16086327/19531250) pt55.2 hd8.1 (by norm_num)) (imul_nx (-28100843/5000000000) (28100843/5000000000) pt55.1 hd8.2 (by norm_num)) (by norm_num))
  have hr8 : (-1937253057/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-370372017/2000000000) := imul_px (-1937253057/10000000000) (-370372017/2000000000) hp8 hc8 (by norm_num)
  have hi8 : (42343329/156250000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (558469343/2000000000) := imul_nn (42343329/156250000) (558469343/2000000000) hp8 hs8 (by norm_num)
  have hS8 : (6342773301/5000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (13206818653/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (28169344441/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (28649505771/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (326331/1048576) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (5311703/16777216) := rpow_mid 9 (by norm_num) rp47 rp48 h1 h2
  have hx9 : (2397555/1048576) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (2419341/1048576) := imul_nn (2397555/1048576) (2419341/1048576) hT hL9 (by norm_num)
  have hd9 := dtrig _ (147/64) (10893/1048576) (by norm_num) hx9
  have hc9 : (-3358553499/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-6561383603/10000000000) := cos_encl2 _ (147/64) (isub (-3358553499/5000000000) (-6561383603/10000000000) (imul_py (-663942443/1000000000) (-6639066171/10000000000) pt56.1 hd9.1 (by norm_num)) (imul_px (-9710321/1250000000) (9710321/1250000000) pt56.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9 : (7408460477/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (754680963/1000000000) := sin_encl2 _ (147/64) (iadd (7408460477/10000000000) (754680963/1000000000) (imul_nn (934679163/1250000000) (7477836803/10000000000) pt56.2 hd9.1 (by norm_num)) (imul_nx (-68972827/10000000000) (68972827/10000000000) pt56.1 hd9.2 (by norm_num)) (by norm_num))
  have hr9 : (-425330131/2000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-255248889/1250000000) := imul_px (-425330131/2000000000) (-255248889/1250000000) hp9 hc9 (by norm_num)
  have hi9 : (461122573/2000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (2389336309/10000000000) := imul_nn (461122573/2000000000) (2389336309/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (10558895947/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (11164827541/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (15237478653/5000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (193992763/62500000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2468537/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (628337/2097152) := rpow_mid 10 (by norm_num) rp66 rp67 h1 h2
  have hx10 : (1256069/524288) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (1267579/524288) := imul_nn (1256069/524288) (1267579/524288) hT hL10 (by norm_num)
  have hd10 := dtrig _ (4929/2048) (5755/524288) (by norm_num) hx10
  have hc10 : (-749288111/1000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (-3672619973/5000000000) := cos_encl2 _ (4929/2048) (isub (-749288111/1000000000) (-3672619973/5000000000) (imul_py (-463705251/625000000) (-92735463/125000000) pt57.1 hd10.1 (by norm_num)) (imul_px (-36798547/5000000000) (36798547/5000000000) pt57.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10 : (6622947311/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (1696557777/2500000000) := sin_encl2 _ (4929/2048) (iadd (6622947311/10000000000) (1696557777/2500000000) (imul_nn (1676096811/2500000000) (268191647/400000000) pt57.2 hd10.1 (by norm_num)) (imul_nx (-81439933/10000000000) (81439933/10000000000) pt57.1 hd10.2 (by norm_num)) (by norm_num))
  have hr10 : (-2244975299/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (-216150243/1000000000) := imul_px (-2244975299/10000000000) (-216150243/1000000000) hp10 hc10 (by norm_num)
  have hi10 : (97447577/500000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (1016626381/5000000000) := imul_nn (97447577/500000000) (1016626381/5000000000) hp10 hs10 (by norm_num)
  have hS10 : (1039240081/1250000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (9003325111/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (16211954423/5000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (16536047421/5000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have e1 := imul_py (-1072661781/2500000000) (-3897150303/10000000000) hM hS10 (by norm_num)
  have e2 := imul_nn (16870565071/5000000000) (6945139917/2000000000) hT hI10 (by norm_num)
  have e3 := icmul (-2244975299/1000000000) (-216150243/100000000) (((10:ℕ)):ℝ) (by positivity) hr10 (by norm_num)
  have hPR : (1750182507/2500000000) ≤ PRe 10 σ t ∧ PRe 10 σ t ≤ (4606762491/5000000000) := iadd (1750182507/2500000000) (4606762491/5000000000) (iadd (14725241509/5000000000) (15414274641/5000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (4325836837/5000000000) (9453491367/10000000000) hT hS10 (by norm_num)
  have f2 := imul_py (-15760920199/10000000000) (-15198707271/10000000000) hM hI10 (by norm_num)
  have f3 := icmul (97447577/50000000) (1016626381/500000000) (((10:ℕ)):ℝ) (by positivity) hi10 (by norm_num)
  have hPI : (140714133/400000000) ≤ PIm 10 σ t ∧ PIm 10 σ t ≤ (2862448083/5000000000) := isub (140714133/400000000) (2862448083/5000000000) (isub (4770076189/2000000000) (12607205783/5000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (1750182507/2500000000)^2 ≤ PRe 10 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (140714133/400000000)^2 ≤ PIm 10 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 10 σ t (67/128) (17/32) (21/20) (628337/2097152) (1750182507/2500000000) (140714133/400000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp10.2 hdR hdI (by norm_num)

theorem cover (σ t : ℝ) (h1 : (33/64) ≤ σ) (h2 : σ ≤ (17/32)) (h3 : (33/32) ≤ t) (h4 : t ≤ (21/20)) : ZC σ t := by
  rcases le_total t (333/320) with g1 | g1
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

theorem zeta_ne_zero_rect (s : ℂ) : (33/64) ≤ s.re → s.re ≤ (17/32) → (33/32) ≤ |s.im| → |s.im| ≤ (21/20) → riemannZeta s ≠ 0 := by
  intro h1 h2 h0 h3
  exact zeta_of_ZC s (by linarith) (by linarith) (cover s.re |s.im| h1 h2 h0 h3)

end RB_T120_c31
end EM

#print axioms EM.RB_T120_c31.zeta_ne_zero_rect
